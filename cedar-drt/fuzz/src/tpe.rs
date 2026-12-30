/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

//! Test utilities for type-directed partial evaluation fuzz targets

use cedar_drt::tests::drop_some_entities;
use cedar_lean_ffi::{
    CedarLeanFfi, FfiError, LeanSchema, UncheckedPartialEntity, UncheckedPartialRequest,
    ValidationResponse,
};
use cedar_policy::pst::{Clause, Expr, UnaryOp};
use cedar_policy::{
    Context, Entities, Entity, EntityId, EntityUid, PartialAttribute, PartialContext,
    PartialEntities, PartialEntity, PartialEntityUid, PartialRecord, PartialRequest, Policy,
    PolicyId, PolicySet, Request, RestrictedExpression, Schema, Validator,
};
use cedar_policy_core::ast::{self, Value, ValueKind};
use cedar_policy_core::extensions::Extensions;
use cedar_policy_core::tpe::residual::Residual;
use cedar_policy_core::validator::types::{Attributes, Type};
use cedar_policy_generators::{
    abac::ABACRequest, hierarchy::HierarchyGenerator, schema, schema_gen::SchemaGen,
    settings::ABACSettings,
};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::debug;
use ref_cast::RefCast;
use smol_str::SmolStr;
use std::collections::{BTreeMap, HashMap, HashSet};
use std::convert::TryFrom;
use std::sync::Arc;

use crate::{abac, schemas};

/// Generates a schema and a hierarchy of entities for it, including its action entities.
pub fn arbitrary_schema_and_entities(
    settings: ABACSettings,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<(Schema, Entities)> {
    let generated_schema = schema::Schema::arbitrary(settings, u)?;
    let hierarchy = generated_schema.arbitrary_hierarchy(u)?;
    let schema =
        Schema::try_from(generated_schema).map_err(|_| arbitrary::Error::IncorrectFormat)?;
    let entities = schemas::add_actions_to_entities(
        &schema,
        Entities::try_from(hierarchy).map_err(|_| arbitrary::Error::NotEnoughData)?,
    )?;
    Ok((schema, entities))
}

/// Generates a schema and 8 requests for it.
pub fn arbitrary_schema_and_requests(
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<(Schema, [ABACRequest; 8])> {
    let generated_schema = schema::Schema::arbitrary(ABACSettings::undirected(), u)?;
    let hierarchy = generated_schema.arbitrary_hierarchy(u)?;
    let requests = [
        generated_schema.arbitrary_request(&hierarchy, u)?,
        generated_schema.arbitrary_request(&hierarchy, u)?,
        generated_schema.arbitrary_request(&hierarchy, u)?,
        generated_schema.arbitrary_request(&hierarchy, u)?,
        generated_schema.arbitrary_request(&hierarchy, u)?,
        generated_schema.arbitrary_request(&hierarchy, u)?,
        generated_schema.arbitrary_request(&hierarchy, u)?,
        generated_schema.arbitrary_request(&hierarchy, u)?,
    ];
    let schema =
        Schema::try_from(generated_schema).map_err(|_| arbitrary::Error::IncorrectFormat)?;
    Ok((schema, requests))
}

/// Size hint for the inputs of [`arbitrary_schema_and_entities`].
pub fn schema_and_entities_size_hint(
    depth: usize,
) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
    Ok(arbitrary::size_hint::and_all(&[
        schema::Schema::arbitrary_size_hint(depth)?,
        HierarchyGenerator::size_hint(depth),
    ]))
}

/// Size hint for the inputs of [`arbitrary_schema_and_requests`].
pub fn schema_and_requests_size_hint(
    depth: usize,
) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
    Ok(arbitrary::size_hint::and_all(&[
        schema_and_entities_size_hint(depth)?,
        schema::Schema::arbitrary_request_size_hint(depth),
        schema::Schema::arbitrary_request_size_hint(depth),
        schema::Schema::arbitrary_request_size_hint(depth),
        schema::Schema::arbitrary_request_size_hint(depth),
        schema::Schema::arbitrary_request_size_hint(depth),
        schema::Schema::arbitrary_request_size_hint(depth),
        schema::Schema::arbitrary_request_size_hint(depth),
        schema::Schema::arbitrary_request_size_hint(depth),
    ]))
}

/// Downgrade one concrete attribute value of declared type `ty` into an arbitrary
/// [`PartialAttribute`].
///
/// Only emits [`PartialAttribute::Absent`] for a declared optional attribute missing from a
/// nested record, so the result stays valid and consistent with `value`.
fn arbitrary_partial_attribute(
    value: &Value,
    ty: Option<&Type>,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<PartialAttribute> {
    if let ValueKind::Record(fields) = value.value_kind() {
        if u.ratio(1, 2)? {
            let declared = match ty {
                Some(Type::Record { attrs, .. }) => Some(attrs),
                _ => None,
            };
            return Ok(PartialAttribute::Record(PartialRecord::new(
                arbitrary_partial_fields(fields.as_ref(), declared, u)?,
            )));
        }
    }
    Ok(match u.int_in_range::<u8>(0..=2)? {
        0 => PartialAttribute::Value(RestrictedExpression::from(ast::RestrictedExpr::from(
            value.clone(),
        ))),
        1 => PartialAttribute::Present,
        _ => PartialAttribute::Unknown,
    })
}

/// Downgrade the concrete fields of a record whose declared attributes are `declared`.
///
/// A stated field may be omitted, leaving it to the schema-inferred default. A declared field the
/// record lacks is optional (the record is valid), so it may be stated `Absent`.
fn arbitrary_partial_fields(
    fields: &BTreeMap<SmolStr, Value>,
    declared: Option<&Attributes>,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<Vec<(SmolStr, PartialAttribute)>> {
    let mut out = Vec::new();
    for (k, v) in fields {
        // `ratio` is `true` once the input is exhausted, so keeping data is the default.
        if !u.ratio(4, 5)? {
            continue;
        }
        let ty = declared
            .and_then(|d| d.get_attr(k))
            .map(|at| at.attr_type.as_ref());
        out.push((k.clone(), arbitrary_partial_attribute(v, ty, u)?));
    }
    for (k, _) in declared.into_iter().flat_map(Attributes::iter) {
        if !fields.contains_key(k) && u.ratio(1, 2)? {
            out.push((k.clone(), PartialAttribute::Absent));
        }
    }
    Ok(out)
}

/// Downgrade concrete attributes or tags with declared attributes `declared` (`None` for tags);
/// every state produced is schema-valid, so the result passes the validation gate in
/// `PartialEntity::new`/`PartialRequest::new`.
fn to_partial_attrs<'a>(
    pairs: impl Iterator<Item = (&'a SmolStr, &'a ast::PartialValue)>,
    declared: Option<&Attributes>,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<PartialRecord> {
    let fields = pairs
        .map(|(k, v)| Ok((k.clone(), Value::try_from(v.clone())?)))
        .collect::<Result<BTreeMap<_, _>, ast::PartialValueToValueError>>()
        .map_err(|_| arbitrary::Error::IncorrectFormat)?;
    Ok(PartialRecord::new(arbitrary_partial_fields(
        &fields, declared, u,
    )?))
}

/// Downgrade concrete tags whose values have type `tag_ty`. A tag from `tag_keys` the entity lacks
/// may be stated `Absent`; nothing may be stated when the entity type declares no tags.
fn to_partial_tags<'a>(
    pairs: impl Iterator<Item = (&'a SmolStr, &'a ast::PartialValue)>,
    tag_ty: Option<&Type>,
    tag_keys: &[SmolStr],
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<PartialRecord> {
    let tags = pairs
        .map(|(k, v)| Ok((k.clone(), Value::try_from(v.clone())?)))
        .collect::<Result<BTreeMap<_, _>, ast::PartialValueToValueError>>()
        .map_err(|_| arbitrary::Error::IncorrectFormat)?;
    let mut out = Vec::new();
    for (k, v) in &tags {
        if u.ratio(4, 5)? {
            out.push((k.clone(), arbitrary_partial_attribute(v, tag_ty, u)?));
        }
    }
    if tag_ty.is_some() {
        for k in tag_keys {
            if !tags.contains_key(k) && u.ratio(1, 2)? {
                out.push((k.clone(), PartialAttribute::Absent));
            }
        }
    }
    Ok(PartialRecord::new(out))
}

/// A concrete value of a different kind than `v`, so it is ill-typed wherever `v` is well typed.
fn ill_typed_like(v: &Value) -> Value {
    match v.value_kind() {
        ValueKind::Lit(ast::Literal::Long(_)) => Value::from("ill-typed"),
        _ => Value::from(0),
    }
}

fn value_attr(v: &Value) -> PartialAttribute {
    PartialAttribute::Value(RestrictedExpression::from(ast::RestrictedExpr::from(
        v.clone(),
    )))
}

/// An arbitrary, possibly schema-violating, state for the concrete value `v`: a nested partial
/// record (also where `v` is not a record), an ill-typed value, or any of the plain states.
fn unchecked_partial_value(
    v: &Value,
    depth: u32,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<PartialAttribute> {
    Ok(match u.int_in_range::<u8>(0..=6)? {
        1 => PartialAttribute::Present,
        2 => PartialAttribute::Absent,
        3 => PartialAttribute::Unknown,
        4 if depth > 0 => {
            let empty = BTreeMap::new();
            let fields = match v.value_kind() {
                ValueKind::Record(fields) => fields.as_ref(),
                _ => &empty,
            };
            PartialAttribute::Record(PartialRecord::new(unchecked_partial_fields(
                fields.iter(),
                depth - 1,
                u,
            )?))
        }
        5 => value_attr(&ill_typed_like(v)),
        _ => value_attr(v),
    })
}

/// As [`unchecked_partial_value`] for each field, sometimes adding a field no schema declares.
fn unchecked_partial_fields<'a>(
    fields: impl Iterator<Item = (&'a SmolStr, &'a Value)>,
    depth: u32,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<BTreeMap<SmolStr, PartialAttribute>> {
    let mut out = BTreeMap::new();
    for (k, v) in fields {
        if u.ratio(5, 6)? {
            out.insert(k.clone(), unchecked_partial_value(v, depth, u)?);
        }
    }
    if !u.ratio(3, 4)? {
        let state = match u.int_in_range::<u8>(0..=3)? {
            0 => PartialAttribute::Absent,
            1 => PartialAttribute::Unknown,
            2 => PartialAttribute::Present,
            _ => value_attr(&Value::from(1)),
        };
        out.insert(SmolStr::new_static("tpe_drt_undeclared"), state);
    }
    Ok(out)
}

/// As [`to_partial_attrs`], but without a schema, so the result may violate it, e.g. with
/// `Absent` for a required attribute, an undeclared attribute, or a partial record where the
/// declared type is not a record.
///
/// That is on purpose: the validation targets check that Rust and Lean agree on which inputs are
/// rejected.
fn unchecked_partial_attrs<'a>(
    pairs: impl Iterator<Item = (&'a SmolStr, &'a ast::PartialValue)>,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<BTreeMap<SmolStr, PartialAttribute>> {
    let fields = pairs
        .map(|(k, v)| Ok((k.clone(), Value::try_from(v.clone())?)))
        .collect::<Result<BTreeMap<_, _>, ast::PartialValueToValueError>>()
        .map_err(|_| arbitrary::Error::IncorrectFormat)?;
    unchecked_partial_fields(fields.iter(), 2, u)
}

fn concrete_context(context: &ast::Context) -> arbitrary::Result<Context> {
    let ast::Context::Value(fields) = context else {
        return Err(arbitrary::Error::IncorrectFormat);
    };
    Context::from_pairs(fields.iter().map(|(k, v)| {
        (
            k.to_string(),
            RestrictedExpression::from(ast::RestrictedExpr::from(v.clone())),
        )
    }))
    .map_err(|_| arbitrary::Error::IncorrectFormat)
}

fn to_partial_context(
    context: &ast::Context,
    action: &ast::EntityUID,
    schema: &Schema,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<PartialContext> {
    let ast::Context::Value(fields) = context else {
        return Err(arbitrary::Error::IncorrectFormat);
    };
    let declared = match schema.as_ref().context_type(action) {
        Some(Type::Record { attrs, .. }) => Some(attrs),
        _ => None,
    };
    let record = arbitrary_partial_fields(fields.as_ref(), declared, u)?;
    PartialContext::from_partial_record(PartialRecord::new(record))
        .map_err(|_| arbitrary::Error::IncorrectFormat)
}

/// Builds a partial entity whose uid and ancestors come from `entity` and whose attributes
/// and tags come from `attrs_from`, which must have the same entity type as `entity`.
fn entity_to_partial_entity(
    entity: &Entity,
    attrs_from: &Entity,
    u: &mut Unstructured<'_>,
    leafs: &HashSet<EntityUid>,
    tag_keys: &[SmolStr],
    schema: &Schema,
) -> arbitrary::Result<PartialEntity> {
    let is_action = entity.uid().type_name().as_ref().is_action();
    let et = schema
        .as_ref()
        .get_entity_type(entity.uid().type_name().as_ref());
    let declared = et.map(|et| et.attributes());
    let tag_ty = et.and_then(|et| et.tag_type());
    PartialEntity::new(
        entity.as_ref().uid().clone().into(),
        // Unknown attributes are an empty open record.
        if is_action || u.ratio(3, 4)? {
            to_partial_attrs(attrs_from.as_ref().attrs(), declared, u)?
        } else {
            PartialRecord::unknown()
        },
        // We can only mark ancestors of leaf nodes to unknown
        if is_action || !leafs.contains(&entity.uid()) || u.ratio(3, 4)? {
            Some(HashSet::from_iter(
                entity.as_ref().ancestors().cloned().map(Into::into),
            ))
        } else {
            None
        },
        // Unknown tags are an empty open record.
        if is_action {
            PartialRecord::new(Vec::<(SmolStr, PartialAttribute)>::new())
        } else if u.ratio(3, 4)? {
            to_partial_tags(attrs_from.as_ref().tags(), tag_ty, tag_keys, u)?
        } else {
            PartialRecord::unknown()
        },
        schema,
    )
    .map_err(|_| arbitrary::Error::IncorrectFormat)
}

// Reorders `sorted` so that each entity might be associated with another entity of the same type to
// take its attributes from. This functions doesn't actually change the attributes. That's done when
// building the final partial entity.
fn shuffle_within_entity_types<'a>(
    sorted: &[&'a Entity],
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<Vec<&'a Entity>> {
    sorted
        .iter()
        .enumerate()
        .map(|(i, e)| {
            if u.ratio(1, 2)? {
                Ok(*e)
            } else {
                Ok(sorted
                    .get(i + 1)
                    .filter(|next| next.uid().type_name() == e.uid().type_name())
                    .copied()
                    .unwrap_or(*e))
            }
        })
        .collect()
}

/// Constructs a `PartialEntities` given some concrete entities, using `u` to
/// arbitrarily choose some data to delete, making it unknown in subsequent
/// partial evaluation.
///
/// When `shuffle_attrs` is set each resulting partial entity may take its attributes from a different
/// entity of the same type. This way the entities are valid, but aren't consistent.
pub fn entities_to_partial_entities<'a>(
    entities: impl Iterator<Item = &'a Entity>,
    shuffle_attrs: bool,
    u: &mut Unstructured<'_>,
    schema: &Schema,
) -> arbitrary::Result<PartialEntities> {
    let entities: HashSet<Entity> = HashSet::from_iter(entities.cloned());
    let mut leafs: HashSet<_> = entities.iter().map(|e| e.uid().clone()).collect();
    for e in &entities {
        for a in e.as_ref().ancestors() {
            leafs.remove(RefCast::ref_cast(a));
        }
    }
    // Tag keys used anywhere in the hierarchy, which other entities may state `Absent`.
    let mut tag_keys: Vec<SmolStr> = entities
        .iter()
        .flat_map(|e| e.as_ref().tags().map(|(k, _)| k.clone()))
        .collect();
    tag_keys.sort();
    tag_keys.dedup();
    let partial_entities = if shuffle_attrs {
        // Sort for determinism: `HashSet` iteration order is unspecified
        let mut sorted: Vec<&Entity> = entities.iter().collect();
        sorted.sort_by_cached_key(|e| e.uid().to_string());
        sorted
            .iter()
            .zip(shuffle_within_entity_types(&sorted, u)?)
            .map(|(e, attrs_from)| {
                entity_to_partial_entity(e, attrs_from, u, &leafs, &tag_keys, schema)
            })
            .collect::<arbitrary::Result<Vec<PartialEntity>>>()?
    } else {
        entities
            .iter()
            .map(|e| entity_to_partial_entity(e, e, u, &leafs, &tag_keys, schema))
            .collect::<arbitrary::Result<Vec<PartialEntity>>>()?
    };
    PartialEntities::from_partial_entities(partial_entities, schema)
        .map_err(|_| arbitrary::Error::IncorrectFormat)
}

/// Input for TPE fuzz targets: an ABAC hierarchy, schema, and 8 associated partial requests.
#[derive(Debug, Clone)]
pub struct TpeFuzzTargetInput {
    pub abac_input: abac::FuzzTargetInput<true>,
    pub partial_requests: [PartialRequest; 8],
    /// The components each of `partial_requests` was built from
    pub request_parts: Vec<PartialRequestParts>,
    pub partial_entities: PartialEntities,
    /// Policies probing declared attribute paths, to add to `abac_input.policy`
    pub probes: Vec<Policy>,
}

/// The components of a [`PartialRequest`]
#[derive(Debug, Clone)]
pub struct PartialRequestParts {
    pub principal: PartialEntityUid,
    pub action: EntityUid,
    pub resource: PartialEntityUid,
    pub context: PartialContext,
}

impl PartialRequestParts {
    pub fn to_request(
        &self,
        context: PartialContext,
        schema: &Schema,
    ) -> Result<PartialRequest, cedar_policy::PartialRequestCreationError> {
        PartialRequest::new(
            self.principal.clone(),
            self.action.clone(),
            self.resource.clone(),
            context,
            schema,
        )
    }
}

/// `policies` with `probes` added
pub fn with_probes(mut policies: PolicySet, probes: &[Policy]) -> PolicySet {
    for p in probes {
        // probe ids are distinct from the generated policy's
        let _ = policies.add(p.clone());
    }
    policies
}

/// Is `s` usable as an identifier in extended `has` (`e has a.b`)?
fn is_ident(s: &str) -> bool {
    const RESERVED: &[&str] = &[
        "true", "false", "if", "then", "else", "in", "is", "like", "has", "__cedar",
    ];
    let mut chars = s.chars();
    chars
        .next()
        .is_some_and(|c| c == '_' || c.is_ascii_alphabetic())
        && chars.all(|c| c == '_' || c.is_ascii_alphanumeric())
        && !RESERVED.contains(&s)
}

/// The declared attributes of a value of type `ty`: a record, or a single entity type
fn declared_attrs(schema: &Schema, ty: &Type) -> Vec<(SmolStr, Type)> {
    let attrs = match ty {
        Type::Record { attrs, .. } => Some(attrs),
        Type::Entity(cedar_policy_core::validator::types::EntityKind::Entity(lub)) => lub
            .get_single_entity()
            .and_then(|ety| schema.as_ref().get_entity_type(ety))
            .map(|et| et.attributes()),
        _ => None,
    };
    attrs
        .into_iter()
        .flat_map(Attributes::iter)
        .map(|(k, at)| (k.clone(), at.attr_type.as_ref().clone()))
        .collect()
}

/// A path of declared attributes starting from attributes `attrs`, following records and entity
/// references.
fn arbitrary_attr_path(
    schema: &Schema,
    mut attrs: Vec<(SmolStr, Type)>,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<Vec<SmolStr>> {
    let mut path = Vec::new();
    while path.len() < 3 {
        if attrs.is_empty() || (!path.is_empty() && !u.ratio(2, 3)?) {
            break;
        }
        let (k, next) = u.choose(&attrs)?.clone();
        path.push(k);
        attrs = declared_attrs(schema, &next);
    }
    Ok(path)
}

/// `var has p₁ && var.p₁ has p₂ && …` for `path`, using extended `has` when every name is an
/// identifier
fn has_chain(var: &str, path: &[SmolStr]) -> String {
    if path.iter().all(|a| is_ident(a)) {
        return format!("({var} has {})", path.join("."));
    }
    let mut access = var.to_string();
    let mut steps = Vec::new();
    for a in path {
        steps.push(format!("{access} has {a:?}"));
        access = format!("{access}[{a:?}]");
    }
    format!("({})", steps.join(" && "))
}

fn access(var: &str, path: &[SmolStr]) -> String {
    path.iter()
        .fold(var.to_string(), |e, a| format!("{e}[{a:?}]"))
}

/// Up to three policies whose conditions read declared attribute paths of the request variables:
/// `has` chains, comparing an attribute with itself (which folds whole records), and comparing
/// the same path of the principal and resource. Only policies that pass strict validation are
/// kept, so a bad probe can't discard the input.
pub fn arbitrary_probe_policies(
    schema: &Schema,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<Vec<Policy>> {
    let validator = Validator::new(schema.clone());
    let actions: Vec<_> = schema
        .as_ref()
        .action_ids()
        .filter(|a| {
            a.applies_to_principals().next().is_some() && a.applies_to_resources().next().is_some()
        })
        .collect();
    let mut probes = Vec::new();
    if actions.is_empty() {
        return Ok(probes);
    }
    for i in 0..u.int_in_range::<u8>(1..=3)? {
        let action = *u.choose(&actions)?;
        let principals: Vec<_> = action.applies_to_principals().collect();
        let resources: Vec<_> = action.applies_to_resources().collect();
        let p_ty = *u.choose(&principals)?;
        let r_ty = *u.choose(&resources)?;
        let entity_attrs = |ety: &ast::EntityType| {
            schema
                .as_ref()
                .get_entity_type(ety)
                .into_iter()
                .flat_map(|et| et.attributes().iter())
                .map(|(k, at)| (k.clone(), at.attr_type.as_ref().clone()))
                .collect::<Vec<_>>()
        };
        let (var, var_attrs) = match u.int_in_range::<u8>(0..=2)? {
            0 => ("principal", entity_attrs(p_ty)),
            1 => ("resource", entity_attrs(r_ty)),
            _ => match action.context_type() {
                Some(ty) => ("context", declared_attrs(schema, ty)),
                None => continue,
            },
        };
        let path = arbitrary_attr_path(schema, var_attrs, u)?;
        if path.is_empty() {
            continue;
        }
        let guard = has_chain(var, &path);
        let cond = match u.int_in_range::<u8>(0..=2)? {
            0 => format!(
                "{guard} && {} == {}",
                access(var, &path),
                access(var, &path)
            ),
            1 => guard,
            _ if p_ty == r_ty && var != "context" => format!(
                "{} && {} && {} == {}",
                has_chain("principal", &path),
                has_chain("resource", &path),
                access("principal", &path),
                access("resource", &path)
            ),
            _ => guard,
        };
        let effect = if u.arbitrary()? { "permit" } else { "forbid" };
        let text = format!(
            "{effect}(principal is {p_ty}, action == {}, resource is {r_ty}) when {{ {cond} }};",
            action.name()
        );
        let Ok(policy) = Policy::parse(Some(PolicyId::new(format!("tpe_probe{i}"))), &text) else {
            continue;
        };
        let Ok(set) = PolicySet::from_policies([policy.clone()]) else {
            continue;
        };
        if passes_policyset_validation(&validator, &set) {
            debug!("probe: {text}");
            probes.push(policy);
        }
    }
    Ok(probes)
}

fn maybe_eid(
    uid: &ast::EntityUID,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<PartialEntityUid> {
    Ok(PartialEntityUid::new(
        uid.entity_type().clone().into(),
        if u.ratio(3, 4)? {
            Some(EntityId::new(uid.eid()))
        } else {
            None
        },
    ))
}

/// Constructs a partial request that is not validated against any schema, taking the principal
/// and resource from `req` but the action and context from `action_from`. Mixing two requests
/// yields requests whose principal and resource types don't apply to the action, or whose
/// context doesn't match it.
pub fn make_unchecked_partial_request(
    req: &ABACRequest,
    action_from: &ABACRequest,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<UncheckedPartialRequest> {
    let ast::Context::Value(context) = &action_from.context else {
        // generated requests always have concrete contexts
        return Err(arbitrary::Error::IncorrectFormat);
    };
    Ok(UncheckedPartialRequest {
        principal: maybe_eid(&req.principal, u)?,
        action: action_from.action.clone().into(),
        resource: maybe_eid(&req.resource, u)?,
        context: if u.ratio(3, 4)? {
            Some(unchecked_partial_fields(context.iter(), 2, u)?)
        } else {
            None
        },
    })
}

pub fn entity_to_unchecked_partial_entity(
    entity: &Entity,
    u: &mut Unstructured<'_>,
) -> arbitrary::Result<UncheckedPartialEntity> {
    Ok(UncheckedPartialEntity {
        uid: entity.uid(),
        attrs: if u.ratio(3, 4)? {
            Some(unchecked_partial_attrs(entity.as_ref().attrs(), u)?)
        } else {
            None
        },
        ancestors: if u.ratio(3, 4)? {
            Some(HashSet::from_iter(
                entity.as_ref().ancestors().cloned().map(Into::into),
            ))
        } else {
            None
        },
        // Unchecked tags may state a tag on an entity type that declares none.
        tags: if u.ratio(3, 4)? {
            Some(unchecked_partial_attrs(entity.as_ref().tags(), u)?)
        } else {
            None
        },
    })
}

pub fn make_partial_request(
    req: &ABACRequest,
    u: &mut Unstructured<'_>,
    schema: &Schema,
) -> arbitrary::Result<PartialRequest> {
    make_partial_request_parts(req, u, schema).map(|(request, _)| request)
}

/// As [`make_partial_request`], also returning the components it was built from
pub fn make_partial_request_parts(
    req: &ABACRequest,
    u: &mut Unstructured<'_>,
    schema: &Schema,
) -> arbitrary::Result<(PartialRequest, PartialRequestParts)> {
    // The first choice is the default once the input is exhausted, so it keeps the most data.
    let context: PartialContext = match u.int_in_range::<u8>(0..=2)? {
        0 => PartialContext::from_concrete(
            &concrete_context(&req.context)?,
            &req.action.clone().into(),
            schema,
        )
        .map_err(|_| arbitrary::Error::IncorrectFormat)?,
        1 => to_partial_context(&req.context, &req.action, schema, u)?,
        _ => PartialContext::unknown(),
    };
    let parts = PartialRequestParts {
        principal: maybe_eid(&req.principal, u)?,
        action: req.action.clone().into(),
        resource: maybe_eid(&req.resource, u)?,
        context,
    };
    let request = parts
        .to_request(parts.context.clone(), schema)
        .map_err(|_| arbitrary::Error::IncorrectFormat)?;
    Ok((request, parts))
}

impl<'a> Arbitrary<'a> for TpeFuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let abac_input = abac::FuzzTargetInput::<true>::arbitrary(u)?;
        let schema: Schema = abac_input
            .schema
            .clone()
            .try_into()
            .map_err(|_| arbitrary::Error::IncorrectFormat)?;
        let (partial_requests, request_parts): (Vec<_>, Vec<_>) = abac_input
            .requests
            .iter()
            .map(|req| make_partial_request_parts(req, u, &schema))
            .collect::<arbitrary::Result<Vec<_>>>()?
            .into_iter()
            .unzip();
        let partial_entities =
            entities_to_partial_entities(abac_input.entities.iter(), false, u, &schema)?;
        let probes = arbitrary_probe_policies(&schema, u)?;
        Ok(Self {
            abac_input,
            partial_requests: partial_requests.try_into().unwrap(),
            request_parts,
            partial_entities,
            probes,
        })
    }

    fn try_size_hint(
        depth: usize,
    ) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
        abac::FuzzTargetInput::<true>::try_size_hint(depth)
    }
}

/// A schema, a hierarchy, and eight (request, residual) pairs.
#[derive(Debug, Clone)]
pub struct TpeResidualFuzzTargetInput {
    pub entities: Entities,
    pub residual: Residual,
    pub reqs: [ABACRequest; 8],
}

impl<'a> Arbitrary<'a> for TpeResidualFuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let settings = abac::FuzzTargetInput::<true>::settings();
        let gen_schema = schema::Schema::arbitrary(settings.clone(), u)?;
        let hierarchy = gen_schema.arbitrary_hierarchy(u)?;
        let reqs = [
            gen_schema.arbitrary_request(&hierarchy, u)?,
            gen_schema.arbitrary_request(&hierarchy, u)?,
            gen_schema.arbitrary_request(&hierarchy, u)?,
            gen_schema.arbitrary_request(&hierarchy, u)?,
            gen_schema.arbitrary_request(&hierarchy, u)?,
            gen_schema.arbitrary_request(&hierarchy, u)?,
            gen_schema.arbitrary_request(&hierarchy, u)?,
            gen_schema.arbitrary_request(&hierarchy, u)?,
        ];
        let residual = gen_schema
            .exprgenerator(Some(&hierarchy))
            .generate_residual(settings.max_depth, u)?;

        let entities = drop_some_entities(
            Entities::try_from(hierarchy).map_err(|_| arbitrary::Error::NotEnoughData)?,
            u,
        )?;
        Ok(Self {
            entities,
            reqs,
            residual,
        })
    }

    fn try_size_hint(
        depth: usize,
    ) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
        Ok(arbitrary::size_hint::and_all(&[
            schema::Schema::arbitrary_size_hint(depth)?,
            HierarchyGenerator::size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
            schema::Schema::arbitrary_request_size_hint(depth),
        ]))
    }
}

/// Compare Rust and the model on reauthorizing an arbitrary residual against concrete data.
pub fn test_tpe_reauthorize_residual_equiv(
    ffi: &CedarLeanFfi,
    residual: &Residual,
    request: &Request,
    entities: &Entities,
) {
    let expr = ast::Expr::from(residual.clone());
    let evaluator = cedar_policy_core::evaluator::Evaluator::new(
        request.as_ref().clone(),
        entities.as_ref(),
        Extensions::all_available(),
    );
    let rust_val = evaluator.interpret(&expr, &HashMap::new());
    let rust_val = rust_val.as_ref().map_err(|_| ());

    let check = match ffi.check_reauthorize_residual(residual, request, entities, rust_val) {
        Ok(c) => c,
        Err(FfiError::LeanBackendError(e)) => {
            debug!("{e}");
            return;
        }
        Err(e) => panic!("Unexpected FfiError: {e:?}"),
    };
    assert!(
        check.agrees,
        "arbitrary-residual reauthorization mismatch\n\
         input: {residual:?}\n\
         Rust:  {}\n\
         Lean:  {}",
        check.expected, check.actual
    );
}

/// Whether a policyset passes strict validation.
pub fn passes_policyset_validation(validator: &Validator, pset: &PolicySet) -> bool {
    validator
        .validate(pset, cedar_policy::ValidationMode::Strict)
        .validation_passed()
}

/// Whether a request passes validation against the validator's schema.
pub fn passes_request_validation(validator: &Validator, request: &Request) -> bool {
    Request::new(
        request.principal().unwrap().clone(),
        request.action().unwrap().clone(),
        request.resource().unwrap().clone(),
        request.context().unwrap().clone(),
        Some(validator.schema()),
    )
    .is_ok()
}

/// Compare Rust and Lean TPE outputs for a single partial request.
pub fn test_tpe_is_authorized_equiv(
    ffi: &CedarLeanFfi,
    schema: &Schema,
    policies: &PolicySet,
    partial_request: &PartialRequest,
    partial_entities: &PartialEntities,
) {
    // Run Rust TPE
    let maybe_rust_resp = policies.tpe(partial_request, partial_entities, schema);

    // Run Lean TPE
    let maybe_lean_resp =
        ffi.is_authorized_partial(policies, partial_request, partial_entities, schema);

    let (rust_resp, lean_resp) = match (maybe_rust_resp, maybe_lean_resp) {
        (Ok(r), Ok(l)) => (r, l),
        (Ok(r), Err(e)) => panic!(
            "Got Lean TPE error, but Rust returned response.\nRust: {:?}\n, Lean: {}",
            r, e
        ),
        (Err(e), Ok(l)) => panic!(
            "Got Rust TPE error, but Lean returned response.\nRust: {}\n, Lean: {:?}",
            e, l
        ),
        // LeanBackendError is returned for expected error conditions like ill-typed policies
        (Err(_), Err(FfiError::LeanBackendError(_))) => return,
        // other FfiError variants indicate a bug in the FFI layer
        (Err(_), Err(e)) => panic!("Unexpected FfiError: {e:?}"),
    };

    // Compare decisions
    assert_eq!(
        rust_resp.decision(),
        lean_resp.decision,
        "TPE decision mismatch"
    );

    // Compare policy categorizations (comparing sets of policy IDs)
    fn to_set<'a>(iter: impl Iterator<Item = &'a PolicyId> + 'a) -> HashSet<PolicyId> {
        iter.cloned().collect::<HashSet<_>>()
    }
    // The satisfied forbids/permits match.
    assert_eq!(
        to_set(rust_resp.true_permits()),
        lean_resp.satisfied_permits,
        "satisfied_permits mismatch"
    );
    assert_eq!(
        to_set(rust_resp.true_forbids()),
        lean_resp.satisfied_forbids,
        "satisfied_forbids mismatch"
    );
    // False permits/forbids match
    assert_eq!(
        to_set(rust_resp.false_permits()),
        lean_resp.false_permits,
        "false_permits mismatch"
    );
    assert_eq!(
        to_set(rust_resp.false_forbids()),
        lean_resp.false_forbids,
        "false_forbids mismatch"
    );
    // Error permits/forbids match
    assert_eq!(
        to_set(rust_resp.error_permits()),
        lean_resp.error_permits,
        "error_permits mismatch"
    );
    assert_eq!(
        to_set(rust_resp.error_forbids()),
        lean_resp.error_forbids,
        "error_forbids mismatch"
    );
    // The policies with residuals match on both sides.
    assert_eq!(
        to_set(rust_resp.residual_permits()),
        lean_resp.residual_permits,
        "residual_permits mismatch"
    );
    assert_eq!(
        to_set(rust_resp.residual_forbids()),
        lean_resp.residual_forbids,
        "residual_forbids mismatch"
    );

    // Compare residual expressions by policy ID via PST
    let rust_residual_map: HashMap<PolicyId, Expr> = rust_resp
        .policies()
        .map(|rp| {
            let pst = rp
                .to_pst()
                .expect("policy->pst conversion should succeed for residuals");
            // Residual should have exactly one clause
            let clause = match pst.body().clauses().as_slice() {
                [Clause::When(x)] => x.clone(),
                [Clause::Unless(x)] => Arc::new(Expr::UnaryOp {
                    op: UnaryOp::Not,
                    expr: x.clone(),
                }),
                _ => panic!("zero or multiple when/unless clauses in residual policy"),
            };
            (rp.id().clone(), Arc::unwrap_or_clone(clause))
        })
        .collect();

    for lean_rp in &lean_resp.residuals {
        let lean_pst = Expr::try_from(lean_rp.residual.clone())
            .expect("lean residual->pst conversion should succeed");
        let rust_pst = rust_residual_map.get(&lean_rp.id).unwrap_or_else(|| {
            panic!(
                "Lean returned residual for policy {:?} but Rust did not.\n\
                 Rust residual IDs: {:?}",
                lean_rp.id,
                rust_residual_map.keys().collect::<Vec<_>>()
            )
        });
        assert_eq!(
            rust_pst, &lean_pst,
            "Residual expression mismatch for policy {:?}\n\
             Rust PST: {rust_pst:?}\nLean PST: {lean_pst:?}",
            lean_rp.id,
        );
    }
}

/// Panics unless Lean agrees with `rust_passed`. `detail` is only formatted on failure.
fn assert_lean_agrees(
    check: &str,
    rust_passed: bool,
    lean: &ValidationResponse,
    detail: impl FnOnce() -> String,
) {
    assert_eq!(
        rust_passed,
        lean == &ValidationResponse::Ok(()),
        "{check} mismatch\nLean: {lean:?}\n{}",
        detail()
    );
}

/// Check that Rust and Lean agree on whether `entities` are valid for `schema`.
pub fn test_partial_entity_validation_equiv(
    ffi: &CedarLeanFfi,
    schema: &Schema,
    lean_schema: LeanSchema,
    entities: &[UncheckedPartialEntity],
) {
    // `PartialEntity::new` validates; unlike `PartialEntities::from_partial_entities` it
    // does not additionally compute the transitive closure, which Lean does not model.
    let rust_err = entities.iter().find_map(|e| {
        PartialEntity::new(
            e.uid.clone(),
            PartialRecord::new(e.attrs.clone().unwrap_or_default()),
            e.ancestors.clone(),
            PartialRecord::new(e.tags.clone().unwrap_or_default()),
            schema,
        )
        .err()
    });
    let lean_res = ffi
        .validate_partial_entities(lean_schema, entities)
        .expect("failed to execute partial entity validation");
    assert_lean_agrees(
        "partial entity validation",
        rust_err.is_none(),
        &lean_res,
        || format!("Rust: {rust_err:?}\nEntities: {entities:?}"),
    );
}

/// Check that Rust and Lean agree on whether `partial_entities` are consistent with `entities`.
pub fn test_partial_entity_consistency_equiv(
    ffi: &CedarLeanFfi,
    entities: &Entities,
    partial_entities: &PartialEntities,
) {
    let rust_res = partial_entities
        .as_ref()
        .check_consistency(entities.as_ref());
    let lean_res = ffi
        .check_partial_entity_consistency(entities, partial_entities)
        .expect("failed to execute partial entity consistency check");
    assert_lean_agrees(
        "partial entity consistency",
        rust_res.is_ok(),
        &lean_res,
        || {
            format!(
                "Rust: {rust_res:?}\nPartial entities: {partial_entities:?}\nEntities: {}",
                entities.as_ref()
            )
        },
    );
}

/// Check that Rust and Lean agree on whether `request` is valid for `schema`.
pub fn test_partial_request_validation_equiv(
    ffi: &CedarLeanFfi,
    schema: &Schema,
    lean_schema: LeanSchema,
    request: &UncheckedPartialRequest,
) {
    let context: PartialContext = match request.context.clone() {
        Some(fields) => PartialContext::from_partial_record(PartialRecord::new(fields))
            .expect("unchecked context values are concrete"),
        None => PartialContext::unknown(),
    };
    let rust_res = PartialRequest::new(
        request.principal.clone(),
        request.action.clone(),
        request.resource.clone(),
        context,
        schema,
    );
    let lean_res = ffi
        .validate_partial_request(lean_schema, request)
        .expect("failed to execute partial request validation");
    assert_lean_agrees(
        "partial request validation",
        rust_res.is_ok(),
        &lean_res,
        || format!("Rust: {:?}\nRequest: {request:?}", rust_res.err()),
    );
}

/// Check that Rust and Lean agree on whether `partial_request` is consistent with `request`.
pub fn test_partial_request_consistency_equiv(
    ffi: &CedarLeanFfi,
    request: &Request,
    partial_request: &PartialRequest,
) {
    let rust_res = partial_request.as_ref().check_consistency(request.as_ref());
    let lean_res = ffi
        .check_partial_request_consistency(request, partial_request)
        .expect("failed to execute partial request consistency check");
    assert_lean_agrees(
        "partial request consistency",
        rust_res.is_ok(),
        &lean_res,
        || format!("Rust: {rust_res:?}\nPartial request: {partial_request:?}\nRequest: {request}"),
    );
}
