use std::collections::BTreeMap;

use crate::{
    abac::{
        self, ABACPolicy, ABACRequest, AvailableExtensionFunctions, ConstantPool, QualifiedType,
        StaticABACPolicy,
    },
    err::{while_doing, Error, Result},
    expr::ExprGenerator,
    hierarchy::{Hierarchy, HierarchyGenerator, HierarchyGeneratorMode, NumEntities},
    policy::{
        ActionConstraint, GeneratedLink, GeneratedPolicy, GeneratedTemplate,
        PrincipalOrResourceConstraint,
    },
    request::Request,
    schema::Schema,
    settings::ABACSettings,
    types::TypeGenerator,
};
use arbitrary::Unstructured;
use cedar_policy_core::{
    ast::{self, Eid, EntityType, EntityUID, PolicyID},
    extensions::Extensions,
    validator::{
        types::{self, OpenTag},
        ValidatorSchema as CoreSchema,
    },
};
use indexmap::IndexMap;
use itertools::Itertools;
use nonempty::NonEmpty;
use smol_str::{format_smolstr, SmolStr};

impl From<types::Type> for abac::Type {
    fn from(ty: types::Type) -> Self {
        match ty {
            types::Type::Bool(_) => Self::Bool,
            types::Type::Long => Self::Long,
            types::Type::String => Self::String,
            types::Type::Never => {
                unreachable!("validated schema shouldn't contain such type variant")
            }
            types::Type::Entity(types::EntityKind::AnyEntity) => {
                unreachable!("validated schema shouldn't contain such type variant")
            }
            types::Type::Entity(types::EntityKind::Entity(lub)) => Self::Entity(
                lub.into_single_entity()
                    .expect("should contain just one element"),
            ),
            types::Type::Record { attrs, .. } => Self::record(attrs.iter().map(|(a, ty)| {
                (
                    a.clone(),
                    QualifiedType {
                        ty: ty.attr_type.as_ref().clone().into(),
                        required: ty.is_required,
                    },
                )
            })),
            types::Type::Set { element_type } => Self::Set(Box::new(
                element_type
                    .expect("validated schema shouldn't contain such type")
                    .as_ref()
                    .clone()
                    .into(),
            )),
            types::Type::ExtensionType { name } if name.to_string() == "datetime" => Self::DateTime,
            types::Type::ExtensionType { name } if name.to_string() == "duration" => Self::Duration,
            types::Type::ExtensionType { name } if name.to_string() == "ipaddr" => Self::IPAddr,
            types::Type::ExtensionType { name } if name.to_string() == "decimal" => Self::Decimal,
            types::Type::ExtensionType { .. } => unreachable!("invalid extension name"),
        }
    }
}

/// A trait that specifies what methods other generators expect from a schema
pub trait SchemaGen: std::fmt::Debug {
    /// Gen all entity types
    fn entity_types(&self) -> Box<dyn ExactSizeIterator<Item = &EntityType> + '_>;
    /// Get an arbitrary entity type
    fn arbitrary_entity_type(&self, u: &mut Unstructured<'_>) -> Result<EntityType>;
    /// Get an arbitrary attribute
    fn arbitrary_attr(&self, u: &mut Unstructured<'_>) -> Result<SmolStr>;
    /// Get an arbitrary attribute of type `target_type`
    fn arbitrary_attr_for_type(
        &self,
        target_type: &abac::Type,
        u: &mut Unstructured<'_>,
    ) -> Result<&(ast::EntityType, SmolStr)>;
    /// Get an arbitrary entity type that has tag type `target_type`
    fn arbitrary_entity_type_with_tag_type(
        &self,
        target_type: &abac::Type,
        u: &mut Unstructured<'_>,
    ) -> Result<ast::EntityType>;
    /// Get an arbitrary attribute of an entity type
    fn arbitrary_attr_of_entity_type(
        &self,
        entity_type: &ast::EntityType,
        u: &mut Unstructured<'_>,
    ) -> Result<SmolStr>;
    /// Get uid choices of an entity type
    fn get_uid_enum_choices(&self, ty: &ast::EntityType) -> Option<&NonEmpty<Eid>>;
    /// Get an arbitrary principal type
    fn arbitrary_principal_type(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityType>;
    /// Get an arbitrary resource type
    fn arbitrary_resource_type(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityType>;
    /// Get an arbitrary action
    fn arbitrary_action_uid(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityUID>;
    /// Get allowed parent type names
    fn allowed_parent_typenames(
        &self,
        ety: &EntityType,
    ) -> Option<Box<dyn Iterator<Item = EntityType> + '_>>;
    /// Get attribute types and whether there are additional attributes
    fn attribute_by_entity_type(
        &self,
        ety: &EntityType,
    ) -> Option<(BTreeMap<SmolStr, QualifiedType>, bool)>;
    /// Get tag type of an entity type
    /// Return `None` if `ety` is not defined in the schema
    /// Return `Some(None)` if `ety` does not have tags defined
    fn tag_type_by_entity_type(&self, ety: &EntityType) -> Option<Option<abac::Type>>;
    /// Get settings
    fn get_abac_settings(&self) -> &ABACSettings;
    /// Get an expression generator
    fn exprgenerator<'s>(&'s self, hierarchy: Option<&'s Hierarchy>) -> ExprGenerator<'s>;
    /// Get a type generator
    fn type_generator<'s>(&'s self) -> TypeGenerator<'s>;
    /// Get an arbitrary Hierarchy conforming to the schema.
    fn arbitrary_hierarchy(&self, u: &mut Unstructured<'_>) -> Result<Hierarchy>;
    /// get an arbitrary static policy conforming to this schema
    fn arbitrary_static_policy(
        &self,
        hierarchy: &Hierarchy,
        u: &mut Unstructured<'_>,
    ) -> Result<StaticABACPolicy> {
        Ok(StaticABACPolicy(
            self.arbitrary_template(hierarchy, false, u)?,
        ))
    }
    /// get an arbitrary static or linked policy conforming to this schema
    fn arbitrary_policy(
        &self,
        hierarchy: &Hierarchy,
        u: &mut Unstructured<'_>,
    ) -> Result<ABACPolicy> {
        let template = self.arbitrary_template(hierarchy, true, u)?;
        let policy = if template.has_slots() {
            let link_id = PolicyID::from_smolstr(format_smolstr!("link_{}", template.id()));
            let link = GeneratedLink::arbitrary(
                link_id,
                &template,
                |u| {
                    self.exprgenerator(Some(hierarchy))
                        .arbitrary_principal_uid(u)
                },
                |u| {
                    self.exprgenerator(Some(hierarchy))
                        .arbitrary_resource_uid(u)
                },
                u,
            )?;
            GeneratedPolicy::Linked { template, link }
        } else {
            GeneratedPolicy::Static(template)
        };
        Ok(ABACPolicy(policy))
    }
    /// Get an arbitrary unlinked template conforming to this schema.
    ///
    /// If `allow_slots` is false, then the template will not have any slots and
    /// can be used to construct a static policy (though you should prefer
    /// calling `arbitrary_static_policy` directly).
    fn arbitrary_template(
        &self,
        hierarchy: &Hierarchy,
        allow_slots: bool,
        u: &mut Unstructured<'_>,
    ) -> Result<GeneratedTemplate> {
        let id = u.arbitrary()?;
        let effect = u.arbitrary()?;
        let principal_constraint =
            self.arbitrary_principal_constraint(hierarchy, allow_slots, u)?;
        let action_constraint = self.arbitrary_action_constraint(u, Some(3))?;
        let resource_constraint = self.arbitrary_resource_constraint(hierarchy, allow_slots, u)?;
        let conjunction = self.arbitrary_abac_constraints(hierarchy, u)?;
        Ok(GeneratedTemplate::new(
            id,
            u.arbitrary()?,
            effect,
            principal_constraint,
            action_constraint,
            resource_constraint,
            conjunction,
        ))
    }
    /// Generate an arbitrary principal constraint
    fn arbitrary_principal_constraint(
        &self,
        hierarchy: &Hierarchy,
        allow_slots: bool,
        u: &mut Unstructured<'_>,
    ) -> Result<PrincipalOrResourceConstraint> {
        let choose_uid = |u: &mut Unstructured<'_>| {
            self.exprgenerator(Some(hierarchy))
                .arbitrary_principal_uid(u)
        };
        self.arbitrary_principal_or_resource_constraint(&choose_uid, allow_slots, u)
    }
    /// Generates an arbitrary action constraint.
    fn arbitrary_action_constraint(
        &self,
        u: &mut Unstructured<'_>,
        max_list_length: Option<u32>,
    ) -> Result<ActionConstraint> {
        if !self.get_abac_settings().enable_action_in_constraints {
            // 25% of the time, NoConstraint; 75%, Eq
            gen!(u,
        1 => Ok(ActionConstraint::NoConstraint),
        3 => Ok(ActionConstraint::Eq(self.arbitrary_action_uid(u)?)))
        } else {
            // 10% of the time, NoConstraint; 30%, Eq; 30%, In; 30%, InList
            gen!(u,
            1 => Ok(ActionConstraint::NoConstraint),
            3 => Ok(ActionConstraint::Eq(self.arbitrary_action_uid(u)?)),
            3 => Ok(ActionConstraint::In(self.arbitrary_action_uid(u)?)),
            3 => {
                let mut uids = vec![];
                u.arbitrary_loop(Some(0), max_list_length, |u| {
                    uids.push(self.arbitrary_action_uid(u)?);
                    Ok(std::ops::ControlFlow::Continue(()))
                })?;
                Ok(ActionConstraint::InList(uids))
            })
        }
    }
    /// Generate an arbitrary resource constraint
    fn arbitrary_resource_constraint(
        &self,
        hierarchy: &Hierarchy,
        allow_slots: bool,
        u: &mut Unstructured<'_>,
    ) -> Result<PrincipalOrResourceConstraint> {
        let choose_uid = |u: &mut Unstructured<'_>| {
            self.exprgenerator(Some(hierarchy))
                .arbitrary_resource_uid(u)
        };
        self.arbitrary_principal_or_resource_constraint(&choose_uid, allow_slots, u)
    }
    /// Generate an arbitrary principal or resource constraint with entity uids drawn from `uid_gen`
    fn arbitrary_principal_or_resource_constraint(
        &self,
        uid_gen: &dyn Fn(&mut Unstructured<'_>) -> Result<EntityUID>,
        allow_slots: bool,
        u: &mut Unstructured<'_>,
    ) -> Result<PrincipalOrResourceConstraint> {
        // 20% of the time, NoConstraint
        if u.ratio(1, 5)? {
            Ok(PrincipalOrResourceConstraint::NoConstraint)
        } else {
            let choose_ety = |u: &mut Unstructured<'_>| u.choose_iter(self.entity_types()).cloned();
            // If slots are allowed, then generate a slot 50% of the time.
            if allow_slots && u.ratio(1, 2)? {
                // 40% Eq, 40% In or IsIn.
                // Don't generate `Is` on its own because it can't have a slot.
                gen!(u,
                    2 => Ok(PrincipalOrResourceConstraint::EqSlot),
                    1 => Ok(PrincipalOrResourceConstraint::InSlot),
                    1 => Ok(PrincipalOrResourceConstraint::IsTypeInSlot(choose_ety(u)?))
                )
            } else {
                // 32% Eq, 16% In, 16% Is, 16% IsIn
                gen!(u,
                    2 => Ok(PrincipalOrResourceConstraint::Eq(uid_gen(u)?)),
                    1 => Ok(PrincipalOrResourceConstraint::In(uid_gen(u)?)),
                    1 => Ok(PrincipalOrResourceConstraint::IsType(choose_ety(u)?)),
                    1 => Ok(PrincipalOrResourceConstraint::IsTypeIn(choose_ety(u)?, uid_gen(u)?))
                )
            }
        }
    }
    /// Generates arbitrary non-scope constraints
    fn arbitrary_abac_constraints(
        &self,
        hierarchy: &Hierarchy,
        u: &mut Unstructured<'_>,
    ) -> Result<ast::Expr> {
        let mut abac_constraints = Vec::new();
        let exprgenerator = self.exprgenerator(Some(hierarchy));
        u.arbitrary_loop(
            Some(0),
            Some(self.get_abac_settings().max_depth as u32),
            |u| {
                if self.get_abac_settings().match_types {
                    abac_constraints.push(exprgenerator.generate_expr_for_type(
                        &abac::Type::bool(),
                        self.get_abac_settings().max_depth,
                        u,
                    )?);
                } else {
                    abac_constraints
                        .push(exprgenerator.generate_expr(self.get_abac_settings().max_depth, u)?);
                }
                Ok(std::ops::ControlFlow::Continue(()))
            },
        )?;
        let mut conjunction = ast::Expr::val(true);
        for constraint in abac_constraints {
            conjunction = ast::Expr::and(conjunction, constraint);
        }
        Ok(conjunction)
    }
    /// Generate an arbitrary request
    fn arbitrary_request(
        &self,
        hierarchy: &Hierarchy,
        u: &mut Unstructured<'_>,
    ) -> Result<abac::ABACRequest>;
}

/// A wrapper around the validator schema of core
#[derive(Debug)]
pub struct ValidatorSchema<'a> {
    core_schema: &'a CoreSchema,
    entity_types: Vec<EntityType>,
    attributes: Vec<(SmolStr, abac::Type)>,
    attributes_by_type: IndexMap<abac::Type, Vec<(ast::EntityType, SmolStr)>>,
    settings: &'a ABACSettings,
    constant_pool: ConstantPool,
    ext_funcs: AvailableExtensionFunctions,
}

impl<'a> ValidatorSchema<'a> {
    /// Create such wrapper
    pub fn new(
        core_schema: &'a CoreSchema,
        settings: &'a ABACSettings,
        u: &mut Unstructured<'_>,
    ) -> Result<Self> {
        let entity_types = core_schema
            .entity_type_names()
            .cloned()
            .sorted()
            .collect_vec();
        let attributes_by_type = Self::build_attributes(core_schema);
        let attributes = attributes_by_type
            .iter()
            .flat_map(|(ty, pairs)| {
                pairs
                    .iter()
                    .map(move |(_, attr)| (attr.clone(), ty.clone()))
            })
            .collect();
        Ok(Self {
            core_schema,
            entity_types,
            attributes,
            attributes_by_type,
            settings,
            constant_pool: ConstantPool::arbitrary_for_settings(settings, u)?,
            ext_funcs: AvailableExtensionFunctions::create(settings),
        })
    }
    fn build_attributes(
        core_schema: &'a CoreSchema,
    ) -> IndexMap<abac::Type, Vec<(ast::EntityType, SmolStr)>> {
        let mut attributes = IndexMap::new();
        for et in core_schema
            .entity_types()
            .sorted_by(|a, b| a.name().cmp(b.name()))
        {
            for (attr, ty) in et.attributes().iter() {
                let attr_type = abac::Type::from(ty.attr_type.as_ref().clone());
                attributes
                    .entry(attr_type)
                    .or_insert_with(Vec::new)
                    .push((et.name().clone(), attr.clone()));
            }
        }
        attributes
    }
}

impl SchemaGen for ValidatorSchema<'_> {
    fn arbitrary_entity_type(&self, u: &mut Unstructured<'_>) -> Result<EntityType> {
        Ok(u.choose(&self.entity_types)?.clone())
    }
    fn arbitrary_attr(&self, u: &mut Unstructured<'_>) -> Result<SmolStr> {
        Ok(u.choose(&self.attributes).map(|(a, _)| a.clone())?)
    }
    fn arbitrary_attr_for_type(
        &self,
        target_type: &abac::Type,
        u: &mut Unstructured<'_>,
    ) -> Result<&(ast::EntityType, SmolStr)> {
        match self.attributes_by_type.get(target_type) {
            Some(vec) => u.choose(vec).map_err(|e| {
                while_doing(
                    format!("getting arbitrary attr for type {target_type:?}"),
                    e,
                )
            }),
            None => Err(crate::err::Error::EmptyChoose {
                doing_what: format!("getting arbitrary attr for type {target_type:?}"),
            }),
        }
    }
    fn arbitrary_entity_type_with_tag_type(
        &self,
        target_type: &abac::Type,
        u: &mut Unstructured<'_>,
    ) -> Result<ast::EntityType> {
        let candidates: Vec<&ast::EntityType> = self
            .core_schema
            .entity_types()
            .filter_map(|ty| match ty.tag_type() {
                Some(t) if &abac::Type::from(t.clone()) == target_type => Some(ty.name()),
                _ => None,
            })
            .sorted()
            .collect_vec();
        u.choose(&candidates).cloned().cloned().map_err(|e| {
            while_doing(
                format!("getting entity type with tag schematype {target_type:?}"),
                e,
            )
        })
    }
    fn arbitrary_attr_of_entity_type(
        &self,
        entity_type: &ast::EntityType,
        u: &mut Unstructured<'_>,
    ) -> Result<SmolStr> {
        Ok(u.choose(
            &self
                .core_schema
                .get_entity_type(entity_type)
                .expect("entity type should exist")
                .attributes()
                .iter()
                .map(|a| a.0.clone())
                .collect::<Vec<_>>(),
        )?
        .clone())
    }
    fn arbitrary_action_uid(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityUID> {
        Ok(u.choose(
            &self
                .core_schema
                .action_ids()
                .map(|id| id.name().clone())
                .sorted()
                .collect_vec(),
        )?
        .clone())
    }
    fn arbitrary_principal_type(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityType> {
        let principals = self
            .core_schema
            .principals()
            .cloned()
            .sorted()
            .collect_vec();
        Ok(u.choose(&principals)?.clone())
    }
    fn arbitrary_resource_type(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityType> {
        let resources = self.core_schema.resources().cloned().sorted().collect_vec();
        Ok(u.choose(&resources)?.clone())
    }
    fn get_uid_enum_choices(&self, ty: &ast::EntityType) -> Option<&NonEmpty<Eid>> {
        self.core_schema
            .get_entity_type(ty)
            .and_then(|ty| match &ty.kind {
                cedar_policy_core::validator::ValidatorEntityTypeKind::Enum(choices) => {
                    Some(choices)
                }
                cedar_policy_core::validator::ValidatorEntityTypeKind::Standard(_) => None,
                cedar_policy_core::validator::ValidatorEntityTypeKind::External => None,
            })
    }
    fn entity_types(&self) -> Box<dyn ExactSizeIterator<Item = &EntityType> + '_> {
        Box::new(self.entity_types.iter())
    }
    fn allowed_parent_typenames(
        &self,
        ety: &EntityType,
    ) -> Option<Box<dyn Iterator<Item = EntityType> + '_>> {
        self.core_schema.get_entity_type(ety).map(|_| {
            let parent_types: Vec<EntityType> = self
                .core_schema
                .entity_types()
                .filter(|t| t.has_descendant_entity_type(ety))
                .map(|t| t.name().clone())
                .sorted()
                .collect_vec();
            Box::new(parent_types.into_iter()) as Box<dyn Iterator<Item = EntityType> + '_>
        })
    }
    fn attribute_by_entity_type(
        &self,
        ety: &EntityType,
    ) -> Option<(BTreeMap<SmolStr, QualifiedType>, bool)> {
        self.core_schema.get_entity_type(ety).map(|ty| {
            (
                ty.attributes()
                    .iter()
                    .map(|(a, q)| {
                        (
                            a.clone(),
                            QualifiedType {
                                ty: q.attr_type.as_ref().clone().into(),
                                required: q.is_required,
                            },
                        )
                    })
                    .collect(),
                matches!(ty.open_attributes(), OpenTag::OpenAttributes),
            )
        })
    }
    fn tag_type_by_entity_type(&self, ety: &EntityType) -> Option<Option<abac::Type>> {
        self.core_schema
            .get_entity_type(ety)
            .map(|ty| ty.tag_type().map(|ty| abac::Type::from(ty.clone())))
    }
    fn get_abac_settings(&self) -> &ABACSettings {
        self.settings
    }
    fn exprgenerator<'s>(&'s self, hierarchy: Option<&'s Hierarchy>) -> ExprGenerator<'s> {
        ExprGenerator {
            schema: self,
            settings: self.settings,
            constant_pool: &self.constant_pool,
            ext_funcs: &self.ext_funcs,
            hierarchy,
        }
    }
    fn type_generator<'s>(&'s self) -> TypeGenerator<'s> {
        TypeGenerator {
            schema: self,
            constant_pool: &self.constant_pool,
            settings: self.settings,
        }
    }
    fn arbitrary_hierarchy(&self, u: &mut Unstructured<'_>) -> Result<Hierarchy> {
        HierarchyGenerator {
            mode: HierarchyGeneratorMode::SchemaBased { schema: self },
            num_entities: NumEntities::RangePerEntityType(1..=self.settings.max_width),
            u,
            extensions: Extensions::all_available(),
        }
        .generate()
    }
    fn arbitrary_request(
        &self,
        hierarchy: &Hierarchy,
        u: &mut Unstructured<'_>,
    ) -> Result<abac::ABACRequest> {
        let actions = self
            .core_schema
            .action_ids()
            .filter(|id| !id.is_external())
            .map(|id| id.name().clone())
            .sorted()
            .collect_vec();
        let action = u.choose(&actions)?;
        let action_id = self
            .core_schema
            .get_action_id(action)
            .expect("action id should exist");
        let principals = action_id
            .applies_to_principals()
            .cloned()
            .sorted()
            .collect_vec();
        let principal_type = u.choose(&principals)?;
        let resources = action_id
            .applies_to_resources()
            .cloned()
            .sorted()
            .collect_vec();
        let resource_type = u.choose(&resources)?;
        let context_ty = abac::Type::from(
            action_id
                .context_type()
                .expect("a non-external action has a context type")
                .clone(),
        );
        Ok(ABACRequest(Request {
            principal: self
                .exprgenerator(Some(hierarchy))
                .arbitrary_uid_with_type(principal_type, u)?,
            action: action_id.name().clone(),
            resource: self
                .exprgenerator(Some(hierarchy))
                .arbitrary_uid_with_type(resource_type, u)?,
            context: {
                let abac::Type::Record(m) = context_ty else {
                    unreachable!("record should be a map")
                };
                let mut attrs = BTreeMap::new();

                for (a, t) in m {
                    if t.required || u.ratio(1, 2)? {
                        attrs.insert(
                            a,
                            self.exprgenerator(Some(hierarchy))
                                .generate_attr_value_for_type(
                                    &t.ty,
                                    self.get_abac_settings().max_depth,
                                    u,
                                )?
                                .into(),
                        );
                    }
                }
                ast::Context::from_pairs(attrs, Extensions::all_available())
                    .map_err(|e| Error::ContextError(Box::new(e)))?
            },
        }))
    }
}

impl SchemaGen for Schema {
    fn arbitrary_entity_type(&self, u: &mut Unstructured<'_>) -> Result<EntityType> {
        Ok(u.choose(&self.entity_types)?.clone())
    }
    fn arbitrary_attr(&self, u: &mut Unstructured<'_>) -> Result<SmolStr> {
        self.arbitrary_attr(u)
    }
    fn arbitrary_attr_for_type(
        &self,
        target_type: &abac::Type,
        u: &mut Unstructured<'_>,
    ) -> Result<&(ast::EntityType, SmolStr)> {
        self.arbitrary_attr_for_type(target_type, u)
    }
    fn arbitrary_entity_type_with_tag_type(
        &self,
        target_type: &abac::Type,
        u: &mut Unstructured<'_>,
    ) -> Result<ast::EntityType> {
        self.arbitrary_entity_type_with_tag_type(target_type, u)
    }
    fn arbitrary_attr_of_entity_type(
        &self,
        entity_type: &ast::EntityType,
        u: &mut Unstructured<'_>,
    ) -> Result<SmolStr> {
        self.arbitrary_attr_of_entity_type(entity_type, u)
    }
    fn arbitrary_action_uid(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityUID> {
        self.arbitrary_action_uid(u)
    }
    fn arbitrary_principal_type(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityType> {
        // TODO: figure out if we need to qualify them with ns
        Ok(u.choose(&self.principal_types).cloned()?)
    }
    fn arbitrary_resource_type(&self, u: &mut Unstructured<'_>) -> Result<ast::EntityType> {
        // TODO: figure out if we need to qualify them with ns
        Ok(u.choose(&self.resource_types).cloned()?)
    }
    fn get_uid_enum_choices(&self, ty: &ast::EntityType) -> Option<&NonEmpty<Eid>> {
        self.get_uid_enum_choices(ty)
    }
    fn entity_types(&self) -> Box<dyn ExactSizeIterator<Item = &EntityType> + '_> {
        Box::new(self.entity_types.iter())
    }
    fn allowed_parent_typenames(
        &self,
        ety: &EntityType,
    ) -> Option<Box<dyn Iterator<Item = EntityType> + '_>> {
        self.allowed_parent_typenames(ety)
            .map(|iter| Box::new(iter) as Box<dyn Iterator<Item = EntityType> + '_>)
    }
    fn attribute_by_entity_type(
        &self,
        ety: &EntityType,
    ) -> Option<(BTreeMap<SmolStr, QualifiedType>, bool)> {
        self.attribute_by_entity_type(ety)
    }
    fn tag_type_by_entity_type(&self, ety: &EntityType) -> Option<Option<abac::Type>> {
        self.tag_type_by_entity_type(ety)
    }
    fn get_abac_settings(&self) -> &ABACSettings {
        &self.settings
    }
    fn exprgenerator<'s>(&'s self, hierarchy: Option<&'s Hierarchy>) -> ExprGenerator<'s> {
        self.exprgenerator(hierarchy)
    }
    fn type_generator<'s>(&'s self) -> TypeGenerator<'s> {
        TypeGenerator {
            schema: self,
            constant_pool: &self.constant_pool,
            settings: &self.settings,
        }
    }
    fn arbitrary_hierarchy(&self, u: &mut Unstructured<'_>) -> Result<Hierarchy> {
        HierarchyGenerator {
            mode: HierarchyGeneratorMode::SchemaBased { schema: self },
            num_entities: NumEntities::RangePerEntityType(1..=self.settings.max_width),
            u,
            extensions: Extensions::all_available(),
        }
        .generate()
    }
    fn arbitrary_request(
        &self,
        hierarchy: &Hierarchy,
        u: &mut Unstructured<'_>,
    ) -> Result<abac::ABACRequest> {
        self.arbitrary_request(hierarchy, u)
    }
}
