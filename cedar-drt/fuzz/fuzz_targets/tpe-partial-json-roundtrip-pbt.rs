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

//! Partial entities and contexts written to JSON, with `partial` markers, and parsed back give
//! the same TPE results as the originals, and writing the parsed data gives the same JSON.

#![no_main]
use cedar_drt::logger::initialize_log;
use cedar_drt_inner::{
    fuzz_target,
    tpe::{TpeFuzzTargetInput, passes_policyset_validation, with_probes},
};
use cedar_policy::{
    Decision, PartialAttribute, PartialContext, PartialEntities, PartialEntity, PartialEntityUid,
    PartialRecord, PartialRequest, PolicyId, PolicySet, RestrictedExpression, Schema, TpeResponse,
    Validator, tpe_err,
};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::debug;
use std::collections::BTreeSet;
use std::convert::TryFrom;
use std::str::FromStr;

/// The decision and the policies TPE decided, by category
fn decided(resp: &TpeResponse<'_>) -> (Option<Decision>, [BTreeSet<String>; 6]) {
    let ids = |it: Box<dyn Iterator<Item = &PolicyId> + '_>| {
        it.map(ToString::to_string).collect::<BTreeSet<_>>()
    };
    (
        resp.decision(),
        [
            ids(Box::new(resp.true_permits())),
            ids(Box::new(resp.true_forbids())),
            ids(Box::new(resp.false_permits())),
            ids(Box::new(resp.false_forbids())),
            ids(Box::new(resp.error_permits())),
            ids(Box::new(resp.error_forbids())),
        ],
    )
}

/// Write `entities` and read them back.
///
/// `None` when the entities can't be written, e.g. because a marker would be ambiguous.
fn roundtrip_entities(entities: &PartialEntities, schema: &Schema) -> Option<PartialEntities> {
    let json = match entities.to_json_value(schema) {
        Ok(json) => json,
        Err(tpe_err::EntitiesError::AmbiguousMarker(_)) => return None,
        // a concrete record with a reserved key such as `__extn` can't be written
        Err(tpe_err::EntitiesError::Serialization(_)) => return None,
        Err(e) => panic!("unexpected error serializing partial entities: {e}"),
    };
    debug!("partial entities: {json}");
    let reparsed = PartialEntities::from_json_value(json.clone(), schema)
        .unwrap_or_else(|e| panic!("serialized partial entities should parse: {e}\n{json}"));
    assert_eq!(
        reparsed
            .to_json_value(schema)
            .expect("reparsed entities should serialize"),
        json,
        "partial entity JSON changed after a round trip"
    );
    Some(reparsed)
}

/// Write `context` and read it back for `action`; `None` if it is unknown or can't round-trip,
/// as for [`roundtrip_entities`].
fn roundtrip_context(
    context: &PartialContext,
    action: &cedar_policy::EntityUid,
    schema: &Schema,
) -> Option<PartialContext> {
    let json = match context.to_json_value(action, schema) {
        Ok(json) => json,
        Err(tpe_err::EntitiesError::AmbiguousMarker(_)) => return None,
        Err(tpe_err::EntitiesError::Serialization(_)) => return None,
        Err(e) => panic!("unexpected error serializing a partial context: {e}"),
    };
    debug!("partial context: {json}");
    let reparsed = PartialContext::from_json_value(json.clone(), action, schema)
        .unwrap_or_else(|e| panic!("serialized partial context should parse: {e}\n{json}"));
    assert_eq!(
        reparsed
            .to_json_value(action, schema)
            .expect("reparsed context should serialize"),
        json,
        "partial context JSON changed after a round trip"
    );
    Some(reparsed)
}

fn assert_same_tpe(
    policies: &PolicySet,
    schema: &Schema,
    (req, entities): (&PartialRequest, &PartialEntities),
    (req2, entities2): (&PartialRequest, &PartialEntities),
) {
    match (
        policies.tpe(req, entities, schema),
        policies.tpe(req2, entities2, schema),
    ) {
        // A round trip may lose information (a concrete record value is read back field by
        // field, so its omitted optional fields become unknown), but must never contradict the
        // original: whatever the round-tripped input decides, the original decided the same way.
        (Ok(o), Ok(r)) => {
            let ((od, o), (rd, r)) = (decided(&o), decided(&r));
            if rd.is_some() {
                assert_eq!(od, rd, "TPE decision changed");
            }
            for (o, r) in o.iter().zip(r.iter()) {
                assert!(
                    r.is_subset(o),
                    "TPE decided a policy differently: {o:?} vs {r:?}"
                );
            }
        }
        (o, r) => assert_eq!(o.is_ok(), r.is_ok(), "TPE error changed"),
    }
}

/// A record type with an `__extn` attribute, where a `partial` marker is ambiguous
const EXTN_SCHEMA: &str = r#"
    type X = { "__extn": { "fn": String, "arg": String } };
    entity U { r?: X } tags X;
    action a appliesTo { principal: U, resource: U, context: { c?: X } };
"#;

const EXTN_POLICIES: &str = r#"
    permit(principal, action, resource) when { principal has r };
    permit(principal, action, resource) when { principal has r.__extn };
    permit(principal, action, resource) when { principal has r.__extn.fn && principal.r.__extn.fn == "partial" };
    permit(principal, action, resource) when { principal.hasTag("t") };
    permit(principal, action, resource) when { principal.hasTag("t") && principal.getTag("t") has __extn };
    permit(principal, action, resource) when { context has c.__extn.arg };
"#;

/// The state of an attribute of type `X` in [`EXTN_SCHEMA`], including values shaped like markers
fn arbitrary_extn_state(u: &mut Unstructured<'_>) -> arbitrary::Result<PartialAttribute> {
    let fn_name = *u.choose(&["partial", "decimal"])?;
    let arg = *u.choose(&["absent", "present", "unknown", "x"])?;
    let escape = || {
        RestrictedExpression::new_record([
            (
                "fn".into(),
                RestrictedExpression::new_string(fn_name.into()),
            ),
            ("arg".into(), RestrictedExpression::new_string(arg.into())),
        ])
        .unwrap()
    };
    Ok(match u.int_in_range::<u8>(0..=5)? {
        0 => PartialAttribute::Record(PartialRecord::new([(
            "__extn",
            PartialAttribute::Value(escape()),
        )])),
        1 => PartialAttribute::Value(
            RestrictedExpression::new_record([("__extn".into(), escape())]).unwrap(),
        ),
        2 => PartialAttribute::Record(PartialRecord::new([(
            "__extn",
            PartialAttribute::Record(PartialRecord::new([(
                "fn",
                PartialAttribute::Value(RestrictedExpression::new_string(fn_name.into())),
            )])),
        )])),
        3 => PartialAttribute::Present,
        4 => PartialAttribute::Absent,
        _ => PartialAttribute::Unknown,
    })
}

/// Partial data for [`EXTN_SCHEMA`]
#[derive(Debug, Clone)]
struct ExtnCase {
    r: PartialAttribute,
    t: PartialAttribute,
    c: PartialAttribute,
}

impl<'a> Arbitrary<'a> for ExtnCase {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        Ok(Self {
            r: arbitrary_extn_state(u)?,
            t: arbitrary_extn_state(u)?,
            c: arbitrary_extn_state(u)?,
        })
    }
}

impl ExtnCase {
    fn check(self) {
        let schema = Schema::from_str(EXTN_SCHEMA).unwrap();
        let policies = PolicySet::from_str(EXTN_POLICIES).unwrap();
        let alice = cedar_policy::EntityUid::from_str(r#"U::"alice""#).unwrap();
        let action = cedar_policy::EntityUid::from_str(r#"Action::"a""#).unwrap();
        // Invalid partial data (e.g. `absent` for a required field) is rejected before any JSON.
        let Ok(entity) = PartialEntity::new(
            alice.clone(),
            PartialRecord::new([("r", self.r)]),
            Some(Default::default()),
            PartialRecord::new([("t", self.t)]),
            &schema,
        ) else {
            return;
        };
        let Ok(entities) = PartialEntities::from_partial_entities([entity], &schema) else {
            return;
        };
        let Ok(context) = PartialContext::from_partial_record(PartialRecord::new([("c", self.c)]))
        else {
            return;
        };
        let request = |context| {
            PartialRequest::new(
                PartialEntityUid::from_concrete(alice.clone()),
                action.clone(),
                PartialEntityUid::new("U".parse().unwrap(), None),
                context,
                &schema,
            )
        };
        let Ok(req) = request(context.clone()) else {
            return;
        };
        if let Some(reparsed) = roundtrip_entities(&entities, &schema) {
            assert_same_tpe(&policies, &schema, (&req, &entities), (&req, &reparsed));
        }
        if let Some(reparsed) = roundtrip_context(&context, &action, &schema) {
            let req2 = request(reparsed).expect("reparsed context should be valid");
            assert_same_tpe(&policies, &schema, (&req, &entities), (&req2, &entities));
        }
    }
}

#[derive(Debug, Clone)]
struct Input {
    tpe: TpeFuzzTargetInput,
    extn: ExtnCase,
}

impl<'a> Arbitrary<'a> for Input {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        // The small `extn` case goes first, so the input runs out in the larger part.
        let extn = ExtnCase::arbitrary(u)?;
        Ok(Self {
            tpe: TpeFuzzTargetInput::arbitrary(u)?,
            extn,
        })
    }

    fn try_size_hint(
        depth: usize,
    ) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
        TpeFuzzTargetInput::try_size_hint(depth)
    }
}

fuzz_target!(|input: Input| {
    initialize_log();
    input.extn.check();
    let input = input.tpe;
    let Ok(schema) = Schema::try_from(input.abac_input.schema) else {
        return;
    };
    let validator = Validator::new(schema.clone());
    let policyset = with_probes(input.abac_input.policy.into_policy_set(), &input.probes);
    if !passes_policyset_validation(&validator, &policyset) {
        return;
    }
    let entities = &input.partial_entities;
    if let Some(reparsed) = roundtrip_entities(entities, &schema) {
        for req in &input.partial_requests {
            assert_same_tpe(&policyset, &schema, (req, entities), (req, &reparsed));
        }
    }
    for (req, parts) in input.partial_requests.iter().zip(&input.request_parts) {
        if let Some(reparsed) = roundtrip_context(&parts.context, &parts.action, &schema) {
            let req2 = parts
                .to_request(reparsed, &schema)
                .expect("reparsed context should be valid");
            assert_same_tpe(&policyset, &schema, (req, entities), (&req2, entities));
        }
    }
});
