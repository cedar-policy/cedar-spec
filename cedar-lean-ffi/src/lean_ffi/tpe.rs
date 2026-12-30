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

use crate::datatypes::{
    self as datatypes, ResultDef, TimedDef, TimedResult, TpeResponseInner, ValidationResponse,
};
use crate::err::FfiError;
use crate::messages::proto;
use crate::messages::tpe::{UncheckedPartialEntity, UncheckedPartialRequest};

use cedar_policy::{Entities, PartialEntities, PartialRequest, PolicySet, Request, Schema};

use super::{
    CedarLeanFfi, LeanSchema, call_lean_ffi_takes_obj_and_protobuf, call_lean_ffi_takes_protobuf,
    checkPartialEntityConsistency, checkPartialRequestConsistency, isAuthorizedPartial,
    reauthorizeResidual, validatePartialEntities, validatePartialRequest,
};

impl CedarLeanFfi {
    /// Calls the Lean backend and performs type-aware partial evaluation of the partial request,
    /// given a policy set, a schema and a set of partial entities.
    /// This function returns a [`Result`] that is an [`FfiError`] when the FFI call failed,
    /// otherwise it is a [`TimedResult`] wrapping the response [`datatypes::TpeResponse`].
    pub fn is_authorized_partial_timed(
        &self,
        policies: &PolicySet,
        request: &PartialRequest,
        entities: &PartialEntities,
        schema: &Schema,
    ) -> Result<TimedResult<datatypes::TpeResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                isAuthorizedPartial,
                &proto::PartialAuthorizationRequest::new(schema, request, entities, policies),
            )
        };
        match response
            .as_borrowed()
            .deserialize_into::<ResultDef<TimedDef<ResultDef<TpeResponseInner>>>>()?
        {
            ResultDef::Ok(resp) => match resp.data {
                ResultDef::Ok(inner) => {
                    let tdef = TimedDef {
                        data: datatypes::TpeResponse::from_inner(inner)?,
                        duration: resp.duration,
                    };
                    Ok(TimedResult::from_def(tdef))
                }
                ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
            },
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }

    /// Ask the Lean model to evaluate a residual against concrete data and compare its answer to `expected`.
    pub fn check_reauthorize_residual(
        &self,
        residual: &cedar_policy_core::tpe::residual::Residual,
        request: &Request,
        entities: &Entities,
        expected: Result<&cedar_policy_core::ast::Value, ()>,
    ) -> Result<datatypes::tpe::CheckResult, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                reauthorizeResidual,
                &proto::ResidualReauthorizationRequest::new(residual, request, entities, expected),
            )
        };
        match response
            .as_borrowed()
            .deserialize_into::<ResultDef<TimedDef<datatypes::tpe::CheckResult>>>()?
        {
            ResultDef::Ok(resp) => Ok(resp.data),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }

    /// Takes the result out of [`Self::is_authorized_partial_timed`].
    pub fn is_authorized_partial(
        &self,
        policies: &PolicySet,
        request: &PartialRequest,
        entities: &PartialEntities,
        schema: &Schema,
    ) -> Result<datatypes::TpeResponse, FfiError> {
        Ok(self
            .is_authorized_partial_timed(policies, request, entities, schema)?
            .take_result())
    }

    /// Calls the Lean backend to validate partial entities against the provided schema
    pub fn validate_partial_entities(
        &self,
        schema: LeanSchema,
        entities: &[UncheckedPartialEntity],
    ) -> Result<ValidationResponse, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_obj_and_protobuf(
                validatePartialEntities,
                schema.0,
                &proto::PartialEntityValidationRequest::new(entities),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res).take_result()),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }

    /// Calls the Lean backend to check that `partial_entities` are consistent with `entities`.
    pub fn check_partial_entity_consistency(
        &self,
        entities: &Entities,
        partial_entities: &PartialEntities,
    ) -> Result<ValidationResponse, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                checkPartialEntityConsistency,
                &proto::PartialEntityConsistencyRequest::new(entities, partial_entities),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res).take_result()),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }

    /// Calls the Lean backend to validate a partial request against the provided schema.
    pub fn validate_partial_request(
        &self,
        schema: LeanSchema,
        request: &UncheckedPartialRequest,
    ) -> Result<ValidationResponse, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_obj_and_protobuf(
                validatePartialRequest,
                schema.0,
                &proto::PartialRequestValidationRequest::new(request),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res).take_result()),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }

    /// Calls the Lean backend to check that `partial_request` is consistent with `request`.
    pub fn check_partial_request_consistency(
        &self,
        request: &Request,
        partial_request: &PartialRequest,
    ) -> Result<ValidationResponse, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                checkPartialRequestConsistency,
                &proto::PartialRequestConsistencyRequest::new(request, partial_request),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res).take_result()),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
}

#[cfg(test)]
mod test {
    /***************** Copy Extern Block so that Tests are also linked with lean code *****************/
    #[allow(clippy::duplicated_attributes)]
    #[link(name = "Cedar_Cedar", kind = "static")]
    #[link(name = "Cedar_Cedar_SymCC", kind = "static")]
    #[link(name = "Cedar_Protobuf", kind = "static")]
    #[link(name = "Cedar_CedarProto", kind = "static")]
    #[link(name = "batteries_Batteries", kind = "static")]
    #[link(name = "Cedar_CedarFFI", kind = "static")]
    unsafe extern "C" {}

    use cedar_policy::{
        Context, Entities, EntityTypeName, EntityUid, PartialAttribute, PartialContext,
        PartialEntities, PartialEntity, PartialEntityUid, PartialRecord, PartialRequest, Policy,
        PolicyId, PolicySet, RestrictedExpression, Schema,
    };
    use cool_asserts::assert_matches;

    use std::collections::{BTreeMap, HashMap, HashSet};
    use std::str::FromStr;

    use crate::{
        CedarLeanFfi, UncheckedPartialEntity, UncheckedPartialRequest, ValidationResponse,
    };
    use cedar_policy_core::ast::{EntityUID, Value, Var};
    use cedar_policy_core::tpe::residual::{Residual, ResidualKind};
    use cedar_policy_core::validator::types::{EntityKind, EntityLUB, Type};

    fn partial_attrs<const N: usize>(
        attrs: [(smol_str::SmolStr, RestrictedExpression); N],
    ) -> PartialRecord {
        PartialRecord::new(
            attrs
                .into_iter()
                .map(|(key, value)| (key.to_string(), PartialAttribute::Value(value))),
        )
    }

    fn empty_record() -> PartialRecord {
        PartialRecord::new(Vec::<(String, PartialAttribute)>::new())
    }

    /// Helper to compare Rust and Lean TPE responses: decision, policy categorizations,
    /// and residual expressions (via PST comparison).
    ///
    /// Uses explicit checks with `eprintln!` instead of `assert_eq!` so that failure
    /// messages are visible even when the Lean runtime's `exit_on_panic` is active.
    /// Collects all mismatches and panics once at the end.
    ///
    /// When using this, re-run tests with --nocapture to get output.
    fn assert_tpe_responses_match(
        rust: &cedar_policy::TpeResponse<'_>,
        lean: &crate::datatypes::TpeResponse,
    ) {
        let mut errors = Vec::new();
        // Compare decisions
        if lean.decision != rust.decision() {
            errors.push(format!(
                "decision mismatch: lean={:?}, rust={:?}",
                lean.decision,
                rust.decision()
            ));
        }

        fn check_set<'a>(
            lean_field: &HashSet<PolicyId>,
            rust_iter: impl Iterator<Item = &'a PolicyId>,
            name: &str,
            errors: &mut Vec<String>,
        ) {
            let rust_set: HashSet<PolicyId> = rust_iter.cloned().collect();
            if lean_field != &rust_set {
                errors.push(format!(
                    "{} mismatch:\n  lean={:?}\n  rust={:?}",
                    name, lean_field, rust_set
                ));
            }
        }
        check_set(
            &lean.satisfied_permits,
            rust.true_permits(),
            "satisfied_permits",
            &mut errors,
        );
        check_set(
            &lean.satisfied_forbids,
            rust.true_forbids(),
            "satisfied_forbids",
            &mut errors,
        );
        check_set(
            &lean.false_permits,
            rust.false_permits(),
            "false_permits",
            &mut errors,
        );
        check_set(
            &lean.false_forbids,
            rust.false_forbids(),
            "false_forbids",
            &mut errors,
        );
        check_set(
            &lean.residual_permits,
            rust.residual_permits(),
            "residual_permits",
            &mut errors,
        );
        check_set(
            &lean.residual_forbids,
            rust.residual_forbids(),
            "residual_forbids",
            &mut errors,
        );

        // Compare residual expressions via PST
        use cedar_policy_core::pst;
        let rust_residual_map: HashMap<String, pst::Expr> = rust
            .policies()
            .map(|rp| {
                let id = rp.id().to_string();
                let pst_policy = rp
                    .to_pst()
                    .expect("ast->pst conversion should succeed for residuals");
                let [pst::Clause::When(pst_expr)] = pst_policy.body().clauses().as_slice() else {
                    panic!("expected exactly one `when` clause in residual")
                };
                (id, pst_expr.as_ref().clone())
            })
            .collect();

        for lean_rp in &lean.residuals {
            let lean_pst = pst::Expr::try_from(lean_rp.residual.clone())
                .expect("lean residual->pst conversion should succeed");
            let id_str = lean_rp.id.to_string();
            match rust_residual_map.get(&id_str) {
                None => {
                    errors.push(format!(
                        "Lean returned residual for policy {id_str:?} but Rust did not.\n\
                         Rust residual IDs: {:?}",
                        rust_residual_map.keys().collect::<Vec<_>>()
                    ));
                }
                Some(rust_pst) if rust_pst != &lean_pst => {
                    errors.push(format!(
                        "Residual expression mismatch for policy {id_str:?}\n\
                         Rust PST: {rust_pst:?}\n\
                         Lean PST: {lean_pst:?}"
                    ));
                }
                _ => {}
            }
        }

        if !errors.is_empty() {
            let msg = errors.join("\n\n");
            // Use eprint + exit instead of panic! because Lean's `exit_on_panic`
            // aborts the process before Rust can print the panic message.
            eprint!("TPE response comparison failed:\n{msg}\n");
            std::process::exit(1);
        }
    }

    /// Concrete entities for the arbitrary-residual tests.
    fn concrete_entities() -> cedar_policy::Entities {
        let schema = tpe_schema();
        cedar_policy::Entities::from_json_value(
            serde_json::json!([
                {
                    "uid": { "type": "User", "id": "alice" },
                    "attrs": { "name": "Alice", "age": 30 },
                    "parents": []
                }
            ]),
            Some(&schema),
        )
        .expect("concrete entities should parse")
    }

    /// Concrete request for the arbitrary-residual tests.
    fn concrete_req() -> cedar_policy::Request {
        let schema = tpe_schema();
        cedar_policy::Request::new(
            EntityUid::from_str(r#"User::"alice""#).unwrap(),
            EntityUid::from_str(r#"Action::"transfer""#).unwrap(),
            EntityUid::from_str(r#"Account::"checking""#).unwrap(),
            Context::from_pairs([
                ("amount".into(), RestrictedExpression::new_long(500)),
                (
                    "memo".into(),
                    RestrictedExpression::new_string("rent".into()),
                ),
            ])
            .unwrap(),
            Some(&schema),
        )
        .expect("concrete request should validate")
    }

    #[test]
    fn test_residual_check_detects_disagreement() {
        let request = concrete_req();
        let entities = concrete_entities();
        let ffi = CedarLeanFfi::new();
        let residual = Residual::Concrete {
            value: Value::from(7),
            ty: Type::primitive_long(),
        };
        let check = ffi
            .check_reauthorize_residual(&residual, &request, &entities, Ok(&Value::from(8)))
            .expect("the model should answer");
        assert!(!check.agrees, "a wrong `expected` must not be accepted");
        assert!(
            check.expected.contains('8') && check.actual.contains('7'),
            "both answers should be rendered, got expected={:?} actual={:?}",
            check.expected,
            check.actual
        );
    }

    #[test]
    fn test_residual_agree_concrete() {
        let request = concrete_req();
        let entities = concrete_entities();
        let ffi = CedarLeanFfi::new();
        let residual = Residual::Concrete {
            value: Value::from(7),
            ty: Type::primitive_long(),
        };
        let check = ffi
            .check_reauthorize_residual(&residual, &request, &entities, Ok(&Value::from(7)))
            .expect("the model should answer");
        assert!(check.agrees);
    }

    #[test]
    fn test_residual_agree_error() {
        let request = concrete_req();
        let entities = concrete_entities();
        let ffi = CedarLeanFfi::new();
        let residual = Residual::Error(Type::primitive_boolean());
        let check = ffi
            .check_reauthorize_residual(&residual, &request, &entities, Err(()))
            .expect("the model should answer");
        assert!(check.agrees);
    }

    #[test]
    fn test_residual_agree_partial() {
        let request = concrete_req();
        let entities = concrete_entities();
        let ffi = CedarLeanFfi::new();
        let residual = Residual::Partial {
            kind: ResidualKind::Var(Var::Principal),
            ty: Type::Entity(EntityKind::Entity(EntityLUB::single_entity(
                "User".parse().unwrap(),
            ))),
        };

        let check = ffi
            .check_reauthorize_residual(
                &residual,
                &request,
                &entities,
                Ok(&Value::from(
                    EntityUID::from_str(r#"User::"alice""#).unwrap(),
                )),
            )
            .expect("the model should answer");
        assert!(check.agrees);
    }

    fn tpe_schema() -> Schema {
        Schema::from_cedarschema_str(
            r#"
            entity Account = {
                balance: Long,
                owner: String,
            } tags Set<String>;
            entity User in [Account] = {
                name: String,
                age: Long,
            };
            action transfer appliesTo {
                principal: [User],
                resource: [Account],
                context: {
                    amount: Long,
                    memo: String,
                }
            };
        "#,
        )
        .expect("TPE test schema failed to parse")
        .0
    }

    /// Fully concrete partial authorization: all fields known, expect a definite decision
    #[test]
    fn test_is_authorized_partial_fully_concrete() {
        let schema = tpe_schema();
        let policies = PolicySet::from_str(
            r#"
            permit(principal, action == Action::"transfer", resource)
            when { context.amount < 1000 };
            "#,
        )
        .unwrap();

        let principal =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"User::"alice""#).unwrap());
        let action = EntityUid::from_str(r#"Action::"transfer""#).unwrap();
        let resource =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"Account::"checking""#).unwrap());
        let context = Context::from_pairs([
            ("amount".into(), RestrictedExpression::new_long(500)),
            (
                "memo".into(),
                RestrictedExpression::new_string("rent".into()),
            ),
        ])
        .unwrap();
        let request = PartialRequest::new(
            principal,
            action.clone(),
            resource,
            PartialContext::from_concrete(&context, &action, &schema).unwrap(),
            &schema,
        )
        .unwrap();

        let account = PartialEntity::new(
            EntityUid::from_str(r#"Account::"checking""#).unwrap(),
            partial_attrs([
                ("balance".into(), RestrictedExpression::new_long(10000)),
                (
                    "owner".into(),
                    RestrictedExpression::new_string("alice".into()),
                ),
            ]),
            Some(HashSet::new()),
            empty_record(),
            &schema,
        )
        .unwrap();
        let user = PartialEntity::new(
            EntityUid::from_str(r#"User::"alice""#).unwrap(),
            partial_attrs([
                (
                    "name".into(),
                    RestrictedExpression::new_string("Alice".into()),
                ),
                ("age".into(), RestrictedExpression::new_long(30)),
            ]),
            Some(HashSet::from([EntityUid::from_str(
                r#"Account::"checking""#,
            )
            .unwrap()])),
            empty_record(),
            &schema,
        )
        .unwrap();
        let entities = PartialEntities::from_partial_entities([account, user], &schema).unwrap();

        // First verify Rust TPE accepts this input
        let rust_resp = policies
            .tpe(&request, &entities, &schema)
            .expect("Rust TPE call failed");

        let ffi = CedarLeanFfi::new();
        let lean_resp = ffi
            .is_authorized_partial(&policies, &request, &entities, &schema)
            .expect("Lean FFI call failed");

        assert_tpe_responses_match(&rust_resp, &lean_resp);
        // Fully concrete: definite Allow, one satisfied permit, nothing residual
        assert_eq!(lean_resp.decision, Some(cedar_policy::Decision::Allow));
        assert_eq!(lean_resp.satisfied_permits.len(), 1);
        assert!(lean_resp.residual_permits.is_empty());
        assert!(lean_resp.error_permits.is_empty());
        assert!(lean_resp.false_forbids.is_empty() || lean_resp.satisfied_forbids.is_empty());
    }

    /// Partial authorization with unknown resource eid: expect residuals
    #[test]
    fn test_is_authorized_partial_unknown_resource() {
        let schema = tpe_schema();
        let policies = PolicySet::from_str(
            r#"
            permit(principal, action == Action::"transfer", resource)
            when { context.amount < resource.balance };
            "#,
        )
        .unwrap();

        let principal =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"User::"alice""#).unwrap());
        let action = EntityUid::from_str(r#"Action::"transfer""#).unwrap();
        let resource = PartialEntityUid::new(
            EntityTypeName::from_str("Account").unwrap(),
            None, // unknown resource eid
        );
        let context = Context::from_pairs([
            ("amount".into(), RestrictedExpression::new_long(500)),
            (
                "memo".into(),
                RestrictedExpression::new_string("rent".into()),
            ),
        ])
        .unwrap();
        let request = PartialRequest::new(
            principal,
            action.clone(),
            resource,
            PartialContext::from_concrete(&context, &action, &schema).unwrap(),
            &schema,
        )
        .unwrap();

        let user = PartialEntity::new(
            EntityUid::from_str(r#"User::"alice""#).unwrap(),
            partial_attrs([
                (
                    "name".into(),
                    RestrictedExpression::new_string("Alice".into()),
                ),
                ("age".into(), RestrictedExpression::new_long(30)),
            ]),
            Some(HashSet::new()),
            empty_record(),
            &schema,
        )
        .unwrap();
        let entities = PartialEntities::from_partial_entities([user], &schema).unwrap();

        let rust_resp = policies
            .tpe(&request, &entities, &schema)
            .expect("Rust TPE call failed");

        let ffi = CedarLeanFfi::new();
        let lean_resp = ffi
            .is_authorized_partial(&policies, &request, &entities, &schema)
            .expect("FFI call failed");

        assert_tpe_responses_match(&rust_resp, &lean_resp);
        // Unknown resource → can't evaluate resource.balance → residual
        assert_eq!(lean_resp.decision, None);
        assert!(lean_resp.satisfied_permits.is_empty());
        assert!(!lean_resp.residual_permits.is_empty());
        assert!(!lean_resp.residuals.is_empty());
    }

    /// Partial authorization with unknown context: expect residuals
    #[test]
    fn test_is_authorized_partial_unknown_context() {
        let schema = tpe_schema();
        let policies = PolicySet::from_str(
            r#"
            permit(principal, action == Action::"transfer", resource)
            when { context.amount < 1000 };
            "#,
        )
        .unwrap();

        let principal =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"User::"alice""#).unwrap());
        let action = EntityUid::from_str(r#"Action::"transfer""#).unwrap();
        let resource =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"Account::"checking""#).unwrap());
        // No context → unknown
        let request = PartialRequest::new(
            principal,
            action,
            resource,
            PartialContext::unknown(),
            &schema,
        )
        .unwrap();

        let account = PartialEntity::new(
            EntityUid::from_str(r#"Account::"checking""#).unwrap(),
            partial_attrs([
                ("balance".into(), RestrictedExpression::new_long(10000)),
                (
                    "owner".into(),
                    RestrictedExpression::new_string("alice".into()),
                ),
            ]),
            Some(HashSet::new()),
            empty_record(),
            &schema,
        )
        .unwrap();
        let user = PartialEntity::new(
            EntityUid::from_str(r#"User::"alice""#).unwrap(),
            partial_attrs([
                (
                    "name".into(),
                    RestrictedExpression::new_string("Alice".into()),
                ),
                ("age".into(), RestrictedExpression::new_long(30)),
            ]),
            Some(HashSet::from([EntityUid::from_str(
                r#"Account::"checking""#,
            )
            .unwrap()])),
            empty_record(),
            &schema,
        )
        .unwrap();
        let entities = PartialEntities::from_partial_entities([account, user], &schema).unwrap();

        let rust_resp = policies
            .tpe(&request, &entities, &schema)
            .expect("Rust TPE call failed");

        let ffi = CedarLeanFfi::new();
        let lean_resp = ffi
            .is_authorized_partial(&policies, &request, &entities, &schema)
            .expect("FFI call failed");

        assert_tpe_responses_match(&rust_resp, &lean_resp);
        // Unknown context → can't evaluate context.amount → residual
        assert_eq!(lean_resp.decision, None);
        assert!(!lean_resp.residual_permits.is_empty());
        assert!(!lean_resp.residuals.is_empty());
    }

    /// Partial authorization: forbid always satisfied → definite Deny even with unknowns
    #[test]
    fn test_is_authorized_partial_definite_deny() {
        let schema = tpe_schema();
        let policies = PolicySet::from_str(
            r#"
            forbid(principal, action, resource);
            permit(principal, action == Action::"transfer", resource)
            when { context.amount < resource.balance };
            "#,
        )
        .unwrap();

        let principal =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"User::"alice""#).unwrap());
        let action = EntityUid::from_str(r#"Action::"transfer""#).unwrap();
        let resource =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"Account::"checking""#).unwrap());
        let context = Context::from_pairs([
            ("amount".into(), RestrictedExpression::new_long(500)),
            (
                "memo".into(),
                RestrictedExpression::new_string("test".into()),
            ),
        ])
        .unwrap();
        let request = PartialRequest::new(
            principal,
            action.clone(),
            resource,
            PartialContext::from_concrete(&context, &action, &schema).unwrap(),
            &schema,
        )
        .unwrap();

        let user = PartialEntity::new(
            EntityUid::from_str(r#"User::"alice""#).unwrap(),
            partial_attrs([
                (
                    "name".into(),
                    RestrictedExpression::new_string("Alice".into()),
                ),
                ("age".into(), RestrictedExpression::new_long(30)),
            ]),
            Some(HashSet::from([EntityUid::from_str(
                r#"Account::"checking""#,
            )
            .unwrap()])),
            empty_record(),
            &schema,
        )
        .unwrap();
        // Resource entity with unknown attrs — can't evaluate resource.balance
        let account = PartialEntity::new(
            EntityUid::from_str(r#"Account::"checking""#).unwrap(),
            empty_record(), // unknown attrs
            Some(HashSet::new()),
            empty_record(),
            &schema,
        )
        .unwrap();
        let entities = PartialEntities::from_partial_entities([user, account], &schema).unwrap();

        let rust_resp = policies
            .tpe(&request, &entities, &schema)
            .expect("Rust TPE call failed");

        let ffi = CedarLeanFfi::new();
        let lean_resp = ffi
            .is_authorized_partial(&policies, &request, &entities, &schema)
            .expect("FFI call failed");

        assert_tpe_responses_match(&rust_resp, &lean_resp);
        // Unconditional forbid → definite Deny; permit is residual due to unknown attrs
        assert_eq!(lean_resp.decision, Some(cedar_policy::Decision::Deny));
        assert!(!lean_resp.satisfied_forbids.is_empty());
        assert!(!lean_resp.residual_permits.is_empty());
    }

    /// Multiple policies: mix of satisfied, false, and residual in both permit and forbid
    #[test]
    fn test_is_authorized_partial_multi_policy() {
        let schema = tpe_schema();
        let mut policies = PolicySet::new();
        policies
            .add(
                Policy::parse(
                    Some(PolicyId::new("always-permit")),
                    r#"permit(principal, action, resource);"#,
                )
                .unwrap(),
            )
            .unwrap();
        policies
            .add(
                Policy::parse(
                    Some(PolicyId::new("condition-on-context")),
                    r#"permit(principal, action, resource) when { context.amount > 9999 };"#,
                )
                .unwrap(),
            )
            .unwrap();
        policies
            .add(
                Policy::parse(
                    Some(PolicyId::new("always-false-forbid")),
                    r#"forbid(principal, action, resource) when { false };"#,
                )
                .unwrap(),
            )
            .unwrap();
        policies
            .add(
                Policy::parse(
                    Some(PolicyId::new("residual-forbid")),
                    r#"forbid(principal, action, resource) when { context.memo == "blocked" };"#,
                )
                .unwrap(),
            )
            .unwrap();

        let principal =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"User::"alice""#).unwrap());
        let action = EntityUid::from_str(r#"Action::"transfer""#).unwrap();
        let resource =
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"Account::"checking""#).unwrap());
        // Unknown context
        let request = PartialRequest::new(
            principal,
            action,
            resource,
            PartialContext::unknown(),
            &schema,
        )
        .unwrap();

        let account = PartialEntity::new(
            EntityUid::from_str(r#"Account::"checking""#).unwrap(),
            partial_attrs([
                ("balance".into(), RestrictedExpression::new_long(10000)),
                (
                    "owner".into(),
                    RestrictedExpression::new_string("alice".into()),
                ),
            ]),
            Some(HashSet::new()),
            empty_record(),
            &schema,
        )
        .unwrap();
        let user = PartialEntity::new(
            EntityUid::from_str(r#"User::"alice""#).unwrap(),
            partial_attrs([
                (
                    "name".into(),
                    RestrictedExpression::new_string("Alice".into()),
                ),
                ("age".into(), RestrictedExpression::new_long(30)),
            ]),
            Some(HashSet::from([EntityUid::from_str(
                r#"Account::"checking""#,
            )
            .unwrap()])),
            empty_record(),
            &schema,
        )
        .unwrap();
        let entities = PartialEntities::from_partial_entities([account, user], &schema).unwrap();

        let rust_resp = policies
            .tpe(&request, &entities, &schema)
            .expect("Rust TPE call failed");

        let ffi = CedarLeanFfi::new();
        let lean_resp = ffi
            .is_authorized_partial(&policies, &request, &entities, &schema)
            .expect("FFI call failed");

        assert_tpe_responses_match(&rust_resp, &lean_resp);

        // With unknown context:
        // - "always-permit" (permit with no when) → satisfied (scope matches, no condition)
        // - "condition-on-context" (permit when context.amount > 9999) → residual
        // - "always-false-forbid" (forbid when false) → false
        // - "residual-forbid" (forbid when context.memo == "blocked") → residual
        assert!(
            lean_resp
                .satisfied_permits
                .contains(&PolicyId::new("always-permit"))
        );
        assert!(
            lean_resp
                .residual_permits
                .contains(&PolicyId::new("condition-on-context"))
        );
        assert!(
            lean_resp
                .false_forbids
                .contains(&PolicyId::new("always-false-forbid"))
        );
        assert!(
            lean_resp
                .residual_forbids
                .contains(&PolicyId::new("residual-forbid"))
        );
        assert!(lean_resp.error_permits.is_empty());
        assert!(lean_resp.error_forbids.is_empty());
        assert!(lean_resp.satisfied_forbids.is_empty());
        assert!(lean_resp.false_permits.is_empty());

        // With a satisfied permit and residual forbid → no definite decision
        assert_eq!(lean_resp.decision, None);
        // 4 policies → 4 residuals
        assert_eq!(lean_resp.residuals.len(), 4);
    }

    /// Attribute states written as `partial` markers, including in a nested record and in the
    /// context, reach Lean intact
    #[test]
    fn test_is_authorized_partial_attr_states() {
        let schema = Schema::from_cedarschema_str(
            r#"
            entity User = { name: String, nick?: String, meta: { level: Long, tag?: String } };
            entity Doc;
            action view appliesTo {
                principal: [User],
                resource: [Doc],
                context: { level: Long, mfa?: Bool }
            };
        "#,
        )
        .unwrap()
        .0;
        let marker = |arg| serde_json::json!({ "__extn": { "fn": "partial", "arg": arg } });
        let entities = PartialEntities::from_json_value(
            serde_json::json!([
                {
                    "uid": { "type": "User", "id": "alice" },
                    "attrs": {
                        "name": "Alice",
                        "nick": marker("absent"),
                        "meta": { "level": 5, "tag": marker("present") },
                    },
                    "parents": [],
                },
                { "uid": { "type": "Doc", "id": "d" }, "attrs": {}, "parents": [] },
            ]),
            &schema,
        )
        .unwrap();
        let action = EntityUid::from_str(r#"Action::"view""#).unwrap();
        let context = PartialContext::from_json_value(
            serde_json::json!({ "level": marker("unknown"), "mfa": marker("present") }),
            &action,
            &schema,
        )
        .unwrap();
        let request = PartialRequest::new(
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"User::"alice""#).unwrap()),
            action,
            PartialEntityUid::from_concrete(EntityUid::from_str(r#"Doc::"d""#).unwrap()),
            context,
            &schema,
        )
        .unwrap();
        let policies = PolicySet::from_str(
            r#"
            permit(principal, action, resource) when { principal has nick };
            permit(principal, action, resource) when { principal.meta has tag };
            permit(principal, action, resource) when { principal.meta.level > 3 };
            permit(principal, action, resource) when { principal.meta has tag && principal.meta.tag == "x" };
            forbid(principal, action, resource) when { context has mfa && context.mfa };
            permit(principal, action, resource) when { context.level > 1 };
            "#,
        )
        .unwrap();

        let rust_resp = policies
            .tpe(&request, &entities, &schema)
            .expect("Rust TPE call failed");
        let lean_resp = CedarLeanFfi::new()
            .is_authorized_partial(&policies, &request, &entities, &schema)
            .expect("FFI call failed");

        assert_tpe_responses_match(&rust_resp, &lean_resp);
        let ids = |ids: &[&str]| {
            ids.iter()
                .map(|id| PolicyId::new(*id))
                .collect::<HashSet<_>>()
        };
        assert_eq!(lean_resp.false_permits, ids(&["policy0"]));
        assert_eq!(lean_resp.satisfied_permits, ids(&["policy1", "policy2"]));
        assert_eq!(lean_resp.residual_permits, ids(&["policy3", "policy5"]));
        assert_eq!(lean_resp.residual_forbids, ids(&["policy4"]));
    }

    #[test]
    fn test_validate_partial_entities() {
        let schema = tpe_schema();
        let user = UncheckedPartialEntity {
            uid: EntityUid::from_str(r#"User::"alice""#).unwrap(),
            attrs: Some(BTreeMap::from([
                (
                    "name".into(),
                    RestrictedExpression::new_string("Alice".into()).into(),
                ),
                ("age".into(), PartialAttribute::Present),
            ])),
            ancestors: None,
            tags: None,
        };

        let ffi = CedarLeanFfi::new();
        let lean_schema = ffi.load_lean_schema_object(&schema).unwrap();
        assert_eq!(
            ffi.validate_partial_entities(lean_schema.clone(), std::slice::from_ref(&user))
                .expect("Lean FFI call failed"),
            ValidationResponse::Ok(())
        );

        let ill_typed = UncheckedPartialEntity {
            attrs: Some(BTreeMap::from([
                (
                    "name".into(),
                    RestrictedExpression::new_string("Alice".into()).into(),
                ),
                (
                    "age".into(),
                    RestrictedExpression::new_string("30".into()).into(),
                ),
            ])),
            ..user.clone()
        };
        assert_matches!(
            ffi.validate_partial_entities(lean_schema.clone(), &[ill_typed])
                .expect("Lean FFI call failed"),
            ValidationResponse::Error(_)
        );

        // A required attribute cannot be absent
        let absent_required = UncheckedPartialEntity {
            attrs: Some(BTreeMap::from([("age".into(), PartialAttribute::Absent)])),
            ..user
        };
        assert_matches!(
            ffi.validate_partial_entities(lean_schema, &[absent_required])
                .expect("Lean FFI call failed"),
            ValidationResponse::Error(_)
        );
    }

    #[test]
    fn test_check_partial_entity_consistency() {
        let schema = tpe_schema();
        let concrete = |age| {
            Entities::from_json_value(
                serde_json::json!([
                    {"uid": {"type": "User", "id": "alice"}, "attrs": {"name": "Alice", "age": age}, "parents": []},
                    {"uid": {"type": "Action", "id": "transfer"}, "attrs": {}, "parents": []},
                ]),
                Some(&schema),
            )
            .expect("entities should conform to the schema")
        };
        let entities = concrete(30);
        let partial = PartialEntities::from_concrete(entities.clone(), &schema)
            .expect("from_concrete should succeed on valid entities");
        let ffi = CedarLeanFfi::new();
        assert_eq!(
            ffi.check_partial_entity_consistency(&entities, &partial)
                .expect("Lean FFI call failed"),
            ValidationResponse::Ok(())
        );
        assert_matches!(
            ffi.check_partial_entity_consistency(&concrete(31), &partial)
                .expect("Lean FFI call failed"),
            ValidationResponse::Error(_)
        );
        assert_matches!(
            ffi.check_partial_entity_consistency(&Entities::empty(), &partial)
                .expect("Lean FFI call failed"),
            ValidationResponse::Error(_)
        );
    }

    #[test]
    fn test_validate_partial_request() {
        let schema = tpe_schema();
        let ffi = CedarLeanFfi::new();
        let lean_schema = ffi.load_lean_schema_object(&schema).unwrap();
        let valid = UncheckedPartialRequest {
            principal: PartialEntityUid::new(EntityTypeName::from_str("User").unwrap(), None),
            action: EntityUid::from_str(r#"Action::"transfer""#).unwrap(),
            resource: PartialEntityUid::new(EntityTypeName::from_str("Account").unwrap(), None),
            context: None,
        };
        assert_eq!(
            ffi.validate_partial_request(lean_schema.clone(), &valid)
                .expect("Lean FFI call failed"),
            ValidationResponse::Ok(())
        );

        // `transfer` does not apply to a `User` resource
        let bad_resource = UncheckedPartialRequest {
            resource: PartialEntityUid::new(EntityTypeName::from_str("User").unwrap(), None),
            ..valid
        };
        assert_matches!(
            ffi.validate_partial_request(lean_schema, &bad_resource)
                .expect("Lean FFI call failed"),
            ValidationResponse::Error(_)
        );
    }

    #[test]
    fn test_check_partial_request_consistency() {
        let schema = tpe_schema();
        let ffi = CedarLeanFfi::new();
        let action = EntityUid::from_str(r#"Action::"transfer""#).unwrap();
        let request = cedar_policy::Request::new(
            EntityUid::from_str(r#"User::"alice""#).unwrap(),
            action.clone(),
            EntityUid::from_str(r#"Account::"checking""#).unwrap(),
            Context::from_pairs([
                ("amount".into(), RestrictedExpression::new_long(1)),
                (
                    "memo".into(),
                    RestrictedExpression::new_string("rent".into()),
                ),
            ])
            .unwrap(),
            Some(&schema),
        )
        .expect("request should conform to the schema");
        // the principal eid is unknown, so any `User` principal is consistent
        let partial = |resource: &str| {
            PartialRequest::new(
                PartialEntityUid::new(EntityTypeName::from_str("User").unwrap(), None),
                action.clone(),
                PartialEntityUid::from_concrete(EntityUid::from_str(resource).unwrap()),
                PartialContext::unknown(),
                &schema,
            )
            .unwrap()
        };
        assert_eq!(
            ffi.check_partial_request_consistency(&request, &partial(r#"Account::"checking""#))
                .expect("Lean FFI call failed"),
            ValidationResponse::Ok(())
        );
        // a known resource eid must match
        assert_matches!(
            ffi.check_partial_request_consistency(&request, &partial(r#"Account::"savings""#))
                .expect("Lean FFI call failed"),
            ValidationResponse::Error(_)
        );
    }

    /// Regression: enum entity type with `principal is a` scope and unknown principal eid.
    /// Rust TPE simplifies away the `is` check and keeps the `in` (since the type is
    /// already constrained),
    /// Lean keeps both checks it in the residual.
    ///
    /// Both are semantically correct.
    #[test]
    fn test_is_authorized_partial_enum_entity_scope_residual() {
        let schema = Schema::from_cedarschema_str(
            r#"
            entity A enum ["X", "Y"];
            action "action" appliesTo {
                principal: [A],
                resource: [A],
                context: {}
            };
            "#,
        )
        .expect("schema parse failed")
        .0;

        let policies = PolicySet::from_str(
            r#"
            forbid(principal is A, action == Action::"action", resource == A::"Y")
            when { true };
            "#,
        )
        .unwrap();

        let principal = PartialEntityUid::new(
            EntityTypeName::from_str("A").unwrap(),
            None, // unknown principal eid
        );
        let action = EntityUid::from_str(r#"Action::"action""#).unwrap();
        let resource = PartialEntityUid::new(
            EntityTypeName::from_str("A").unwrap(),
            None, // unknown resource eid
        );
        let request = PartialRequest::new(
            principal,
            action,
            resource,
            PartialContext::unknown(),
            &schema,
        )
        .unwrap();

        let entity_a = PartialEntity::new(
            EntityUid::from_str(r#"A::"Y" "#.trim()).unwrap(),
            empty_record(),
            None,
            empty_record(),
            &schema,
        )
        .unwrap();
        let action_entity = PartialEntity::new(
            EntityUid::from_str(r#"Action::"action""#).unwrap(),
            empty_record(),
            Some(HashSet::new()),
            empty_record(),
            &schema,
        )
        .unwrap();
        let entities =
            PartialEntities::from_partial_entities([entity_a, action_entity], &schema).unwrap();

        let rust_resp = policies
            .tpe(&request, &entities, &schema)
            .expect("Rust TPE call failed");

        let ffi = CedarLeanFfi::new();
        let lean_resp = ffi
            .is_authorized_partial(&policies, &request, &entities, &schema)
            .expect("Lean FFI call failed");

        // TODO: this fails! (pass --no-capture to get output)
        // Residual on the Rust side: `resource == A::"Y"``
        // Residual on the Lean side: `resource is A && resource == A::"Y"`
        assert_tpe_responses_match(&rust_resp, &lean_resp);
    }
}
