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

#![expect(
    dead_code,
    reason = "declares a broad array of FFI functions, some of which are not currently used in any fuzz targets but are declared for completeness"
)]

mod tpe;

use crate::datatypes::{
    AuthorizationResponse, AuthorizationResponseInner, Env, ResultDef, Term, TimedDef, TimedResult,
    TpeResponse, TpeResponseInner, ValidationResponse,
};
use crate::err::FfiError;
use crate::lean_object::{
    OwnedLeanObject, call_lean_ffi_function, call_lean_ffi_takes_obj_and_protobuf,
    call_lean_ffi_takes_obj_protobuf_and_string, call_lean_ffi_takes_protobuf,
};
use crate::messages::*;

use cedar_policy::{
    Entities, Expression, Policy, PolicySet, Request, RequestEnv, Schema, ValidationMode,
};
use lean_sys::{
    lean_dec, lean_dec_ref, lean_finalize_thread, lean_initialize_runtime_module_locked,
    lean_initialize_thread, lean_io_mark_end_initialization, lean_io_mk_world,
    lean_io_result_is_ok, lean_io_result_show_error, lean_object, lean_set_exit_on_panic,
};

use std::sync::Once;

mod test_implementation;

// Import and signal Rust to link the exported Lean FFI code (which are C functions at this point)
#[allow(clippy::duplicated_attributes)]
#[link(name = "Cedar_Cedar", kind = "static")]
#[link(name = "Cedar_Cedar_SymCC", kind = "static")]
#[link(name = "Cedar_Protobuf", kind = "static")]
#[link(name = "Cedar_CedarProto", kind = "static")]
#[link(name = "LeanParserGenerator_LeanParserGeneratorRuntime", kind = "static")]
#[link(name = "batteries_Batteries", kind = "static")]
#[link(name = "Cedar_CedarFFI", kind = "static")]
unsafe extern "C" {
    fn runCheckNeverErrors(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckNeverErrorsWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckNeverErrorsWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckAlwaysMatches(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckAlwaysMatchesWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckAlwaysMatchesWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckNeverMatches(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckNeverMatchesWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckNeverMatchesWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckAlwaysAllows(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckAlwaysAllowsWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckAlwaysAllowsWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckAlwaysDenies(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckAlwaysDeniesWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckAlwaysDeniesWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckEquivalent(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckEquivalentWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckEquivalentWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckImplies(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckImpliesWithCex(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckImpliesWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckDisjoint(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckDisjointWithCex(schema: *mut lean_object, req: *mut lean_object)
    -> *mut lean_object;
    fn runCheckDisjointWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckMatchesEquivalent(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckMatchesEquivalentWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckMatchesEquivalentWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckMatchesImplies(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn runCheckMatchesImpliesWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckMatchesImpliesWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckMatchesDisjoint(schema: *mut lean_object, req: *mut lean_object)
    -> *mut lean_object;
    fn runCheckMatchesDisjointWithCex(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn runCheckMatchesDisjointWithCexGivenRawModel(
        schema: *mut lean_object,
        req: *mut lean_object,
        raw_model: *mut lean_object,
    ) -> *mut lean_object;

    fn printCheckNeverErrors(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn printCheckAlwaysMatches(schema: *mut lean_object, req: *mut lean_object)
    -> *mut lean_object;
    fn printCheckNeverMatches(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn printCheckAlwaysAllows(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn printCheckAlwaysDenies(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn printCheckEquivalent(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn printCheckImplies(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn printCheckDisjoint(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn printCheckMatchesEquivalent(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn printCheckMatchesImplies(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn printCheckMatchesDisjoint(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;

    fn smtLibOfCheckNeverErrors(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn smtLibOfCheckAlwaysMatches(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn smtLibOfCheckNeverMatches(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn smtLibOfCheckAlwaysAllows(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn smtLibOfCheckAlwaysDenies(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn smtLibOfCheckEquivalent(schema: *mut lean_object, req: *mut lean_object)
    -> *mut lean_object;
    fn smtLibOfCheckImplies(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn smtLibOfCheckDisjoint(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn smtLibOfCheckMatchesEquivalent(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn smtLibOfCheckMatchesImplies(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn smtLibOfCheckMatchesDisjoint(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;

    fn isAuthorized(req: *mut lean_object) -> *mut lean_object;
    fn validate(req: *mut lean_object) -> *mut lean_object;
    fn levelValidate(req: *mut lean_object) -> *mut lean_object;
    fn printEvaluation(req: *mut lean_object) -> *mut lean_object;
    fn checkEvaluate(req: *mut lean_object) -> *mut lean_object;
    fn validateEntities(req: *mut lean_object) -> *mut lean_object;
    fn validateRequest(req: *mut lean_object) -> *mut lean_object;
    fn parseRequestJson(req: *mut lean_object) -> *mut lean_object;
    fn parseRequestJsonEq(json: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn parseEntitiesJson(req: *mut lean_object) -> *mut lean_object;
    fn parseEntitiesJsonEq(json: *mut lean_object, es: *mut lean_object) -> *mut lean_object;
    fn parseEntitiesCedar(req: *mut lean_object) -> *mut lean_object;
    fn parseEntitiesCedarEq(src: *mut lean_object, es: *mut lean_object) -> *mut lean_object;
    fn parseSchemaCedar(req: *mut lean_object) -> *mut lean_object;
    fn parseSchemaCedarEq(src: *mut lean_object, schema: *mut lean_object) -> *mut lean_object;
    fn isAuthorizedJson(req: *mut lean_object) -> *mut lean_object;
    fn validateEntitiesPartialSchema(req: *mut lean_object) -> *mut lean_object;
    fn validateRequestPartialSchema(req: *mut lean_object) -> *mut lean_object;
    fn linkPartialSchemas(req: *mut lean_object) -> *mut lean_object;

    fn runCheckAsserts(schema: *mut lean_object, asserts: *mut lean_object) -> *mut lean_object;
    fn printCheckAsserts(schema: *mut lean_object, asserts: *mut lean_object) -> *mut lean_object;
    fn smtLibOfCheckAsserts(
        schema: *mut lean_object,
        asserts: *mut lean_object,
    ) -> *mut lean_object;

    fn assertsOfCheckNeverErrors(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckAlwaysMatches(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckNeverMatches(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckAlwaysAllows(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckAlwaysDenies(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckEquivalent(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckImplies(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn assertsOfCheckDisjoint(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;
    fn assertsOfCheckMatchesEquivalent(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckMatchesImplies(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;
    fn assertsOfCheckMatchesDisjoint(
        schema: *mut lean_object,
        req: *mut lean_object,
    ) -> *mut lean_object;

    fn batchedAuthorizationFFI(req: *mut lean_object) -> *mut lean_object;

    fn isAuthorizedPartial(req: *mut lean_object) -> *mut lean_object;

    fn reauthorizeResidual(req: *mut lean_object) -> *mut lean_object;
    fn validatePartialEntities(schema: *mut lean_object, req: *mut lean_object)
    -> *mut lean_object;

    fn checkPartialEntityConsistency(req: *mut lean_object) -> *mut lean_object;

    fn validatePartialRequest(schema: *mut lean_object, req: *mut lean_object) -> *mut lean_object;

    fn checkPartialRequestConsistency(req: *mut lean_object) -> *mut lean_object;

    fn initialize_Cedar_CedarFFI(builtin: u8, ob: *mut lean_object) -> *mut lean_object;

    fn loadProtobufSchema(req: *mut lean_object) -> *mut lean_object;

    #[cfg(test)]
    static ffiTestString: *mut lean_object;
    #[cfg(test)]
    static ffiTestExceptOk: *mut lean_object;
    #[cfg(test)]
    static ffiTestExceptErr: *mut lean_object;
}

/// New type wrapper around a `OwnedLeanObject` containing a schema which has already been parsed into a Lean object.
#[derive(Clone, Debug)]
pub struct LeanSchema(OwnedLeanObject);

/// Lean can only be initialized once, use a static variable to know if lean backend needs
/// to be initialized
static START: Once = Once::new();

#[derive(Default)]
/// A struct which will initialize the lean backend (and initialize a thread running the lean runtime)
pub struct CedarLeanFfi {}

/// A macro which converts symcc-request to protobuf, calls the lean code, then deserializes the output
macro_rules! checkPolicy_func {
    // Pattern for function identifier
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:ident, $ret_ty:ty) => {
        checkPolicy_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Pattern for closure expression
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        checkPolicy_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Internal implementation
    (@internal $timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        pub fn $timed_func_name(
            &self,
            policy: &Policy,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<TimedResult<$ret_ty>, FfiError> {
            let response = unsafe { call_lean_ffi_takes_obj_and_protobuf(
                $lean_func_name,
                schema.0,
                &proto::CheckPolicyRequest::new(policy, request_env),
            )};
            match response.as_borrowed().deserialize_into()? {
                ResultDef::Ok(t) => Ok(TimedResult::from_def(t).transform($transform)),
                ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
            }
        }
        pub fn $untimed_func_name(
            &self,
            policy: &Policy,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<$ret_ty, FfiError> {
            Ok(self
                .$timed_func_name(policy, schema, request_env)?
                .take_result())
        }
    };
}

/// A macro which converts symcc-request to protobuf, calls the lean code, then deserializes the output
macro_rules! checkPolicySet_func {
    // Pattern for function identifier
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:ident, $ret_ty:ty) => {
        checkPolicySet_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Pattern for closure expression
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        checkPolicySet_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Internal implementation
    (@internal $timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        pub fn $timed_func_name(
            &self,
            policyset: &PolicySet,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<TimedResult<$ret_ty>, FfiError> {
            let response = unsafe { call_lean_ffi_takes_obj_and_protobuf(
                $lean_func_name,
                schema.0,
                &proto::CheckPolicySetRequest::new(policyset, request_env),
            )};
            match response.as_borrowed().deserialize_into()? {
                ResultDef::Ok(t) => Ok(TimedResult::from_def(t).transform($transform)),
                ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
            }
        }
        pub fn $untimed_func_name(
            &self,
            policyset: &PolicySet,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<$ret_ty, FfiError> {
            Ok(self
                .$timed_func_name(policyset, schema, request_env)?
                .take_result())
        }
    };
}

/// A macro which converts symcc-request to protobuf, calls the lean code, then deserializes the output
macro_rules! comparePolicies_func {
    // Pattern for function identifier
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:ident, $ret_ty:ty) => {
        comparePolicies_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Pattern for closure expression
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        comparePolicies_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Internal implementation
    (@internal $timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        pub fn $timed_func_name(
            &self,
            src_policy: &Policy,
            tgt_policy: &Policy,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<TimedResult<$ret_ty>, FfiError> {
            let response = unsafe { call_lean_ffi_takes_obj_and_protobuf(
                $lean_func_name,
                schema.0,
                &proto::ComparePoliciesRequest::new(
                    src_policy,
                    tgt_policy,
                    request_env,
                ),
            )};
            match response.as_borrowed().deserialize_into()? {
                ResultDef::Ok(t) => Ok(TimedResult::from_def(t).transform($transform)),
                ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
            }
        }
        pub fn $untimed_func_name(
            &self,
            src_policy: &Policy,
            tgt_policy: &Policy,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<$ret_ty, FfiError> {
            Ok(self
                .$timed_func_name(src_policy, tgt_policy, schema, request_env)?
                .take_result())
        }
    };
}

/// A macro which converts symcc-request to protobuf, calls the lean code, then deserializes the output
macro_rules! comparePolicySet_func {
    // Pattern for function identifier
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:ident, $ret_ty:ty) => {
        comparePolicySet_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Pattern for closure expression
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        comparePolicySet_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Internal implementation
    (@internal $timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        pub fn $timed_func_name(
            &self,
            src_policyset: &PolicySet,
            tgt_policyset: &PolicySet,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<TimedResult<$ret_ty>, FfiError> {
            let response = unsafe { call_lean_ffi_takes_obj_and_protobuf(
                $lean_func_name,
                schema.0,
                &proto::ComparePolicySetsRequest::new(
                    src_policyset,
                    tgt_policyset,
                    request_env,
                ),
            )};
            match response.as_borrowed().deserialize_into()? {
                ResultDef::Ok(t) => Ok(TimedResult::from_def(t).transform($transform)),
                ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
            }
        }
        pub fn $untimed_func_name(
            &self,
            src_policyset: &PolicySet,
            tgt_policyset: &PolicySet,
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<$ret_ty, FfiError> {
            Ok(self
                .$timed_func_name(src_policyset, tgt_policyset, schema, request_env)?
                .take_result())
        }
    };
}

/// A macro which converts symcc-request to protobuf, calls the lean code, then deserializes the output
///
/// We could easily create the `*GivenRawModel` variants of the other macros, but today we only need this one
macro_rules! comparePolicySetGivenRawModel_func {
    // Pattern for function identifier
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:ident, $ret_ty:ty) => {
        comparePolicySetGivenRawModel_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Pattern for closure expression
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        comparePolicySetGivenRawModel_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Internal implementation
    (@internal $timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        pub fn $timed_func_name(
            &self,
            src_policyset: &PolicySet,
            tgt_policyset: &PolicySet,
            schema: LeanSchema,
            request_env: &RequestEnv,
            raw_model: &str,
        ) -> Result<TimedResult<$ret_ty>, FfiError> {
            let response = unsafe { call_lean_ffi_takes_obj_protobuf_and_string(
                $lean_func_name,
                schema.0,
                &proto::ComparePolicySetsRequest::new(
                    src_policyset,
                    tgt_policyset,
                    request_env,
                ),
                raw_model,
            )};
            match response.as_borrowed().deserialize_into()? {
                ResultDef::Ok(t) => Ok(TimedResult::from_def(t).transform($transform)),
                ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
            }
        }
        pub fn $untimed_func_name(
            &self,
            src_policyset: &PolicySet,
            tgt_policyset: &PolicySet,
            schema: LeanSchema,
            request_env: &RequestEnv,
            raw_model: &str,
        ) -> Result<$ret_ty, FfiError> {
            Ok(self
                .$timed_func_name(src_policyset, tgt_policyset, schema, request_env, raw_model)?
                .take_result())
        }
    };
}

macro_rules! checkAsserts_func {
    // Pattern for function identifier
    (&timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:ident, $ret_ty:ty) => {
        checkAsserts_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Pattern for closure expression
    ($timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        checkAsserts_func!(@internal $timed_func_name, $untimed_func_name, $lean_func_name, $transform, $ret_ty);
    };
    // Internal implementation
    (@internal $timed_func_name:ident, $untimed_func_name:ident, $lean_func_name:ident, $transform:expr, $ret_ty:ty) => {
        pub fn $timed_func_name(
            &self,
            asserts: &[Term],
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<TimedResult<$ret_ty>, FfiError> {
            let response = unsafe { call_lean_ffi_takes_obj_and_protobuf(
                $lean_func_name,
                schema.0,
                &proto::CheckAssertsRequest::new(asserts, request_env),
            )};
            match response.as_borrowed().deserialize_into()? {
                ResultDef::Ok(t) => Ok(TimedResult::from_def(t).transform($transform)),
                ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
            }
        }
        pub fn $untimed_func_name(
            &self,
            asserts: &[Term],
            schema: LeanSchema,
            request_env: &RequestEnv,
        ) -> Result<$ret_ty, FfiError> {
            Ok(self.$timed_func_name(asserts, schema, request_env)?.take_result())
        }
    };
}

impl CedarLeanFfi {
    /// WARNING: we can only have one Lean thread
    pub fn new() -> Self {
        START.call_once(|| {
            unsafe {
                // following: https://lean-lang.org/lean4/doc/dev/ffi.html
                lean_initialize_runtime_module_locked();
                let builtin: u8 = 1;
                let res = initialize_Cedar_CedarFFI(builtin, lean_io_mk_world());
                if lean_io_result_is_ok(res) {
                    lean_dec_ref(res);
                } else {
                    lean_io_result_show_error(res);
                    lean_dec(res);
                    panic!("Failed to initialize Lean");
                }
                lean_io_mark_end_initialization();
                // If we don't explicitly set this, Lean does not abort after hitting a panic
                lean_set_exit_on_panic(true);
            };
        });
        unsafe { lean_initialize_thread() };
        Self {}
    }

    // Adds each of the run_(symcc-command) to call the corresponding lean function
    // returns true if the check definitely holds and false if it definitely doesn't
    // returns an error if the lean could not successfully run the solver or if the solver returned unknown
    checkPolicy_func!(
        run_check_never_errors_timed,
        run_check_never_errors,
        runCheckNeverErrors,
        |x| x,
        bool
    );

    checkPolicy_func!(
        run_check_never_errors_with_cex_timed,
        run_check_never_errors_with_cex,
        runCheckNeverErrorsWithCex,
        |x| x,
        Option<Env>
    );

    checkPolicy_func!(
        run_check_always_matches_timed,
        run_check_always_matches,
        runCheckAlwaysMatches,
        |x| x,
        bool
    );

    checkPolicy_func!(
        run_check_always_matches_with_cex_timed,
        run_check_always_matches_with_cex,
        runCheckAlwaysMatchesWithCex,
        |x| x,
        Option<Env>
    );

    checkPolicy_func!(
        run_check_never_matches_timed,
        run_check_never_matches,
        runCheckNeverMatches,
        |x| x,
        bool
    );

    checkPolicy_func!(
        run_check_never_matches_with_cex_timed,
        run_check_never_matches_with_cex,
        runCheckNeverMatchesWithCex,
        |x| x,
        Option<Env>
    );

    checkPolicySet_func!(
        run_check_always_allows_timed,
        run_check_always_allows,
        runCheckAlwaysAllows,
        |x| x,
        bool
    );

    checkPolicySet_func!(
        run_check_always_allows_with_cex_timed,
        run_check_always_allows_with_cex,
        runCheckAlwaysAllowsWithCex,
        |x| x,
        Option<Env>
    );

    checkPolicySet_func!(
        run_check_always_denies_timed,
        run_check_always_denies,
        runCheckAlwaysDenies,
        |x| x,
        bool
    );

    checkPolicySet_func!(
        run_check_always_denies_with_cex_timed,
        run_check_always_denies_with_cex,
        runCheckAlwaysDeniesWithCex,
        |x| x,
        Option<Env>
    );

    comparePolicySet_func!(
        run_check_equivalent_timed,
        run_check_equivalent,
        runCheckEquivalent,
        |x| x,
        bool
    );

    comparePolicySet_func!(
        run_check_equivalent_with_cex_timed,
        run_check_equivalent_with_cex,
        runCheckEquivalentWithCex,
        |x| x,
        Option<Env>
    );

    comparePolicySetGivenRawModel_func!(
        run_check_equivalent_with_cex_given_raw_model_timed,
        run_check_equivalent_with_cex_given_raw_model,
        runCheckEquivalentWithCexGivenRawModel,
        |x| x,
        Env
    );

    comparePolicySet_func!(
        run_check_implies_timed,
        run_check_implies,
        runCheckImplies,
        |x| x,
        bool
    );

    comparePolicySet_func!(
        run_check_implies_with_cex_timed,
        run_check_implies_with_cex,
        runCheckImpliesWithCex,
        |x| x,
        Option<Env>
    );

    comparePolicySetGivenRawModel_func!(
        run_check_implies_with_cex_given_raw_model_timed,
        run_check_implies_with_cex_given_raw_model,
        runCheckImpliesWithCexGivenRawModel,
        |x| x,
        Env
    );

    comparePolicySet_func!(
        run_check_disjoint_timed,
        run_check_disjoint,
        runCheckDisjoint,
        |x| x,
        bool
    );

    comparePolicySet_func!(
        run_check_disjoint_with_cex_timed,
        run_check_disjoint_with_cex,
        runCheckDisjointWithCex,
        |x| x,
        Option<Env>
    );

    comparePolicySetGivenRawModel_func!(
        run_check_disjoint_with_cex_given_raw_model_timed,
        run_check_disjoint_with_cex_given_raw_model,
        runCheckDisjointWithCexGivenRawModel,
        |x| x,
        Env
    );

    comparePolicies_func!(
        run_check_matches_equivalent_timed,
        run_check_matches_equivalent,
        runCheckMatchesEquivalent,
        |x| x,
        bool
    );

    comparePolicies_func!(
        run_check_matches_equivalent_with_cex_timed,
        run_check_matches_equivalent_with_cex,
        runCheckMatchesEquivalentWithCex,
        |x| x,
        Option<Env>
    );

    comparePolicies_func!(
        run_check_matches_implies_timed,
        run_check_matches_implies,
        runCheckMatchesImplies,
        |x| x,
        bool
    );

    comparePolicies_func!(
        run_check_matches_implies_with_cex_timed,
        run_check_matches_implies_with_cex,
        runCheckMatchesImpliesWithCex,
        |x| x,
        Option<Env>
    );

    comparePolicies_func!(
        run_check_matches_disjoint_timed,
        run_check_matches_disjoint,
        runCheckMatchesDisjoint,
        |x| x,
        bool
    );

    comparePolicies_func!(
        run_check_matches_disjoint_with_cex_timed,
        run_check_matches_disjoint_with_cex,
        runCheckMatchesDisjointWithCex,
        |x| x,
        Option<Env>
    );

    // Adds each of the print_(symcc-command) to call the corresponding lean function
    checkPolicy_func!(
        print_check_never_errors_timed,
        print_check_never_errors,
        printCheckNeverErrors,
        |x| x,
        ()
    );

    checkPolicySet_func!(
        print_check_always_allows_timed,
        print_check_always_allows,
        printCheckAlwaysAllows,
        |x| x,
        ()
    );

    checkPolicySet_func!(
        print_check_always_denies_timed,
        print_check_always_denies,
        printCheckAlwaysDenies,
        |x| x,
        ()
    );

    comparePolicySet_func!(
        print_check_equivalent_timed,
        print_check_equivalent,
        printCheckEquivalent,
        |x| x,
        ()
    );

    comparePolicySet_func!(
        print_check_implies_timed,
        print_check_implies,
        printCheckImplies,
        |x| x,
        ()
    );

    comparePolicySet_func!(
        print_check_disjoint_timed,
        print_check_disjoint,
        printCheckDisjoint,
        |x| x,
        ()
    );

    checkAsserts_func!(
        run_check_asserts_timed,
        run_check_asserts,
        runCheckAsserts,
        |x| x,
        bool
    );

    checkAsserts_func!(
        print_check_asserts_timed,
        print_check_asserts,
        printCheckAsserts,
        |x| x,
        ()
    );

    checkAsserts_func!(
        smtlib_of_check_asserts_timed,
        smtlib_of_check_asserts,
        smtLibOfCheckAsserts,
        |x| x,
        String
    );

    checkPolicy_func!(
        asserts_of_check_never_errors_timed,
        asserts_of_check_never_errors,
        assertsOfCheckNeverErrors,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    checkPolicy_func!(
        asserts_of_check_always_matches_timed,
        asserts_of_check_always_matches,
        assertsOfCheckAlwaysMatches,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    checkPolicy_func!(
        asserts_of_check_never_matches_timed,
        asserts_of_check_never_matches,
        assertsOfCheckNeverMatches,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    checkPolicySet_func!(
        asserts_of_check_always_allows_timed,
        asserts_of_check_always_allows,
        assertsOfCheckAlwaysAllows,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    checkPolicySet_func!(
        asserts_of_check_always_denies_timed,
        asserts_of_check_always_denies,
        assertsOfCheckAlwaysDenies,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    comparePolicySet_func!(
        asserts_of_check_equivalent_timed,
        asserts_of_check_equivalent,
        assertsOfCheckEquivalent,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    comparePolicySet_func!(
        asserts_of_check_implies_timed,
        asserts_of_check_implies,
        assertsOfCheckImplies,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    comparePolicySet_func!(
        asserts_of_check_disjoint_timed,
        asserts_of_check_disjoint,
        assertsOfCheckDisjoint,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    comparePolicies_func!(
        asserts_of_check_matches_equivalent_timed,
        asserts_of_check_matches_equivalent,
        assertsOfCheckMatchesEquivalent,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    comparePolicies_func!(
        asserts_of_check_matches_implies_timed,
        asserts_of_check_matches_implies,
        assertsOfCheckMatchesImplies,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    comparePolicies_func!(
        asserts_of_check_matches_disjoint_timed,
        asserts_of_check_matches_disjoint,
        assertsOfCheckMatchesDisjoint,
        ResultDef::to_terms_result,
        Result<Vec<cedar_policy_symcc::term::Term>, String>
    );

    // Adds each of the smtlib_of_(symcc-command) to call the corresponding lean function
    checkPolicy_func!(
        smtlib_of_check_never_errors_timed,
        smtlib_of_check_never_errors,
        smtLibOfCheckNeverErrors,
        |x| x,
        String
    );

    checkPolicySet_func!(
        smtlib_of_check_always_allows_timed,
        smtlib_of_check_always_allows,
        smtLibOfCheckAlwaysAllows,
        |x| x,
        String
    );

    checkPolicySet_func!(
        smtlib_of_check_always_denies_timed,
        smtlib_of_check_always_denies,
        smtLibOfCheckAlwaysDenies,
        |x| x,
        String
    );

    comparePolicySet_func!(
        smtlib_of_check_equivalent_timed,
        smtlib_of_check_equivalent,
        smtLibOfCheckEquivalent,
        |x| x,
        String
    );

    comparePolicySet_func!(
        smtlib_of_check_implies_timed,
        smtlib_of_check_implies,
        smtLibOfCheckImplies,
        |x| x,
        String
    );

    comparePolicySet_func!(
        smtlib_of_check_disjoint_timed,
        smtlib_of_check_disjoint,
        smtLibOfCheckDisjoint,
        |x| x,
        String
    );

    /// Calls the lean backend to determine if the `Request` is allowed
    /// by the `PolicySet` given the provided set of `Entities`
    pub fn is_authorized_timed(
        &self,
        policyset: &PolicySet,
        entities: &Entities,
        request: &Request,
    ) -> Result<TimedResult<AuthorizationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                isAuthorized,
                &proto::AuthorizationRequest::new(policyset, entities, request),
            )
        };
        match response
            .as_borrowed()
            .deserialize_into::<ResultDef<TimedDef<AuthorizationResponseInner>>>()?
        {
            ResultDef::Ok(resp) => {
                let tdef = TimedDef {
                    data: AuthorizationResponse::from_inner(resp.data)?,
                    duration: resp.duration,
                };
                Ok(TimedResult::from_def(tdef))
            }
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn is_authorized(
        &self,
        policyset: &PolicySet,
        entities: &Entities,
        request: &Request,
    ) -> Result<AuthorizationResponse, FfiError> {
        Ok(self
            .is_authorized_timed(policyset, entities, request)?
            .take_result())
    }

    /// Calls the lean backend to print the evaluation of the input Cedar `Expression`
    pub fn print_evaluation_timed(
        &self,
        input_expr: &Expression,
        entities: &Entities,
        request: &Request,
    ) -> Result<TimedResult<()>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                printEvaluation,
                &proto::EvaluationRequestChecked::new(input_expr, entities, request),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(t) => Ok(TimedResult::from_def(t)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn print_evaluation(
        &self,
        input_expr: &Expression,
        entities: &Entities,
        request: &Request,
    ) -> Result<(), FfiError> {
        self.print_evaluation_timed(input_expr, entities, request)?;
        Ok(())
    }

    /// Calls the lean backend and returns `true` if the input Cedar `Expression`
    /// evaluates to the output cedar `Expression`
    pub fn check_evaluate_timed(
        &self,
        input_expr: &Expression,
        entities: &Entities,
        request: &Request,
        output_expr: Option<&Expression>,
    ) -> Result<TimedResult<bool>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                checkEvaluate,
                &proto::EvaluationRequestChecked::new_checked(
                    input_expr,
                    entities,
                    request,
                    output_expr,
                ),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(are_eq) => Ok(TimedResult::from_def(are_eq)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn check_evaluate(
        &self,
        input_expr: &Expression,
        entities: &Entities,
        request: &Request,
        output_expr: Option<&Expression>,
    ) -> Result<bool, FfiError> {
        Ok(self
            .check_evaluate_timed(input_expr, entities, request, output_expr)?
            .take_result())
    }

    /// Calls the lean backend to validate the `PolicySet` against the provided `Schema`
    pub fn validate_timed(
        &self,
        policyset: &PolicySet,
        schema: &Schema,
        mode: &ValidationMode,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                validate,
                &proto::ValidationRequest::new(policyset, schema, mode),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn validate(
        &self,
        policyset: &PolicySet,
        schema: &Schema,
        mode: &ValidationMode,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self.validate_timed(policyset, schema, mode)?.take_result())
    }

    /// Calls the lean backend to validate the `PolicySet` against the provided `Schema` at level `level`
    pub fn level_validate_timed(
        &self,
        policyset: &PolicySet,
        schema: &Schema,
        level: i32,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                levelValidate,
                &proto::LevelValidationRequest::new(policyset, schema, level),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn level_validate(
        &self,
        policyset: &PolicySet,
        schema: &Schema,
        level: i32,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self
            .level_validate_timed(policyset, schema, level)?
            .take_result())
    }

    /// Calls the lean backend to validate the `Entities` against the provided `Schema`
    pub fn validate_entities_timed(
        &self,
        schema: &Schema,
        entities: &Entities,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                validateEntities,
                &proto::EntityValidationRequest::new(schema, entities),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn validate_entities(
        &self,
        schema: &Schema,
        entities: &Entities,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self
            .validate_entities_timed(schema, entities)?
            .take_result())
    }

    /// Calls the lean backend to parse `json` as a JSON request (without a schema). The
    /// result is `Ok(())` if Lean accepts the document, and `Error("<category>: <message>")`
    /// otherwise. Categories are `json`, `shape`, `name`, `unsupported`, and `extension`.
    pub fn parse_request_json_timed(
        &self,
        json: &str,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_function(
                parseRequestJson,
                OwnedLeanObject::new_array_from_buf(json.as_bytes()),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_request_json(&self, json: &str) -> Result<ValidationResponse, FfiError> {
        Ok(self.parse_request_json_timed(json)?.take_result())
    }

    /// Calls the lean backend to parse `json` as a JSON request (without a schema) and to
    /// compare the result with `request`, which Rust read from the same document. The result is
    /// `Ok(())` if Lean accepts the document and reads the same request, `Error("<category>:
    /// <message>")` if Lean rejects it, and `Error("mismatch: ...")` if Lean reads a different
    /// request.
    pub fn parse_request_json_eq_timed(
        &self,
        json: &str,
        request: &Request,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_obj_and_protobuf(
                parseRequestJsonEq,
                OwnedLeanObject::new_array_from_buf(json.as_bytes()),
                &cedar_policy::proto::models::Request::from(request),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_request_json_eq(
        &self,
        json: &str,
        request: &Request,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self
            .parse_request_json_eq_timed(json, request)?
            .take_result())
    }

    /// Calls the lean backend to parse `json` as a JSON array of entities (without
    /// a schema). The result is `Ok(())` if Lean accepts the document, and
    /// `Error("<category>: <message>")` otherwise. Categories are `json`, `shape`,
    /// `name`, `unsupported`, `extension`, and `duplicate`.
    pub fn parse_entities_json_timed(
        &self,
        json: &str,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_function(
                parseEntitiesJson,
                OwnedLeanObject::new_array_from_buf(json.as_bytes()),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_entities_json(&self, json: &str) -> Result<ValidationResponse, FfiError> {
        Ok(self.parse_entities_json_timed(json)?.take_result())
    }

    /// Calls the lean backend to parse `json` as in `parse_entities_json` and to compare the
    /// closed entities that Lean reads with `entities`, which Rust read from the same document.
    /// The result is `Ok(())` if Lean accepts the document and reads the same entities,
    /// `Error("<category>: <message>")` if Lean rejects it, and `Error("mismatch: ...")` if Lean
    /// reads different entities.
    pub fn parse_entities_json_eq_timed(
        &self,
        json: &str,
        entities: &Entities,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_obj_and_protobuf(
                parseEntitiesJsonEq,
                OwnedLeanObject::new_array_from_buf(json.as_bytes()),
                &cedar_policy::proto::models::Entities::from(entities),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_entities_json_eq(
        &self,
        json: &str,
        entities: &Entities,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self
            .parse_entities_json_eq_timed(json, entities)?
            .take_result())
    }

    /// Calls the lean backend to read `src` in the Cedar text entity format (without a
    /// schema). The result is `Ok(())` if Lean accepts the document, and `Error("<category>")`
    /// otherwise, where the categories are those of `TextError.category`.
    pub fn parse_entities_cedar_timed(
        &self,
        src: &str,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_function(
                parseEntitiesCedar,
                OwnedLeanObject::new_array_from_buf(src.as_bytes()),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_entities_cedar(&self, src: &str) -> Result<ValidationResponse, FfiError> {
        Ok(self.parse_entities_cedar_timed(src)?.take_result())
    }

    /// Calls the lean backend to read `src` as in `parse_entities_cedar` and to compare the
    /// closed entities that Lean reads with `entities`, which Rust read from the same document.
    /// The result is `Ok(())` if Lean accepts the document and reads the same entities,
    /// `Error("<category>")` if Lean rejects it, and `Error("mismatch: ...")` if Lean reads
    /// different entities.
    pub fn parse_entities_cedar_eq_timed(
        &self,
        src: &str,
        entities: &Entities,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_obj_and_protobuf(
                parseEntitiesCedarEq,
                OwnedLeanObject::new_array_from_buf(src.as_bytes()),
                &cedar_policy::proto::models::Entities::from(entities),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_entities_cedar_eq(
        &self,
        src: &str,
        entities: &Entities,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self.parse_entities_cedar_eq_timed(src, entities)?.take_result())
    }

    /// Calls the lean backend to read `src` in the Cedar schema text format. The result is
    /// `Ok(())` if Lean accepts the text as a complete schema, and `Error("<category>")`
    /// otherwise, where the categories are those of `SchemaError.category`.
    pub fn parse_schema_cedar_timed(
        &self,
        src: &str,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_function(
                parseSchemaCedar,
                OwnedLeanObject::new_array_from_buf(src.as_bytes()),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_schema_cedar(&self, src: &str) -> Result<ValidationResponse, FfiError> {
        Ok(self.parse_schema_cedar_timed(src)?.take_result())
    }

    /// Calls the lean backend to read `src` as in `parse_schema_cedar` and to compare the schema
    /// that Lean reads with `schema`, which Rust read from the same text. The result is `Ok(())`
    /// if Lean accepts the text and reads the same schema, `Error("<category>")` if Lean rejects
    /// it, and `Error("mismatch: ...")` if Lean reads a different schema.
    pub fn parse_schema_cedar_eq_timed(
        &self,
        src: &str,
        schema: &Schema,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_obj_and_protobuf(
                parseSchemaCedarEq,
                OwnedLeanObject::new_array_from_buf(src.as_bytes()),
                &cedar_policy::proto::models::Schema::from(schema),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn parse_schema_cedar_eq(
        &self,
        src: &str,
        schema: &Schema,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self.parse_schema_cedar_eq_timed(src, schema)?.take_result())
    }

    /// Calls the lean backend to run `Cedar.Api.JsonInterface.isAuthorized` on `json`, the
    /// document of the JSON interface. Returns the response of the authorizer, or
    /// `FfiError::LeanBackendError("<category>: <message>")` where the category is `malformed`,
    /// `failure` or `unsupported`.
    pub fn is_authorized_json_timed(
        &self,
        json: &str,
    ) -> Result<TimedResult<AuthorizationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_function(
                isAuthorizedJson,
                OwnedLeanObject::new_array_from_buf(json.as_bytes()),
            )
        };
        match response
            .as_borrowed()
            .deserialize_into::<ResultDef<TimedDef<AuthorizationResponseInner>>>()?
        {
            ResultDef::Ok(resp) => {
                let tdef = TimedDef {
                    data: AuthorizationResponse::from_inner(resp.data)?,
                    duration: resp.duration,
                };
                Ok(TimedResult::from_def(tdef))
            }
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn is_authorized_json(&self, json: &str) -> Result<AuthorizationResponse, FfiError> {
        Ok(self.is_authorized_json_timed(json)?.take_result())
    }

    /// Calls the lean backend to validate the `Request` against the provided `Schema`
    pub fn validate_request_timed(
        &self,
        schema: &Schema,
        request: &Request,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                validateRequest,
                &proto::RequestValidationRequest::new(schema, request),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn validate_request(
        &self,
        schema: &Schema,
        request: &Request,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self.validate_request_timed(schema, request)?.take_result())
    }

    /// Validate entities against a possibly incomplete schema in Lean.
    pub fn validate_entities_partial_schema_timed(
        &self,
        schema: &Schema,
        entities: &Entities,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                validateEntitiesPartialSchema,
                &proto::EntityValidationRequest::new(schema, entities),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn validate_entities_partial_schema(
        &self,
        schema: &Schema,
        entities: &Entities,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self
            .validate_entities_partial_schema_timed(schema, entities)?
            .take_result())
    }

    /// Validate a request against a possibly incomplete schema in Lean.
    pub fn validate_request_partial_schema_timed(
        &self,
        schema: &Schema,
        request: &Request,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                validateRequestPartialSchema,
                &proto::RequestValidationRequest::new(schema, request),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn validate_request_partial_schema(
        &self,
        schema: &Schema,
        request: &Request,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self
            .validate_request_partial_schema_timed(schema, request)?
            .take_result())
    }

    /// Compare Lean's partial-schema link with `linked` (`None` means rejected).
    pub fn link_partial_schemas_timed(
        &self,
        first: &Schema,
        second: &Schema,
        linked: Option<&Schema>,
    ) -> Result<TimedResult<ValidationResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                linkPartialSchemas,
                &proto::PartialSchemaLinkRequest::new(first, second, linked),
            )
        };
        match response.as_borrowed().deserialize_into()? {
            ResultDef::Ok(res) => Ok(TimedResult::from_def(res)),
            ResultDef::Error(s) => Err(FfiError::LeanBackendError(s)),
        }
    }
    pub fn link_partial_schemas(
        &self,
        first: &Schema,
        second: &Schema,
        linked: Option<&Schema>,
    ) -> Result<ValidationResponse, FfiError> {
        Ok(self
            .link_partial_schemas_timed(first, second, linked)?
            .take_result())
    }

    /// Calls the lean backend to perform batched authorization
    pub fn batched_authorization_timed(
        &self,
        policyset: &PolicySet,
        schema: &Schema,
        request: &Request,
        entities: &Entities,
        iteration: u32,
    ) -> Result<TimedResult<TpeResponse>, FfiError> {
        let response = unsafe {
            call_lean_ffi_takes_protobuf(
                batchedAuthorizationFFI,
                &proto::BatchedAuthorizationRequest::new(
                    policyset, schema, request, entities, iteration,
                ),
            )
        };
        response
            .as_borrowed()
            .deserialize_into::<ResultDef<TimedDef<ResultDef<TpeResponseInner>>>>()?
            .to_result()
            .map_err(FfiError::LeanBackendError)?
            .to_timed_result()
            .transform_m(ResultDef::to_result)
            .map_err(FfiError::LeanBackendError)?
            .transform_m(TpeResponse::from_inner)
    }

    pub fn batched_authorization(
        &self,
        policy: &PolicySet,
        schema: &Schema,
        request: &Request,
        entities: &Entities,
        iteration: u32,
    ) -> Result<TpeResponse, FfiError> {
        Ok(self
            .batched_authorization_timed(policy, schema, request, entities, iteration)?
            .take_result())
    }

    pub fn load_lean_schema_object(&self, schema: &Schema) -> Result<LeanSchema, FfiError> {
        let lean_schema_object = unsafe {
            call_lean_ffi_takes_protobuf(
                loadProtobufSchema,
                &cedar_policy::proto::models::Schema::from(schema),
            )
        };
        match lean_schema_object.as_borrowed().as_result()? {
            Ok(lean_ok_obj) => Ok(LeanSchema(lean_ok_obj.to_owned())),
            Err(lean_err_obj) => Err(FfiError::LeanBackendError(
                lean_err_obj.as_rust_str()?.to_string(),
            )),
        }
    }
}

/// uninitialize lean thread when done
impl Drop for CedarLeanFfi {
    fn drop(&mut self) {
        unsafe { lean_finalize_thread() }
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
    #[link(name = "LeanParserGenerator_LeanParserGeneratorRuntime", kind = "static")]
    #[link(name = "batteries_Batteries", kind = "static")]
    #[link(name = "Cedar_CedarFFI", kind = "static")]
    unsafe extern "C" {}

    use cedar_policy::{
        Context, Entities, Entity, EntityTypeName, EntityUid, Expression, Policy, PolicyId,
        PolicySet, Request, RequestEnv, Schema, ValidationMode,
    };
    use cool_asserts::assert_matches;

    use std::collections::HashSet;
    use std::marker::PhantomData;
    use std::str::FromStr;

    use crate::{
        CedarLeanFfi, TimedResult, ValidationResponse,
        lean_ffi::{ffiTestExceptErr, ffiTestExceptOk, ffiTestString},
        lean_object::LeanObject,
    };

    impl CedarLeanFfi {
        fn ffi_test_string(&self) -> LeanObject<'static> {
            unsafe { LeanObject(ffiTestString, PhantomData) }
        }

        fn ffi_test_except_ok(&self) -> LeanObject<'static> {
            unsafe { LeanObject(ffiTestExceptOk, PhantomData) }
        }

        fn ffi_test_except_err(&self) -> LeanObject<'static> {
            unsafe { LeanObject(ffiTestExceptErr, PhantomData) }
        }
    }

    #[test]
    fn read_test_string() {
        let ffi = CedarLeanFfi::new();
        let rust_str = ffi.ffi_test_string().as_rust_str().unwrap();
        assert_eq!(rust_str, "ffiTestString");
    }

    #[test]
    fn read_test_except_ok() {
        let ffi = CedarLeanFfi::new();
        let ok_str = ffi
            .ffi_test_except_ok()
            .as_ctor()
            .unwrap()
            .as_result()
            .unwrap()
            .unwrap()
            .as_rust_str()
            .unwrap();
        assert_eq!(ok_str, "ok");
    }

    #[test]
    fn read_test_except_err() {
        let ffi = CedarLeanFfi::new();
        let err_str = ffi
            .ffi_test_except_err()
            .as_ctor()
            .unwrap()
            .as_result()
            .unwrap()
            .unwrap_err()
            .as_rust_str()
            .unwrap();
        assert_eq!(err_str, "error");
    }

    fn example_schema() -> Schema {
        Schema::from_cedarschema_str(
            r#"
            entity Account;
            entity Identity {
                account: Account
            };
            entity Thing in Account {
                owner: Identity,
                description: String,
                private: Bool
            };
            action view appliesTo {
            principal: [Identity],
            resource: [Thing],
            context: {
                n1: String
            }
            };
            "#,
        )
        .expect("Example schema failed to parse")
        .0
    }

    #[test]
    fn load_schema() {
        let ffi = CedarLeanFfi::new();
        let schema = example_schema();
        let t = ffi.load_lean_schema_object(&schema);
        t.unwrap();
    }

    fn request(principal: &str, action: &str, resource: &str) -> Request {
        let principal = EntityUid::from_str(principal).expect("Failed to parse principal");
        let action = EntityUid::from_str(action).expect("Failed to parse action");
        let resource = EntityUid::from_str(resource).expect("Failed to parse resource");
        let ctx = Context::from_pairs([(
            "n1".to_string(),
            cedar_policy::RestrictedExpression::new_string("Some value".to_string()),
        )])
        .expect("Failed to construct context");
        Request::new(principal, action, resource, ctx, None).expect("Failed to construct request")
    }

    fn request_env(principal_type: &str, action: &str, resource_type: &str) -> RequestEnv {
        let principal_type =
            EntityTypeName::from_str(principal_type).expect("Failed to parse principal type");
        let action = EntityUid::from_str(action).expect("Failed to parse action");
        let resource_type =
            EntityTypeName::from_str(resource_type).expect("Failed to parse resource type");
        RequestEnv::new(principal_type, action, resource_type)
    }

    #[test]
    fn test_check_never_errors() {
        let trivial_policy = Policy::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy");
        let ffi = CedarLeanFfi::new();
        let schema = ffi.load_lean_schema_object(&example_schema()).unwrap();
        let req_env = request_env("Identity", "Action::\"view\"", "Thing");

        let res = ffi
            .run_check_never_errors(&trivial_policy, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for run_check_never_errors");
        assert!(
            res,
            "run_check_never_errors returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_never_errors(&trivial_policy, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for smtlib_of_check_never_errors");

        ffi.asserts_of_check_never_errors(&trivial_policy, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for asserts_of_check_never_errors")
            .expect(
                "Lean SymCC unexpectedly failed to encode term for asserts_of_check_never_errors",
            );
    }

    #[test]
    fn test_check_always_allows() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let always_denies_pset = PolicySet::from_str("forbid(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let ffi = CedarLeanFfi::new();
        let schema = ffi.load_lean_schema_object(&example_schema()).unwrap();
        let req_env = request_env("Identity", "Action::\"view\"", "Thing");

        let res = ffi
            .run_check_always_allows(&always_allows_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for run_check_always_allows");
        assert!(
            res,
            "run_check_always_allows returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_always_allows(&always_allows_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for smtlib_of_check_always_allows");

        ffi.asserts_of_check_always_allows(&always_allows_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for asserts_of_check_always_allows")
            .expect(
                "Lean SymCC unexpectedly failed to encode term for asserts_of_check_always_allows",
            );

        let res = ffi
            .run_check_always_allows(&always_denies_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for run_check_always_allows");
        assert!(
            !res,
            "run_check_always_allows returned wrong result. Expected: false"
        );

        ffi.smtlib_of_check_always_allows(&always_denies_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for smtlib_of_check_always_allows");

        ffi.asserts_of_check_always_allows(&always_denies_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for asserts_of_check_always_allows")
            .expect(
                "Lean SymCC unexpectedly failed to encode term for asserts_of_check_always_allows",
            );
    }

    #[test]
    fn test_check_always_denies() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let always_denies_pset = PolicySet::from_str("forbid(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let ffi = CedarLeanFfi::new();
        let schema = ffi.load_lean_schema_object(&example_schema()).unwrap();
        let req_env = request_env("Identity", "Action::\"view\"", "Thing");

        let res = ffi
            .run_check_always_denies(&always_allows_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for run_check_always_denies");
        assert!(
            !res,
            "run_check_always_denies returned wrong result. Expected: false"
        );

        ffi.smtlib_of_check_always_denies(&always_allows_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for smtlib_of_check_always_denies");

        ffi.asserts_of_check_always_denies(&always_allows_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for asserts_of_check_always_denies")
            .expect(
                "Lean SymCC unexpectedly failed to encode term for asserts_of_check_always_denies",
            );

        let res = ffi
            .run_check_always_denies(&always_denies_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for run_check_always_denies");
        assert!(
            res,
            "run_check_always_denies returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_always_denies(&always_denies_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for smtlib_of_check_always_denies");

        ffi.asserts_of_check_always_denies(&always_denies_pset, schema.clone(), &req_env)
            .expect("Lean call unexpectedly failed for asserts_of_check_always_denies")
            .expect(
                "Lean SymCC unexpectedly failed to encode term for asserts_of_check_always_denies",
            );
    }

    #[test]
    fn test_check_equivalent() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let always_denies_pset = PolicySet::from_str("forbid(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let ffi = CedarLeanFfi::new();
        let schema = ffi.load_lean_schema_object(&example_schema()).unwrap();
        let req_env = request_env("Identity", "Action::\"view\"", "Thing");

        let res = ffi
            .run_check_equivalent(
                &always_allows_pset,
                &always_allows_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_equivalent");
        assert!(
            res,
            "run_check_equivalent returned wrong result. Expected: true"
        );

        ffi.asserts_of_check_equivalent(
            &always_allows_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_equivalent")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_equivalent");

        ffi.smtlib_of_check_equivalent(
            &always_allows_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_equivalent");

        let res = ffi
            .run_check_equivalent(
                &always_denies_pset,
                &always_denies_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_equivalent");
        assert!(
            res,
            "run_check_equivalent returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_equivalent(
            &always_denies_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_equivalent");

        ffi.asserts_of_check_equivalent(
            &always_denies_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_equivalent")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_equivalent");

        let res = ffi
            .run_check_equivalent(
                &always_allows_pset,
                &always_denies_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_equivalent");
        assert!(
            !res,
            "run_check_equivalent returned wrong result. Expected: false"
        );

        ffi.smtlib_of_check_equivalent(
            &always_allows_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_equivalent");

        ffi.asserts_of_check_equivalent(
            &always_allows_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_equivalent")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_equivalent");
    }

    #[test]
    fn test_check_implies() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let always_denies_pset = PolicySet::from_str("forbid(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let ffi = CedarLeanFfi::new();
        let schema = ffi.load_lean_schema_object(&example_schema()).unwrap();
        let req_env = request_env("Identity", "Action::\"view\"", "Thing");

        let res = ffi
            .run_check_implies(
                &always_allows_pset,
                &always_allows_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_implies");
        assert!(
            res,
            "run_check_implies returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_implies(
            &always_allows_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_implies");

        ffi.asserts_of_check_implies(
            &always_allows_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_implies")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_implies");

        let res = ffi
            .run_check_implies(
                &always_denies_pset,
                &always_denies_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_implies");
        assert!(
            res,
            "run_check_implies returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_implies(
            &always_denies_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_implies");

        ffi.asserts_of_check_implies(
            &always_denies_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_implies")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_implies");

        let res = ffi
            .run_check_implies(
                &always_allows_pset,
                &always_denies_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_implies");
        assert!(
            !res,
            "run_check_implies returned wrong result. Expected: false"
        );

        ffi.smtlib_of_check_implies(
            &always_allows_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_implies");

        ffi.asserts_of_check_implies(
            &always_allows_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_implies")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_implies");

        let res = ffi
            .run_check_implies(
                &always_denies_pset,
                &always_allows_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_implies");
        assert!(
            res,
            "run_check_implies returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_implies(
            &always_denies_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_implies");

        ffi.asserts_of_check_implies(&always_denies_pset, &always_allows_pset, schema, &req_env)
            .expect("Lean call unexpectedly failed for asserts_of_check_implies")
            .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_implies");
    }

    #[test]
    fn test_check_disjoint() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let always_denies_pset = PolicySet::from_str("forbid(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let ffi = CedarLeanFfi::new();
        let schema = ffi.load_lean_schema_object(&example_schema()).unwrap();
        let req_env = request_env("Identity", "Action::\"view\"", "Thing");

        let res = ffi
            .run_check_disjoint(
                &always_allows_pset,
                &always_allows_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_disjoint");
        assert!(
            !res,
            "run_check_disjoint returned wrong result. Expected: false"
        );

        ffi.smtlib_of_check_disjoint(
            &always_allows_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_disjoint");

        ffi.asserts_of_check_disjoint(
            &always_allows_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_disjoint")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_disjoint");

        let res = ffi
            .run_check_disjoint(
                &always_denies_pset,
                &always_denies_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_disjoint");
        assert!(
            res,
            "run_check_disjoint returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_disjoint(
            &always_denies_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_disjoint");

        ffi.asserts_of_check_disjoint(
            &always_denies_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_disjoint")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_disjoint");

        let res = ffi
            .run_check_disjoint(
                &always_allows_pset,
                &always_denies_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_disjoint");
        assert!(
            res,
            "run_check_disjoint returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_disjoint(
            &always_allows_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_disjoint");

        ffi.asserts_of_check_disjoint(
            &always_allows_pset,
            &always_denies_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_disjoint")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_disjoint");

        let res = ffi
            .run_check_disjoint(
                &always_denies_pset,
                &always_allows_pset,
                schema.clone(),
                &req_env,
            )
            .expect("Lean call unexpectedly failed for run_check_disjoint");
        assert!(
            res,
            "run_check_disjoint returned wrong result. Expected: true"
        );

        ffi.smtlib_of_check_disjoint(
            &always_denies_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for smtlib_of_check_disjoint");

        ffi.asserts_of_check_disjoint(
            &always_denies_pset,
            &always_allows_pset,
            schema.clone(),
            &req_env,
        )
        .expect("Lean call unexpectedly failed for asserts_of_check_disjoint")
        .expect("Lean SymCC unexpectedly failed to encode term for asserts_of_check_disjoint");
    }

    #[test]
    fn test_is_authorized() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let always_denies_pset = PolicySet::from_str("forbid(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let req = request(
            "Identity::\"Alice\"",
            "Action::\"view\"",
            "Thing::\"Thing1\"",
        );
        let principal = Entity::with_uid(req.principal().unwrap().clone());
        let action = Entity::with_uid(req.action().unwrap().clone());
        let resource = Entity::with_uid(req.resource().unwrap().clone());
        let entities = Entities::from_entities(vec![principal, action, resource], None)
            .expect("Failed to construct entities");

        let ffi = CedarLeanFfi::new();

        let res = ffi
            .is_authorized(&always_allows_pset, &entities, &req)
            .expect("Lean call unexpectedly failed for is_authorized");

        assert_eq!(res.decision(), cedar_policy::Decision::Allow);
        let deciding_policies = HashSet::from_iter(vec![PolicyId::from_str("policy0").unwrap()]);
        assert_eq!(*res.determining_policies(), deciding_policies);
        assert!(
            res.erroring_policies().is_empty(),
            "Always allows policyset should have no erroring policies"
        );

        let res = ffi
            .is_authorized(&always_denies_pset, &entities, &req)
            .expect("Lean call unexpectedly failed for is_authorized");
        assert_eq!(res.decision(), cedar_policy::Decision::Deny);
        assert_eq!(*res.determining_policies(), deciding_policies);
        assert!(
            res.erroring_policies().is_empty(),
            "Always denies policyset should have no erroring policies"
        );
    }

    #[test]
    fn test_print_evaluate() {
        let input_expr = Expression::from_str("1 + 2").expect("Failed to parse expression");
        let err_expr = Expression::from_str("1 + true").expect("Failed to parse expression");
        let entities = Entities::empty();
        let req = request(
            "Identity::\"Alice\"",
            "Action::\"view\"",
            "Thing::\"Thing1\"",
        );

        let ffi = CedarLeanFfi::new();

        ffi.print_evaluation(&input_expr, &entities, &req)
            .expect("Lean call unexpectedly failed for check_evaluate");

        // Erroring expressions should print the evaluation error, not result in an FFI error.
        ffi.print_evaluation(&err_expr, &entities, &req)
            .expect("Lean call unexpectedly failed for check_evaluate");
    }

    #[test]
    fn test_check_evaluate() {
        let input_expr = Expression::from_str("1 + 2").expect("Failed to parse expression");
        let eval_expr = Expression::from_str("3").expect("Failed to parse expression");
        let wrong_expr = Expression::from_str("2").expect("Failed to parse expression");
        let entities = Entities::empty();
        let req = request(
            "Identity::\"Alice\"",
            "Action::\"view\"",
            "Thing::\"Thing1\"",
        );

        let ffi = CedarLeanFfi::new();

        let res = ffi
            .check_evaluate(&input_expr, &entities, &req, Some(&eval_expr))
            .expect("Lean call unexpectedly failed for check_evaluate");
        assert!(res, "check_evaluate returned wrong result: Expected true");

        let res = ffi
            .check_evaluate(&input_expr, &entities, &req, Some(&wrong_expr))
            .expect("Lean call unexpectedly failed for check_evaluate");
        assert!(!res, "check_evaluate returned wrong result: Expected false");
    }

    #[test]
    fn test_validate() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let schema = example_schema();
        let mode = ValidationMode::Strict;

        let ffi = CedarLeanFfi::new();

        let res = ffi
            .validate(&always_allows_pset, &schema, &mode)
            .expect("Lean call unexpectedly failed for validate");
        assert_eq!(res, ValidationResponse::Ok(()));
    }

    #[test]
    fn test_level_validate() {
        let always_allows_pset = PolicySet::from_str("permit(principal, action, resource);")
            .expect("Failed to parse trivial policy set");
        let schema = example_schema();

        let ffi = CedarLeanFfi::new();

        let res = ffi
            .level_validate(&always_allows_pset, &schema, 0)
            .expect("Lean call unexpectedly failed for level_validate");
        assert_eq!(res, ValidationResponse::Ok(()));
    }

    /// `T0 = {a: Long}` and `Ti = {a: T(i-1), b: T(i-1)}`.
    fn shared_schema(n: usize) -> Schema {
        let mut src = "type T0 = { a: Long };\n".to_string();
        for i in 1..=n {
            src += &format!("type T{i} = {{ a: T{p}, b: T{p} }};\n", p = i - 1);
        }
        src += &format!(
            "entity E {{ x: T{n} }};\n\
             action act appliesTo {{ principal: E, resource: E, context: {{ c: T{n} }} }};\n"
        );
        Schema::from_cedarschema_str(&src)
            .expect("failed to parse schema")
            .0
    }

    /// A value of type `Ti` with `leaf` at every `T0.a`.
    fn shared_value(i: usize, leaf: &serde_json::Value) -> serde_json::Value {
        if i == 0 {
            serde_json::json!({ "a": leaf })
        } else {
            let v = shared_value(i - 1, leaf);
            serde_json::json!({ "a": v, "b": v })
        }
    }

    #[test]
    fn test_encoding_of_shared_schema() {
        let schema = shared_schema(8);
        let encoded = cedar_policy::proto::models::Schema::from(schema.as_ref());
        assert_eq!(encoded.type_defs.len(), 9);
    }

    #[test]
    fn test_validate_shared_schema() {
        let schema = shared_schema(8);
        let ffi = CedarLeanFfi::new();
        let mode = ValidationMode::Strict;

        // `principal.x.b.a` and `context.c.a.b` are both `T6`.
        let ok = PolicySet::from_str(
            "permit(principal, action, resource) when { principal.x.b.a == context.c.a.b };",
        )
        .expect("failed to parse policy");
        assert_eq!(
            ffi.validate(&ok, &schema, &mode)
                .expect("Lean call unexpectedly failed for validate"),
            ValidationResponse::Ok(())
        );

        // `T7` and `T6` have no least upper bound in strict mode.
        let bad = PolicySet::from_str(
            "permit(principal, action, resource) when { principal.x.b == context.c.a.b };",
        )
        .expect("failed to parse policy");
        assert_matches!(
            ffi.validate(&bad, &schema, &mode)
                .expect("Lean call unexpectedly failed for validate"),
            ValidationResponse::Error(_)
        );
        assert!(
            !cedar_policy::Validator::new(schema.clone())
                .validate(&bad, mode)
                .validation_passed()
        );
    }

    #[test]
    fn test_validate_entities_shared_schema() {
        let schema = shared_schema(3);
        let ffi = CedarLeanFfi::new();
        let entities = |leaf: serde_json::Value| {
            serde_json::json!([
                { "uid": { "type": "E", "id": "e" }, "attrs": { "x": shared_value(3, &leaf) }, "parents": [] },
                { "uid": { "type": "Action", "id": "act" }, "attrs": {}, "parents": [] }
            ])
        };

        let good = entities(serde_json::json!(1));
        assert!(Entities::from_json_value(good.clone(), Some(&schema)).is_ok());
        let good = Entities::from_json_value(good, None).expect("failed to parse entities");
        assert_eq!(
            ffi.validate_entities(&schema, &good)
                .expect("Lean call unexpectedly failed for validate_entities"),
            ValidationResponse::Ok(())
        );

        let bad = entities(serde_json::json!("one"));
        assert!(Entities::from_json_value(bad.clone(), Some(&schema)).is_err());
        let bad = Entities::from_json_value(bad, None).expect("failed to parse entities");
        assert_matches!(
            ffi.validate_entities(&schema, &bad)
                .expect("Lean call unexpectedly failed for validate_entities"),
            ValidationResponse::Error(_)
        );
    }

    #[test]
    fn test_validate_entities() {
        let schema = example_schema();
        let account = Entity::with_uid(EntityUid::from_str("Account::\"account\"").unwrap());
        let action = Entity::with_uid(EntityUid::from_str("Action::\"view\"").unwrap());
        let entities = Entities::from_entities(vec![account, action], None)
            .expect("Failed to construct entities");

        let ffi = CedarLeanFfi::new();

        let res = ffi
            .validate_entities(&schema, &entities)
            .expect("Lean call unexpectedly failed for validate_entities");
        assert_eq!(res, ValidationResponse::Ok(()));
    }

    #[test]
    fn test_validate_request() {
        let schema = example_schema();
        let req = request(
            "Identity::\"Alice\"",
            "Action::\"view\"",
            "Thing::\"thing1\"",
        );

        let ffi = CedarLeanFfi::new();

        let res = ffi
            .validate_request(&schema, &req)
            .expect("Lean call unexpectedly failed for validate_request");
        assert_eq!(res, ValidationResponse::Ok(()));
    }

    fn partial_schema() -> Schema {
        Schema::from_str(
            r#"
            entity User;
            external entity Photo in [Album];
            entity Album;
            external action audit;
            action view appliesTo {
                principal: [User],
                resource: [Album],
                context: { n1: String }
            };
            "#,
        )
        .expect("failed to parse partial schema")
    }

    #[test]
    fn test_validate_entities_partial_schema() {
        let schema = partial_schema();
        let ffi = CedarLeanFfi::new();

        let album = Entity::with_uid(EntityUid::from_str("Album::\"a\"").unwrap());
        let audit = Entity::with_uid(EntityUid::from_str("Action::\"audit\"").unwrap());
        let entities = Entities::from_entities(vec![album, audit], None)
            .expect("Failed to construct entities");
        assert_eq!(
            ffi.validate_entities_partial_schema(&schema, &entities)
                .expect("Lean call unexpectedly failed"),
            ValidationResponse::Ok(())
        );

        let photo = Entity::with_uid(EntityUid::from_str("Photo::\"p\"").unwrap());
        let entities =
            Entities::from_entities(vec![photo], None).expect("Failed to construct entities");
        assert!(matches!(
            ffi.validate_entities_partial_schema(&schema, &entities)
                .expect("Lean call unexpectedly failed"),
            ValidationResponse::Error(_)
        ));
    }

    #[test]
    fn test_validate_request_partial_schema() {
        let schema = partial_schema();
        let ffi = CedarLeanFfi::new();

        assert_eq!(
            ffi.validate_request_partial_schema(
                &schema,
                &request("User::\"alice\"", "Action::\"view\"", "Album::\"a\"")
            )
            .expect("Lean call unexpectedly failed"),
            ValidationResponse::Ok(())
        );

        assert!(matches!(
            ffi.validate_request_partial_schema(
                &schema,
                &request("User::\"alice\"", "Action::\"audit\"", "Album::\"a\"")
            )
            .expect("Lean call unexpectedly failed"),
            ValidationResponse::Error(_)
        ));
    }

    #[test]
    fn test_link_partial_schemas() {
        let ffi = CedarLeanFfi::new();
        let parse = |src: &str| Schema::from_str(src).expect("failed to parse schema");

        let first = parse("entity User; external entity Album; external action view;");
        let second = parse(
            r#"external entity User;
               entity Album;
               action view appliesTo { principal: [User], resource: [Album] };"#,
        );
        let linked = parse(
            r#"entity User;
               entity Album;
               action view appliesTo { principal: [User], resource: [Album] };"#,
        );
        assert_eq!(
            ffi.link_partial_schemas(&first, &second, Some(&linked))
                .expect("Lean call unexpectedly failed"),
            ValidationResponse::Ok(())
        );

        assert!(matches!(
            ffi.link_partial_schemas(&first, &second, None)
                .expect("Lean call unexpectedly failed"),
            ValidationResponse::Error(_)
        ));
    }

    #[test]
    fn test_cex() {
        let ffi = CedarLeanFfi::new();
        let schema = ffi
            .load_lean_schema_object(
                &Schema::from_str(
                    r#"
        entity a {
          r : Bool,
        };
        action "action" appliesTo {
          principal: a,
          resource: a,
        };
        "#,
                )
                .unwrap(),
            )
            .unwrap();
        let ps = PolicySet::from_str(
            r#"
        permit(
      principal,
      action in [Action::"action"],
      resource
    ) when {
      ((true && (a::"*"["r"])) && true) && true
    };"#,
        )
        .unwrap();
        let req_env = request_env("a", "Action::\"action\"", "a");

        assert_matches!(
            ffi.run_check_always_denies_with_cex_timed(&ps, schema.clone(), &req_env),
            Ok(TimedResult {
                result: Some(_),
                ..
            })
        );
        assert_matches!(
            ffi.run_check_always_denies_timed(&ps, schema.clone(), &req_env),
            Ok(TimedResult { result: false, .. })
        );

        assert_matches!(
            ffi.run_check_always_allows_with_cex_timed(&ps, schema.clone(), &req_env),
            Ok(TimedResult {
                result: Some(_),
                ..
            })
        );
        assert_matches!(
            ffi.run_check_always_allows_timed(&ps, schema.clone(), &req_env),
            Ok(TimedResult { result: false, .. })
        );

        assert_matches!(
            ffi.run_check_never_errors_with_cex_timed(
                ps.policies().next().unwrap(),
                schema.clone(),
                &req_env,
            ),
            Ok(TimedResult { result: None, .. })
        );
        assert_matches!(
            ffi.run_check_never_errors_timed(
                ps.policies().next().unwrap(),
                schema.clone(),
                &req_env,
            ),
            Ok(TimedResult { result: true, .. })
        );

        let ps_new = PolicySet::from_str(
            r#"
        permit(
      principal,
      action in [Action::"action"],
      resource
    ) when {
      ((true && (a::"..."["r"])) && true) && true
    };"#,
        )
        .unwrap();

        assert_matches!(
            ffi.run_check_equivalent_with_cex_timed(&ps, &ps_new, schema.clone(), &req_env),
            Ok(TimedResult {
                result: Some(_),
                ..
            })
        );
        assert_matches!(
            ffi.run_check_equivalent_timed(&ps, &ps_new, schema.clone(), &req_env),
            Ok(TimedResult { result: false, .. })
        );

        assert_matches!(
            ffi.run_check_implies_with_cex_timed(&ps, &ps_new, schema.clone(), &req_env),
            Ok(TimedResult {
                result: Some(_),
                ..
            })
        );
        assert_matches!(
            ffi.run_check_implies_timed(&ps, &ps_new, schema.clone(), &req_env),
            Ok(TimedResult { result: false, .. })
        );

        assert_matches!(
            ffi.run_check_disjoint_with_cex_timed(&ps, &ps_new, schema.clone(), &req_env),
            Ok(TimedResult {
                result: Some(_),
                ..
            })
        );
        assert_matches!(
            ffi.run_check_disjoint_timed(&ps, &ps_new, schema, &req_env),
            Ok(TimedResult { result: false, .. })
        );
    }

    #[test]
    fn test_batched_evaluation() {
        let schema = Schema::from_str(
            r#"
            namespace Taxpreparer {
  type orgInfo = {
    organization: String,
    serviceline: String,
    location: String,
  };
  // A tax-preparing professional
  entity Professional = {
    assigned_orgs: Set<orgInfo>,
    location: String,
  };
  // A client's tax document
  entity Document = {
    serviceline: String,
    location: String,
    owner: Client,
  };
  // A client
  entity Client = {
    organization: String
  };

  action viewDocument appliesTo {
    principal: [Professional],
    resource: [Document],
  };
}
        "#,
        )
        .expect("valid schema");
        let policy = PolicySet::from_str(
            r#"
        // Rule 1a: organization-level access
permit (
  principal,
  action == Taxpreparer::Action::"viewDocument",
  resource
)
when
{
  principal.assigned_orgs
    .contains
    (
      {organization
       :resource.owner.organization,
       serviceline
       :resource.serviceline,
       location
       :resource.location}
    )
};
        "#,
        )
        .expect("valid policy");
        let entities = Entities::from_json_value(
            serde_json::json!([
                {
                    "uid": {
                        "type": "Taxpreparer::Professional",
                        "id": "Alice"
                    },
                    "attrs": {
                        "location": "IAD",
                        "assigned_orgs": [
                            {
                                "organization": "org-1",
                                "serviceline": "corporate",
                                "location": "IAD"
                            }
                        ]
                    },
                    "parents": []
                },
                {
                    "uid": {
                        "type": "Taxpreparer::Professional",
                        "id": "Bob"
                    },
                    "attrs": {
                        "location": "JFK",
                        "assigned_orgs": [
                            {
                                "organization": "org-1",
                                "serviceline": "corporate",
                                "location": "JFK"
                            }
                        ]
                    },
                    "parents": []
                },
                {
                    "uid": {
                        "type": "Taxpreparer::Client",
                        "id": "Ramon"
                    },
                    "attrs": {
                        "organization": "org-1"
                    },
                    "parents": []
                },
                {
                    "uid": {
                        "type": "Taxpreparer::Document",
                        "id": "ABC"
                    },
                    "attrs": {
                        "serviceline": "corporate",
                        "location": "IAD",
                        "owner": {
                            "type": "Taxpreparer::Client",
                            "id": "Ramon"
                        }
                    },
                    "parents": []
                },
                {
                    "uid": {
                        "type": "Taxpreparer::Document",
                        "id": "DEF"
                    },
                    "attrs": {
                        "serviceline": "corporate",
                        "location": "JFK",
                        "owner": {
                            "type": "Taxpreparer::Client",
                            "id": "Ramon"
                        }
                    },
                    "parents": []
                }
            ]),
            Some(&schema),
        )
        .expect("valid entities");
        let request = Request::new(
            "Taxpreparer::Professional::\"Alice\"".parse().unwrap(),
            "Taxpreparer::Action::\"viewDocument\"".parse().unwrap(),
            "Taxpreparer::Document::\"ABC\"".parse().unwrap(),
            Context::empty(),
            None,
        )
        .expect("valid request");
        let ffi = CedarLeanFfi::new();
        let response = ffi
            .batched_authorization(&policy, &schema, &request, &entities, 3)
            .unwrap();
        assert_eq!(response.decision, Some(cedar_policy::Decision::Allow));
    }

    #[test]
    fn empty_record_encoding() {
        let schema = Schema::from_str(
            r#"
            entity V;
entity N;
entity V3 = {
  "x": {}
};
action "" appliesTo {
  principal: [N],
  resource: [V],
  context: {}
};
            "#,
        )
        .unwrap();
        let pset = PolicySet::from_str(
            r#"
            permit(
  principal,
  action in [Action::""],
  resource
) when {
  {} == (V3::"".x)
};
            "#,
        )
        .unwrap();
        let request_env = request_env("N", "Action::\"\"", "V");
        let ffi = CedarLeanFfi::new();
        assert!(
            !ffi.run_check_always_denies(
                &pset,
                ffi.load_lean_schema_object(&schema).unwrap(),
                &request_env
            )
            .unwrap()
        );
    }

    fn nested_has_schema() -> Schema {
        Schema::from_str(
            r#"
            entity Principal;
            entity Resource = {
                "m": {
                    "r": { "r": { "r": Bool } },
                    "A": { "r": Bool }
                }
            };
            action "act" appliesTo {
                principal: [Principal],
                resource: [Resource],
                context: {}
            };
            "#,
        )
        .expect("nested-has schema should parse")
    }

    fn nested_if_has_policy(depth: usize) -> String {
        let mut e = "resource".to_string();
        for _ in 0..depth {
            e = format!("(if ({e} has m.A.r) then {e} else {e})");
        }
        format!("permit(principal, action, resource) when {{ {e} has m.r.r.r }};")
    }

    #[test]
    fn pathological_nested_ext_has_encoding() {
        let schema = nested_has_schema();
        // With depth 10 and without the serialization based on common subexrepssion elimination,
        // this would trigger serde's recursion limit exceeded. We test it doesn't
        let policy =
            Policy::from_str(&nested_if_has_policy(10)).expect("pathological policy should parse");
        let ffi = CedarLeanFfi::new();
        let lean_schema = ffi.load_lean_schema_object(&schema).unwrap();
        let req_env = request_env("Principal", "Action::\"act\"", "Resource");

        ffi.asserts_of_check_never_errors(&policy, lean_schema, &req_env)
            .expect("Lean call unexpectedly failed for asserts_of_check_never_errors")
            .expect("SymCC unexpectedly failed to encode/serialize the pathological term");
    }
}
