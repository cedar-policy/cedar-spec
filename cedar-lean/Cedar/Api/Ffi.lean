/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

module

public import Cedar.Api.Authorizer
public import Cedar.Frontend.Json.Call

/-!
# The JSON entry point of the API

`Cedar.Api.Ffi.isAuthorizedJsonStr` corresponds to `cedar_policy::ffi::is_authorized_json_str`. It
reads the text of an `AuthorizationCall` with the frontend loaders (`Cedar.Frontend.Json.parseCall`),
builds the types of the API from the result, as `AuthorizationCall::parse` does, and calls
`Cedar.Api.isAuthorized`. The errors and the documents that are not modeled are described in
`Cedar/Frontend/Json/Call.lean`.
-/

namespace Cedar.Api.Ffi

open Cedar.Frontend.Json

/-- Builds the entities and the policy set of a call: the closure of the parents of the entities,
and the check that the ids of the policies are distinct. Both failures are `failure` errors, as in
Rust. -/
def toApi (c : AuthorizationCall) :
    CallResult (Request × PolicySet × Entities) := do
  let entities ← match Entities.fromEntities? c.entities with
    | some es => .ok es
    | none => .error (.failure "the parents of the entities have a cycle")
  let policies ← match PolicySet.fromPolicies? c.policies with
    | some ps => .ok ps
    | none => .error (.failure "two policies have the same id")
  .ok (c.request, policies, entities)

/-- Reads the call from its text and evaluates it with `Cedar.Api.isAuthorized`. -/
public def isAuthorizedJsonStr (json : String) : CallResult Response := do
  let (request, policies, entities) ← toApi (← parseCall json)
  .ok (isAuthorized request policies entities)

end Cedar.Api.Ffi
