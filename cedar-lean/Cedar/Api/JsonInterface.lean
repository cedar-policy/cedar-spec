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
public import Cedar.Frontend.Json.IsAuthorizedInput

/-!
# The JSON interface

Cedar's JSON interface takes all the inputs of an authorization in one JSON document: the request,
the policies in the Cedar text format, and the entities. `Cedar.Api.JsonInterface.isAuthorized` reads
the document with `Cedar.Frontend.Json.parseIsAuthorizedInput`, computes the transitive closure of
the entities, checks that the ids of the policies are distinct, and evaluates the inputs with
`Cedar.Api.isAuthorized`. The format of the document, its errors, and the documents that are
rejected as unsupported are described in `Cedar/Frontend/Json/IsAuthorizedInput.lean`.

This is the one module of `Cedar.Api` that models an interface of the Rust implementation, the
function `is_authorized_json_str` of `cedar_policy::ffi`, which `cedar-wasm` exposes to JavaScript.
It exists so that this interface has a specification (`Cedar.Thm.JsonInterface.isAuthorized_sound`)
and can be differentially tested against Rust.
-/

namespace Cedar.Api.JsonInterface

open Cedar.Frontend.Json

/-- Builds the entity store and the policy set of the inputs. A cycle in the parents of the entities, and
two policies with the same id, are `failure` errors. -/
def toApi (c : IsAuthorizedInput) :
    InputResult (Request × PolicySet × Entities) := do
  let entities ← match Entities.fromEntities? c.entities with
    | some es => .ok es
    | none => .error (.failure "the parents of the entities have a cycle")
  let policies ← match PolicySet.fromPolicies? c.policies with
    | some ps => .ok ps
    | none => .error (.failure "two policies have the same id")
  .ok (c.request, policies, entities)

/-- Reads the inputs from the text of the document and evaluates them with `Cedar.Api.isAuthorized`. -/
public def isAuthorized (json : String) : InputResult Response := do
  let (request, policies, entities) ← toApi (← parseIsAuthorizedInput json)
  .ok (Api.isAuthorized request policies entities)

end Cedar.Api.JsonInterface
