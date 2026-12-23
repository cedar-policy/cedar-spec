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

public import Cedar.Api.Entity
public import Cedar.Api.Request
public import Cedar.Api.Entities
public import Cedar.Api.Schema
public import Cedar.Api.PolicySet
public import Cedar.Api.Authorizer
public import Cedar.Api.JsonInterface

/-!
# The authorization API

`Cedar.Api` defines the inputs of an authorization call and the authorizer that evaluates them. The
types of the inputs carry the invariants that the frontend establishes when it loads them:
- an `Entities` is an entity store that is transitively closed and acyclic;
- a `PolicySet` is a list of static policies whose ids are pairwise distinct;
- a `Request` and a `Context` are those of `Cedar.Spec`.

`Cedar.Spec.isAuthorized` is defined on every entity store and every list of policies. It reads the
`ancestors` of an entity as they are stored, so on a store that is not transitively closed,
`principal in g` is `false` when `g` is a parent of a parent of the principal. The frontend computes
the transitive closure of the parents of the entities it loads (`Cedar.Frontend.computeTC`) and
rejects a cycle, so such a store never reaches the authorizer. `Cedar.Api.isAuthorized` is
`Cedar.Spec.isAuthorized` restricted to the inputs with the invariants above
(`Cedar.Thm.isAuthorized_eq_spec` and `Cedar.Thm.isAuthorized_complete`).

The functions `fromJsonStr?` and `fromStr?` load each input from its text with the frontend parsers
and establish its invariant. `Entities.fromCedarStr?` does the same for the text entity format.
`Schema.fromCedarStr?` reads a schema in the Cedar schema format into a `Cedar.Validation.Schema`. `Cedar.Api.JsonInterface.isAuthorized` loads all the inputs of an
authorization from one JSON document and evaluates them.
-/
