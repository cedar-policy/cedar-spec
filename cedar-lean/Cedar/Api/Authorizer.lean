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

public import Cedar.Spec
public import Cedar.Api.Entities
public import Cedar.Api.PolicySet

/-!
# The authorizer of the API

`Cedar.Api.isAuthorized` corresponds to `cedar_policy::Authorizer::is_authorized`. It takes a
request, a policy set and entities, in this order, and returns a response. The policy set and the
entities are the types of this API: the entities are transitively closed and acyclic, and the policy
ids are distinct. The functions that load these inputs from a format (the JSON loaders in
`Cedar.Frontend.Json`, and the text parsers) return values of these types, so every call reaches the
authorizer with inputs that Rust could have built.

`Cedar.Api.isAuthorized` and `Cedar.Spec.isAuthorized` are different functions with different
argument orders. Code that refers to both writes the qualified names `Api.isAuthorized` and
`Spec.isAuthorized`, and does not open both namespaces.
-/

namespace Cedar.Api

/-- A request: a principal, an action, a resource and a context. -/
public abbrev Request := Spec.Request

/-- A response: the decision, the ids of the determining policies and the ids of the policies with
an error. -/
public abbrev Response := Spec.Response

/-- The response of the Cedar authorizer (`Cedar.Spec.isAuthorized`) on the request, the policies
and the entities. -/
public def isAuthorized (request : Request) (policies : PolicySet) (entities : Entities) : Response :=
  Spec.isAuthorized request entities.toSpec policies.toSpec

end Cedar.Api
