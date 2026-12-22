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
public import Cedar.Frontend.PolicyText

/-!
# Policy sets of the API

`Cedar.Api.PolicySet` corresponds to `cedar_policy::PolicySet`. Rust rejects a policy that has the
id of a policy already in the set (`PolicySet::add` returns `PolicySetError::AlreadyDefined`), so the
ids of the policies of a `PolicySet` are pairwise distinct. `Cedar.Spec.Policies` is a list, and the
authorizer collects the ids of the policies in sets, so two policies that share an id would be
indistinguishable in a response. This file defines the type of the lists of policies with distinct
ids.

Templates and template links are not modeled: a `PolicySet` holds static policies.
-/

namespace Cedar.Api

/-- A list of static policies with pairwise distinct ids. -/
public structure PolicySet where
  toSpec : Spec.Policies
  uniqueIds : (toSpec.map Spec.Policy.id).Nodup

/-- Corresponds to `PolicySet::from_policies`. Returns `none` if two policies have the same id. -/
public def PolicySet.fromPolicies? (ps : Spec.Policies) : Option PolicySet :=
  if h : (ps.map Spec.Policy.id).Nodup then some ⟨ps, h⟩ else none

/-- Corresponds to `PolicySet::from_str`. Reads the text of a list of static policies with
`Cedar.Frontend.parsePolicies?`, and numbers them `policy0`, `policy1`, ... with
`Cedar.Frontend.namePolicies`. Returns `none` if the text does not parse and translate. The ids are
distinct, so the set is always built. -/
public def PolicySet.fromStr? (src : String) : Option PolicySet := do
  PolicySet.fromPolicies? (Frontend.namePolicies (← Frontend.parsePolicies? src))

end Cedar.Api
