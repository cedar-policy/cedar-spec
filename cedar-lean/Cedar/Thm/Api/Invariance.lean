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

public import Cedar.Api
public import Cedar.Thm.Api
public import Cedar.Thm.Authorization
import all Cedar.Api.Authorizer
import all Cedar.Api.PolicySet
import all Cedar.Frontend.PolicyText

/-!
# Invariance of the API authorizer, and the ids of policies read from text

The response of `Cedar.Api.isAuthorized` does not depend on the order of the policies of the policy
set (`isAuthorized_policies_equiv`). The ids of the policies of `Cedar.Api.PolicySet.fromStr?` are
`policy0`, `policy1`, ... in the order of the text (`fromStr?_ids`). Therefore a reordering of the
policies in a text renames them, and the response for the reordered text names the determining
policies by their new positions.
-/

namespace Cedar.Thm

open Cedar.Api
open Cedar.Data

/-- **The API authorizer does not depend on the order of the policies.** For every request `req`,
store `es` and policy sets `ps₁` and `ps₂` whose lists of policies have the same elements (in any
order and with any multiplicity), `Cedar.Api.isAuthorized req ps₁ es` is
`Cedar.Api.isAuthorized req ps₂ es`. -/
public theorem isAuthorized_policies_equiv (req : Request) (ps₁ ps₂ : PolicySet) (es : Entities) :
  ps₁.toSpec ≡ ps₂.toSpec →
  Api.isAuthorized req ps₁ es = Api.isAuthorized req ps₂ es
:= by
  intro h
  exact order_and_dup_independent req es.toSpec ps₁.toSpec ps₂.toSpec h

/-- **The ids of the policies read from text.** For every text `s`, if `PolicySet.fromStr? s`
returns `ps`, then the `i`-th policy of `ps` has the id `policy` followed by the decimal numeral of
`i`, for every position `i` of the list. -/
public theorem fromStr?_ids (s : String) (ps : PolicySet) :
  PolicySet.fromStr? s = some ps →
  ∀ (i : Nat) (h : i < ps.toSpec.length), (ps.toSpec[i]'h).id = s!"policy{i}"
:= by
  intro h i hi
  unfold PolicySet.fromStr? at h
  cases hp : Frontend.parsePolicies? s with
  | none => simp only [hp, bind, Option.bind] at h; contradiction
  | some pols =>
    simp only [hp, bind, Option.bind] at h
    unfold PolicySet.fromPolicies? at h
    split at h
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Frontend.namePolicies, List.getElem_mapIdx]
    · contradiction

end Cedar.Thm
