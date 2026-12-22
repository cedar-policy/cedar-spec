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

public import Cedar.Frontend
public import Cedar.Thm.Api
import all Cedar.Frontend.Json.Call

/-!
# Soundness of the JSON `isAuthorized`

`Cedar.Frontend.Json.isAuthorizedCall` loads a call from its text and evaluates it with
`Cedar.Api.isAuthorized`. The loaders return the types of the API, so every call that succeeds
reaches the authorizer with entities that are transitively closed and acyclic, and with distinct
policy ids (`Cedar.Thm.isAuthorized_eq_spec`).
-/

namespace Cedar.Thm

open Cedar.Api

/-- **Soundness of the JSON `isAuthorized`.** If `Cedar.Frontend.Json.isAuthorizedCall` returns the
response `r` on the text `s`, then there are a request `req`, a policy set `ps` and an entity store
`es` such that `r` is `Cedar.Api.isAuthorized req ps es`. By `isAuthorized_eq_spec`, `r` is then the
response of the Cedar authorizer on closed entities and policies with distinct ids. -/
public theorem isAuthorizedCall_sound {s : String} {r : Response}
    (h : Cedar.Frontend.Json.isAuthorizedCall s = .ok r) :
    ∃ (req : Request) (ps : PolicySet) (es : Entities), r = Api.isAuthorized req ps es := by
  unfold Cedar.Frontend.Json.isAuthorizedCall at h
  cases hc : Cedar.Frontend.Json.parseCall s with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    simp only [hc, bind, Except.bind, Except.ok.injEq] at h
    exact ⟨c.request, c.policies, c.entities, h.symm⟩

end Cedar.Thm
