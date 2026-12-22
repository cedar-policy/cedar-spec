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
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.Set
import all Cedar.Api.Entities
import all Cedar.Api.Authorizer
import all Cedar.Api.Ffi

/-!
# The API authorizer runs on closed entities and distinct policy ids

`Cedar.Api.isAuthorized` takes a request, a `PolicySet` and an `Entities`, and runs
`Cedar.Spec.isAuthorized` on them. These theorems state what the types of the API guarantee about
the inputs of the authorizer, as Rust's types do: the entities are transitively closed and
acyclic, and the policy ids are distinct.
-/

namespace Cedar.Thm

open Cedar.Data
open Cedar.Api

/-- If `isTransitivelyClosed es` returns `true`, the store `es` is transitively closed:
for every entity `e` of `es` and every ancestor `a` of `e` that is an entity of `es`, the
ancestors of `a` are ancestors of `e`. -/
public theorem isTransitivelyClosed_sound {es : Spec.Entities}
    (h : isTransitivelyClosed es = true) : TransitivelyClosed es := by
  intro e d a d' he ha ha' x hx
  have h₁ := Map.find?_mem_toList he
  simp only [isTransitivelyClosed, List.all_eq_true, Set.all_eq_true] at h
  have h₂ := h (e, d) h₁ a ha
  rw [ha'] at h₂
  exact Set.subset_def.mp h₂ x hx

/-- If `isAcyclic es` returns `true`, no entity of `es` is its own ancestor. -/
public theorem isAcyclic_sound {es : Spec.Entities} (h : isAcyclic es = true) : Acyclic es := by
  intro e d he hmem
  have h₁ := Map.find?_mem_toList he
  simp only [isAcyclic, List.all_eq_true] at h
  have h₂ := h (e, d) h₁
  simp [Set.contains_prop_bool_equiv.mpr hmem] at h₂

/-- The store of an `Entities` is transitively closed. -/
public theorem entities_transitivelyClosed (es : Entities) : TransitivelyClosed es.toSpec :=
  isTransitivelyClosed_sound es.closed

/-- The store of an `Entities` is acyclic. -/
public theorem entities_acyclic (es : Entities) : Acyclic es.toSpec :=
  isAcyclic_sound es.acyclic

/-- If `Entities.fromEntities?` returns a store, that store is transitively closed and acyclic. -/
public theorem fromEntities?_sound {es : Spec.Entities} {c : Entities}
    (_ : Entities.fromEntities? es = some c) :
    TransitivelyClosed c.toSpec ∧ Acyclic c.toSpec :=
  ⟨entities_transitivelyClosed c, entities_acyclic c⟩

/-- If `PolicySet.fromPolicies?` returns a policy set, the ids of its policies are distinct. -/
public theorem fromPolicies?_unique_ids {ps : Spec.Policies} {p : PolicySet}
    (_ : PolicySet.fromPolicies? ps = some p) :
    (p.toSpec.map Spec.Policy.id).Nodup :=
  p.uniqueIds

/-- **The API authorizer is the Cedar authorizer on closed entities.** For every request `req`,
every policy set `ps` and every `Entities` store `es`, the store is transitively closed and acyclic,
the ids of the policies of `ps` are distinct, and `Cedar.Api.isAuthorized` returns the response of
`Cedar.Spec.isAuthorized` on `req`, `es.toSpec` and `ps.toSpec`. -/
public theorem isAuthorized_eq_spec (req : Request) (ps : PolicySet) (es : Entities) :
    TransitivelyClosed es.toSpec ∧ Acyclic es.toSpec ∧
    (ps.toSpec.map Spec.Policy.id).Nodup ∧
    Api.isAuthorized req ps es = Spec.isAuthorized req es.toSpec ps.toSpec :=
  ⟨entities_transitivelyClosed es, entities_acyclic es, ps.uniqueIds, rfl⟩

/-- **Soundness of the JSON `isAuthorized`.** If `Cedar.Api.Ffi.isAuthorizedJsonStr` returns the
response `r` on the text `s`, then there are a request `req`, a policy set `ps` and an entity store
`es` such that `r` is `Cedar.Api.isAuthorized req ps es`. By `isAuthorized_eq_spec`, `r` is then the
response of the Cedar authorizer on closed entities and on policies with distinct ids. -/
public theorem isAuthorizedJsonStr_sound {s : String} {r : Response}
    (h : Ffi.isAuthorizedJsonStr s = .ok r) :
    ∃ (req : Request) (ps : PolicySet) (es : Entities), r = Api.isAuthorized req ps es := by
  unfold Ffi.isAuthorizedJsonStr at h
  cases hc : Cedar.Frontend.Json.parseCall s with
  | error e => simp [hc, bind, Except.bind] at h
  | ok c =>
    cases ht : Ffi.toApi c with
    | error e => simp [hc, ht, bind, Except.bind] at h
    | ok t =>
      obtain ⟨req, ps, es⟩ := t
      simp only [hc, ht, bind, Except.bind, Except.ok.injEq] at h
      exact ⟨req, ps, es, h.symm⟩

end Cedar.Thm
