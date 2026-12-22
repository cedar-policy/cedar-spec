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
public import Cedar.Thm.Data.LT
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

/-- The converse of `isTransitivelyClosed_sound`, for a well-formed store `es` (a `Map` with
sorted keys, which makes `Map.find?` agree with `Map.toList`). -/
public theorem isTransitivelyClosed_complete {es : Spec.Entities} (hwf : es.WellFormed)
    (h : TransitivelyClosed es) : isTransitivelyClosed es = true := by
  simp only [isTransitivelyClosed, List.all_eq_true, Set.all_eq_true]
  intro ⟨e, d⟩ hmem a ha
  have he := (Map.in_list_iff_find?_some hwf).mp hmem
  cases ha' : es.find? a with
  | none => rfl
  | some d' => exact Set.subset_def.mpr (h e d a d' he ha ha')

/-- The converse of `isAcyclic_sound`, for a well-formed store `es`. -/
public theorem isAcyclic_complete {es : Spec.Entities} (hwf : es.WellFormed)
    (h : Acyclic es) : isAcyclic es = true := by
  simp only [isAcyclic, List.all_eq_true]
  intro ⟨e, d⟩ hmem
  have he := (Map.in_list_iff_find?_some hwf).mp hmem
  simp [Set.not_contains_prop_bool_equiv.mpr (h e d he)]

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

/-- **Completeness of the API authorizer, for the inputs that Rust can build.** For every request
`req`, every well-formed entity store `es` that is transitively closed and acyclic, and every list of
policies `ps` with distinct ids, there are a policy set `ps'` and an `Entities` store `es'` with
`ps'.toSpec = ps` and `es'.toSpec = es`, and `Cedar.Api.isAuthorized` on them returns the response
of `Cedar.Spec.isAuthorized` on `req`, `es` and `ps`.

The hypotheses are needed. `Cedar.Spec.isAuthorized` is defined on every `Spec.Entities` and every list
of policies, but a store that is not closed or that has a cycle is not the `toSpec` of any
`Entities`, and a list with two policies of the same id is not the `toSpec` of any `PolicySet`.
For a store that is not closed, the answers of the two authorizers differ: with `x` whose ancestors
are `{h}`, `h` whose ancestors are `{g}`, and the policy `permit(principal in Group::"g", action,
resource)`, the spec denies, and the closed store with the same parents allows. -/
public theorem isAuthorized_complete (req : Request) (es : Spec.Entities) (ps : Spec.Policies)
    (hwf : es.WellFormed) (hc : TransitivelyClosed es) (ha : Acyclic es)
    (hids : (ps.map Spec.Policy.id).Nodup) :
    ∃ (ps' : PolicySet) (es' : Entities),
      ps'.toSpec = ps ∧ es'.toSpec = es ∧
      Api.isAuthorized req ps' es' = Spec.isAuthorized req es ps :=
  ⟨⟨ps, hids⟩, ⟨es, isTransitivelyClosed_complete hwf hc, isAcyclic_complete hwf ha⟩,
    rfl, rfl, rfl⟩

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
