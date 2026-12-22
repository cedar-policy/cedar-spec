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
public import Cedar.Thm.Data.LT
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.Relation
public import Cedar.Thm.Data.Set
public import Cedar.Thm.Frontend.TransitiveClosure
import all Cedar.Api.Authorizer
import all Cedar.Api.Entities

/-!
# Correctness of the API authorizer

`Cedar.Api.isAuthorized` takes a request, a `PolicySet` and an `Entities`, and runs
`Cedar.Spec.isAuthorized` on them. We prove that the two authorizers agree on exactly the inputs
whose entity store is transitively closed and acyclic and whose policy ids are distinct: every input
of `Cedar.Api.isAuthorized` is such an input (`isAuthorized_eq_spec`), and every such input of
`Cedar.Spec.isAuthorized` is an input of `Cedar.Api.isAuthorized` (`isAuthorized_complete`). We also
prove that `Entities.fromEntities?` computes the transitive closure of the parents and fails exactly
on a cycle.
-/

namespace Cedar.Thm

open Cedar.Api
open Cedar.Data
open Cedar.Frontend

/-- The store of an `Entities` is transitive. -/
public theorem entities_transitive (es : Entities) :
  Spec.Entities.Transitive es.toSpec
:= isTransitive_sound es.toSpec es.transitive

/-- The store of an `Entities` is acyclic. -/
public theorem entities_acyclic (es : Entities) :
  Spec.Entities.Acyclic es.toSpec
:= isAcyclic_sound es.toSpec es.acyclic

/-- `Entities.fromEntities? es` returns the closure `computeTC es` when it returns a store. -/
theorem fromEntities?_toSpec (es : Spec.Entities) (c : Entities) :
  Entities.fromEntities? es = some c →
  c.toSpec = computeTC es
:= by
  intro h
  unfold Entities.fromEntities? at h
  simp only at h
  split at h
  · split at h
    · simp only [Option.some.injEq] at h
      subst h
      rfl
    · contradiction
  · contradiction

/-- **The entities of `fromEntities?`.** If `Entities.fromEntities? es` returns `c`, then for every
entity uid `u`, `u` is an entity of `c` exactly when it is an entity of `es`, and then with the same
attributes and tags. -/
public theorem fromEntities?_entities (es : Spec.Entities) (c : Entities) (u : Spec.EntityUID) :
  Entities.fromEntities? es = some c →
  (c.toSpec.find? u).map (λ d => (d.attrs, d.tags)) = (es.find? u).map (λ d => (d.attrs, d.tags))
:= by
  intro h
  rw [fromEntities?_toSpec es c h]
  exact computeTC_entities es u

/-- **The ancestors of `fromEntities?`.** If `Entities.fromEntities? es` returns `c`, then for every
entity `u` of `c` with data `d` and every entity uid `x`, `x` is an ancestor of `u` in `d` exactly
when `x` is reachable from `u` through the parents of the entities of `es` (`ParentEdge es`). -/
public theorem fromEntities?_ancestors
  (es : Spec.Entities) (c : Entities) (u x : Spec.EntityUID) (d : Spec.EntityData) :
  Entities.fromEntities? es = some c
  → c.toSpec.find? u = some d
  → (x ∈ d.ancestors ↔ Relation.TransGen (ParentEdge es) u x)
:= by
  intro h hu
  rw [fromEntities?_toSpec es c h] at hu
  exact computeTC_ancestors es u x d hu

/-- **`fromEntities?` fails exactly on a cycle.** For every store `es`, `Entities.fromEntities? es`
returns a store exactly when no entity uid is reachable from itself through the parents of the
entities of `es`. -/
public theorem fromEntities?_isSome_iff (es : Spec.Entities) :
  (Entities.fromEntities? es).isSome ↔
  ∀ (u : Spec.EntityUID), ¬ Relation.TransGen (ParentEdge es) u u
:= by
  rw [← computeTC_acyclic_iff]
  constructor
  · intro h
    have ⟨c, hc⟩ := Option.isSome_iff_exists.mp h
    rw [← fromEntities?_toSpec es c hc]
    exact entities_acyclic c
  · intro ha
    have hc := isTransitive_complete (computeTC es) (computeTC_wf es) (computeTC_transitive es)
    have ha' := isAcyclic_complete (computeTC es) (computeTC_wf es) ha
    unfold Entities.fromEntities?
    simp [hc, ha']

/-- If `PolicySet.fromPolicies?` returns a policy set, the ids of its policies are distinct. -/
public theorem fromPolicies?_unique_ids (ps : Spec.Policies) (p : PolicySet) :
  PolicySet.fromPolicies? ps = some p →
  (p.toSpec.map Spec.Policy.id).Nodup
:= λ _ => p.uniqueIds

/-- **The API authorizer is the Cedar authorizer on closed entities.** For every request `req`,
every policy set `ps` and every `Entities` store `es`, the store is transitive and acyclic, the ids
of the policies of `ps` are distinct, and `Cedar.Api.isAuthorized` returns the response of
`Cedar.Spec.isAuthorized` on `req`, `es.toSpec` and `ps.toSpec`. -/
public theorem isAuthorized_eq_spec (req : Request) (ps : PolicySet) (es : Entities) :
  Spec.Entities.Transitive es.toSpec ∧
  Spec.Entities.Acyclic es.toSpec ∧
  (ps.toSpec.map Spec.Policy.id).Nodup ∧
  Api.isAuthorized req ps es = Spec.isAuthorized req es.toSpec ps.toSpec
:= ⟨entities_transitive es, entities_acyclic es, ps.uniqueIds, rfl⟩

/-- **Completeness of the API authorizer.** For every request `req`, every well-formed entity store
`es` that is transitive and acyclic, and every list of policies `ps` with distinct ids, there are a
policy set `ps'` and an `Entities` store `es'` with `ps'.toSpec = ps` and `es'.toSpec = es`, and
`Cedar.Api.isAuthorized` on them returns the response of `Cedar.Spec.isAuthorized` on `req`, `es`
and `ps`.

The hypotheses are needed. `Cedar.Spec.isAuthorized` is defined on every `Spec.Entities` and every
list of policies, but a store that is not transitive or that has a cycle is not the `toSpec` of any
`Entities`, and a list with two policies of the same id is not the `toSpec` of any `PolicySet`.
For a store that is not transitive, the answers of the two authorizers differ: with `x` whose
ancestors are `{h}`, `h` whose ancestors are `{g}`, and the policy `permit(principal in
Group::"g", action, resource)`, the spec denies, and the closed store with the same parents
allows. -/
public theorem isAuthorized_complete (req : Request) (es : Spec.Entities) (ps : Spec.Policies) :
  es.WellFormed
  → Spec.Entities.Transitive es
  → Spec.Entities.Acyclic es
  → (ps.map Spec.Policy.id).Nodup
  → ∃ (ps' : PolicySet) (es' : Entities),
      ps'.toSpec = ps ∧ es'.toSpec = es ∧
      Api.isAuthorized req ps' es' = Spec.isAuthorized req es ps
:= by
  intro hwf hc ha hids
  exact ⟨⟨ps, hids⟩, ⟨es, isTransitive_complete es hwf hc, isAcyclic_complete es hwf ha⟩,
    rfl, rfl, rfl⟩

end Cedar.Thm
