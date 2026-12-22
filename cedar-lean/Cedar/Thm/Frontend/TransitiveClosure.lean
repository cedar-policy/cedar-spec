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

public import Cedar.Frontend.TransitiveClosure
public import Cedar.Thm.Data.LT
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.Relation
public import Cedar.Thm.Data.Set
public import Cedar.Thm.Validation.CloseAncestors
import all Cedar.Frontend.TransitiveClosure

/-!
# Correctness of the transitive closure of entity stores

We prove that the `Bool` checks `isTransitive` and `isAcyclic` agree with the properties
`Cedar.Spec.Entities.Transitive` and `Cedar.Spec.Entities.Acyclic`, and that `computeTC es` keeps
the entities of `es` with their attributes and tags, and gives each entity as ancestors exactly the entities reachable from it in
`es` through `ParentEdge es`. It follows that `computeTC es` is always transitive, and that
it is acyclic exactly when the parent relation of `es` has no cycle.
-/

namespace Cedar.Thm

open Cedar.Data
open Cedar.Frontend

/-- If `isTransitive es` returns `true`, the store `es` is transitive. -/
public theorem isTransitive_sound (es : Spec.Entities) :
  isTransitive es = true →
  Spec.Entities.Transitive es
:= by
  intro h e d a d' he ha' ha
  have h₁ := Map.find?_mem_toList he
  simp only [isTransitive, List.all_eq_true, Set.all_eq_true] at h
  have h₂ := h (e, d) h₁ a ha
  rw [ha'] at h₂
  exact h₂

/-- If `isAcyclic es` returns `true`, no entity of `es` is its own ancestor. -/
public theorem isAcyclic_sound (es : Spec.Entities) :
  isAcyclic es = true →
  Spec.Entities.Acyclic es
:= by
  intro h e d he hmem
  have h₁ := Map.find?_mem_toList he
  simp only [isAcyclic, List.all_eq_true] at h
  have h₂ := h (e, d) h₁
  simp [Set.contains_prop_bool_equiv.mpr hmem] at h₂

/-- The converse of `isTransitive_sound`, for a well-formed store `es` (a `Map` with sorted keys,
which makes `Map.find?` agree with `Map.toList`). -/
public theorem isTransitive_complete (es : Spec.Entities) :
  es.WellFormed
  → Spec.Entities.Transitive es
  → isTransitive es = true
:= by
  intro hwf h
  simp only [isTransitive, List.all_eq_true, Set.all_eq_true]
  intro ⟨e, d⟩ hmem a ha
  have he := (Map.in_list_iff_find?_some hwf).mp hmem
  cases ha' : es.find? a with
  | none => rfl
  | some d' => exact h e d a d' he ha' ha

/-- The converse of `isAcyclic_sound`, for a well-formed store `es`. -/
public theorem isAcyclic_complete (es : Spec.Entities) :
  es.WellFormed
  → Spec.Entities.Acyclic es
  → isAcyclic es = true
:= by
  intro hwf h
  simp only [isAcyclic, List.all_eq_true]
  intro ⟨e, d⟩ hmem
  have he := (Map.in_list_iff_find?_some hwf).mp hmem
  simp [Set.not_contains_prop_bool_equiv.mpr (h e d he)]

/-- The parent edges of `es` are the edges that `Cedar.Validation.closeAncestors` reads. -/
theorem ancestorEdge_eq_parentEdge (es : Spec.Entities) :
  Validation.AncestorEdge (es.mapOnValues (·.ancestors)) = ParentEdge es
:= by
  funext a b
  simp only [Validation.AncestorEdge, ParentEdge, Map.find?_mapOnValues, eq_iff_iff]
  cases es.find? a <;> simp [EmptyCollection.emptyCollection, Set.not_mem_empty]

/-- The closed ancestors of `u` are the entities reachable from `u` through parents. -/
theorem mem_closedAncestors (es : Spec.Entities) (u x : Spec.EntityUID) :
  x ∈ ((closedAncestors es).find? u).getD ∅ ↔ Relation.TransGen (ParentEdge es) u x
:= by
  rw [← ancestorEdge_eq_parentEdge]
  exact Validation.ancestorEdge_closeAncestors

/-- `computeTC es` has the entities of `es`, with their attributes and tags, and with their closed
ancestors. -/
theorem computeTC_find? (es : Spec.Entities) (u : Spec.EntityUID) :
  (computeTC es).find? u =
    (es.find? u).map (λ d => { d with ancestors := ((closedAncestors es).find? u).getD ∅ })
:= by
  unfold computeTC
  exact Map.make_toList_map_find? es
    (λ k (d : Spec.EntityData) => { d with ancestors := ((closedAncestors es).find? k).getD ∅ }) u

/-- **The entities of `computeTC`.** For every store `es` and every entity uid `u`, `u` is an entity
of `computeTC es` exactly when it is an entity of `es`, and then with the same attributes and tags. -/
public theorem computeTC_entities (es : Spec.Entities) (u : Spec.EntityUID) :
  ((computeTC es).find? u).map (λ d => (d.attrs, d.tags)) =
    (es.find? u).map (λ d => (d.attrs, d.tags))
:= by
  rw [computeTC_find?]
  cases es.find? u <;> rfl

/-- **The ancestors of `computeTC`.** For every store `es`, every entity `u` of `computeTC es` with
data `d`, and every entity uid `x`, `x` is an ancestor of `u` in `d` exactly when `x` is reachable
from `u` in `es` through `ParentEdge es`. -/
public theorem computeTC_ancestors (es : Spec.Entities) (u x : Spec.EntityUID) (d : Spec.EntityData) :
  (computeTC es).find? u = some d →
  (x ∈ d.ancestors ↔ Relation.TransGen (ParentEdge es) u x)
:= by
  intro h
  rw [computeTC_find?] at h
  cases hu : es.find? u with
  | none => simp [hu] at h
  | some d₀ =>
    simp only [hu, Option.map_some, Option.some.injEq] at h
    subst h
    exact mem_closedAncestors es u x

/-- **`computeTC` is transitive.** For every store `es`, `computeTC es` is transitive. -/
public theorem computeTC_transitive (es : Spec.Entities) :
  Spec.Entities.Transitive (computeTC es)
:= by
  intro e d a d' he ha' ha
  refine Set.subset_def.mpr fun x hx => ?_
  rw [computeTC_ancestors es e a d he] at ha
  rw [computeTC_ancestors es e x d he]
  rw [computeTC_ancestors es a x d' ha'] at hx
  exact ha.trans hx

/-- **`computeTC` is acyclic exactly when the parents have no cycle.** For every store `es`,
`computeTC es` is acyclic exactly when no entity uid `u` is reachable from itself through
`ParentEdge es`. -/
public theorem computeTC_acyclic_iff (es : Spec.Entities) :
  Spec.Entities.Acyclic (computeTC es) ↔
  ∀ (u : Spec.EntityUID), ¬ Relation.TransGen (ParentEdge es) u u
:= by
  constructor
  · intro h u hu
    have ⟨_, d₀, hd₀, _⟩ := Cedar.Relation.transGen_head hu
    have he : ((computeTC es).find? u).isSome := by
      rw [computeTC_find?, hd₀]; rfl
    have ⟨d, hd⟩ := Option.isSome_iff_exists.mp he
    exact h u d hd ((computeTC_ancestors es u u d hd).mpr hu)
  · intro h u d hd hu
    exact h u ((computeTC_ancestors es u u d hd).mp hu)

/-- `computeTC es` is a well-formed map. -/
public theorem computeTC_wf (es : Spec.Entities) :
  (computeTC es).WellFormed
:= Map.make_wf _

end Cedar.Thm
