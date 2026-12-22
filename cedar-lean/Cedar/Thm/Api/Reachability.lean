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
public import Cedar.Thm.Api.Membership
public import Cedar.Thm.Data.Relation
import all Cedar.Api.Entities
import all Cedar.Frontend.TransitiveClosure

/-!
# `in` is reachability through the parents of the loaded entities

`Cedar.Api.Entities.fromEntities?` closes the parents of a store, and `Cedar.Api.Entities.fromJsonStr?`
reads a store from JSON text and closes it. This file proves that on the result, `a in b` evaluates
to `true` exactly when `a` is `b` or `b` is reachable from `a` through the parents that the loaded
entities declare (`Cedar.Frontend.ParentEdge`).
-/

namespace Cedar.Thm

open Cedar.Api
open Cedar.Data
open Cedar.Frontend
open Cedar.Spec (inₑ)

/-- **`in` is reachability through parents, for `fromEntities?`.** For every store `es`, if
`Entities.fromEntities? es` returns `c`, then for every entity uids `a` and `b`, `inₑ a b c.toSpec`
is `true` exactly when `a = b` or `b` is reachable from `a` through one or more parent edges of `es`
(`Relation.TransGen (ParentEdge es) a b`). The entity `a` need not be in the store: then no edge
leaves `a`, and `a in b` is `true` only for `b = a`. -/
public theorem fromEntities?_inₑ_iff (es : Spec.Entities) (c : Entities) (a b : Spec.EntityUID) :
  Entities.fromEntities? es = some c →
  (inₑ a b c.toSpec = true ↔ a = b ∨ Relation.TransGen (ParentEdge es) a b)
:= by
  intro h
  simp only [inₑ, Bool.or_eq_true, beq_iff_eq, Set.contains_prop_bool_equiv]
  apply or_congr Iff.rfl
  rw [mem_ancestorsOrEmpty]
  constructor
  · intro ⟨d, hd, hb⟩
    exact (fromEntities?_ancestors es c a b d h hd).mp hb
  · intro ht
    -- `a` is an entity of `es`, because the path starts with an edge from `a`
    have ⟨v, hv⟩ := Relation.transGen_head ht
    have ⟨d₀, hd₀, _⟩ := hv
    have hc := fromEntities?_entities es c a h
    simp only [hd₀] at hc
    cases hca : c.toSpec.find? a with
    | none => simp only [hca] at hc; contradiction
    | some d => exact ⟨d, rfl, (fromEntities?_ancestors es c a b d h hca).mpr ht⟩

/-- **`in` is reachability through parents, for `fromJsonStr?`.** For every text `s`, if
`Entities.fromJsonStr? s` returns the store `c`, then there is a store `es`, the entities that
`Cedar.Frontend.Json.parseEntities` reads from `s` with their parents as declared, such that for
every entity uids `a` and `b`, `inₑ a b c.toSpec` is `true` exactly when `a = b` or `b` is reachable
from `a` through one or more parent edges of `es`. -/
public theorem fromJsonStr?_inₑ_iff (s : String) (c : Entities) :
  Entities.fromJsonStr? s = .ok c →
  ∃ (es : Spec.Entities), Frontend.Json.parseEntities s = .ok es ∧
    ∀ (a b : Spec.EntityUID),
      (inₑ a b c.toSpec = true ↔ a = b ∨ Relation.TransGen (ParentEdge es) a b)
:= by
  intro h
  unfold Entities.fromJsonStr? at h
  cases hp : Frontend.Json.parseEntities s with
  | error e => simp only [hp, bind, Except.bind] at h; contradiction
  | ok es =>
    refine ⟨es, rfl, ?_⟩
    cases hf : Entities.fromEntities? es with
    | none => simp only [hp, hf, bind, Except.bind] at h; contradiction
    | some c' =>
      simp only [hp, hf, bind, Except.bind, Except.ok.injEq] at h
      subst h
      exact λ a b => fromEntities?_inₑ_iff es c' a b hf

/-- **No entity is in a parent cycle.** For every text `s`, if `Entities.fromJsonStr? s` returns a
store, then the entities read from `s` have no cycle: no entity uid `u` is reachable from itself
through one or more parent edges. -/
public theorem fromJsonStr?_no_cycle (s : String) (c : Entities) :
  Entities.fromJsonStr? s = .ok c →
  ∃ (es : Spec.Entities), Frontend.Json.parseEntities s = .ok es ∧
    ∀ (u : Spec.EntityUID), ¬ Relation.TransGen (ParentEdge es) u u
:= by
  intro h
  have ⟨es, hp, _⟩ := fromJsonStr?_inₑ_iff s c h
  refine ⟨es, hp, ?_⟩
  unfold Entities.fromJsonStr? at h
  simp only [hp, bind, Except.bind] at h
  cases hf : Entities.fromEntities? es with
  | none => simp only [hf] at h; contradiction
  | some c' =>
    exact fromEntities?_isSome_iff es |>.mp (by simp only [hf, Option.isSome_some])

/-- In a transitive store, a path along parent edges is a single parent edge: for every transitive
store `es` and entity uids `a` and `b`, if `b` is reachable from `a` through one or more parent edges
of `es`, then `b` is a parent of `a` in `es`. -/
theorem transGen_parentEdge_of_transitive (es : Spec.Entities) (a b : Spec.EntityUID) :
  Spec.Entities.Transitive es →
  Relation.TransGen (ParentEdge es) a b →
  ParentEdge es a b
:= by
  intro ht h
  induction h with
  | single h => exact h
  | @tail x b' _ hxb ih =>
    have ⟨da, hda, hx⟩ := ih
    have ⟨dx, hdx, hb⟩ := hxb
    exact ⟨da, hda, (Set.subset_def.mp (ht a da x dx hda hdx hx)) b' hb⟩

/-- **Loading a store that is already closed does not change `in`.** For every transitive store
`es`, if `Entities.fromEntities? es` returns `c`, then for every entity uids `a` and `b`,
`inₑ a b c.toSpec` is `inₑ a b es`. -/
public theorem fromEntities?_inₑ_of_transitive (es : Spec.Entities) (c : Entities) (a b : Spec.EntityUID) :
  Spec.Entities.Transitive es →
  Entities.fromEntities? es = some c →
  inₑ a b c.toSpec = inₑ a b es
:= by
  intro ht h
  have h₁ := fromEntities?_inₑ_iff es c a b h
  have h₂ : inₑ a b es = true ↔ a = b ∨ Relation.TransGen (ParentEdge es) a b := by
    simp only [inₑ, Bool.or_eq_true, beq_iff_eq, Set.contains_prop_bool_equiv]
    apply or_congr Iff.rfl
    rw [mem_ancestorsOrEmpty]
    constructor
    · intro ⟨d, hd, hb⟩; exact Relation.TransGen.single ⟨d, hd, hb⟩
    · intro hg; exact transGen_parentEdge_of_transitive es a b ht hg
  exact Bool.eq_iff_iff.mpr (h₁.trans h₂.symm)

/-- **`in` is strictly asymmetric on the stores of the API.** For every `Entities` store `es` and
entity uids `a` and `b`, if `a ≠ b` and `inₑ a b es.toSpec` is `true`, then `inₑ b a es.toSpec` is
`false`. -/
public theorem entities_inₑ_asymm (es : Entities) (a b : Spec.EntityUID) :
  a ≠ b →
  inₑ a b es.toSpec = true →
  inₑ b a es.toSpec = false
:= by
  intro hne hab
  cases hba : inₑ b a es.toSpec with
  | false => rfl
  | true => exact absurd (entities_inₑ_antisymm es a b hab hba) hne

end Cedar.Thm
