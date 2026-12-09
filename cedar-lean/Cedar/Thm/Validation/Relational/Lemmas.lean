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

public import Cedar.Validation.Relational.Assumptions
import Batteries.Data.List.Lemmas
import all Cedar.Validation.Typechecker
import all Cedar.Validation.Validator

/-! # Helper lemmas shared by the relational validator proofs -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-! ## `Except` -/

/-- Injectivity of the typechecker's `ok`. -/
theorem ok_inj {α} {a b : α} {c c' : Capabilities} (h : ok a c = .ok (b, c')) :
    a = b ∧ c = c' := by
  simpa only [ok, Except.ok.injEq, Prod.mk.injEq] using h

/-- A sequence of two unit computations succeeds exactly when both do. -/
theorem bind_unit_ok_iff {ε : Type} {x y : Except ε Unit} :
    (x >>= fun _ => y) = .ok () ↔ x = .ok () ∧ y = .ok () := by
  cases x <;> simp [bind, Except.bind]

/-- A guarded computation that fails when its guard is false succeeds exactly when the guard
    holds and the computation succeeds. -/
theorem ite_error_eq_ok_iff {ε α : Type} {c : Bool} {x : Except ε α} {e : ε} {v : α} :
    (if c = true then x else .error e) = .ok v ↔ c = true ∧ x = .ok v := by
  cases c <;> simp

/-- `Except.map f r` succeeds exactly when `r` does, with `f` applied to its value. -/
theorem except_map_eq_ok {ε α β} {f : α → β} {r : Except ε α} {b : β} :
    r.map f = .ok b ↔ ∃ a, r = .ok a ∧ f a = b := by
  cases r <;> simp [Except.map]

/-! ## List relations -/

/-- A list relation given by a `nil` rule and a `cons` rule that checks the head and recurses on
    the tail holds exactly when its head check holds for every element. -/
theorem list_rel_iff_forall {α} {R : List α → Prop} {P : α → Prop} (hnil : R [])
    (hcons : ∀ x l, R (x :: l) ↔ P x ∧ R l) : ∀ {l}, R l ↔ ∀ x ∈ l, P x
  | [] => iff_of_true hnil fun _ h => absurd h List.not_mem_nil
  | x :: _ => (hcons x _).trans (by rw [List.forall_mem_cons, list_rel_iff_forall hnil hcons])

/-! ## Schemas -/

/-- Every environment of `schema` shares its entity and action schemas. -/
theorem mem_environments {schema : Schema} {env : TypeEnv} (h : env ∈ schema.environments) :
    env.ets = schema.ets ∧ env.acts = schema.acts := by
  simp only [Schema.environments, List.mem_map] at h
  obtain ⟨_, _, rfl⟩ := h
  exact ⟨rfl, rfl⟩

/-- The schemas of an environment of `schema` have distinct keys. -/
theorem keys_nodup_of_mem_environments {schema : Schema} {env : TypeEnv}
    (hwf : ∀ env ∈ schema.environments, EnvAssumptions env) (h : env ∈ schema.environments) :
    (schema.ets.toList.map Prod.fst).Nodup ∧ (schema.acts.toList.map Prod.fst).Nodup :=
  have ⟨hets, hacts⟩ := mem_environments h
  ⟨hets ▸ (hwf env h).ets_keys_nodup, hacts ▸ (hwf env h).acts_keys_nodup⟩

/-! ## Capability set-equality -/

/-- Two capability lists are equivalent when they have the same elements. -/
def CapsEquiv (c₁ c₂ : Capabilities) : Prop := ∀ k, k ∈ c₁ ↔ k ∈ c₂

/-- Every capability list is equivalent to itself. -/
theorem CapsEquiv.refl (c : Capabilities) : CapsEquiv c c := fun _ => Iff.rfl

/-- Capability equivalence is symmetric. -/
theorem CapsEquiv.symm {c₁ c₂ : Capabilities} (h : CapsEquiv c₁ c₂) : CapsEquiv c₂ c₁ :=
  fun k => (h k).symm

/-- Capability equivalence is transitive. -/
theorem CapsEquiv.trans {c₁ c₂ c₃ : Capabilities}
    (h₁ : CapsEquiv c₁ c₂) (h₂ : CapsEquiv c₂ c₃) : CapsEquiv c₁ c₃ :=
  fun k => (h₁ k).trans (h₂ k)

/-- `∪` respects capability set-equality. -/
theorem CapsEquiv.union {a a' b b' : Capabilities}
    (ha : CapsEquiv a a') (hb : CapsEquiv b b') : CapsEquiv (a ∪ b) (a' ∪ b') := by
  intro k; simp only [List.mem_union_iff, ha k, hb k]

/-- `∩` respects capability set-equality. -/
theorem CapsEquiv.inter {a a' b b' : Capabilities}
    (ha : CapsEquiv a a') (hb : CapsEquiv b b') : CapsEquiv (a ∩ b) (a' ∩ b') := by
  intro k; simp only [List.mem_inter_iff, ha k, hb k]

/-- Membership through a structural `CapMerge` is exactly membership in either side. -/
theorem capMerge_mem {c₁ c₂ c : Capabilities} (h : CapMerge c₁ c₂ c) (k : Expr × Key) :
    k ∈ c ↔ k ∈ c₁ ∨ k ∈ c₂ := by
  induction h with
  | nil => simp
  | left _ _ _ _ _ ih => simp only [List.mem_cons]; grind
  | right _ _ _ _ _ ih => simp only [List.mem_cons]; grind
  | both _ _ _ _ _ ih => simp only [List.mem_cons]; grind

/-- A structural `CapMerge` output is set-equivalent to the functional `∪`. -/
theorem capMerge_capsEquiv_union {c₁ c₂ c : Capabilities} (h : CapMerge c₁ c₂ c) :
    CapsEquiv c (c₁ ∪ c₂) := by
  intro k
  rw [capMerge_mem h k, List.mem_union_iff]

/-- A `CapMerge` of caps equivalent to `c` and `c₁` is equivalent to `c ∪ c₁`. -/
theorem capMerge_capsEquiv {c₀ c ca c₁ cca : Capabilities} (hm : CapMerge c₀ ca cca)
    (hc : CapsEquiv c₀ c) (hca : CapsEquiv ca c₁) : CapsEquiv cca (c ∪ c₁) :=
  (capMerge_capsEquiv_union hm).trans (CapsEquiv.union hc hca)

end Cedar.Validation.Relational
