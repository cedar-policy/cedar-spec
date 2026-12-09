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

import CedarGen.Relational.Instances
import Specimen.Basalt
import Specimen.Correctness.SoundOf
import Specimen.Correctness.CompleteOf
import CedarGen.Relational.SchemaLeaves

/-! # What the schema generator is built from

Membership and non-membership of entity types, the hierarchy modes, the request environments an
environment's actions declare, and the uniform pick among declared entity types, with its laws. -/

namespace Cedar.Validation.Relational.Schema

open Cedar.Spec

/-- The entity type occurs in the list. -/
inductive DefinedEntityType : List EntityType → EntityType → Prop where
  | here : ∀ et rest, DefinedEntityType (et :: rest) et
  | there : ∀ et et' rest,
      et ≠ et' →
      DefinedEntityType rest et →
      DefinedEntityType (et' :: rest) et

/-- `et` does not appear in the list. -/
inductive NotInET : EntityType → List EntityType → Prop where
  | nil  : ∀ et, NotInET et []
  | cons : ∀ et x rest, et ≠ x → NotInET et rest → NotInET et (x :: rest)

theorem DefinedEntityType.ne_nil {ets et} (h : DefinedEntityType ets et) : ets ≠ [] := by
  cases h <;> simp

end Cedar.Validation.Relational.Schema

namespace Cedar.Validation.Relational.SchemaGen

open Cedar.Spec
open Cedar.Data
open Cedar.Validation
open Cedar.Validation.Relational.Schema

/-- `DefinedEntityType ets`, uniformly: the derived `here`/`there` generator is geometric, biased to
    the most recently declared type. -/
instance {ets : List EntityType} : BacktrackGenFor EntityType (fun et => DefinedEntityType ets et) where
  gen _ _ := do
    if ets.isEmpty then Specimen.Fail.fail else
    let i ← chooseNat 0 (ets.length - 1)
    match ets[i]? with
    | some et => pure et
    | none => Specimen.Fail.fail

/-! ### How dense the hierarchies are

A schema's hierarchies are drawn in one of three modes, chosen per schema, so that a campaign
covers each:
* `dense`: every earlier type (action) is a parent independently with probability one half, as in
  Cedar's own schema generator; the closures come out close to complete.
* `sparse`: no parent or one earlier type, all equally likely: a random recursive forest, in which
  the `j`-th type has on average `H_j - 1` ancestors.
* `chain`: mostly (7 in 8) the type just before, otherwise as `sparse`: chains restarting now and
  then, of expected depth near `7`.
* `flat`: no parents. -/

inductive HierMode where
  | dense
  | sparse
  | chain
  | flat
  deriving Repr, DecidableEq, Inhabited

/-! ### Environments -/

private theorem set_mk_toList {α : Type} (l : List α) : (Set.mk l).toList = l := rfl

/-- The request environments the actions declare. -/
def envCount (acts : List (EntityUID × ActionSchemaEntry)) : Nat :=
  (acts.map fun (_, e) => e.appliesToPrincipal.toList.length * e.appliesToResource.toList.length).sum

theorem envCount_cons (x : EntityUID × ActionSchemaEntry) (xs : List (EntityUID × ActionSchemaEntry)) :
    envCount (x :: xs) =
      x.2.appliesToPrincipal.toList.length * x.2.appliesToResource.toList.length + envCount xs := by
  simp [envCount]

theorem length_product {α β : Type} (l₁ : List α) (l₂ : List β) :
    (l₁.product l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [List.product]
  | cons a l ih => simp [List.product, List.flatMap_cons, Nat.succ_mul, Nat.add_comm] at ih ⊢ <;> omega

theorem environments_length (env : TypeEnv) :
    env.schema.environments.length = envCount env.acts.toList := by
  simp only [TypeEnv.schema, Schema.environments, List.length_map, List.length_flatMap, envCount]
  congr 1
  apply List.map_congr_left
  intro ⟨a, e⟩ _
  show ((List.product _ _).map _).length = _
  rw [List.length_map, length_product]

section Laws
open Specimen.Correctness Basalt

theorem definedEntityType_of_mem {ets : List EntityType} {x : EntityType} (h : x ∈ ets) :
    DefinedEntityType ets x := by
  induction ets with
  | nil => cases h
  | cons y ys ih =>
    by_cases hxy : x = y
    · subst hxy; exact .here _ _
    · exact .there _ _ _ hxy (ih ((List.mem_cons.mp h).resolve_left hxy))

@[specimen_sound]
theorem definedEntityType_gen (ets : List EntityType) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun et => DefinedEntityType ets et) (G := SGen) s l)
      (DefinedEntityType ets) := by
  show succObs.spec (do
    if ets.isEmpty then Specimen.Fail.fail else
    let i ← chooseNat 0 (ets.length - 1)
    match ets[i]? with
    | some et => pure et
    | none => Specimen.Fail.fail : SGen EntityType) _
  walk
  exact definedEntityType_of_mem (List.mem_of_getElem? ‹_›)

theorem list_lt_append {l m : List Char} (hm : m ≠ []) : l < l ++ m := by
  induction l with
  | nil => obtain ⟨c, cs, rfl⟩ := List.exists_cons_of_ne_nil hm; exact List.nil_lt_cons _ _
  | cons x xs ih => simp only [List.cons_append]; exact List.cons_lt_cons_iff.mpr (Or.inr ⟨rfl, ih⟩)

theorem string_lt_append (b : String) (n : Nat) (hn : 1 ≤ n) :
    b < b ++ String.ofList (List.replicate n 'a') := by
  rw [← String.toList_lt_toList_iff, String.toList_append, String.toList_ofList]
  exact list_lt_append (by cases n <;> simp_all)

/-- The attribute generator above a bound: mostly the bound and one or more `a`s, sometimes any string above it. -/
@[specimen_sound]
theorem attr_lt_gen (b : Attr) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun a => b < a) (G := SGen) s l) (fun a => b < a) := by
  show succObs.spec (frequency [
    (3, fun _ => do
      let n ← chooseNat 1 (s + 1)
      return b ++ String.ofList (List.replicate n 'a')),
    (1, fun _ => do
      let a ← anyString s
      return if b < a then a else b ++ String.ofList (List.replicate 1 'a'))] : SGen Attr) _
  walk
  -- The drawn string first: unifying its `if` with an append unfolds the comparison.
  all_goals first
    | (split
       · assumption
       · exact string_lt_append b 1 (Nat.le_refl 1))
    | exact string_lt_append b _ (‹1 ≤ _ ∧ _›).1

theorem mem_of_definedEntityType {ets : List EntityType} {x : EntityType} (h : DefinedEntityType ets x) :
    x ∈ ets := by
  induction h with
  | here => exact List.mem_cons_self
  | there _ _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

instance (ets : List EntityType) :
    BacktrackGenForComplete EntityType (fun et => DefinedEntityType ets et) where
  complete et h := by
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (mem_of_definedEntityType h)
    have hlt : i < ets.length := (List.getElem?_eq_some_iff.mp hi).1
    refine ⟨0, fun s l _ _ => ?_⟩
    show Produces (do
      if ets.isEmpty then Specimen.Fail.fail else
      let i ← chooseNat 0 (ets.length - 1)
      match ets[i]? with
      | some et => pure et
      | none => Specimen.Fail.fail : SGen EntityType) et
    have hne : ets.isEmpty = false := by cases ets <;> simp_all
    rw [hne]
    refine produces_bind_of (produces_chooseNat (k := i) _ (Nat.zero_le _) (by omega)) ?_
    simp only [hi]
    exact produces_pure_iff.mpr rfl

end Laws

deriving instance Basalt.ArbitrarySized for HierMode

open Specimen.Correctness in
instance : ArbitrarySizedComplete HierMode where
  complete r := ⟨0, fun s _ => produces_of_reach (by
    dsimp only [Basalt.ArbitrarySized.arbitrarySized]
    unfold_derived_arbitrary
    cases r <;> cases s <;> walk)⟩

end Cedar.Validation.Relational.SchemaGen
