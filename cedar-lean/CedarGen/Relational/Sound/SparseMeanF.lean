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

import CedarGen.Relational.Sound.SureF
import CedarGen.Relational.Sound.ForestF
import Specimen.Correctness.MeanWalk
import Mathlib.NumberTheory.Harmonic.Bounds

/-! # Sparse hierarchies are logarithmic

In the sparse mode an entity type has no parent or one earlier type, all equally likely (`PickET`);
closed, its ancestors are its parent's and the parent (`sum_length_closeAll`), so their number is its
depth. A potential over the entity worker (`entsF_potential`) gives the depths' sum on average
exactly, and with it (`pot_bound`) the `j`-th type's at most `H_j - 1`, equal without enumerations:
a standard type has on average at most `H_n - 1 ≤ ln n` ancestors. -/

namespace Cedar.Validation.Relational.SchemaGen.SureF
open Specimen.Correctness Specimen.Backtrack Cedar.Spec Cedar.Validation
open Specimen.Correctness Basalt ENNReal

/-- Indices `0 … n-1` of a list are its entries (`getElem?` form). -/
theorem sum_range_getElem?' {β : Type} (f : β → ℝ≥0∞) : ∀ (B : List β),
    ∑ i ∈ Finset.range B.length, (match B[i]? with | some b => f b | none => 0) = (B.map f).sum
  | [] => by simp
  | b :: B => by
    rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
    rw [sum_range_getElem?' f B]

/-- **The uniform pick, on average.** -/
theorem sexpect_gen_defined (ets : List EntityType) (h : ets ≠ []) (s l : Nat) (φ : EntityType → ℝ≥0∞) :
    sexpect (BacktrackGenFor.gen (P := fun et => Schema.DefinedEntityType ets et) (G := SGen) s l) φ =
      (ets.map φ).sum / ets.length := by
  have hpos := List.length_pos_of_ne_nil h
  dsimp only [BacktrackGenFor.gen]
  simp only [show ets.isEmpty = false from by simpa using h, Bool.false_eq_true, ↓reduceIte]
  rw [sexpect_bind, sexpect_chooseNat]
  rw [show ets.length - 1 - 0 + 1 = ets.length by omega,
    show Finset.Icc 0 (ets.length - 1) = Finset.range ets.length by
      ext x; simp only [Finset.mem_Icc, Finset.mem_range]; omega,
    ← sum_range_getElem?' φ ets]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [List.getElem?_eq_getElem (Finset.mem_range.mp hi)]
  simp [sexpect_pure]

theorem sexpect_eq_of_support {A : Type} {g : SGen A} {c : A} (hg : sok g = 1)
    (h : ∀ x, Produces g x → x = c) (φ : A → ℝ≥0∞) : sexpect g φ = φ c := by
  have : sexpect g φ = sexpect g (fun _ => φ c) := by
    unfold sexpect
    exact SPMF.expect_congr_support fun o ho => by
      rcases o with _ | _ | a
      · rfl
      · rfl
      · simp only [succVal]; rw [h a ho]
  rw [this, sexpect_const', hg, one_mul]

theorem sexpect_congr_support' {A : Type} {g : SGen A} {f f' : A → ℝ≥0∞}
    (h : ∀ a, Produces g a → f a = f' a) : sexpect g f = sexpect g f' := by
  unfold sexpect
  exact SPMF.expect_congr_support fun o ho => by
    rcases o with _ | _ | a
    · rfl
    · rfl
    · exact h a ho

/-- The `i`-th element (from one) as a one-element list; none at `0` or past the end. -/
def pickAt {α : Type} : List α → Nat → List α
  | _, 0 => []
  | [], _ + 1 => []
  | x :: _, 1 => [x]
  | _ :: xs, i + 2 => pickAt xs (i + 1)

theorem _root_.Cedar.Validation.Relational.SchemaGen.PickAtET.det {seen i ps} (h : PickAtET seen i ps) :
    ps = pickAt seen i := by
  induction h with
  | none seen => cases seen <;> rfl
  | head => rfl
  | tail _ _ _ _ _ ih => exact ih

theorem pickAt_succ {α : Type} : ∀ (xs : List α) (j : Nat), pickAt xs (j + 1) = (xs[j]?).toList
  | [], _ => rfl
  | x :: _, 0 => rfl
  | _ :: xs, j + 1 => pickAt_succ xs j

theorem sexpect_run_lt {n : Nat} (hn : 0 < n) (ψ : Nat → ℝ≥0∞) :
    sexpect (Specimen.TotalFor.run (P := fun k => k < n) : SGen Nat) ψ =
      (∑ i ∈ Finset.range n, ψ i) / n := by
  show sexpect (Specimen.Backtrack.backtrack ((List.range n).map fun x =>
    (1, fun _ => if x < n then (pure x : SGen Nat) else Specimen.Fail.fail))) ψ = _
  have hw : Specimen.Backtrack.sumWeights ((List.range n).map fun x =>
      ((1 : Nat), fun (_ : Unit) => if x < n then (pure x : SGen Nat) else Specimen.Fail.fail)) = n := by
    unfold Specimen.Backtrack.sumWeights
    simp [Function.comp_def]
  rw [sexpect_backtrack_eq _ _ (by rw [hw]; exact hn) (by
    intro p hp
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
    simp only [show x < n from List.mem_range.mp hx, ↓reduceIte]
    exact sok_pure _)]
  rw [hw]
  congr 1
  rw [List.map_map, ← List.sum_toFinset _ List.nodup_range]
  simp only [Function.comp, Nat.cast_one, one_mul, List.toFinset_range]
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [show i < n from Finset.mem_range.mp hi, ↓reduceIte, sexpect_pure]


theorem sum_pickAt {β : Type} (φ : List β → ℝ≥0∞) (xs : List β) :
    ∑ i ∈ Finset.range (xs.length + 1), φ (pickAt xs i) = φ [] + (xs.map fun p => φ [p]).sum := by
  rw [Finset.sum_range_succ', add_comm]
  congr 1
  · cases xs <;> rfl
  rw [← sum_range_getElem?' (fun p => φ [p]) xs]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [pickAt_succ, List.getElem?_eq_getElem (Finset.mem_range.mp hj)]
  rfl
where
  sum_range_getElem?' (f : β → ℝ≥0∞) : ∀ (B : List β),
      ∑ i ∈ Finset.range B.length, (match B[i]? with | some b => f b | none => 0) = (B.map f).sum
    | [] => by simp
    | b :: B => by
      rw [List.length_cons, Finset.sum_range_succ', List.map_cons, List.sum_cons, add_comm]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero]
      rw [sum_range_getElem?' f B]

/-- **The pick, on average:** no parent and each earlier name, uniformly. -/
theorem sexpect_run_pickET (seen : List EntityType) (φ : List EntityType → ℝ≥0∞) :
    sexpect (Specimen.TotalFor.run (P := fun o => SchemaGen.PickET seen o) : SGen _) φ =
      (φ [] + (seen.map fun p => φ [p]).sum) / (seen.length + 1 : ℕ) := by
  show sexpect ((worker% total SchemaGen.PickET [1] (Gₘ := SGen)) seen) φ = _
  rw [(worker% total SchemaGen.PickET [1] eq_def), sexpect_bind]
  erw [sexpect_run_lt (Nat.succ_pos _)]
  rw [← sum_pickAt φ seen]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [sexpect_bind, sexpect_pure]
  refine sexpect_eq_of_support (sok_total_pickAtET seen i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))
    (fun x hx => ?_) φ
  exact PickAtET.det ((Specimen.Correctness.produces_run_iff (P := fun o => SchemaGen.PickAtET seen i o)).mp hx)

/-- **The sparse parent pick, on average.** -/
theorem sexpect_parentsF_sparse (m d : Bool) (ks sks eks seen seenStd : List EntityType)
    (s l : Nat) (φ : List EntityType → ℝ≥0∞) :
    sexpect (BacktrackGenFor.gen
      (P := fun ps => SchemaGen.ParentsF .sparse m d ks sks eks seen seenStd ps) (G := SGen) s l) φ =
      (φ [] + (seen.map fun p => φ [p]).sum) / (seen.length + 1 : ℕ) := by
  show sexpect (parentsFGen (s + 1) l s .sparse m d ks sks eks seen seenStd) φ = _
  rw [parentsFGen, (worker% gen SchemaGen.ParentsF [8] eq_def)]
  rcases s with _ | s <;>
  · simp only
    rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      exact sok_bind_one (sok_run_pickET seen) fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights,
      sexpect_bind, sexpect_pure]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp), sexpect_run_pickET]


theorem sexpect_const_sure {A : Type} {g : SGen A} {f : A → ℝ≥0∞} {c : ℝ≥0∞} (hg : sok g = 1)
    (h : ∀ x, f x = c) : sexpect g f = c := by
  rw [sexpect_congr g h, sexpect_const', hg, one_mul]

theorem sexpect_add_const' {A : Type} {g : SGen A} (hg : sok g = 1) (c : ℝ≥0∞) (f : A → ℝ≥0∞) :
    sexpect g (fun a => f a + c) = sexpect g f + c := by
  rw [sexpect_add, sexpect_const', hg, one_mul]

theorem sexpect_add_const {A : Type} {g : SGen A} (hg : sok g = 1) (c : ℝ≥0∞) (f : A → ℝ≥0∞) :
    sexpect g (fun a => c + f a) = c + sexpect g f := by
  rw [sexpect_add, sexpect_const', hg, one_mul]

/-- A standard entry's depth: its parent's plus one, or none. -/
def dOf (D : EntityType → ℕ) : List EntityType → ℕ
  | [p] => D p + 1
  | _ => 0

theorem depStep_std (D : EntityType → ℕ) (ps : List EntityType) (a) (t) :
    depStep entAncs D (.standard ⟨Cedar.Data.Set.mk ps, a, t⟩) = dOf D ps := by
  unfold depStep; simp only [entAncs, Cedar.Data.Set.elts]
  rcases ps with _ | ⟨p, _ | _⟩ <;> rfl

theorem depStep_enum (D : EntityType → ℕ) (es) : depStep entAncs D (.enum es) = 0 := rfl

theorem sok_gen_tagsF (m d i : Bool) (ks ats : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.TagsF m d i ks ats o) (G := SGen) s l) = 1 :=
  sok_tagsF s l s m d i ks ats

theorem sok_gen_parentsF (r : HierMode) (m d : Bool) (ks sks eks seen seenStd : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen
      (P := fun ps => SchemaGen.ParentsF r m d ks sks eks seen seenStd ps) (G := SGen) s l) = 1 :=
  sok_parentsF s l s r m d ks sks eks seen seenStd

theorem sok_gen_eidsF (m e : Bool) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.EidsF m e o) (G := SGen) s l) = 1 :=
  sok_eidsF s l s m e

/-! ## The potential over the sparse entity worker -/

/-- The expected depths drawn from here on, over the kinds left, `k` names before: `aCoef` times the
depths before plus `bCoef`, exactly. A standard type has no parent or each earlier name equally
likely, so it adds, on average, `(S + k) / (k + 1)`. -/
noncomputable def aCoef : ℕ → List (EntityType × Bool) → ℝ≥0∞
  | _, [] => 0
  | k, (_, false) :: ks => aCoef (k + 1) ks + (1 + aCoef (k + 1) ks) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  | k, (_, true) :: ks => aCoef (k + 1) ks

noncomputable def bCoef : ℕ → List (EntityType × Bool) → ℝ≥0∞
  | _, [] => 0
  | k, (_, false) :: ks => bCoef (k + 1) ks + (1 + aCoef (k + 1) ks) * k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹
  | k, (_, true) :: ks => bCoef (k + 1) ks

/-- **The potential, exactly.** Over the sparse entity worker, from the names `seen` before (with
depths `D`, summing to `S`), the depths drawn are on average `aCoef · S + bCoef`. -/
theorem entsF_potential (m e d i : Bool) (ks sks eks ats : List EntityType) :
    ∀ (kinds : List (EntityType × Bool)) (f iS sz : Nat) (seen seenStd : List EntityType) (D : EntityType → ℕ),
    kinds.length ≤ sz → sz ≤ f → (seen ++ kinds.map Prod.fst).Nodup →
    sexpect (entsFGen (f + 1) iS sz m e d i .sparse ks sks eks ats seen seenStd kinds)
        (fun out => (depSum entAncs D out : ℝ≥0∞)) =
      aCoef seen.length kinds * ((seen.map D).sum : ℕ) + bCoef seen.length kinds
  | [], f, iS, sz, seen, seenStd, D, _, _, _ => by
    rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]
    rcases sz with _ | s <;>
    · simp only
      rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by simp [sok_pure])]
      simp [Specimen.Backtrack.sumWeights, sexpect_pure, depSum, aCoef, bCoef]
  | (x, b) :: kinds, f, iS, sz, seen, seenStd, D, hl, hf, hnd => by
    obtain ⟨s, rfl⟩ : ∃ s, sz = s + 1 := ⟨sz - 1, by simp at hl; omega⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hl' : kinds.length ≤ s := by simp at hl; omega
    have hxs : x ∉ seen := fun h => by
      have := List.nodup_append.mp hnd
      exact this.2.2 x h x (by simp) rfl
    have hnd' : (x :: seen ++ kinds.map Prod.fst).Nodup :=
      List.perm_middle.nodup_iff.mp (by simpa using hnd)
    have hsum : ∀ v, (((x :: seen).map (Function.update D x v)).sum : ℕ) = v + (seen.map D).sum := by
      intro v
      rw [List.map_cons, List.sum_cons, Function.update_self]
      congr 1
      refine congrArg List.sum (List.map_congr_left fun y hy => ?_)
      exact Function.update_of_ne (by rintro rfl; exact hxs hy) _ _
    rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]
    rcases b
    · -- a standard type
      simp only [List.filterMap_cons, List.filterMap_nil, Bool.false_eq_true, ↓reduceIte]
      have hW := sok_entsF kinds f iS s m e d i .sparse ks sks eks ats (x :: seen) (x :: seenStd) hl' (by omega)
      have hPA := sok_parentsF iS iS iS .sparse m d ks sks eks seen seenStd
      rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
        simp only [List.mem_singleton, forall_eq]
        exact sok_bind_one (sok_gen_recTyF _ _ _ _ _ _ _ _) fun _ =>
          sok_bind_one (sok_tagsF _ _ _ _ _ _ _ _) fun _ =>
          sok_bind_one hPA fun _ => sok_bind_one hW fun _ => sok_pure _)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Specimen.Backtrack.sumWeights]
      rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
      simp only [sexpect_bind, sexpect_pure, depSum, depStep_std, Nat.cast_add]
      simp only [sexpect_add_const hW]
      rw [sexpect_const_sure (sok_gen_recTyF _ _ _ _ _ _ _ _) fun _ =>
        sexpect_const_sure (sok_gen_tagsF _ _ _ _ _ _ _) fun _ => rfl]
      set k := seen.length with hk
      set S : ℝ≥0∞ := (((seen.map D).sum : ℕ) : ℝ≥0∞) with hS
      set a' := aCoef (k + 1) kinds
      set b' := bCoef (k + 1) kinds
      have ih : ∀ v : ℕ, sexpect (entsFGen (f + 1) iS s m e d i .sparse ks sks eks ats (x :: seen) (x :: seenStd) kinds)
          (fun out => (depSum entAncs (Function.update D x v) out : ℝ≥0∞)) = a' * ((v : ℝ≥0∞) + S) + b' := by
        intro v
        have := entsF_potential m e d i ks sks eks ats kinds f iS s (x :: seen) (x :: seenStd)
          (Function.update D x v) hl' (by omega) hnd'
        simp only [hsum, List.length_cons, Nat.cast_add] at this
        exact this
      simp only [ih]
      rw [show (fun ps => (dOf D ps : ℝ≥0∞) + (a' * ((dOf D ps : ℝ≥0∞) + S) + b')) =
          fun ps => (1 + a') * (dOf D ps : ℝ≥0∞) + (a' * S + b') from funext fun _ => by ring]
      rw [sexpect_add_const' (sok_gen_parentsF _ _ _ _ _ _ _ _ _ _), sexpect_mul_left,
        sexpect_parentsF_sparse]
      have hsumk : (seen.map fun p => ((dOf D [p] : ℕ) : ℝ≥0∞)).sum = S + k := by
        simp only [dOf, Nat.cast_add, Nat.cast_one, hS, hk]
        rw [List.sum_map_add]
        simp [Function.comp_def]
      simp only [dOf, Nat.cast_zero, zero_add] at hsumk ⊢
      rw [hsumk]
      simp only [aCoef, bCoef, ← hk, div_eq_mul_inv]
      push_cast
      ring
    · -- an enumeration
      simp only [List.filterMap_cons, List.filterMap_nil, Bool.false_eq_true, ↓reduceIte]
      have hW := sok_entsF kinds f iS s m e d i .sparse ks sks eks ats (x :: seen) seenStd hl' (by omega)
      rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
        simp only [List.mem_singleton, forall_eq]
        exact sok_bind_one (sok_gen_eidsF _ _ _ _) fun _ => sok_bind_one hW fun _ => sok_pure _)]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
        Specimen.Backtrack.sumWeights]
      rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
      simp only [sexpect_bind, sexpect_pure, depSum, depStep_enum, zero_add]
      rw [sexpect_const_sure (sok_gen_eidsF _ _ _ _) fun _ => rfl]
      have := entsF_potential m e d i ks sks eks ats kinds f iS s (x :: seen) seenStd
        (Function.update D x 0) hl' (by omega) hnd'
      simp only [hsum, List.length_cons, zero_add] at this
      simpa only [aCoef, bCoef] using this


/-! ## The harmonic bound -/

/-- `H_k - 1`, the expected depth of the `k`-th type when all are standard. -/
noncomputable def Gh : ℕ → ℝ≥0∞
  | 0 => 0
  | 1 => 0
  | k + 2 => Gh (k + 1) + ((k + 2 : ℕ) : ℝ≥0∞)⁻¹

/-- `Gh 1 + … + Gh k`. -/
noncomputable def Mh : ℕ → ℝ≥0∞
  | 0 => 0
  | k + 1 => Mh k + Gh (k + 1)

theorem Gh_succ (k : ℕ) (hk : 1 ≤ k) : Gh (k + 1) = Gh k + ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rfl

theorem Gh_mono : ∀ {j k : ℕ}, j ≤ k → Gh j ≤ Gh k := by
  intro j k h
  induction h with
  | refl => exact le_rfl
  | @step k _ ih =>
    rcases k with _ | k
    · exact ih.trans (by simp [Gh])
    · exact ih.trans (by rw [Gh]; exact le_self_add)

theorem Mh_add : ∀ k : ℕ, Mh k + k = ((k + 1 : ℕ) : ℝ≥0∞) * Gh (k + 1)
  | 0 => by simp [Mh, Gh]
  | k + 1 => by
    rw [Mh, show ((k + 1 : ℕ) : ℝ≥0∞) = (k : ℝ≥0∞) + 1 by push_cast; ring,
      show Mh k + Gh (k + 1) + ((k : ℝ≥0∞) + 1) = (Mh k + k) + Gh (k + 1) + 1 by ring, Mh_add k,
      Gh_succ (k + 1) (by omega)]
    have hinv : ((k + 1 + 1 : ℕ) : ℝ≥0∞) * ((k + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ = 1 :=
      ENNReal.mul_inv_cancel (by simp) (by simp)
    calc ((k + 1 : ℕ) : ℝ≥0∞) * Gh (k + 1) + Gh (k + 1) + 1
        = ((k + 1 + 1 : ℕ) : ℝ≥0∞) * Gh (k + 1) + ((k + 1 + 1 : ℕ) : ℝ≥0∞) * ((k + 1 + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
          rw [hinv]; push_cast; ring
      _ = _ := by rw [mul_add]

theorem Mh_div (k : ℕ) : (Mh k + k) * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ = Gh (k + 1) := by
  rw [Mh_add, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]

/-- The standard kinds. -/
def stdCount : List (EntityType × Bool) → ℕ
  | [] => 0
  | (_, false) :: ks => stdCount ks + 1
  | (_, true) :: ks => stdCount ks

/-- The expected depths of the standard types left, each `Gh` of its position. -/
noncomputable def hsum : ℕ → List (EntityType × Bool) → ℝ≥0∞
  | _, [] => 0
  | k, (_, false) :: ks => Gh (k + 1) + hsum (k + 1) ks
  | k, (_, true) :: ks => hsum (k + 1) ks

/-- **The potential's harmonic bound**, with equality without enumerations. -/
theorem pot_bound : ∀ (ks : List (EntityType × Bool)) (k : ℕ), aCoef k ks * Mh k + bCoef k ks ≤ hsum k ks
  | [], k => by simp [aCoef, bCoef, hsum]
  | (_, false) :: ks, k => by
    have ih := pot_bound ks (k + 1)
    simp only [aCoef, bCoef, hsum]
    set a' := aCoef (k + 1) ks
    set b' := bCoef (k + 1) ks
    have hM : (1 + a') * Mh k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + (1 + a') * k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ =
        (1 + a') * Gh (k + 1) := by
      rw [← Mh_div k]; ring
    calc (a' + (1 + a') * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * Mh k + (b' + (1 + a') * k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        = a' * Mh k + ((1 + a') * Mh k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
            (1 + a') * k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) + b' := by ring
      _ = Gh (k + 1) + (a' * Mh (k + 1) + b') := by rw [hM, Mh]; ring
      _ ≤ _ := by gcongr
  | (_, true) :: ks, k => by
    have ih := pot_bound ks (k + 1)
    simp only [aCoef, bCoef, hsum]
    refine le_trans ?_ ih
    gcongr
    rw [Mh]; exact le_self_add

/-- Without enumerations, the bound is exact. -/
theorem pot_eq : ∀ (ks : List (EntityType × Bool)) (k : ℕ), (∀ p ∈ ks, p.2 = false) →
    aCoef k ks * Mh k + bCoef k ks = hsum k ks
  | [], k, _ => by simp [aCoef, bCoef, hsum]
  | (_, false) :: ks, k, hs => by
    have ih := pot_eq ks (k + 1) fun p hp => hs p (List.mem_cons_of_mem _ hp)
    simp only [aCoef, bCoef, hsum]
    set a' := aCoef (k + 1) ks
    set b' := bCoef (k + 1) ks
    have hM : (1 + a') * Mh k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + (1 + a') * k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ =
        (1 + a') * Gh (k + 1) := by
      rw [← Mh_div k]; ring
    calc (a' + (1 + a') * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) * Mh k + (b' + (1 + a') * k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹)
        = a' * Mh k + ((1 + a') * Mh k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ +
            (1 + a') * k * ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) + b' := by ring
      _ = Gh (k + 1) + (a' * Mh (k + 1) + b') := by rw [hM, Mh]; ring
      _ = _ := by rw [ih]
  | (_, true) :: ks, k, hs => absurd (hs _ List.mem_cons_self) (by simp)

/-- Without enumerations, the standard types' expected depths sum to `Gh 1 + … + Gh n`. -/
theorem hsum_add_Mh : ∀ (ks : List (EntityType × Bool)) (k : ℕ), (∀ p ∈ ks, p.2 = false) →
    hsum k ks + Mh k = Mh (k + ks.length)
  | [], k, _ => by simp [hsum]
  | (_, false) :: ks, k, hs => by
    have ih := hsum_add_Mh ks (k + 1) fun p hp => hs p (List.mem_cons_of_mem _ hp)
    simp only [hsum, List.length_cons]
    rw [show k + (ks.length + 1) = k + 1 + ks.length by omega, ← ih, Mh]; ring
  | (_, true) :: ks, k, hs => absurd (hs _ List.mem_cons_self) (by simp)

theorem stdCount_le_hsum : ∀ (ks : List (EntityType × Bool)) (k : ℕ),
    hsum k ks ≤ (stdCount ks : ℝ≥0∞) * Gh (k + ks.length)
  | [], k => by simp [hsum]
  | (_, false) :: ks, k => by
    have ih := stdCount_le_hsum ks (k + 1)
    simp only [hsum, stdCount, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    rw [add_comm (_ * _)]
    gcongr
    · exact Gh_mono (by omega)
    · exact ih.trans_eq (by congr 2; omega)
  | (_, true) :: ks, k => by
    have ih := stdCount_le_hsum ks (k + 1)
    simp only [hsum, stdCount, List.length_cons]
    exact ih.trans_eq (by congr 2; omega)

theorem one_le_harmonic_succ : ∀ n : ℕ, (1 : ℝ) ≤ (harmonic (n + 1) : ℝ)
  | 0 => by simp [harmonic]
  | n + 1 => by
    rw [harmonic_succ]; push_cast
    have := one_le_harmonic_succ n
    have : (0 : ℝ) ≤ ((n + 1 + 1 : ℕ) : ℝ)⁻¹ := by positivity
    push_cast at this ⊢; linarith

theorem Gh_eq_ofReal : ∀ n : ℕ, 1 ≤ n → Gh n = ENNReal.ofReal ((harmonic n : ℝ) - 1)
  | 1, _ => by simp [Gh, harmonic]
  | n + 2, _ => by
    rw [Gh, Gh_eq_ofReal (n + 1) (by omega), harmonic_succ (n + 1)]
    have h1 := one_le_harmonic_succ n
    have hpos : (0 : ℝ) < ((n + 1 + 1 : ℕ) : ℝ) := by positivity
    rw [show ((harmonic (n + 1) + ((n + 1 + 1 : ℕ) : ℚ)⁻¹ : ℚ) : ℝ) - 1 =
        ((harmonic (n + 1) : ℝ) - 1) + (((n + 1 + 1 : ℕ) : ℝ))⁻¹ by push_cast; ring,
      ENNReal.ofReal_add (by linarith) (by positivity), ENNReal.ofReal_inv_of_pos hpos,
      ENNReal.ofReal_natCast]

/-- `H_n - 1 ≤ ln n`. -/
theorem Gh_le_log (n : ℕ) (hn : 1 ≤ n) : Gh n ≤ ENNReal.ofReal (Real.log n) := by
  rw [Gh_eq_ofReal n hn]
  exact ENNReal.ofReal_le_ofReal (by have := harmonic_le_one_add_log n; linarith)

/-- The standard types of an entity list, each with its ancestor list. -/
def standardPairs : List (EntityType × EntitySchemaEntry) → List (EntityType × List EntityType)
  | [] => []
  | (et, .standard e) :: rest => (et, e.ancestors.elts) :: standardPairs rest
  | (_, .enum _) :: rest => standardPairs rest

/-! ## Counting ancestors -/

/-- The entries' ancestors and standard entries, counted. -/
def ancStats : List (EntityType × EntitySchemaEntry) → ℕ × ℕ
  | [] => (0, 0)
  | (_, .standard e) :: rest => ((ancStats rest).1 + e.ancestors.elts.length, (ancStats rest).2 + 1)
  | (_, .enum _) :: rest => ancStats rest

/-- The mean number of ancestors of a standard entry; `0` without one. -/
noncomputable def meanAnc (entries : List (EntityType × EntitySchemaEntry)) : ℝ :=
  if (ancStats entries).2 = 0 then 0 else ((ancStats entries).1 : ℝ) / (ancStats entries).2

theorem ancStats_fst : ∀ g : List (EntityType × EntitySchemaEntry),
    (ancStats g).1 = (g.map fun q => (entAncs q.2).length).sum
  | [] => rfl
  | (_, .standard e) :: rest => by
    simp only [ancStats, ancStats_fst rest, List.map_cons, List.sum_cons, entAncs]; omega
  | (_, .enum _) :: rest => by simp only [ancStats, ancStats_fst rest, List.map_cons, List.sum_cons, entAncs]; simp

/-- Whether an entry is standard. -/
def isStd : EntitySchemaEntry → Bool
  | .standard _ => true
  | .enum _ => false

theorem ancStats_snd : ∀ g : List (EntityType × EntitySchemaEntry),
    (ancStats g).2 = (g.filter fun q => isStd q.2).length
  | [] => rfl
  | (_, .standard e) :: rest => by simp [ancStats, ancStats_snd rest, isStd]
  | (_, .enum _) :: rest => by simp [ancStats, ancStats_snd rest, isStd]

theorem isStd_entWith (e : EntitySchemaEntry) (l : List EntityType) : isStd (entWith e l) = isStd e := by
  cases e <;> rfl

theorem ancStats_snd_closeAll (s : Bool) (g : List (EntityType × EntitySchemaEntry)) :
    (ancStats (closeAll entAncs entWith s g)).2 = (ancStats g).2 := by
  rw [ancStats_snd, ancStats_snd]
  unfold closeAll
  generalize g.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    unfold closeStep
    rw [List.filter_map, List.length_map]
    congr 2
    funext q
    simp [Function.comp, isStd_entWith]

/-! ## The sparse entity worker's output -/

theorem _root_.Cedar.Validation.Relational.SchemaGen.EntsF.parentsIn {m e d i r ks sks eks ats seen seenStd kinds ents}
    (h : EntsF m e d i r ks sks eks ats seen seenStd kinds ents) (hr : OneParent r) :
    ParentsIn entAncs seen ents := by
  induction h with
  | nil => trivial
  | std _ _ _ _ ps _ _ _ hpar _ _ _ ih =>
    refine ⟨fun p hp => ?_, ih⟩
    simp only [entAncs, Cedar.Data.Set.elts] at hp
    cases hpar
    case sparse hpk => exact (PickET.ok (m := false) hpk).1 p hp
    case chainPick hpk => exact (PickET.ok (m := false) hpk).1 p hp
    case chainLast => rcases List.mem_singleton.mp hp with rfl; exact List.mem_cons_self
    case flat => cases hp
    all_goals exact absurd hr (by simp [OneParent])
  | enum _ _ _ _ _ _ _ _ ih => exact ⟨fun p hp => by simp [entAncs] at hp, ih⟩

theorem _root_.Cedar.Validation.Relational.SchemaGen.EntsF.std_count {m e d i r ks sks eks ats seen seenStd kinds ents}
    (h : EntsF m e d i r ks sks eks ats seen seenStd kinds ents) : (ancStats ents).2 = stdCount kinds := by
  induction h with
  | nil => rfl
  | std _ _ _ _ _ _ _ _ _ _ _ _ ih => simp [ancStats, stdCount, ih]
  | enum _ _ _ _ _ _ _ _ ih => simp [ancStats, stdCount, ih]


/-- The mean of a closure of the sparse worker's output: its depths' mean. -/
theorem meanAnc_closeAll {m e d i r ks sks eks ats kinds pre}
    (h : EntsF m e d i r ks sks eks ats [] [] kinds pre) (hr : OneParent r) (hnd : (kinds.map Prod.fst).Nodup)
    (s : Bool) :
    meanAnc (closeAll entAncs entWith s pre) =
      if stdCount kinds = 0 then 0 else (depSum entAncs (fun _ => 0) pre : ℝ) / stdCount kinds := by
  have hkeys : (pre.map Prod.fst).Nodup := by rw [h.keys]; exact hnd
  have hone := h.sparse_one hr
  have hgn : AncsNodup entAncs pre := fun q hq => by
    rcases hone q hq with h | ⟨p, h⟩ <;> rw [h] <;> simp
  have hsum := sum_length_closeAll setsAncs_ent s hkeys hgn hone (h.parentsIn hr)
  unfold meanAnc
  rw [ancStats_snd_closeAll, h.std_count, ancStats_fst, hsum]

theorem gen_entsF_sound' (m e d i : Bool) (r : HierMode) (ks sks eks ats seen seenStd : List EntityType)
    (kinds : List (EntityType × Bool)) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen
      (P := fun pre => EntsF m e d i r ks sks eks ats seen seenStd kinds pre) (G := SGen) s l)
      (fun pre => EntsF m e d i r ks sks eks ats seen seenStd kinds pre) :=
  (worker% gen SchemaGen.EntsF [12] sound) (s + 1) l s m e d i r ks sks eks ats seen seenStd kinds

/-- **Per schema, a standard type has on average at most `H_n - 1` ancestors**, `n` the skeleton's
types: over the closed sparse entities on a skeleton (and `0` without a standard type). -/
theorem entsAll_sparse_mean (f iS sz : Nat) (m e d i : Bool) (sk : Skeleton)
    (hlen : sk.kinds.length ≤ iS) (hnd : (sk.kinds.map Prod.fst).Nodup) :
    sexpect (entsAllGen (f + 1) iS sz m e d true i .sparse sk) (fun ents => ENNReal.ofReal (meanAnc ents)) ≤
      if stdCount sk.kinds = 0 then 0 else Gh sk.kinds.length := by
  have hE₀ := entsF_potential m e d i sk.ks sk.sks sk.eks sk.ats sk.kinds iS iS iS [] [] (fun _ => 0)
    hlen le_rfl (by simpa using hnd)
  simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, mul_zero, zero_add] at hE₀
  have hE : sexpect (entsFGen (iS + 1) iS iS m e d i .sparse sk.ks sk.sks sk.eks sk.ats [] [] sk.kinds)
      (fun out => ((depSum entAncs (fun _ => 0) out : ℕ) : ℝ≥0∞)) ≤
      (stdCount sk.kinds : ℝ≥0∞) * Gh sk.kinds.length := by
    rw [hE₀]
    have hb := pot_bound sk.kinds 0
    simp only [Mh, mul_zero, zero_add] at hb
    exact hb.trans ((stdCount_le_hsum sk.kinds 0).trans_eq (by rw [zero_add]))
  rw [entsAllGen, (worker% gen SchemaGen.EntsAll [7] eq_def)]
  rcases sz with _ | s <;>
  · rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      refine sok_bind_one_of_support (sok_gen_entsF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen) fun pre hpre => ?_
      have hkeys := (gen_entsF_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre hpre).keys
      exact sok_bind_one (sok_closeGen_ents true m (by simp only [id]; rw [hkeys]; exact hnd)) fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp), sexpect_bind]
    simp only [sexpect_bind, sexpect_pure]
    have hin : ∀ pre, Produces (BacktrackGenFor.gen (P := fun pre =>
        EntsF m e d i .sparse sk.ks sk.sks sk.eks sk.ats [] [] sk.kinds pre) (G := SGen) iS iS) pre →
        sexpect (BacktrackGenFor.gen (P := fun g' => CloseEnts true m (id pre) g') (G := SGen) iS iS)
          (fun ents => ENNReal.ofReal (meanAnc ents)) ≤
        (if stdCount sk.kinds = 0 then 0 else ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞) / stdCount sk.kinds) := by
      intro pre hp
      have hrel := gen_entsF_sound' _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre hp
      have hkeys : ((id pre).map Prod.fst).Nodup := by simp only [id]; rw [hrel.keys]; exact hnd
      refine le_trans (sexpect_mono_support fun ents hents => ?_)
        (le_of_eq (sexpect_const_sure (sok_closeGen_ents true m hkeys) fun _ => rfl))
      have hc := closeEnts_gen _ _ _ _ _ ents hents
      have hval : ∀ s, ENNReal.ofReal (meanAnc (closeAll entAncs entWith s pre)) =
          (if stdCount sk.kinds = 0 then 0 else ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞) / stdCount sk.kinds) := by
        intro s
        rw [meanAnc_closeAll hrel trivial hnd s]
        split
        · simp
        · rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero ‹_›), ENNReal.ofReal_natCast,
            ENNReal.ofReal_natCast]
      cases hc with
      | closeS => exact le_of_eq (hval true)
      | closeA => exact le_of_eq (hval false)
    refine le_trans (sexpect_mono_support hin) ?_
    split
    · rw [sexpect_const_sure (sok_gen_entsF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen) fun _ => rfl]
    · have hE' : sexpect (BacktrackGenFor.gen (P := fun pre =>
          EntsF m e d i .sparse sk.ks sk.sks sk.eks sk.ats [] [] sk.kinds pre) (G := SGen) iS iS)
          (fun out => ((depSum entAncs (fun _ => 0) out : ℕ) : ℝ≥0∞)) ≤
          (stdCount sk.kinds : ℝ≥0∞) * Gh sk.kinds.length := hE
      simp only [div_eq_mul_inv]
      rw [show (fun pre => ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞) * (stdCount sk.kinds : ℝ≥0∞)⁻¹) =
        fun pre => (stdCount sk.kinds : ℝ≥0∞)⁻¹ * ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞) from
        funext fun _ => mul_comm _ _, sexpect_mul_left]
      calc _ ≤ (stdCount sk.kinds : ℝ≥0∞)⁻¹ * ((stdCount sk.kinds : ℝ≥0∞) * Gh sk.kinds.length) := by
            gcongr
        _ = Gh sk.kinds.length := by
          rw [← mul_assoc, ENNReal.inv_mul_cancel (by exact_mod_cast ‹_›) (by simp), one_mul]


theorem stdCount_of_std : ∀ ks : List (EntityType × Bool), (∀ p ∈ ks, p.2 = false) →
    stdCount ks = ks.length
  | [], _ => rfl
  | (_, false) :: ks, hs => by
    simp only [stdCount, List.length_cons, stdCount_of_std ks fun q hq => hs q (List.mem_cons_of_mem _ hq)]
  | (_, true) :: ks, hs => absurd (hs _ List.mem_cons_self) (by simp)

/-- **Exactly, without enumerations.** Over the closed sparse entities on a skeleton of `n ≥ 1`
standard types, the mean number of ancestors is on average `(Gh 1 + … + Gh n) / n`, where
`Gh j = H_j - 1` is the `j`-th type's expected depth. -/
theorem entsAll_sparse_mean_exact (f iS sz : Nat) (m e d i : Bool) (sk : Skeleton)
    (hlen : sk.kinds.length ≤ iS) (hnd : (sk.kinds.map Prod.fst).Nodup)
    (hstd : ∀ p ∈ sk.kinds, p.2 = false) (hne : sk.kinds ≠ []) :
    sexpect (entsAllGen (f + 1) iS sz m e d true i .sparse sk) (fun ents => ENNReal.ofReal (meanAnc ents)) =
      Mh sk.kinds.length / sk.kinds.length := by
  have hN : stdCount sk.kinds = sk.kinds.length := stdCount_of_std sk.kinds hstd
  have hN0 : stdCount sk.kinds ≠ 0 := by rw [hN]; exact (List.length_pos_of_ne_nil hne).ne'
  have hE₀ := entsF_potential m e d i sk.ks sk.sks sk.eks sk.ats sk.kinds iS iS iS [] [] (fun _ => 0)
    hlen le_rfl (by simpa using hnd)
  simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, mul_zero, zero_add] at hE₀
  have hE : sexpect (entsFGen (iS + 1) iS iS m e d i .sparse sk.ks sk.sks sk.eks sk.ats [] [] sk.kinds)
      (fun out => ((depSum entAncs (fun _ => 0) out : ℕ) : ℝ≥0∞)) = Mh sk.kinds.length := by
    rw [hE₀]
    have h1 := pot_eq sk.kinds 0 hstd
    have h2 := hsum_add_Mh sk.kinds 0 hstd
    simp only [Mh, mul_zero, zero_add, add_zero] at h1 h2
    rw [h1, h2]
  rw [entsAllGen, (worker% gen SchemaGen.EntsAll [7] eq_def)]
  rcases sz with _ | s <;>
  · rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      refine sok_bind_one_of_support (sok_gen_entsF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen) fun pre hpre => ?_
      have hkeys := (gen_entsF_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre hpre).keys
      exact sok_bind_one (sok_closeGen_ents true m (by simp only [id]; rw [hkeys]; exact hnd)) fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp), sexpect_bind]
    simp only [sexpect_bind, sexpect_pure]
    have hin : ∀ pre, Produces (BacktrackGenFor.gen (P := fun pre =>
        EntsF m e d i .sparse sk.ks sk.sks sk.eks sk.ats [] [] sk.kinds pre) (G := SGen) iS iS) pre →
        sexpect (BacktrackGenFor.gen (P := fun g' => CloseEnts true m (id pre) g') (G := SGen) iS iS)
          (fun ents => ENNReal.ofReal (meanAnc ents)) =
        (stdCount sk.kinds : ℝ≥0∞)⁻¹ * ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞) := by
      intro pre hp
      have hrel := gen_entsF_sound' _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre hp
      have hkeys : ((id pre).map Prod.fst).Nodup := by simp only [id]; rw [hrel.keys]; exact hnd
      have hval : ∀ s, ENNReal.ofReal (meanAnc (closeAll entAncs entWith s pre)) =
          (stdCount sk.kinds : ℝ≥0∞)⁻¹ * ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞) := by
        intro s
        rw [meanAnc_closeAll hrel trivial hnd s, ite_eq_right hN0,
          ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hN0), ENNReal.ofReal_natCast,
          ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
      have hsure : sok (BacktrackGenFor.gen (P := fun g' => CloseEnts true m (id pre) g') (G := SGen) iS iS) = 1 :=
        sok_closeGen_ents true m hkeys
      rw [sexpect_congr_support' (f' := fun _ => (stdCount sk.kinds : ℝ≥0∞)⁻¹ *
          ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞)) (fun ents hents => by
        cases closeEnts_gen _ _ _ _ _ ents hents with
        | closeS => exact hval true
        | closeA => exact hval false), sexpect_const', hsure, one_mul]
    rw [sexpect_congr_support' hin, sexpect_mul_left]
    have hE' : sexpect (BacktrackGenFor.gen (P := fun pre =>
        EntsF m e d i .sparse sk.ks sk.sks sk.eks sk.ats [] [] sk.kinds pre) (G := SGen) iS iS)
        (fun out => ((depSum entAncs (fun _ => 0) out : ℕ) : ℝ≥0∞)) = Mh sk.kinds.length := hE
    rw [hE', hN, div_eq_mul_inv, mul_comm]

theorem gen_entsAll_sound (m e d c i : Bool) (r : HierMode) (sk : Skeleton) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun ents => EntsAll m e d c i r sk ents) (G := SGen) s l)
      (fun ents => EntsAll m e d c i r sk ents) :=
  (worker% gen SchemaGen.EntsAll [7] sound) (s + 1) l s m e d c i r sk

theorem _root_.Cedar.Validation.Relational.SchemaGen.EntsAll.std_count {m e d c i r sk ents}
    (h : EntsAll m e d c i r sk ents) : (ancStats ents).2 = stdCount sk.kinds := by
  cases h
  case mk pre hpre hclose =>
    cases hclose with
    | keep => exact hpre.std_count
    | closeS => rw [ancStats_snd_closeAll]; exact hpre.std_count
    | closeA => rw [ancStats_snd_closeAll]; exact hpre.std_count

/-- **Sparse hierarchies are logarithmic, for the generator.** At `wfRest` with `closed`, over the
schemas generated in the sparse mode with a standard type, a standard type has on average at most
`H_l - 1` ancestors, `l` the leaf size. -/
theorem genTypeEnvF_sparse_mean (m a e i : Bool) (b s l : Nat) :
    sexpect (BacktrackGenFor.gen
        (P := fun p : HierMode × TypeEnv => GenTypeEnvF m a e true true i p.1 b p.2) (G := SGen) s l)
        (fun p => if p.1 = .sparse then ENNReal.ofReal (meanAnc p.2.ets.toList) else 0) ≤
      Gh l * sprob (BacktrackGenFor.gen
        (P := fun p : HierMode × TypeEnv => GenTypeEnvF m a e true true i p.1 b p.2) (G := SGen) s l)
        {p | p.1 = .sparse ∧ 1 ≤ (ancStats p.2.ets.toList).2} := by
  change MeanLeW (genTypeEnvFGen (s + 1) l s m a e true true i b) _ _ (Gh l)
  rw [genTypeEnvFGen, (worker% gen SchemaGen.GenTypeEnvF [6, 8] eq_def)]
  rcases s with _ | s <;>
  · refine meanLeW_backtrack fun p hp => ?_
    simp only [List.mem_singleton] at hp
    subst hp
    refine meanLeW_bind_const fun r => meanLeW_bind_support fun sk hsk => meanLeW_bind_const fun p => ?_
    rcases p with ⟨acts, reqty⟩
    have hS := gen_skelF_sound _ _ _ _ _ _ sk hsk
    have hlen := skelF_len _ _ _ _ _ _ _ sk hsk
    have hinv := hS.inv
    have hnd : (sk.kinds.map Prod.fst).Nodup := by rw [hinv.kinds_keys]; exact hinv.ks_nodup
    unfold MeanLeW
    simp only [sexpect_bind, sexpect_pure, Cedar.Data.Map.toList, id]
    by_cases hr : r = .sparse
    · subst hr
      simp only [ite_true]
      have hsok := sok_entsAll l l l m e true true i .sparse sk hlen.1 hnd
      have hmean := entsAll_sparse_mean l l l m e true i sk hlen.1 hnd
      refine le_trans hmean (le_trans ?_ (mul_le_mul' le_rfl (le_trans (le_of_eq
        (sexpect_const_sure hsok (c := if 1 ≤ stdCount sk.kinds then 1 else 0) (fun _ => rfl)).symm)
        (sexpect_mono_support fun ents hents => ?_))))
      · split <;> split
        · omega
        · simp
        · simpa using Gh_mono hlen.1
        · omega
      · have hN := (gen_entsAll_sound _ _ _ _ _ _ _ _ _ ents hents).std_count
        simp only [Set.indicator, Set.mem_ofPred_eq, true_and, hN, Pi.one_apply]
        exact le_rfl
    · simp only [hr, ite_false]
      exact le_of_eq_of_le (by simpa using sexpect_const' _ 0) zero_le

/-! ## A witness: one standard type and one action -/

private def wA : EntityType := ⟨"A", []⟩
private def wT : EntityType := ⟨"Action", []⟩
private def wU : EntityUID := ⟨wT, "a"⟩
private def wSk : Skeleton := ⟨[wA], [(wA, false)], [wA], [], [wU], [wT], [(wU, 0)]⟩

theorem witness_skel : SkelF true true true true wSk := by
  have hn : NamesF true true true [wA] := by
    have h1 := KeyArrET.sortT [wA]
    have h2 := ShadowArrET.strictT (List.canonicalize id [wA])
    rw [show List.canonicalize id [wA] = [wA] by decide] at h1 h2
    rw [show unshadowET [wA] = [wA] by decide] at h2
    exact .mk _ _ _ _ [wA] [wA] (.consT _ _ _ (.ident _ _ (by decide)) (.nilF _)) h1 h2
  have hu : UidsF true true true true [wA] [wU] [wT] [(wU, 0)] := by
    have h1 := KeyArrUID.sortT [wU]
    have h2 := ShadowArrUID.strictT (List.canonicalize id [wU])
    rw [show List.canonicalize id [wU] = [wU] by decide] at h1 h2
    rw [show unshadowUID [wU] = [wU] by decide] at h2
    refine .mk _ _ _ _ _ _ _ _ [wU] [wU] (.consT _ _ _ wT "a" _ (.mk _ _ _ _ (.action _ _ (by decide))
      (.strict _ _ _ (.cons _ _ _ (by decide) (.nil _)))) (.nilF _ _ _)) h1 h2 (.cons _ _ _ _ .nil) (.cons _ _ _ _ _ (by decide) (.nil _))
  exact .mk _ _ _ _ _ _ _ _ _ _ _ hn (.cons _ _ _ _ .std .nil) (.std _ _ _ .nil) (.std _ _ _ .nil) hu


private def wPre : List (EntityType × EntitySchemaEntry) :=
  [(wA, .standard ⟨Cedar.Data.Set.mk [], Cedar.Data.Map.mk [], .none⟩)]

theorem witness_ents :
    EntsAll true true true true true .sparse wSk (closeAll entAncs entWith true wPre) := by
  have hrec : RecTyF true true true true [wA] [wT] [] := by
    have := AttrArr.sortTT ([] : List (Attr × QualifiedType))
    rw [show List.canonicalize Prod.fst ([] : List (Attr × QualifiedType)) = [] by rfl] at this
    exact .mk _ [] .nil this
  refine .mk _ wPre ?_ (.closeS _ _ _ (by decide))
  exact .std _ _ wA [] [] [] .none [] (.sparse _ _ _ _ _ _ _ _ (.mk _ 0 _ (by decide)
    (.none _))) hrec .none (.nil _ _)

private def wReq : RequestType := ⟨wA, wU, wA, Cedar.Data.Map.mk []⟩
private def wAct : ActionSchemaEntry :=
  ⟨Cedar.Data.Set.mk [wA], Cedar.Data.Set.mk [wA], Cedar.Data.Set.mk [], Cedar.Data.Map.mk []⟩

theorem witness_applies (n : Nat) : AppliesNEF true true true [wA] [wT] (n + 1) [wA] := by
  have h := SetArrET.sortT [wA]
  rw [show List.canonicalize id [wA] = [wA] by decide] at h
  exact .mk _ _ _ _ _ _ _ [wA] (.mk _ _ _ _ n wA [] (.entTT _ _ _ (.here _ _)) (.nil _ _ _ _ _)) h

theorem witness_acts (n : Nat) :
    ActsAllR true true true .sparse wSk (n + 1) (closeAll actAncs actWith true [(wU, wAct)]) wReq := by
  have hrec : RecTyF true true true true [wA] [wT] [] := by
    have := AttrArr.sortTT ([] : List (Attr × QualifiedType))
    rw [show List.canonicalize Prod.fst ([] : List (Attr × QualifiedType)) = [] by rfl] at this
    exact .mk _ [] .nil this
  refine .mk _ _ [(wU, wAct)] ?_ (.closeS _ _ _ (by decide) (by decide))
  have h := ActsR.request (m := true) (a := true) (d := true) (i := true) (r := .sparse) (ks := [wA])
    (ats := [wT]) (uids := [wU]) (ranked := [(wU, 0)]) (n + 1) wU 0 [] [wA] wA [wA] wA [] [] []
    (witness_applies n) (.here _ _) (by simpa using witness_applies n) (.here _ _)
    (.sparseLowerT _ _ _ _ _ _ (.mk _ 0 _ (by decide) (.none _))) hrec (.nil _)
  exact h

/-- **A sparse schema with a standard type.** -/
theorem witness_sparse (n : Nat) :
    GenTypeEnvF true true true true true true .sparse (n + 1)
      ⟨Cedar.Data.Map.mk (closeAll entAncs entWith true wPre),
        Cedar.Data.Map.mk (closeAll actAncs actWith true [(wU, wAct)]), wReq⟩ :=
  .decl _ _ _ _ _ _ _ _ _ _ wSk .sparse witness_skel witness_ents (witness_acts n)


theorem sprob_ne_zero_of_produces' {A : Type} {g : SGen A} {E : Set A} {x : A} (h : Produces g x)
    (hx : x ∈ E) : sprob g E ≠ 0 := by
  unfold sprob sexpect
  exact (SPMF.expect_pos_iff.mpr ⟨_, h, by simp [succVal, Set.indicator_of_mem hx]⟩).ne'

/-- **The sparse mode has standard types, with positive probability**, at every large enough size and
leaf size, given a request environment in the budget. -/
theorem genTypeEnvF_sparse_pos (b : Nat) (hb : 1 ≤ b) : ∃ k, ∀ s l, k ≤ s → k ≤ l →
    sprob (BacktrackGenFor.gen (P := fun p : HierMode × TypeEnv =>
        GenTypeEnvF true true true true true true p.1 b p.2) (G := SGen) s l)
      {p | p.1 = .sparse ∧ 1 ≤ (ancStats p.2.ets.toList).2} ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  obtain ⟨k, hk⟩ := genTypeEnvF_instance_complete _ _ _ _ _ _ _ _ _ (witness_sparse n)
  refine ⟨k, fun s l hs hl => sprob_ne_zero_of_produces' (hk s l hs hl) ⟨rfl, ?_⟩⟩
  show 1 ≤ (ancStats (closeAll entAncs entWith true wPre)).2
  rw [ancStats_snd_closeAll]; decide

/-! ## Chains -/

/-- The chain pick from no earlier name: none. -/
theorem sexpect_parentsF_chain_nil (m d : Bool) (ks sks eks seenStd : List EntityType)
    (s l : Nat) (φ : List EntityType → ℝ≥0∞) :
    sexpect (BacktrackGenFor.gen
      (P := fun ps => SchemaGen.ParentsF .chain m d ks sks eks [] seenStd ps) (G := SGen) s l) φ = φ [] := by
  show sexpect (parentsFGen (s + 1) l s .chain m d ks sks eks [] seenStd) φ = _
  rw [parentsFGen, (worker% gen SchemaGen.ParentsF [8] eq_def)]
  rcases s with _ | s <;>
  · simp only
    rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      exact sok_bind_one (sok_run_pickET []) fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights,
      sexpect_bind, sexpect_pure]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp), sexpect_run_pickET]
    simp

/-- **The chain pick, at least:** the name just before, seven times in eight. -/
theorem sexpect_parentsF_chain_ge (m d : Bool) (ks sks eks : List EntityType) (x : EntityType)
    (seen seenStd : List EntityType) (s l : Nat) (φ : List EntityType → ℝ≥0∞) :
    7 / 8 * φ [x] ≤ sexpect (BacktrackGenFor.gen
      (P := fun ps => SchemaGen.ParentsF .chain m d ks sks eks (x :: seen) seenStd ps) (G := SGen) s l) φ := by
  show _ ≤ sexpect (parentsFGen (s + 1) l s .chain m d ks sks eks (x :: seen) seenStd) φ
  rw [parentsFGen, (worker% gen SchemaGen.ParentsF [8] eq_def)]
  rcases s with _ | s <;>
  · simp only
    rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      exact ⟨sok_pure _, sok_bind_one (sok_run_pickET _) fun _ => sok_pure _⟩)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights,
      sexpect_pure]
    calc 7 / 8 * φ [x] = (28 : ℝ≥0∞) * φ [x] / 32 := by
          rw [show (7 / 8 : ℝ≥0∞) = 28 / 32 by
            rw [ENNReal.div_eq_div_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)]; norm_num,
            ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
      _ ≤ _ := by
          gcongr
          · exact le_self_add
          · norm_num

/-- The mean over closed one-parent entities: the depths' sum over the standard types. -/
theorem entsAll_meanAnc_eq (f iS sz : Nat) (m e d i : Bool) (r : HierMode) (hr : OneParent r) (sk : Skeleton)
    (hlen : sk.kinds.length ≤ iS) (hnd : (sk.kinds.map Prod.fst).Nodup) (hN0 : stdCount sk.kinds ≠ 0) :
    sexpect (entsAllGen (f + 1) iS sz m e d true i r sk) (fun ents => ENNReal.ofReal (meanAnc ents)) =
      (stdCount sk.kinds : ℝ≥0∞)⁻¹ * sexpect (BacktrackGenFor.gen (P := fun pre =>
        EntsF m e d i r sk.ks sk.sks sk.eks sk.ats [] [] sk.kinds pre) (G := SGen) iS iS)
        (fun out => ((depSum entAncs (fun _ => 0) out : ℕ) : ℝ≥0∞)) := by
  rw [entsAllGen, (worker% gen SchemaGen.EntsAll [7] eq_def)]
  rcases sz with _ | s <;>
  · rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      refine sok_bind_one_of_support (sok_gen_entsF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen) fun pre hpre => ?_
      have hkeys := (gen_entsF_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre hpre).keys
      exact sok_bind_one (sok_closeGen_ents true m (by simp only [id]; rw [hkeys]; exact hnd)) fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp), sexpect_bind]
    simp only [sexpect_bind, sexpect_pure]
    rw [← sexpect_mul_left]
    refine sexpect_congr_support' fun pre hp => ?_
    have hrel := gen_entsF_sound' _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre hp
    have hkeys : ((id pre).map Prod.fst).Nodup := by simp only [id]; rw [hrel.keys]; exact hnd
    have hval : ∀ s, ENNReal.ofReal (meanAnc (closeAll entAncs entWith s pre)) =
        (stdCount sk.kinds : ℝ≥0∞)⁻¹ * ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞) := by
      intro s
      rw [meanAnc_closeAll hrel hr hnd s, ite_eq_right hN0,
        ENNReal.ofReal_div_of_pos (by exact_mod_cast Nat.pos_of_ne_zero hN0), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
    have hsure : sok (BacktrackGenFor.gen (P := fun g' => CloseEnts true m (id pre) g') (G := SGen) iS iS) = 1 :=
      sok_closeGen_ents true m hkeys
    rw [sexpect_congr_support' (f' := fun _ => (stdCount sk.kinds : ℝ≥0∞)⁻¹ *
        ((depSum entAncs (fun _ => 0) pre : ℕ) : ℝ≥0∞)) (fun ents hents => by
      cases closeEnts_gen _ _ _ _ _ ents hents with
      | closeS => exact hval true
      | closeA => exact hval false), sexpect_const', hsure, one_mul]

/-- `7 (1 - (7/8)^r)`, the expected depth `r` types into a chain. -/
noncomputable def βc : ℕ → ℝ≥0∞
  | 0 => 0
  | r + 1 => 7 / 8 * (1 + βc r)

/-- `βc 1 + … + βc m`. -/
noncomputable def γc : ℕ → ℝ≥0∞
  | 0 => 0
  | r + 1 => γc r + βc (r + 1)

/-- **The chain potential, at least.** In the chain mode, after a name `x` of depth `D x`, the depths
drawn for `n` more standard types are on average at least `βc n · D x + γc n`. -/
theorem entsF_chain_low (m e d i : Bool) (ks sks eks ats : List EntityType) :
    ∀ (kinds : List (EntityType × Bool)) (f iS sz : Nat) (x : EntityType) (seen seenStd : List EntityType)
      (D : EntityType → ℕ),
    kinds.length ≤ sz → sz ≤ f → (x :: seen ++ kinds.map Prod.fst).Nodup → (∀ p ∈ kinds, p.2 = false) →
    βc kinds.length * (D x : ℝ≥0∞) + γc kinds.length ≤
      sexpect (entsFGen (f + 1) iS sz m e d i .chain ks sks eks ats (x :: seen) seenStd kinds)
        (fun out => (depSum entAncs D out : ℝ≥0∞))
  | [], _, _, _, _, _, _, _, _, _, _, _ => by simp [βc, γc]
  | (y, true) :: kinds, _, _, _, _, _, _, _, _, _, _, hs => absurd (hs _ List.mem_cons_self) (by simp)
  | (y, false) :: kinds, f, iS, sz, x, seen, seenStd, D, hl, hf, hnd, hs => by
    obtain ⟨s, rfl⟩ : ∃ s, sz = s + 1 := ⟨sz - 1, by simp at hl; omega⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have hl' : kinds.length ≤ s := by simp at hl; omega
    have hnd' : (y :: x :: seen ++ kinds.map Prod.fst).Nodup :=
      List.perm_middle.nodup_iff.mp (by simpa using hnd)
    have hW := sok_entsF kinds f iS s m e d i .chain ks sks eks ats (y :: x :: seen) (y :: seenStd) hl' (by omega)
    have hPA := sok_parentsF iS iS iS .chain m d ks sks eks (x :: seen) seenStd
    rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]
    simp only [List.filterMap_cons, List.filterMap_nil, Bool.false_eq_true, ↓reduceIte]
    rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      exact sok_bind_one (sok_gen_recTyF _ _ _ _ _ _ _ _) fun _ =>
        sok_bind_one (sok_tagsF _ _ _ _ _ _ _ _) fun _ =>
        sok_bind_one hPA fun _ => sok_bind_one hW fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
      Specimen.Backtrack.sumWeights]
    simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, div_one]
    simp only [sexpect_bind, sexpect_pure, depSum, depStep_std, Nat.cast_add]
    simp only [sexpect_add_const hW]
    rw [sexpect_const_sure (sok_gen_recTyF _ _ _ _ _ _ _ _) fun _ =>
      sexpect_const_sure (sok_gen_tagsF _ _ _ _ _ _ _) fun _ => rfl]
    set b' := βc kinds.length
    set g' := γc kinds.length
    have ih : ∀ v : ℕ, b' * (v : ℝ≥0∞) + g' ≤
        sexpect (entsFGen (f + 1) iS s m e d i .chain ks sks eks ats (y :: x :: seen) (y :: seenStd) kinds)
          (fun out => (depSum entAncs (Function.update D y v) out : ℝ≥0∞)) := by
      intro v
      have := entsF_chain_low m e d i ks sks eks ats kinds f iS s y (x :: seen) (y :: seenStd)
        (Function.update D y v) hl' (by omega) hnd' fun p hp => hs p (List.mem_cons_of_mem _ hp)
      simpa only [Function.update_self] using this
    calc βc ((y, false) :: kinds).length * (D x : ℝ≥0∞) + γc ((y, false) :: kinds).length
        = 7 / 8 * ((1 + b') * ((D x : ℝ≥0∞) + 1)) + g' := by
          simp only [List.length_cons, βc, γc, b', g']; ring
      _ ≤ sexpect (BacktrackGenFor.gen
            (P := fun ps => SchemaGen.ParentsF .chain m d ks sks eks (x :: seen) seenStd ps) (G := SGen) iS iS)
            (fun ps => (1 + b') * (dOf D ps : ℝ≥0∞)) + g' := by
          gcongr
          have := sexpect_parentsF_chain_ge m d ks sks eks x seen seenStd iS iS
            (fun ps => (1 + b') * (dOf D ps : ℝ≥0∞))
          simpa [dOf] using this
      _ = sexpect (BacktrackGenFor.gen
            (P := fun ps => SchemaGen.ParentsF .chain m d ks sks eks (x :: seen) seenStd ps) (G := SGen) iS iS)
            (fun ps => (1 + b') * (dOf D ps : ℝ≥0∞) + g') := (sexpect_add_const' hPA _ _).symm
      _ ≤ _ := sexpect_mono _ fun ps => by
          calc (1 + b') * (dOf D ps : ℝ≥0∞) + g' = (dOf D ps : ℝ≥0∞) + (b' * (dOf D ps : ℝ≥0∞) + g') := by ring
            _ ≤ _ := by gcongr; exact ih _

/-- From no names, the first type has no parent; the rest, by the chain potential. -/
theorem entsF_chain_top (m e d i : Bool) (ks sks eks ats : List EntityType)
    (x : EntityType) (kinds : List (EntityType × Bool)) (f iS sz : Nat) (seenStd : List EntityType)
    (hl : kinds.length + 1 ≤ sz) (hf : sz ≤ f) (hnd : (x :: kinds.map Prod.fst).Nodup)
    (hs : ∀ p ∈ kinds, p.2 = false) :
    γc kinds.length ≤
      sexpect (entsFGen (f + 1) iS sz m e d i .chain ks sks eks ats [] seenStd ((x, false) :: kinds))
        (fun out => (depSum entAncs (fun _ => 0) out : ℝ≥0∞)) := by
  obtain ⟨s, rfl⟩ : ∃ s, sz = s + 1 := ⟨sz - 1, by omega⟩
  obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
  have hl' : kinds.length ≤ s := by omega
  have hW := sok_entsF kinds f iS s m e d i .chain ks sks eks ats [x] (x :: seenStd) hl' (by omega)
  have hPA := sok_parentsF iS iS iS .chain m d ks sks eks [] seenStd
  rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]
  simp only [List.filterMap_cons, List.filterMap_nil, Bool.false_eq_true, ↓reduceIte]
  rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
    simp only [List.mem_singleton, forall_eq]
    exact sok_bind_one (sok_gen_recTyF _ _ _ _ _ _ _ _) fun _ =>
      sok_bind_one (sok_tagsF _ _ _ _ _ _ _ _) fun _ =>
      sok_bind_one hPA fun _ => sok_bind_one hW fun _ => sok_pure _)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Specimen.Backtrack.sumWeights]
  simp only [Nat.cast_ofNat, Nat.cast_one, one_mul, div_one]
  simp only [sexpect_bind, sexpect_pure, depSum, depStep_std, Nat.cast_add]
  simp only [sexpect_add_const hW]
  rw [sexpect_const_sure (sok_gen_recTyF _ _ _ _ _ _ _ _) fun _ =>
    sexpect_const_sure (sok_gen_tagsF _ _ _ _ _ _ _) fun _ => rfl, sexpect_parentsF_chain_nil]
  have := entsF_chain_low m e d i ks sks eks ats kinds f iS s x [] (x :: seenStd)
    (Function.update (fun _ => 0) x (dOf (fun _ => 0) [])) hl' (by omega) (by simpa using hnd) hs
  simp only [dOf, Function.update_self, Nat.cast_zero, mul_zero, zero_add] at this ⊢
  exact this

theorem βc_eq : ∀ r : ℕ, βc r = ENNReal.ofReal (7 - 7 * (7 / 8 : ℝ) ^ r)
  | 0 => by simp [βc]
  | r + 1 => by
    rw [βc, βc_eq r]
    have h1 : (0 : ℝ) ≤ 7 - 7 * (7 / 8 : ℝ) ^ r := by
      have : (7 / 8 : ℝ) ^ r ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith
    rw [show (1 : ℝ≥0∞) = ENNReal.ofReal 1 by simp, ← ENNReal.ofReal_add (by norm_num) h1,
      show (7 / 8 : ℝ≥0∞) = ENNReal.ofReal (7 / 8) by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring

theorem γc_nonneg_real (m : ℕ) : (0 : ℝ) ≤ 7 * m - 49 + 49 * (7 / 8 : ℝ) ^ m := by
  have hb := one_add_mul_le_pow (a := (-1 / 8 : ℝ)) (by norm_num) m
  have : (1 + -1 / 8 : ℝ) = 7 / 8 := by norm_num
  rw [this] at hb
  nlinarith [hb]

theorem γc_eq (m : ℕ) : γc m = ENNReal.ofReal (7 * m - 49 + 49 * (7 / 8 : ℝ) ^ m) := by
  induction m with
  | zero => simp [γc]
  | succ m ih =>
    rw [γc, ih, βc_eq, ← ENNReal.ofReal_add (γc_nonneg_real m) (by
      have : (7 / 8 : ℝ) ^ (m + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      linarith)]
    congr 1; push_cast; ring

/-- `γc m ≥ 7m - 49`. -/
theorem γc_ge (m : ℕ) : ENNReal.ofReal (7 * m - 49) ≤ γc m := by
  rw [γc_eq]
  have : (0 : ℝ) ≤ 49 * (7 / 8 : ℝ) ^ m := by positivity
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- **Chains are deep, closely.** Over the closed chain-mode entities on a skeleton of `n ≥ 1`
standard types, the mean number of ancestors is on average at least `γc (n - 1) / n`, that is
`(7 (n - 1) - 49 (1 - (7/8)^(n-1))) / n` (`γc_eq`): about `1.2`, `2.4` and `3.3` at `n = 4, 8, 12`. -/
theorem entsAll_chain_mean_ge_γc (f iS sz : Nat) (m e d i : Bool) (sk : Skeleton)
    (hlen : sk.kinds.length ≤ iS) (hnd : (sk.kinds.map Prod.fst).Nodup)
    (hstd : ∀ p ∈ sk.kinds, p.2 = false) (hne : sk.kinds ≠ []) :
    (sk.kinds.length : ℝ≥0∞)⁻¹ * γc (sk.kinds.length - 1) ≤
      sexpect (entsAllGen (f + 1) iS sz m e d true i .chain sk) (fun ents => ENNReal.ofReal (meanAnc ents)) := by
  have hN : stdCount sk.kinds = sk.kinds.length := stdCount_of_std sk.kinds hstd
  have hN0 : stdCount sk.kinds ≠ 0 := by rw [hN]; exact (List.length_pos_of_ne_nil hne).ne'
  rw [entsAll_meanAnc_eq f iS sz m e d i .chain trivial sk hlen hnd hN0, hN]
  obtain ⟨⟨x, b⟩, rest, hk⟩ := List.exists_cons_of_ne_nil hne
  have hb : b = false := hstd _ (by rw [hk]; exact List.mem_cons_self)
  subst hb
  have hlow := entsF_chain_top m e d i sk.ks sk.sks sk.eks sk.ats x rest iS iS iS []
    (by rw [hk] at hlen; simpa using hlen) le_rfl (by rw [hk] at hnd; simpa using hnd)
    (fun p hp => hstd p (by rw [hk]; exact List.mem_cons_of_mem _ hp))
  rw [← hk] at hlow
  rw [show sk.kinds.length - 1 = rest.length by rw [hk]; simp]
  gcongr
  exact hlow

/-- **Chains are deep.** Over the closed chain-mode entities on a skeleton of `n ≥ 1` standard
types, a standard type has on average at least `7 - 56/n` ancestors (the bound for `γc (n - 1) / n`,
against `H_n - 1` in the sparse mode). -/
theorem entsAll_chain_mean_ge (f iS sz : Nat) (m e d i : Bool) (sk : Skeleton)
    (hlen : sk.kinds.length ≤ iS) (hnd : (sk.kinds.map Prod.fst).Nodup)
    (hstd : ∀ p ∈ sk.kinds, p.2 = false) (hne : sk.kinds ≠ []) :
    ENNReal.ofReal (7 - 56 / sk.kinds.length) ≤
      sexpect (entsAllGen (f + 1) iS sz m e d true i .chain sk) (fun ents => ENNReal.ofReal (meanAnc ents)) := by
  have hN : stdCount sk.kinds = sk.kinds.length := stdCount_of_std sk.kinds hstd
  have hN0 : stdCount sk.kinds ≠ 0 := by rw [hN]; exact (List.length_pos_of_ne_nil hne).ne'
  rw [entsAll_meanAnc_eq f iS sz m e d i .chain trivial sk hlen hnd hN0, hN]
  obtain ⟨⟨x, b⟩, rest, hk⟩ := List.exists_cons_of_ne_nil hne
  have hb : b = false := hstd _ (by rw [hk]; exact List.mem_cons_self)
  subst hb
  have hlow := entsF_chain_top m e d i sk.ks sk.sks sk.eks sk.ats x rest iS iS iS []
    (by rw [hk] at hlen; simpa using hlen) le_rfl (by rw [hk] at hnd; simpa using hnd)
    (fun p hp => hstd p (by rw [hk]; exact List.mem_cons_of_mem _ hp))
  rw [← hk] at hlow
  have hn : (sk.kinds.length : ℝ) = rest.length + 1 := by rw [hk]; simp
  have hpos : (0 : ℝ) < sk.kinds.length := by rw [hn]; positivity
  calc ENNReal.ofReal (7 - 56 / sk.kinds.length)
      = (sk.kinds.length : ℝ≥0∞)⁻¹ * ENNReal.ofReal (7 * rest.length - 49) := by
        rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_inv_of_pos hpos,
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [hn]; field_simp; ring
    _ ≤ (sk.kinds.length : ℝ≥0∞)⁻¹ * γc rest.length := by gcongr; exact γc_ge _
    _ ≤ _ := by gcongr; exact hlow

end Cedar.Validation.Relational.SchemaGen.SureF

#print axioms Cedar.Validation.Relational.SchemaGen.SureF.entsF_potential
#print axioms Cedar.Validation.Relational.SchemaGen.SureF.genTypeEnvF_sparse_mean
#print axioms Cedar.Validation.Relational.SchemaGen.SureF.genTypeEnvF_sparse_pos
#print axioms Cedar.Validation.Relational.SchemaGen.SureF.entsAll_sparse_mean_exact
#print axioms Cedar.Validation.Relational.SchemaGen.SureF.entsAll_chain_mean_ge
