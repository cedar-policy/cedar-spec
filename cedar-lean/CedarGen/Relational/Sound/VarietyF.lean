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

import CedarGen.Relational.Sound.SparseMeanF

/-! # Schemas are varied

The request's action draws its principal types as one type and, with weight `7` against `4`, more,
each uniformly among the entity types (`appliesNEF_few_le`): with at least two entity types, it has
a single principal type at most `15/22` of the time. Over the actions, placing the request or an
action before it (`actsR_few`), so are there fewer than two request environments. -/

namespace Cedar.Validation.Relational.SchemaGen.SureF
open Specimen.Correctness Specimen.Backtrack Cedar.Spec Cedar.Validation
open Specimen.Correctness Basalt ENNReal

/-! ## The request's principal types -/

/-- With `wfRest` and `idents`, a reference is a uniformly chosen entity type. -/
theorem sexpect_refIf_tt (ks ats : List EntityType) (h : ks ≠ []) (s l : Nat) (φ : EntityType → ℝ≥0∞) :
    sexpect (BacktrackGenFor.gen (P := fun x => SchemaGen.RefIf true true ks ats x) (G := SGen) s l) φ =
      (ks.map φ).sum / ks.length := by
  show sexpect (refIfGen (s + 1) l s true true ks ats) φ = _
  rw [refIfGen, (worker% gen SchemaGen.RefIf [4] eq_def)]
  rcases s with _ | s <;>
  · simp only
    rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      exact sok_bind_one (sok_gen_defined_ne ks h _ _) fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights,
      sexpect_bind, sexpect_pure]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp), sexpect_gen_defined ks h]

theorem sum_ite_eq_le_one {α : Type} [DecidableEq α] (x : α) :
    ∀ (ks : List α), ks.Nodup → (ks.map fun y => if y = x then (1 : ℝ≥0∞) else 0).sum ≤ 1
  | [], _ => by simp
  | k :: ks, h => by
    rw [List.nodup_cons] at h
    simp only [List.map_cons, List.sum_cons]
    by_cases hk : k = x
    · subst hk
      have h0 : (ks.map fun y => if y = k then (1 : ℝ≥0∞) else 0).sum = 0 :=
        List.sum_eq_zero fun a ha => by
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ha
          simp only [ite_eq_right_iff, one_ne_zero, imp_false]
          rintro rfl; exact h.1 hy
      simp [h0]
    · simp only [hk, ↓reduceIte, zero_add]
      exact sum_ite_eq_le_one x ks h.2

/-- The chance of a uniformly chosen entity type being `x`: at most one over their number. -/
theorem refIf_eq_le (ks ats : List EntityType) (h : ks ≠ []) (hnd : ks.Nodup) (s l : Nat) (x : EntityType) :
    sexpect (BacktrackGenFor.gen (P := fun y => SchemaGen.RefIf true true ks ats y) (G := SGen) s l)
      (fun y => if y = x then 1 else 0) ≤ (ks.length : ℝ≥0∞)⁻¹ := by
  rw [sexpect_refIf_tt ks ats h, div_eq_mul_inv]
  have : (ks.map fun y => if y = x then (1 : ℝ≥0∞) else 0).sum ≤ 1 := sum_ite_eq_le_one x ks hnd
  calc _ ≤ 1 * (ks.length : ℝ≥0∞)⁻¹ := by gcongr
    _ = _ := one_mul _


/-- The tail of the principal types is empty, or starts with `x`: at most `(4 + 7/k)/11`. -/
theorem appliesBounded_head_le (ks ats : List EntityType) (hks : ks ≠ []) (hnd : ks.Nodup) (n s l : Nat)
    (hn : 1 ≤ n) (hs : 1 ≤ s) (x : EntityType) :
    sexpect (BacktrackGenFor.gen (P := fun xs => SchemaGen.AppliesBounded true true ks ats n xs) (G := SGen) s l)
      (fun xs => if xs = [] ∨ xs.head? = some x then 1 else 0) ≤ (4 + 7 * (ks.length : ℝ≥0∞)⁻¹) / 11 := by
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show sexpect (appliesBoundedGen (s + 1 + 1) l (s + 1) true true ks ats (n + 1)) _ ≤ _
  rw [appliesBoundedGen, (worker% gen SchemaGen.AppliesBounded [5] eq_def)]
  simp only
  have hR := sok_gen_refIf_true true ks ats (.inl hks) l l
  have hrec := sok_appliesBounded s l s true true ks ats n
  rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨sok_pure _, sok_bind_one hR fun _ => sok_bind_one hrec fun _ => sok_pure _⟩)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights,
    sexpect_bind, sexpect_pure, true_or, ↓reduceIte, reduceCtorEq, false_or, List.head?_cons,
    Option.some.injEq, mul_one]
  rw [show (fun y => sexpect (appliesBoundedGen (s + 1) l s true true ks ats n)
      (fun ys => if y = x then (1 : ℝ≥0∞) else 0)) = fun y => if y = x then 1 else 0 from
    funext fun y => sexpect_const_sure hrec fun _ => rfl]
  have hE := refIf_eq_le ks ats hks hnd l l x
  norm_num
  gcongr


/-- Two different principal types survive the arrangement. -/
theorem few_canon {x : EntityType} {xs : List EntityType} (h : (List.canonicalize id (x :: xs)).length < 2) :
    xs = [] ∨ xs.head? = some x := by
  rcases xs with _ | ⟨y, ys⟩
  · exact .inl rfl
  · refine .inr ?_
    simp only [List.head?_cons, Option.some.injEq]
    by_contra hyx
    have hle : [x, y].length ≤ (List.canonicalize id (x :: y :: ys)).length :=
      length_le_of_nodup_sub (by simp [Ne.symm hyx]) fun z hz => by
        rw [mem_canonicalize]
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hz
        rcases hz with rfl | rfl <;> simp
    simp at hle; omega

/-- The event on the drawn principal types, before they are arranged. -/
def headSame : List EntityType → Prop
  | x :: xs => xs = [] ∨ xs.head? = some x
  | [] => True

instance : DecidablePred headSame := fun raw => by
  cases raw <;> unfold headSame <;> infer_instance

theorem appliesNE_headSame_le (ks ats : List EntityType) (hks : ks ≠ []) (hnd : ks.Nodup) (n s l : Nat)
    (hn : 2 ≤ n) (hl : 1 ≤ l) :
    sexpect (BacktrackGenFor.gen (P := fun raw => SchemaGen.AppliesNE true true ks ats n raw) (G := SGen) s l)
      (fun raw => if headSame raw then 1 else 0) ≤ (4 + 7 * (ks.length : ℝ≥0∞)⁻¹) / 11 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  show sexpect (appliesNEGen (s + 1) l s true true ks ats (n + 1)) _ ≤ _
  rw [appliesNEGen, (worker% gen SchemaGen.AppliesNE [5] eq_def)]
  have hR := sok_gen_refIf_true true ks ats (.inl hks) l l
  have hAB := sok_appliesBounded l l l true true ks ats n
  rcases s with _ | s <;>
  · simp only
    rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      exact sok_bind_one hR fun _ => sok_bind_one hAB fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights,
      sexpect_bind, sexpect_pure, headSame]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
    refine le_trans (sexpect_mono _ fun x => appliesBounded_head_le ks ats hks hnd n l l (by omega) hl x)
      (le_of_eq (sexpect_const_sure hR fun _ => rfl))


/-- **One principal type, at most `(4 + 7/k)/11` of the time.** -/
theorem appliesNEF_few_le (ks ats : List EntityType) (hks : ks ≠ []) (hnd : ks.Nodup) (n s l : Nat)
    (hn : 2 ≤ n) (hl : 1 ≤ l) :
    sexpect (BacktrackGenFor.gen (P := fun ps => SchemaGen.AppliesNEF true true true ks ats n ps) (G := SGen) s l)
      (fun ps => if ps.length < 2 then 1 else 0) ≤ (4 + 7 * (ks.length : ℝ≥0∞)⁻¹) / 11 := by
  show sexpect (appliesNEFGen (s + 1) l s true true true ks ats n) _ ≤ _
  rw [appliesNEFGen, (worker% gen SchemaGen.AppliesNEF [6] eq_def)]
  have hNE := sok_gen_appliesNE true ks ats (.inl hks) n (by omega) l l
  rcases s with _ | s <;>
  · simp only
    rw [sexpect_backtrack_eq _ _ (by simp [Specimen.Backtrack.sumWeights]) (by
      simp only [List.mem_singleton, forall_eq]
      exact sok_bind_one hNE fun _ => sok_bind_one (sok_run_setArrET _ _) fun _ => sok_pure _)]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Specimen.Backtrack.sumWeights,
      sexpect_bind, sexpect_pure]
    rw [mul_comm, ENNReal.mul_div_cancel_right (by norm_num) (by simp)]
    refine le_trans (sexpect_mono_support fun raw hraw => ?_) (appliesNE_headSame_le ks ats hks hnd n l l hn hl)
    refine le_trans (sexpect_mono_support fun ps hps => ?_)
      (le_of_eq (sexpect_const_sure (sok_run_setArrET _ _) (c := if headSame raw then 1 else 0) fun _ => rfl))
    have hps := Specimen.Correctness.produces_run_iff.mp hps
    have hraw := (worker% gen SchemaGen.AppliesNE [5] sound) (l + 1) l l _ _ _ _ _ raw hraw
    cases hps
    cases hraw
    split
    · next h =>
      simp only [id] at h
      simp [headSame, few_canon h]
    · exact zero_le


/-! ## Fewer than two environments -/

theorem sexpect_le_supp {A : Type} {g : SGen A} {f : A → ℝ≥0∞} {c : ℝ≥0∞}
    (h : ∀ a, Produces g a → f a ≤ c) : sexpect g f ≤ c := by
  refine le_trans (sexpect_mono_support h) ?_
  rw [sexpect_const']
  exact mul_le_of_le_one_left' (sok_le_one g)

/-- Fewer than two environments with `e₀` before. -/
noncomputable def fewF (e₀ : ℕ) (o : List (EntityUID × ActionSchemaEntry) × RequestType) : ℝ≥0∞ :=
  if envCount o.1 + e₀ < 2 then 1 else 0

theorem bound_15_22 (ks : List EntityType) (h : 2 ≤ ks.length) :
    (4 + 7 * (ks.length : ℝ≥0∞)⁻¹) / 11 ≤ 15 / 22 := by
  have h2 : (ks.length : ℝ≥0∞)⁻¹ ≤ 2⁻¹ := ENNReal.inv_le_inv.mpr (by exact_mod_cast h)
  calc (4 + 7 * (ks.length : ℝ≥0∞)⁻¹) / 11 ≤ (4 + 7 * 2⁻¹) / 11 := by gcongr
    _ = 15 / 22 := by
      have h2 : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1/2) := by
        rw [ENNReal.ofReal_div_of_pos (by norm_num)]; simp
      rw [h2, show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by simp, show (7 : ℝ≥0∞) = ENNReal.ofReal 7 by simp,
        show (11 : ℝ≥0∞) = ENNReal.ofReal 11 by simp, show (15 : ℝ≥0∞) = ENNReal.ofReal 15 by simp,
        show (22 : ℝ≥0∞) = ENNReal.ofReal 22 by simp,
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by norm_num) (by norm_num),
        ← ENNReal.ofReal_div_of_pos (by norm_num), ← ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num


/-- An action entry. -/
def actEntry (ps rs : List EntityType) (ancs : List EntityUID) (ctx : List (Attr × QualifiedType)) :
    ActionSchemaEntry :=
  ⟨Cedar.Data.Set.mk ps, Cedar.Data.Set.mk rs, Cedar.Data.Set.mk ancs, Cedar.Data.Map.mk ctx⟩

/-- A request type. -/
def reqOf (p : EntityType) (u : EntityUID) (res : EntityType) (ctx : List (Attr × QualifiedType)) :
    RequestType :=
  ⟨p, u, res, Cedar.Data.Map.mk ctx⟩

/-- The request placed on `u`: fewer than two environments, at most `15/22` of the time. -/
theorem meanLeW_request (r : HierMode) (ks ats : List EntityType) (uids : List EntityUID)
    (ranked : List (EntityUID × Nat)) (hks : ks ≠ []) (hnd : ks.Nodup) (h2 : 2 ≤ ks.length)
    (u : EntityUID) (k : Nat) (tail : List (EntityUID × Nat)) (iS b e₀ : Nat) (htl : tail.length ≤ iS)
    (hiS : 1 ≤ iS) (hb : 1 ≤ e₀ ∨ 2 ≤ b) :
    MeanLeW (do
      let ps ← BacktrackGenFor.gen (P := fun ps => AppliesNEF true true true ks ats b ps) (G := SGen) iS iS
      let p ← BacktrackGenFor.gen (P := fun p => Schema.DefinedEntityType ps p) (G := SGen) iS iS
      let ctx ← BacktrackGenFor.gen (P := fun ctx => RecTyF true true true true ks ats ctx) (G := SGen) iS iS
      let rs ← BacktrackGenFor.gen (P := fun rs => AppliesNEF true true true ks ats (b / ps.length) rs) (G := SGen) iS iS
      let acts ← BacktrackGenFor.gen
        (P := fun acts => ActsB true true true true r ks ats uids ranked (b - ps.length * rs.length) tail acts)
        (G := SGen) iS iS
      let res ← BacktrackGenFor.gen (P := fun res => Schema.DefinedEntityType rs res) (G := SGen) iS iS
      let ancs ← BacktrackGenFor.gen (P := fun ancs => AParents r true true true ranked k uids ancs) (G := SGen) iS iS
      pure ((u, actEntry ps rs ancs ctx) :: acts, reqOf p u res ctx))
      (fewF e₀) (fun _ => 1) (15 / 22) := by
  unfold MeanLeW
  -- each output's environments: at least the principal types' number, with `e₀` before
  have hinner : ∀ ps : List EntityType, sexpect (do
      let p ← BacktrackGenFor.gen (P := fun p => Schema.DefinedEntityType ps p) (G := SGen) iS iS
      let ctx ← BacktrackGenFor.gen (P := fun ctx => RecTyF true true true true ks ats ctx) (G := SGen) iS iS
      let rs ← BacktrackGenFor.gen (P := fun rs => AppliesNEF true true true ks ats (b / ps.length) rs) (G := SGen) iS iS
      let acts ← BacktrackGenFor.gen
        (P := fun acts => ActsB true true true true r ks ats uids ranked (b - ps.length * rs.length) tail acts)
        (G := SGen) iS iS
      let res ← BacktrackGenFor.gen (P := fun res => Schema.DefinedEntityType rs res) (G := SGen) iS iS
      let ancs ← BacktrackGenFor.gen (P := fun ancs => AParents r true true true ranked k uids ancs) (G := SGen) iS iS
      pure ((u, actEntry ps rs ancs ctx) :: acts, reqOf p u res ctx))
      (fewF e₀) ≤ if e₀ + ps.length < 2 then 1 else 0 := by
    intro ps
    simp only [sexpect_bind, sexpect_pure]
    refine sexpect_le_supp fun p _ => sexpect_le_supp fun ctx _ => sexpect_le_supp fun rs hrs =>
      sexpect_le_supp fun acts _ => sexpect_le_supp fun res _ => sexpect_le_supp fun ancs _ => ?_
    have hrs := (gen_appliesNEF_sound _ _ _ _ _ _ _ _ rs hrs).ok.2.2.2
    have hr1 : 1 ≤ rs.length := List.length_pos_of_ne_nil hrs
    have hmul : ps.length ≤ ps.length * rs.length := Nat.le_mul_of_pos_right _ hr1
    unfold fewF
    simp only [envCount_cons]
    simp only [actEntry, Cedar.Data.Set.toList, Cedar.Data.Set.elts]
    by_cases h₁ : ps.length * rs.length + envCount acts + e₀ < 2 <;>
      by_cases h₂ : e₀ + ps.length < 2 <;> simp only [h₁, h₂, ↓reduceIte, le_refl, zero_le] <;> omega
  rw [sexpect_bind]
  rcases Nat.eq_zero_or_pos e₀ with he | he
  · subst he
    have hb2 : 2 ≤ b := by omega
    have hLHS := le_trans (sexpect_mono _ fun ps => hinner ps) (by
      simp only [zero_add]
      exact (appliesNEF_few_le ks ats hks hnd b iS iS hb2 hiS).trans (bound_15_22 ks h2))
    refine le_trans hLHS (le_of_eq ?_)
    rw [sexpect_one]
    symm
    convert mul_one (15 / 22 : ℝ≥0∞) using 2
    have hR : RefOK true ks ats := .inl hks
    refine sok_bind_one_of_support (sok_gen_appliesNEF _ _ _ _ hR _ (by omega) _ _) fun ps hps => ?_
    have hps' := (gen_appliesNEF_sound _ _ _ _ _ _ _ _ ps hps).ok
    refine sok_bind_one (sok_gen_defined_ne ps hps'.2.2.2 _ _) fun p => ?_
    refine sok_bind_one (sok_gen_recTyF _ _ _ _ _ _ _ _) fun ctx => ?_
    have hpos := List.length_pos_of_ne_nil hps'.2.2.2
    refine sok_bind_one_of_support (sok_gen_appliesNEF _ _ _ _ hR _ (Nat.div_pos (by have := hps'.2.2.1; omega) hpos) _ _)
      fun rs hrs => ?_
    have hrs' := (gen_appliesNEF_sound _ _ _ _ _ _ _ _ rs hrs).ok
    refine sok_bind_one (sok_gen_actsB _ _ _ _ _ _ _ _ _ _ _ _ _ htl) fun acts => ?_
    refine sok_bind_one (sok_gen_defined_ne rs hrs'.2.2.2 _ _) fun res => ?_
    exact sok_bind_one (sok_gen_aParents _ _ _ _ _ _ _ _ _) fun ancs => sok_pure _
  · refine le_trans (le_trans (sexpect_mono _ fun ps => hinner ps)
      (sexpect_le_supp fun ps hps => ?_)) zero_le
    have := List.length_pos_of_ne_nil (gen_appliesNEF_sound _ _ _ _ _ _ _ _ ps hps).ok.2.2.2
    rw [ite_eq_right (by omega)]

set_option maxHeartbeats 1000000 in
/-- **Fewer than two environments, at most `15/22` of the time**, over the actions with the request
to place, given `e₀` environments before and, without one, a budget of two. -/
theorem actsR_few (r : HierMode) (ks ats : List EntityType) (uids : List EntityUID)
    (ranked : List (EntityUID × Nat)) (hks : ks ≠ []) (hnd : ks.Nodup) (h2 : 2 ≤ ks.length) :
    ∀ (todo : List (EntityUID × Nat)) (f iS sz b e₀ : Nat), todo.length ≤ iS → 1 ≤ iS →
      (1 ≤ e₀ ∨ 2 ≤ b) →
      MeanLeW (actsRGen (f + 1) iS sz true true true true r ks ats uids ranked b todo) (fewF e₀)
        (fun _ => 1) (15 / 22)
  | [], f, iS, sz, b, e₀, _, _, _ => by
    rw [actsRGen, (worker% gen SchemaGen.ActsR [11, 12] eq_def)]
    rcases sz with _ | s <;> exact meanLeW_backtrack (by simp)
  | (u, k) :: tail, f, iS, sz, b, e₀, hl, hiS, hb => by
    have htl : tail.length ≤ iS := by simp at hl; omega
    rw [actsRGen, (worker% gen SchemaGen.ActsR [11, 12] eq_def)]
    rcases sz with _ | s
    · simp only [List.filterMap_cons, List.filterMap_nil, ↓reduceIte]
      refine meanLeW_backtrack fun p hp => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only
        exact meanLeW_request r ks ats uids ranked hks hnd h2 u k tail iS b e₀ htl hiS hb
      · dsimp only; exact meanLeW_truncations
    · simp only [List.filterMap_cons, List.filterMap_nil, ↓reduceIte]
      refine meanLeW_backtrack fun p hp => ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl
      · dsimp only
        exact meanLeW_request r ks ats uids ranked hks hnd h2 u k tail iS b e₀ htl hiS hb
      · dsimp only
        refine meanLeW_bind_const fun ps => meanLeW_bind_const fun ctx => meanLeW_bind_const fun rs => ?_
        rcases f with _ | f
        · refine meanLeW_of_zero ?_
          rw [(worker% gen SchemaGen.ActsR [11, 12] eq_def)]
          simp only [sexpect_bind, sexpect_outOfFuel]
        · refine meanLeW_bind_tail (q := 1)
            (actsR_few r ks ats uids ranked hks hnd h2 tail f iS s (b - ps.length * rs.length)
              (e₀ + ps.length * rs.length) htl hiS (by omega)) ?_ ?_
          · rintro ⟨acts, v⟩
            simp only [sexpect_bind, sexpect_pure, one_mul]
            refine sexpect_const_sure (sok_gen_aParents _ _ _ _ _ _ _ _ _) fun ancs => ?_
            unfold fewF
            simp only [envCount_cons, Cedar.Data.Set.toList, Cedar.Data.Set.elts]
            congr 1
            simp only [eq_iff_iff]
            omega
          · rintro ⟨acts, v⟩
            simp only [sexpect_bind, sexpect_pure, one_mul]
            exact sexpect_const_sure (sok_gen_aParents _ _ _ _ _ _ _ _ _) fun _ => rfl

theorem envCount_closeAll (s : Bool) (g : List (EntityUID × ActionSchemaEntry)) :
    envCount (closeAll actAncs actWith s g) = envCount g := by
  unfold closeAll
  generalize g.length = n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ← ih]
    unfold closeStep envCount
    rw [List.map_map]
    rfl

theorem actsAllR_few (r : HierMode) (sk : Skeleton) (hks : sk.ks ≠ []) (hnd : sk.ks.Nodup)
    (h2 : 2 ≤ sk.ks.length) (f iS sz b : Nat) (hl : sk.ranked.length ≤ iS) (hiS : 1 ≤ iS) (hb : 2 ≤ b)
    (hrks : sk.ranked.map Prod.fst = sk.uids) (hund : sk.uids.Nodup) :
    MeanLeW (actsAllRGen (f + 1) iS sz true true true r sk b)
      (fun o => if envCount o.1 < 2 then 1 else 0) (fun _ => 1) (15 / 22) := by
  rw [actsAllRGen, (worker% gen SchemaGen.ActsAllR [6, 7] eq_def)]
  rcases sz with _ | s <;>
  · refine meanLeW_backtrack fun p hp => ?_
    simp only [List.mem_singleton] at hp
    subst hp
    dsimp only
    unfold MeanLeW
    rw [sexpect_bind, sexpect_bind]
    have hA := actsR_few r sk.ks sk.ats sk.uids sk.ranked hks hnd h2 sk.ranked iS iS iS b 0 hl hiS (.inr hb)
    unfold MeanLeW at hA
    calc _ ≤ sexpect (BacktrackGenFor.gen (P := fun x : List (EntityUID × ActionSchemaEntry) × RequestType =>
          ActsR true true true true r sk.ks sk.ats sk.uids sk.ranked b sk.ranked x.1 x.2) (G := SGen) iS iS)
          (fewF 0) := by
          refine sexpect_mono _ fun o => ?_
          rw [sexpect_bind]
          refine sexpect_le_supp fun acts hacts => ?_
          rw [sexpect_pure]
          have hc := closeActs_gen _ _ _ _ _ acts hacts
          unfold fewF
          cases hc with
          | closeS => simp only [id, envCount_closeAll, add_zero]; exact le_rfl
      _ ≤ 15 / 22 * sexpect (BacktrackGenFor.gen (P := fun x : List (EntityUID × ActionSchemaEntry) × RequestType =>
          ActsR true true true true r sk.ks sk.ats sk.uids sk.ranked b sk.ranked x.1 x.2) (G := SGen) iS iS)
          (fun _ => 1) := hA
      _ ≤ _ := by
          gcongr
          refine sexpect_mono_support fun o ho => ?_
          rw [sexpect_bind]
          obtain ⟨pre, reqty⟩ := o
          have hR := gen_actsR_sound _ _ _ _ _ _ _ _ _ _ _ _ _ (pre, reqty) ho
          have hkeys := (hR.ok hrks).1
          have hnd' : ((id pre).map Prod.fst).Nodup := by simp only [id]; rw [hkeys, hrks]; exact hund
          have hsure := sok_closeGen_acts true true hnd' fun _ t =>
            acyclic_of_ranked (hrks ▸ hund) (hR.toB.lower fun x hx => hx) t
          rw [show (fun x => sexpect (pure (x, reqty) : SGen _) (fun _ => (1 : ℝ≥0∞))) = fun _ => 1 from
            funext fun _ => sexpect_pure _ _]
          rw [sexpect_one]
          exact le_of_eq hsure.symm


theorem _root_.Cedar.Validation.Relational.SchemaGen.EntsAll.length {m e d c i r sk ents}
    (h : EntsAll m e d c i r sk ents) : ents.length = sk.kinds.length := by
  cases h
  case mk pre hpre hclose =>
    have hk := hpre.keys
    have : pre.length = sk.kinds.length := by
      simpa using congrArg List.length hk
    cases hclose with
    | keep => exact this
    | closeS => rw [← List.length_map (f := Prod.fst), closeAll_map_fst, List.length_map]; exact this
    | closeA => rw [← List.length_map (f := Prod.fst), closeAll_map_fst, List.length_map]; exact this

/-- **Schemas are varied, for the generator.** With every flag on, a budget of two and a leaf size of
one: given at least two entity types, fewer than two request environments at most `15/22` of the
time. -/
theorem genTypeEnvF_varied (b s l : Nat) (hb : 2 ≤ b) (hl : 1 ≤ l) :
    MeanLeW (BacktrackGenFor.gen
        (P := fun p : HierMode × TypeEnv => GenTypeEnvF true true true true true true p.1 b p.2) (G := SGen) s l)
      (fun p => if 2 ≤ p.2.ets.toList.length ∧ p.2.schema.environments.length < 2 then 1 else 0)
      (fun p => if 2 ≤ p.2.ets.toList.length then 1 else 0) (15 / 22) := by
  change MeanLeW (genTypeEnvFGen (s + 1) l s true true true true true true b) _ _ _
  rw [genTypeEnvFGen, (worker% gen SchemaGen.GenTypeEnvF [6, 8] eq_def)]
  rcases s with _ | s <;>
  · refine meanLeW_backtrack fun p hp => ?_
    simp only [List.mem_singleton] at hp
    subst hp
    dsimp only
    refine meanLeW_bind_const fun r => meanLeW_bind_support fun sk hsk => ?_
    have hS := gen_skelF_sound _ _ _ _ _ _ sk hsk
    have hlen := skelF_len _ _ _ _ _ _ _ sk hsk
    have hinv := hS.inv
    have hknd : (sk.kinds.map Prod.fst).Nodup := by rw [hinv.kinds_keys]; exact hinv.ks_nodup
    have hkl : sk.kinds.length = sk.ks.length := by
      rw [← hinv.kinds_keys, List.length_map]
    have hEA := sok_entsAll l l l true true true true true r sk hlen.1 hknd
    unfold MeanLeW
    simp only [sexpect_bind, sexpect_pure, Cedar.Data.Map.toList, id, environments_length]
    by_cases h2 : 2 ≤ sk.ks.length
    · have hks : sk.ks ≠ [] := fun h => by simp [h] at h2
      calc _ ≤ sexpect (BacktrackGenFor.gen
            (P := fun x : List (EntityUID × ActionSchemaEntry) × RequestType => ActsAllR true true true r sk b x.1 x.2)
            (G := SGen) l l) (fun a => if envCount a.1 < 2 then 1 else 0) := by
            refine sexpect_mono _ fun a => sexpect_le_supp fun ents hents => ?_
            have := (gen_entsAll_sound _ _ _ _ _ _ _ _ _ ents hents).length
            by_cases h₁ : envCount a.1 < 2 <;> by_cases h₃ : 2 ≤ ents.length <;> simp [h₁, h₃]
        _ ≤ 15 / 22 * sexpect (BacktrackGenFor.gen
            (P := fun x : List (EntityUID × ActionSchemaEntry) × RequestType => ActsAllR true true true r sk b x.1 x.2)
            (G := SGen) l l) (fun _ => 1) :=
          actsAllR_few r sk hks hinv.ks_nodup h2 l l l b hlen.2.2 hl hb hinv.ranked_keys hinv.uids_nodup
        _ ≤ _ := by
          gcongr
          refine sexpect_mono _ fun a => ?_
          refine le_trans (le_of_eq (sexpect_const_sure hEA (c := 1) fun _ => rfl).symm)
            (sexpect_mono_support fun ents hents => ?_)
          have := (gen_entsAll_sound _ _ _ _ _ _ _ _ _ ents hents).length
          simp only [show 2 ≤ ents.length by omega, ↓reduceIte, le_refl]
    · refine le_trans (sexpect_le_supp fun a _ => sexpect_le_supp fun ents hents => ?_) zero_le
      have := (gen_entsAll_sound _ _ _ _ _ _ _ _ _ ents hents).length
      simp only [show ¬ 2 ≤ ents.length by omega, false_and, ↓reduceIte, le_refl]

/-! ## A witness with two entity types -/

private def tA : EntityType := ⟨"A", []⟩
private def tB : EntityType := ⟨"B", []⟩
private def tT : EntityType := ⟨"Action", []⟩
private def tU : EntityUID := ⟨tT, "a"⟩
private def tSk : Skeleton := ⟨[tA, tB], [(tA, false), (tB, false)], [tA, tB], [], [tU], [tT], [(tU, 0)]⟩

theorem witness2_skel : SkelF true true true true tSk := by
  have hn : NamesF true true true [tA, tB] := by
    have h1 := KeyArrET.sortT [tA, tB]
    have h2 := ShadowArrET.strictT (List.canonicalize id [tA, tB])
    rw [show List.canonicalize id [tA, tB] = [tA, tB] by decide] at h1 h2
    rw [show unshadowET [tA, tB] = [tA, tB] by decide] at h2
    exact .mk _ _ _ _ [tA, tB] [tA, tB]
      (.consT _ _ _ (.ident _ _ (by decide)) (.consF _ _ _ (.ident _ _ (by decide)) (.nilF _))) h1 h2
  have hu : UidsF true true true true [tA, tB] [tU] [tT] [(tU, 0)] := by
    have h1 := KeyArrUID.sortT [tU]
    have h2 := ShadowArrUID.strictT (List.canonicalize id [tU])
    rw [show List.canonicalize id [tU] = [tU] by decide] at h1 h2
    rw [show unshadowUID [tU] = [tU] by decide] at h2
    refine .mk _ _ _ _ _ _ _ _ [tU] [tU] (.consT _ _ _ tT "a" _ (.mk _ _ _ _ (.action _ _ (by decide))
      (.strict _ _ _ (.cons _ _ _ (by decide) (.cons _ _ _ (by decide) (.nil _))))) (.nilF _ _ _)) h1 h2
      (.cons _ _ _ _ .nil) (.cons _ _ _ _ _ (by decide) (.nil _))
  exact .mk _ _ _ _ _ _ _ _ _ _ _ hn (.cons _ _ _ _ .std (.cons _ _ _ _ .std .nil))
    (.std _ _ _ (.std _ _ _ .nil)) (.std _ _ _ (.std _ _ _ .nil)) hu

private def tPre : List (EntityType × EntitySchemaEntry) :=
  [(tA, .standard ⟨Cedar.Data.Set.mk [], Cedar.Data.Map.mk [], .none⟩),
   (tB, .standard ⟨Cedar.Data.Set.mk [], Cedar.Data.Map.mk [], .none⟩)]

theorem witness2_rec : RecTyF true true true true [tA, tB] [tT] [] := by
  have := AttrArr.sortTT ([] : List (Attr × QualifiedType))
  rw [show List.canonicalize Prod.fst ([] : List (Attr × QualifiedType)) = [] by rfl] at this
  exact .mk _ [] .nil this

theorem witness2_ents :
    EntsAll true true true true true .flat tSk (closeAll entAncs entWith true tPre) := by
  refine .mk _ tPre ?_ (.closeS _ _ _ (by decide))
  exact .std _ _ tA _ [] [] .none _ (.flat _ _ _ _ _ _ _) witness2_rec .none
    (.std _ _ tB _ [] [] .none _ (.flat _ _ _ _ _ _ _) witness2_rec .none (.nil _ _))

private def tReq : RequestType := ⟨tA, tU, tA, Cedar.Data.Map.mk []⟩
private def tAct : ActionSchemaEntry :=
  ⟨Cedar.Data.Set.mk [tA], Cedar.Data.Set.mk [tA], Cedar.Data.Set.mk [], Cedar.Data.Map.mk []⟩

theorem witness2_applies (n : Nat) : AppliesNEF true true true [tA, tB] [tT] (n + 1) [tA] := by
  have h := SetArrET.sortT [tA]
  rw [show List.canonicalize id [tA] = [tA] by decide] at h
  exact .mk _ _ _ _ _ _ _ [tA] (.mk _ _ _ _ n tA [] (.entTT _ _ _ (.here _ _)) (.nil _ _ _ _ _)) h

theorem witness2_acts (n : Nat) :
    ActsAllR true true true .flat tSk (n + 1) (closeAll actAncs actWith true [(tU, tAct)]) tReq := by
  refine .mk _ _ [(tU, tAct)] ?_ (.closeS _ _ _ (by decide) (by decide))
  exact ActsR.request (m := true) (a := true) (d := true) (i := true) (r := .flat) (ks := [tA, tB])
    (ats := [tT]) (uids := [tU]) (ranked := [(tU, 0)]) (n + 1) tU 0 [] [tA] tA [tA] tA [] [] []
    (witness2_applies n) (.here _ _) (by simpa using witness2_applies n) (.here _ _)
    (.flatT _ _ _ _ _) witness2_rec (.nil _)

theorem witness2 (n : Nat) :
    GenTypeEnvF true true true true true true .flat (n + 1)
      ⟨Cedar.Data.Map.mk (closeAll entAncs entWith true tPre),
        Cedar.Data.Map.mk (closeAll actAncs actWith true [(tU, tAct)]), tReq⟩ :=
  .decl _ _ _ _ _ _ _ _ _ _ tSk .flat witness2_skel witness2_ents (witness2_acts n)

/-- **Two entity types, with positive probability**, at every large enough size and leaf size,
given a request environment in the budget. -/
theorem genTypeEnvF_two_types_pos (b : Nat) (hb : 1 ≤ b) : ∃ k, ∀ s l, k ≤ s → k ≤ l →
    sprob (BacktrackGenFor.gen (P := fun p : HierMode × TypeEnv =>
        GenTypeEnvF true true true true true true p.1 b p.2) (G := SGen) s l)
      {p | 2 ≤ p.2.ets.toList.length} ≠ 0 := by
  obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
  obtain ⟨k, hk⟩ := genTypeEnvF_instance_complete _ _ _ _ _ _ _ _ _ (witness2 n)
  refine ⟨k, fun s l hs hl => sprob_ne_zero_of_produces' (hk s l hs hl) ?_⟩
  show 2 ≤ (closeAll entAncs entWith true tPre).length
  rw [← List.length_map (f := Prod.fst), closeAll_map_fst]; decide

end Cedar.Validation.Relational.SchemaGen.SureF

#print axioms Cedar.Validation.Relational.SchemaGen.SureF.actsR_few
#print axioms Cedar.Validation.Relational.SchemaGen.SureF.genTypeEnvF_varied
#print axioms Cedar.Validation.Relational.SchemaGen.SureF.genTypeEnvF_two_types_pos
