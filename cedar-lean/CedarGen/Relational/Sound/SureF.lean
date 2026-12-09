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

import CedarGen.Relational.SchemaGenFThm
import CedarGen.Relational.SchemaGenFClosure
import Specimen.Correctness.Workers
import Specimen.Correctness.SureWalk
import Specimen.Enum.Laws.BacktrackWithWeight

/-! # The schema generator never fails

Proved of the derived code at `SGen`, bottom up: every worker the schema generator runs loses no
mass (`Tot`), and, where its inputs allow, succeeds surely. -/

namespace Cedar.Validation.Relational.SchemaGen.SureF
open Specimen.Correctness Specimen.Backtrack Cedar.Spec Cedar.Validation
open Specimen.Correctness Basalt ENNReal

-- Opaque to unification: on Lean 4.36 a fact about another program (or one with a metavariable not yet
-- assigned) is otherwise rejected only after unfolding the masses down to the generators' sums.
attribute [local irreducible] sok sfail SPMF.expect

/-- `tot_search`, also where a search has no guarded branch to simplify. -/
macro "tot_search'" " [" ts:term,* "]" : tactic => `(tactic| (
  (try simp only [List.filterMap_cons, List.filterMap_nil, Bool.false_eq_true, ↓reduceIte, Bool.or_self,
    Bool.true_or, Bool.or_true, Bool.false_or, Bool.or_false])
  refine tot_backtrack ?_
  (try simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq, List.not_mem_nil,
    false_imp_iff, imp_true_iff, implies_true])
  repeat' apply And.intro
  all_goals tot_walk [$ts,*]))

/-- A total program is total: `pure`, `fail`, binds and choices of total parts, structurally, with
`facts` for what it calls. -/
syntax "tot_struct" " [" term,* "]" : tactic
macro_rules
  | `(tactic| tot_struct [$ts,*]) => `(tactic| (
    (try simp only [Specimen.Total.orElseW, Specimen.Total.orElse, Specimen.Total.guard])
    repeat' (first
      | exact tot_pure _
      | exact tot_fail
      | exact tot_refute
      $[| exact $ts:term]*
      | (refine tot_bind ?_ fun _ => ?_)
      | (refine tot_backtrack ?_
         simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
           List.not_mem_nil, false_imp_iff, imp_true_iff, implies_true]
         repeat' apply And.intro)
      | split)))

/-- A total program succeeds surely: `pure`, binds and choices of sure parts, structurally, with
`facts` for what it calls. -/
syntax "sok_struct" " [" term,* "]" : tactic
macro_rules
  | `(tactic| sok_struct [$ts,*]) => `(tactic| (
    (try simp only [Specimen.Total.orElseW, Specimen.Total.orElse, Specimen.Total.guard])
    repeat' (first
      | exact sok_pure _
      $[| exact $ts:term]*
      | (refine sok_bind_one ?_ fun _ => ?_)
      | (refine sok_backtrack_one _ (by simp [sumWeights]) ?_
         simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq,
           List.not_mem_nil, false_imp_iff, imp_true_iff, implies_true]
         repeat' apply And.intro)
      | split)))

/-- Totality of a pick program's branches: `pure`, `fail`, decisions, nested searches, and calls
`ih` covers. -/
syntax "tot_br" " [" term,* "]" : tactic
macro_rules
  | `(tactic| tot_br [$ts,*]) => `(tactic| (
    repeat' (first
      | exact tot_fail
      | exact total_of_sok (sok_pure _)
      $[| exact $ts:term]*
      | (refine tot_bind ?_ fun _ => ?_)
      | (refine tot_backtrack ?_
         simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
         repeat' apply And.intro)
      | split)))


/-! ## Arbitrary values -/

theorem sok_choose (lo hi : Nat) (h : lo ≤ hi) : sok (RandomChoice.choose lo hi h : SGen _) = 1 := by
  rw [sok, sexpect_choose, SPMF.expect_one]; exact SPMF.mass_choose _ _ _

theorem sok_elements {α : Type} (xs : List α) (h : xs ≠ []) : sok (elements xs h : SGen α) = 1 := by
  unfold elements
  exact sok_bind_one (sok_map_one _ (sok_choose _ _ _)) fun _ => sok_pure _

theorem sok_oneOf {α : Type} (gs : List (Unit → SGen α)) (h : gs ≠ []) (hall : ∀ g ∈ gs, sok (g ()) = 1) :
    sok (oneOf gs h : SGen α) = 1 := by
  unfold oneOf
  exact sok_bind_one (sok_choose _ _ _) fun i => hall _ (List.getElem_mem _)

theorem sok_arbString (n : Nat) : sok (ArbitrarySized.arbitrarySized n : SGen String) = 1 := by
  refine sok_frequency _ fun p hp _ => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact sok_elements _ (by simp [namePool])
  · exact sok_bind_one (sok_chooseNat _ _ _) fun _ =>
      sok_bind_one (sok_vectorOf (sok_bind_one (sok_chooseNat _ _ _) fun _ => sok_pure _) _) fun _ => sok_pure _
  · refine sok_bind_one (sok_chooseNat _ _ _) fun _ =>
      sok_bind_one (sok_vectorOf (sok_frequency _ fun p hp _ => ?_) _) fun _ => sok_pure _
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact sok_bind_one (sok_chooseNat _ _ _) fun _ => sok_pure _

theorem sok_arbListString (n : Nat) : sok (ArbitrarySized.arbitrarySized n : SGen (List String)) = 1 :=
  sok_bind_one (sok_chooseNat _ _ _) fun _ => sok_vectorOf (sok_arbString n) _

theorem sok_arbName (n : Nat) : sok (ArbitrarySized.arbitrarySized n : SGen Name) = 1 := by
  refine sok_bind_one (sok_arbString n) fun _ => sok_bind_one (sok_frequency _ fun p hp _ => ?_) fun _ => sok_pure _
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl
  · exact sok_pure _
  · exact sok_arbListString n

theorem sok_arbMode (n : Nat) : sok (ArbitrarySized.arbitrarySized n : SGen HierMode) = 1 := by
  cases n <;> refine sok_oneOf _ ?_ ?_ <;> simp [sok_pure]

theorem tot_arbString (n : Nat) : Tot (ArbitrarySized.arbitrarySized n : SGen String) := tot_of_sok (sok_arbString n)
theorem tot_arbAttr (n : Nat) : Tot (ArbitrarySized.arbitrarySized n : SGen Attr) := tot_of_sok (sok_arbString n)
theorem tot_arbListString (n : Nat) : Tot (ArbitrarySized.arbitrarySized n : SGen (List String)) :=
  tot_of_sok (sok_arbListString n)
theorem tot_arbName (n : Nat) : Tot (ArbitrarySized.arbitrarySized n : SGen Name) := tot_of_sok (sok_arbName n)
theorem tot_arbMode (n : Nat) : Tot (ArbitrarySized.arbitrarySized n : SGen HierMode) := tot_of_sok (sok_arbMode n)


/-- An equation's one solution, drawn: `pure`. -/
theorem sok_gen_eq {α : Type} (e : α) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun c => c = e) (G := SGen) s l) = 1 := sok_pure e

theorem tot_gen_eq {α : Type} (e : α) (s l : Nat) :
    Tot (BacktrackGenFor.gen (P := fun c => c = e) (G := SGen) s l) := tot_pure e

/-- A number below `n`, drawn by its total program. -/
theorem tot_run_lt (n : Nat) : Tot (Specimen.TotalFor.run (P := fun k => k < n) : SGen Nat) := by
  show Tot (Specimen.Backtrack.backtrack ((List.range n).map fun x =>
    (1, fun _ => if x < n then (pure x : SGen Nat) else Specimen.Fail.fail)))
  refine tot_backtrack fun p hp => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
  dsimp only
  split
  · exact tot_pure _
  · exact tot_fail

theorem tot_run_kindOf : Tot (Specimen.TotalFor.run (P := fun k => KindOf k) : SGen Bool) := by
  show Tot ((worker% total SchemaGen.KindOf [0] (Gₘ := SGen)))
  rw [worker% total SchemaGen.KindOf [0] eq_def]
  exact tot_backtrack fun p hp => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> exact tot_pure _


/-! ## Hand-written producers -/

theorem sok_identString (n : Nat) : sok (identString n : SGen String) = 1 :=
  sok_bind_one (sok_elements _ _) fun _ => sok_bind_one (sok_chooseNat _ _ _) fun _ =>
    sok_bind_one (sok_vectorOf (sok_elements _ _) _) fun _ => sok_pure _

theorem sok_nameCandidate (s : Nat) : sok (nameCandidate s : SGen EntityType) = 1 := by
  refine sok_frequency _ fun p hp _ => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact sok_bind_one (sok_elements _ _) fun _ => sok_pure _
  · exact sok_bind_one (sok_identString _) fun _ => sok_pure _
  · exact sok_arbName s

theorem sok_gen_nameIf (i : Bool) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun x => NameIf i x) (G := SGen) s l) = 1 :=
  sok_bind_one (sok_nameCandidate s) fun _ => sok_pure _

theorem tot_gen_nameIf (i : Bool) (s l : Nat) :
    Tot (BacktrackGenFor.gen (P := fun x => NameIf i x) (G := SGen) s l) := tot_of_sok (sok_gen_nameIf i s l)

theorem sok_actTyCandidate (s : Nat) : sok (actTyCandidate s : SGen EntityType) = 1 := by
  refine sok_frequency _ fun p hp _ => ?_
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact sok_pure _
  · exact sok_bind_one (sok_elements _ _) fun _ => sok_pure _
  · exact sok_arbName s

theorem sok_gen_actTyOK (a i : Bool) (ks : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun x => ActTyOK a i ks x) (G := SGen) s l) = 1 :=
  sok_bind_one (sok_actTyCandidate s) fun _ => sok_pure _

theorem tot_gen_actTyOK (a i : Bool) (ks : List EntityType) (s l : Nat) :
    Tot (BacktrackGenFor.gen (P := fun x => ActTyOK a i ks x) (G := SGen) s l) :=
  tot_of_sok (sok_gen_actTyOK a i ks s l)

theorem sok_arbUID (n : Nat) : sok (Basalt.ArbitrarySized.arbitrarySized n : SGen EntityUID) = 1 :=
  sok_bind_one (sok_arbName n) fun _ => sok_bind_one (sok_arbString n) fun _ => sok_pure _

theorem tot_arbUID (n : Nat) : Tot (Basalt.ArbitrarySized.arbitrarySized n : SGen EntityUID) :=
  tot_of_sok (sok_arbUID n)

theorem tot_frequencyAux {A : Type} {gs : List (Nat × (Unit → SGen A))} (hall : ∀ p ∈ gs, Tot (p.2 ())) :
    ∀ (n : Nat) (h : n < (gs.map Prod.fst).sum), Tot (frequencyAux gs n h) := by
  induction gs with
  | nil => intro n h; simp at h
  | cons q gs ih =>
    intro n h
    obtain ⟨k, x⟩ := q
    simp only [frequencyAux]
    split
    · exact hall _ List.mem_cons_self
    · exact ih (fun p hp => hall p (List.mem_cons_of_mem _ hp)) _ _

theorem tot_frequency {A : Type} {gs : List (Nat × (Unit → SGen A))} (h : 0 < (gs.map Prod.fst).sum)
    (hall : ∀ p ∈ gs, Tot (p.2 ())) : Tot (frequency gs h) := by
  unfold frequency
  refine tot_bind (tot_of_sok (sok_chooseNat _ _ _)) fun n => ?_
  split
  · exact tot_frequencyAux hall _ _
  · unfold Tot; rw [tot_eq_mass]; simp [default, ExceptT.run, OptionT.run, ExceptT.mk]

theorem tot_closeTry {α β : Type} [DecidableEq α] [LT α] [DecidableLT α] (get : β → List α)
    (set : β → List α → β) (ok : List (α × β) → Bool) (s : Bool) (g : List (α × β)) :
    Tot (closeTry get set ok s g : SGen _) := by
  unfold closeTry; split
  · exact tot_pure _
  · exact tot_fail

theorem tot_closeOr {α β : Type} [DecidableEq α] [LT α] [DecidableLT α] (get : β → List α)
    (set : β → List α → β) (ok : List (α × β) → Bool) (s : Bool) (g : List (α × β)) :
    Tot (closeOr get set ok s g : SGen _) := by
  unfold closeOr; split <;> exact tot_pure _

theorem tot_closeGen {α β : Type} [DecidableEq α] [LT α] [DecidableLT α] (get : β → List α)
    (set : β → List α → β) (ok : List (α × β) → Bool) (c m : Bool) (g : List (α × β)) :
    Tot (closeGen get set ok c m g : SGen _) := by
  unfold closeGen
  rcases c <;> rcases m <;> first
    | exact tot_closeTry ..
    | (refine tot_frequency _ fun p hp => ?_
       simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
       rcases hp with rfl | rfl | rfl <;> first | exact tot_pure _ | exact tot_closeTry .. | exact tot_closeOr ..)

theorem tot_gen_closeEnts (c m : Bool) (g : List (EntityType × EntitySchemaEntry)) (s l : Nat) :
    Tot (BacktrackGenFor.gen (P := fun g' => CloseEnts c m g g') (G := SGen) s l) :=
  tot_closeGen _ _ _ c m g

theorem tot_gen_closeActs (a m : Bool) (g : List (EntityUID × ActionSchemaEntry)) (s l : Nat) :
    Tot (BacktrackGenFor.gen (P := fun g' => CloseActs a m g g') (G := SGen) s l) :=
  tot_closeGen _ _ _ a m g

theorem tot_gen_definedUID (us : List EntityUID) (s l : Nat) :
    Tot (BacktrackGenFor.gen (P := fun u => DefinedUID us u) (G := SGen) s l) := by
  show Tot (do
    if us.isEmpty then Specimen.Fail.fail else
    let i ← chooseNat 0 (us.length - 1)
    match us[i]? with
    | some u => pure u
    | none => Specimen.Fail.fail : SGen EntityUID)
  split
  · exact tot_fail
  · refine tot_bind (tot_of_sok (sok_chooseNat _ _ _)) fun i => ?_
    split
    · exact tot_pure _
    · exact tot_fail

theorem tot_gen_defined (ets : List EntityType) (s l : Nat) :
    Tot (BacktrackGenFor.gen (P := fun et => Schema.DefinedEntityType ets et) (G := SGen) s l) := by
  dsimp only [BacktrackGenFor.gen]
  tot_walk []

/-! ## Total programs -/

theorem tot_total_anyMode  : Tot ((worker% total SchemaGen.AnyMode [0] (Gₘ := SGen)) ) := by
  rw [(worker% total SchemaGen.AnyMode [0] eq_def)]
  tot_struct []

theorem tot_run_anyMode  :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.AnyMode  o) : SGen _) := tot_total_anyMode 

theorem tot_total_boolIf (a0 : Bool) : Tot ((worker% total SchemaGen.BoolIf [1] (Gₘ := SGen)) a0) := by
  rw [(worker% total SchemaGen.BoolIf [1] eq_def)]
  tot_struct []

theorem tot_run_boolIf (a0 : Bool) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.BoolIf a0 o) : SGen _) := tot_total_boolIf a0

theorem tot_total_shadowArrET (a0 : Bool) (a1 : List EntityType) : Tot ((worker% total SchemaGen.ShadowArrET [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.ShadowArrET [2] eq_def)]
  tot_struct []

theorem tot_run_shadowArrET (a0 : Bool) (a1 : List EntityType) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.ShadowArrET a0 a1 o) : SGen _) := tot_total_shadowArrET a0 a1

theorem tot_total_shadowArrUID (a0 : Bool) (a1 : List EntityUID) : Tot ((worker% total SchemaGen.ShadowArrUID [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.ShadowArrUID [2] eq_def)]
  tot_struct []

theorem tot_run_shadowArrUID (a0 : Bool) (a1 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.ShadowArrUID a0 a1 o) : SGen _) := tot_total_shadowArrUID a0 a1

theorem tot_total_keyArrET (a0 : Bool) (a1 : List EntityType) : Tot ((worker% total SchemaGen.KeyArrET [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.KeyArrET [2] eq_def)]
  tot_struct []

theorem tot_run_keyArrET (a0 : Bool) (a1 : List EntityType) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.KeyArrET a0 a1 o) : SGen _) := tot_total_keyArrET a0 a1

theorem tot_total_keyArrUID (a0 : Bool) (a1 : List EntityUID) : Tot ((worker% total SchemaGen.KeyArrUID [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.KeyArrUID [2] eq_def)]
  tot_struct []

theorem tot_run_keyArrUID (a0 : Bool) (a1 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.KeyArrUID a0 a1 o) : SGen _) := tot_total_keyArrUID a0 a1

theorem tot_total_setArrET (a0 : Bool) (a1 : List EntityType) : Tot ((worker% total SchemaGen.SetArrET [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.SetArrET [2] eq_def)]
  tot_struct []

theorem tot_run_setArrET (a0 : Bool) (a1 : List EntityType) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.SetArrET a0 a1 o) : SGen _) := tot_total_setArrET a0 a1

theorem tot_total_setArrUID (a0 : Bool) (a1 : List EntityUID) : Tot ((worker% total SchemaGen.SetArrUID [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.SetArrUID [2] eq_def)]
  tot_struct []

theorem tot_run_setArrUID (a0 : Bool) (a1 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.SetArrUID a0 a1 o) : SGen _) := tot_total_setArrUID a0 a1

theorem tot_total_setArrStr (a0 : Bool) (a1 : List String) : Tot ((worker% total SchemaGen.SetArrStr [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.SetArrStr [2] eq_def)]
  tot_struct []

theorem tot_run_setArrStr (a0 : Bool) (a1 : List String) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.SetArrStr a0 a1 o) : SGen _) := tot_total_setArrStr a0 a1

theorem tot_total_attrArr (a0 : Bool) (a1 : Bool) (a2 : List (Attr × QualifiedType)) : Tot ((worker% total SchemaGen.AttrArr [3] (Gₘ := SGen)) a0 a1 a2) := by
  rw [(worker% total SchemaGen.AttrArr [3] eq_def)]
  tot_struct []

theorem tot_run_attrArr (a0 : Bool) (a1 : Bool) (a2 : List (Attr × QualifiedType)) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.AttrArr a0 a1 a2 o) : SGen _) := tot_total_attrArr a0 a1 a2

theorem tot_total_lowerOf (a0 : List (EntityUID × Nat)) (a1 : Nat) : Tot ((worker% total SchemaGen.LowerOf [2] (Gₘ := SGen)) a0 a1) := by
  rw [(worker% total SchemaGen.LowerOf [2] eq_def)]
  tot_struct []

theorem tot_run_lowerOf (a0 : List (EntityUID × Nat)) (a1 : Nat) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.LowerOf a0 a1 o) : SGen _) := tot_total_lowerOf a0 a1

theorem tot_total_aCands (a0 : Bool) (a1 : List (EntityUID × Nat)) (a2 : Nat) (a3 : List EntityUID) : Tot ((worker% total SchemaGen.ACands [4] (Gₘ := SGen)) a0 a1 a2 a3) := by
  rw [(worker% total SchemaGen.ACands [4] eq_def)]
  tot_struct []

theorem tot_run_aCands (a0 : Bool) (a1 : List (EntityUID × Nat)) (a2 : Nat) (a3 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.ACands a0 a1 a2 a3 o) : SGen _) := tot_total_aCands a0 a1 a2 a3

theorem tot_total_typesOf : ∀ (a0 : List EntityUID), Tot ((worker% total SchemaGen.TypesOf [1] (Gₘ := SGen)) a0)
  | [] => by rw [(worker% total SchemaGen.TypesOf [1] eq_def)]; tot_struct []
  | (x :: xs) => by
    have ih := tot_total_typesOf xs
    rw [(worker% total SchemaGen.TypesOf [1] eq_def)]
    tot_struct [ih, tot_run_lt _]

theorem tot_run_typesOf (a0 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.TypesOf a0 o) : SGen _) := tot_total_typesOf a0

theorem tot_total_ranked : ∀ (a0 : Nat) (a1 : List EntityUID), Tot ((worker% total SchemaGen.Ranked [2] (Gₘ := SGen)) a0 a1)
  | a0, [] => by rw [(worker% total SchemaGen.Ranked [2] eq_def)]; tot_struct []
  | a0, (x :: xs) => by
    have ih := tot_total_ranked a0 xs
    rw [(worker% total SchemaGen.Ranked [2] eq_def)]
    tot_struct [ih, tot_run_lt _]

theorem tot_run_ranked (a0 : Nat) (a1 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.Ranked a0 a1 o) : SGen _) := tot_total_ranked a0 a1

theorem tot_total_pickAtET (a0 : List EntityType) :
    ∀ a1, Tot ((worker% total SchemaGen.PickAtET [2] (Gₘ := SGen)) a0 a1) := by
  induction a0 with
  | nil =>
    intro a1
    rw [(worker% total SchemaGen.PickAtET [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    refine tot_backtrack ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · show Tot (dite _ _ _)
      split
      · exact tot_pure _
      · exact tot_fail
    · refine tot_backtrack ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨tot_fail, ?_⟩
      show Tot (match a1 with | i_r2 + 2 => _ | _ => _)
      split <;> exact tot_fail
  | cons x xs ih =>
    intro a1
    rw [(worker% total SchemaGen.PickAtET [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    refine tot_backtrack ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · show Tot (dite _ _ _)
      split
      · exact tot_pure _
      · exact tot_fail
    · refine tot_backtrack ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_⟩
      · show Tot (dite _ _ _)
        split
        · exact tot_pure _
        · exact tot_fail
      · split
        · exact tot_bind (ih _) fun _ => tot_pure _
        · exact tot_fail

theorem tot_run_pickAtET (a0 : List EntityType) (a1 : Nat) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.PickAtET a0 a1 o) : SGen _) := tot_total_pickAtET a0 a1

theorem tot_total_pickET (a0 : List EntityType) : Tot ((worker% total SchemaGen.PickET [1] (Gₘ := SGen)) a0) := by
  rw [(worker% total SchemaGen.PickET [1] eq_def)]
  tot_struct [tot_run_lt _, tot_run_pickAtET _ _]

theorem tot_run_pickET (a0 : List EntityType) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.PickET a0 o) : SGen _) := tot_total_pickET a0

theorem tot_total_pickAtUID (a0 : List EntityUID) :
    ∀ a1, Tot ((worker% total SchemaGen.PickAtUID [2] (Gₘ := SGen)) a0 a1) := by
  induction a0 with
  | nil =>
    intro a1
    rw [(worker% total SchemaGen.PickAtUID [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    refine tot_backtrack ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · show Tot (dite _ _ _)
      split
      · exact tot_pure _
      · exact tot_fail
    · refine tot_backtrack ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨tot_fail, ?_⟩
      show Tot (match a1 with | i_r2 + 2 => _ | _ => _)
      split <;> exact tot_fail
  | cons x xs ih =>
    intro a1
    rw [(worker% total SchemaGen.PickAtUID [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    refine tot_backtrack ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_⟩
    · show Tot (dite _ _ _)
      split
      · exact tot_pure _
      · exact tot_fail
    · refine tot_backtrack ?_
      simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq_or_imp, forall_eq]
      refine ⟨?_, ?_⟩
      · show Tot (dite _ _ _)
        split
        · exact tot_pure _
        · exact tot_fail
      · split
        · exact tot_bind (ih _) fun _ => tot_pure _
        · exact tot_fail

theorem tot_run_pickAtUID (a0 : List EntityUID) (a1 : Nat) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.PickAtUID a0 a1 o) : SGen _) := tot_total_pickAtUID a0 a1

theorem tot_total_pickUID (a0 : List EntityUID) : Tot ((worker% total SchemaGen.PickUID [1] (Gₘ := SGen)) a0) := by
  rw [(worker% total SchemaGen.PickUID [1] eq_def)]
  tot_struct [tot_run_lt _, tot_run_pickAtUID _ _]

theorem tot_run_pickUID (a0 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.PickUID a0 o) : SGen _) := tot_total_pickUID a0

theorem tot_total_stdNames : ∀ (a0 : List (EntityType × Bool)), Tot ((worker% total SchemaGen.StdNames [1] (Gₘ := SGen)) a0)
  | [] => by rw [(worker% total SchemaGen.StdNames [1] eq_def)]; tot_struct []
  | (⟨x, false⟩ :: xs) => by
    have ih := tot_total_stdNames xs
    rw [(worker% total SchemaGen.StdNames [1] eq_def)]
    tot_struct [ih, tot_run_lt _]
  | (⟨x, true⟩ :: xs) => by
    have ih := tot_total_stdNames xs
    rw [(worker% total SchemaGen.StdNames [1] eq_def)]
    tot_struct [ih, tot_run_lt _]

theorem tot_run_stdNames (a0 : List (EntityType × Bool)) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.StdNames a0 o) : SGen _) := tot_total_stdNames a0

theorem tot_total_enumNames : ∀ (a0 : List (EntityType × Bool)), Tot ((worker% total SchemaGen.EnumNames [1] (Gₘ := SGen)) a0)
  | [] => by rw [(worker% total SchemaGen.EnumNames [1] eq_def)]; tot_struct []
  | (⟨x, false⟩ :: xs) => by
    have ih := tot_total_enumNames xs
    rw [(worker% total SchemaGen.EnumNames [1] eq_def)]
    tot_struct [ih, tot_run_lt _]
  | (⟨x, true⟩ :: xs) => by
    have ih := tot_total_enumNames xs
    rw [(worker% total SchemaGen.EnumNames [1] eq_def)]
    tot_struct [ih, tot_run_lt _]

theorem tot_run_enumNames (a0 : List (EntityType × Bool)) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.EnumNames a0 o) : SGen _) := tot_total_enumNames a0

theorem tot_total_kinds : ∀ (a0 : List EntityType), Tot ((worker% total SchemaGen.Kinds [1] (Gₘ := SGen)) a0)
  | [] => by rw [(worker% total SchemaGen.Kinds [1] eq_def)]; tot_struct []
  | (x :: xs) => by
    have ih := tot_total_kinds xs
    rw [(worker% total SchemaGen.Kinds [1] eq_def)]
    tot_struct [ih, tot_run_lt _]

theorem tot_run_kinds (a0 : List EntityType) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.Kinds a0 o) : SGen _) := tot_total_kinds a0

theorem tot_total_subET : ∀ (a0 : List EntityType), Tot ((worker% total SchemaGen.SubET [1] (Gₘ := SGen)) a0)
  | [] => by rw [(worker% total SchemaGen.SubET [1] eq_def)]; tot_struct []
  | (x :: xs) => by
    have ih := tot_total_subET xs
    rw [(worker% total SchemaGen.SubET [1] eq_def)]
    tot_struct [ih, tot_run_lt _]

theorem tot_run_subET (a0 : List EntityType) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.SubET a0 o) : SGen _) := tot_total_subET a0

theorem tot_total_subUID : ∀ (a0 : List EntityUID), Tot ((worker% total SchemaGen.SubUID [1] (Gₘ := SGen)) a0)
  | [] => by rw [(worker% total SchemaGen.SubUID [1] eq_def)]; tot_struct []
  | (x :: xs) => by
    have ih := tot_total_subUID xs
    rw [(worker% total SchemaGen.SubUID [1] eq_def)]
    tot_struct [ih, tot_run_lt _]

theorem tot_run_subUID (a0 : List EntityUID) :
    Tot (Specimen.TotalFor.run (P := fun o => SchemaGen.SubUID a0 o) : SGen _) := tot_total_subUID a0


/-! ## Leaves -/

noncomputable abbrev boolIfGen := worker% gen SchemaGen.BoolIf [1] (G := SGen)
noncomputable abbrev rawStrsGen := worker% gen SchemaGen.RawStrs [0] (G := SGen)
noncomputable abbrev kindOfGen := worker% gen SchemaGen.KindOf [0] (G := SGen)
noncomputable abbrev subETGen := worker% gen SchemaGen.SubET [1] (G := SGen)
noncomputable abbrev subUIDGen := worker% gen SchemaGen.SubUID [1] (G := SGen)
noncomputable abbrev setArrETGen := worker% gen SchemaGen.SetArrET [2] (G := SGen)
noncomputable abbrev setArrStrGen := worker% gen SchemaGen.SetArrStr [2] (G := SGen)
noncomputable abbrev setArrUIDGen := worker% gen SchemaGen.SetArrUID [2] (G := SGen)
noncomputable abbrev keyArrETGen := worker% gen SchemaGen.KeyArrET [2] (G := SGen)
noncomputable abbrev keyArrUIDGen := worker% gen SchemaGen.KeyArrUID [2] (G := SGen)
noncomputable abbrev shadowArrETGen := worker% gen SchemaGen.ShadowArrET [2] (G := SGen)
noncomputable abbrev shadowArrUIDGen := worker% gen SchemaGen.ShadowArrUID [2] (G := SGen)
noncomputable abbrev typesOfGen := worker% gen SchemaGen.TypesOf [1] (G := SGen)
noncomputable abbrev rankedGen := worker% gen SchemaGen.Ranked [2] (G := SGen)
noncomputable abbrev lowerOfGen := worker% gen SchemaGen.LowerOf [2] (G := SGen)
noncomputable abbrev stdNamesGen := worker% gen SchemaGen.StdNames [1] (G := SGen)
noncomputable abbrev enumNamesGen := worker% gen SchemaGen.EnumNames [1] (G := SGen)
noncomputable abbrev anyModeGen := worker% gen SchemaGen.AnyMode [0] (G := SGen)
noncomputable abbrev rawStrsNEGen := worker% gen SchemaGen.RawStrsNE [1] (G := SGen)
noncomputable abbrev kindsGen := worker% gen SchemaGen.Kinds [1] (G := SGen)
theorem tot_boolIf : ∀ (fuel iS sz : Nat) (a0 : Bool), Tot (boolIfGen fuel iS sz a0)
  | 0, _, _, _ => by rw [boolIfGen, (worker% gen SchemaGen.BoolIf [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [boolIfGen, (worker% gen SchemaGen.BoolIf [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> tot_search' [tot_fact% (tot_boolIf f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode]

theorem tot_rawStrs : ∀ (fuel iS sz : Nat) , Tot (rawStrsGen fuel iS sz )
  | 0, _, _ => by rw [rawStrsGen, (worker% gen SchemaGen.RawStrs [0] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz => by
    rw [rawStrsGen, (worker% gen SchemaGen.RawStrs [0] eq_def)]
    rcases sz with _ | s <;> tot_search' [tot_fact% (tot_rawStrs f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf]

theorem tot_kindOf : ∀ (fuel iS sz : Nat) , Tot (kindOfGen fuel iS sz )
  | 0, _, _ => by rw [kindOfGen, (worker% gen SchemaGen.KindOf [0] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz => by
    rw [kindOfGen, (worker% gen SchemaGen.KindOf [0] eq_def)]
    rcases sz with _ | s <;> tot_search' [tot_fact% (tot_kindOf f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs]

theorem tot_subET : ∀ (fuel iS sz : Nat) (a0 : List EntityType), Tot (subETGen fuel iS sz a0)
  | 0, _, _, _ => by rw [subETGen, (worker% gen SchemaGen.SubET [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [subETGen, (worker% gen SchemaGen.SubET [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_subET f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf]

theorem tot_subUID : ∀ (fuel iS sz : Nat) (a0 : List EntityUID), Tot (subUIDGen fuel iS sz a0)
  | 0, _, _, _ => by rw [subUIDGen, (worker% gen SchemaGen.SubUID [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [subUIDGen, (worker% gen SchemaGen.SubUID [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_subUID f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET]

theorem tot_setArrET : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityType), Tot (setArrETGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [setArrETGen, (worker% gen SchemaGen.SetArrET [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [setArrETGen, (worker% gen SchemaGen.SetArrET [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_setArrET f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID]

theorem tot_setArrStr : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List String), Tot (setArrStrGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [setArrStrGen, (worker% gen SchemaGen.SetArrStr [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [setArrStrGen, (worker% gen SchemaGen.SetArrStr [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_setArrStr f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET]

theorem tot_setArrUID : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityUID), Tot (setArrUIDGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [setArrUIDGen, (worker% gen SchemaGen.SetArrUID [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [setArrUIDGen, (worker% gen SchemaGen.SetArrUID [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_setArrUID f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr]

theorem tot_keyArrET : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityType), Tot (keyArrETGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [keyArrETGen, (worker% gen SchemaGen.KeyArrET [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [keyArrETGen, (worker% gen SchemaGen.KeyArrET [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_keyArrET f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID]

theorem tot_keyArrUID : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityUID), Tot (keyArrUIDGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [keyArrUIDGen, (worker% gen SchemaGen.KeyArrUID [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [keyArrUIDGen, (worker% gen SchemaGen.KeyArrUID [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_keyArrUID f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET]

theorem tot_shadowArrET : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityType), Tot (shadowArrETGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [shadowArrETGen, (worker% gen SchemaGen.ShadowArrET [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [shadowArrETGen, (worker% gen SchemaGen.ShadowArrET [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_shadowArrET f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID]

theorem tot_shadowArrUID : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityUID), Tot (shadowArrUIDGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [shadowArrUIDGen, (worker% gen SchemaGen.ShadowArrUID [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [shadowArrUIDGen, (worker% gen SchemaGen.ShadowArrUID [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_shadowArrUID f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET]

theorem tot_typesOf : ∀ (fuel iS sz : Nat) (a0 : List EntityUID), Tot (typesOfGen fuel iS sz a0)
  | 0, _, _, _ => by rw [typesOfGen, (worker% gen SchemaGen.TypesOf [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [typesOfGen, (worker% gen SchemaGen.TypesOf [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_typesOf f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID]

theorem tot_ranked : ∀ (fuel iS sz : Nat) (a0 : Nat) (a1 : List EntityUID), Tot (rankedGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [rankedGen, (worker% gen SchemaGen.Ranked [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [rankedGen, (worker% gen SchemaGen.Ranked [2] eq_def)]
    rcases sz with _ | s <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_ranked f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf]

theorem tot_lowerOf : ∀ (fuel iS sz : Nat) (a0 : List (EntityUID × Nat)) (a1 : Nat), Tot (lowerOfGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [lowerOfGen, (worker% gen SchemaGen.LowerOf [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [lowerOfGen, (worker% gen SchemaGen.LowerOf [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_lowerOf f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked]

theorem tot_stdNames : ∀ (fuel iS sz : Nat) (a0 : List (EntityType × Bool)), Tot (stdNamesGen fuel iS sz a0)
  | 0, _, _, _ => by rw [stdNamesGen, (worker% gen SchemaGen.StdNames [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [stdNamesGen, (worker% gen SchemaGen.StdNames [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨⟨_, _ | _⟩, _⟩ <;> tot_search' [tot_fact% (tot_stdNames f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf]

theorem tot_enumNames : ∀ (fuel iS sz : Nat) (a0 : List (EntityType × Bool)), Tot (enumNamesGen fuel iS sz a0)
  | 0, _, _, _ => by rw [enumNamesGen, (worker% gen SchemaGen.EnumNames [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [enumNamesGen, (worker% gen SchemaGen.EnumNames [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨⟨_, _ | _⟩, _⟩ <;> tot_search' [tot_fact% (tot_enumNames f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames]

theorem tot_anyMode : ∀ (fuel iS sz : Nat) , Tot (anyModeGen fuel iS sz )
  | 0, _, _ => by rw [anyModeGen, (worker% gen SchemaGen.AnyMode [0] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz => by
    rw [anyModeGen, (worker% gen SchemaGen.AnyMode [0] eq_def)]
    rcases sz with _ | s <;> tot_search' [tot_fact% (tot_anyMode f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames]

theorem tot_rawStrsNE : ∀ (fuel iS sz : Nat) (a0 : Bool), Tot (rawStrsNEGen fuel iS sz a0)
  | 0, _, _, _ => by rw [rawStrsNEGen, (worker% gen SchemaGen.RawStrsNE [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [rawStrsNEGen, (worker% gen SchemaGen.RawStrsNE [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> tot_search' [tot_fact% (tot_rawStrsNE f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode]

theorem tot_kinds : ∀ (fuel iS sz : Nat) (a0 : List EntityType), Tot (kindsGen fuel iS sz a0)
  | 0, _, _, _ => by rw [kindsGen, (worker% gen SchemaGen.Kinds [1] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [kindsGen, (worker% gen SchemaGen.Kinds [1] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_kinds f), tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE]


/-! ## Skeleton and references -/

noncomputable abbrev rawNamesNEGen := worker% gen SchemaGen.RawNamesNE [2] (G := SGen)
noncomputable abbrev namesFGen := worker% gen SchemaGen.NamesF [3] (G := SGen)
noncomputable abbrev rawUidsNEGen := worker% gen SchemaGen.RawUidsNE [4] (G := SGen)
noncomputable abbrev uidsFGen := worker% gen SchemaGen.UidsF [5, 6, 7] (G := SGen)
noncomputable abbrev skelFGen := worker% gen SchemaGen.SkelF [4] (G := SGen)
noncomputable abbrev eidsFGen := worker% gen SchemaGen.EidsF [2] (G := SGen)
noncomputable abbrev refIfGen := worker% gen SchemaGen.RefIf [4] (G := SGen)
noncomputable abbrev tyRefIfGen := worker% gen SchemaGen.TyRefIf [4] (G := SGen)
noncomputable abbrev refAnyGen := worker% gen SchemaGen.RefAny [2] (G := SGen)
noncomputable abbrev attrArrGen := worker% gen SchemaGen.AttrArr [3] (G := SGen)
theorem tot_rawNamesNE : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool), Tot (rawNamesNEGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [rawNamesNEGen, (worker% gen SchemaGen.RawNamesNE [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [rawNamesNEGen, (worker% gen SchemaGen.RawNamesNE [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> tot_search' [tot_fact% (tot_rawNamesNE f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode]

theorem tot_namesF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool), Tot (namesFGen fuel iS sz a0 a1 a2)
  | 0, _, _, _, _, _ => by rw [namesFGen, (worker% gen SchemaGen.NamesF [3] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2 => by
    rw [namesFGen, (worker% gen SchemaGen.NamesF [3] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> tot_search' [tot_fact% (tot_namesF f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE]

theorem tot_rawUidsNE : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType), Tot (rawUidsNEGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [rawUidsNEGen, (worker% gen SchemaGen.RawUidsNE [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [rawUidsNEGen, (worker% gen SchemaGen.RawUidsNE [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a3 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_rawUidsNE f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF]

theorem tot_uidsF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : List EntityType), Tot (uidsFGen fuel iS sz a0 a1 a2 a3 a4)
  | 0, _, _, _, _, _, _, _ => by rw [uidsFGen, (worker% gen SchemaGen.UidsF [5, 6, 7] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4 => by
    rw [uidsFGen, (worker% gen SchemaGen.UidsF [5, 6, 7] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a3 <;> rcases a4 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_uidsF f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE]

theorem tot_skelF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool), Tot (skelFGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [skelFGen, (worker% gen SchemaGen.SkelF [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [skelFGen, (worker% gen SchemaGen.SkelF [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a3 <;> tot_search' [tot_fact% (tot_skelF f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF]

theorem tot_eidsF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool), Tot (eidsFGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [eidsFGen, (worker% gen SchemaGen.EidsF [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [eidsFGen, (worker% gen SchemaGen.EidsF [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> tot_search' [tot_fact% (tot_eidsF f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF]

theorem tot_refIf : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType), Tot (refIfGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [refIfGen, (worker% gen SchemaGen.RefIf [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [refIfGen, (worker% gen SchemaGen.RefIf [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 with _ | ⟨_, _⟩ <;> rcases a3 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_refIf f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF]

theorem tot_tyRefIf : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType), Tot (tyRefIfGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [tyRefIfGen, (worker% gen SchemaGen.TyRefIf [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [tyRefIfGen, (worker% gen SchemaGen.TyRefIf [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 with _ | ⟨_, _⟩ <;> rcases a3 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_tyRefIf f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf]

theorem tot_refAny : ∀ (fuel iS sz : Nat) (a0 : List EntityType) (a1 : List EntityType), Tot (refAnyGen fuel iS sz a0 a1)
  | 0, _, _, _, _ => by rw [refAnyGen, (worker% gen SchemaGen.RefAny [2] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1 => by
    rw [refAnyGen, (worker% gen SchemaGen.RefAny [2] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨_, _⟩ <;> rcases a1 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_refAny f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf]

theorem tot_attrArr : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List (Attr × QualifiedType)), Tot (attrArrGen fuel iS sz a0 a1 a2)
  | 0, _, _, _, _, _ => by rw [attrArrGen, (worker% gen SchemaGen.AttrArr [3] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2 => by
    rw [attrArrGen, (worker% gen SchemaGen.AttrArr [3] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_attrArr f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny]


/-! ## Types -/

noncomputable abbrev tyFGen := worker% gen SchemaGen.TyF [6] (G := SGen)
noncomputable abbrev fieldsFGen := worker% gen SchemaGen.FieldsF [6] (G := SGen)

theorem tot_tyF_fieldsF : ∀ fuel : Nat,
    (∀ iS sz m d i c (ks ats : List EntityType), Tot (tyFGen fuel iS sz m d i c ks ats)) ∧
    (∀ iS sz m d i c (ks ats : List EntityType), Tot (fieldsFGen fuel iS sz m d i c ks ats))
  | 0 => ⟨fun _ _ _ _ _ _ _ _ => by rw [tyFGen, (worker% gen SchemaGen.TyF [6] eq_def)]; exact tot_outOfFuel,
          fun _ _ _ _ _ _ _ _ => by rw [fieldsFGen, (worker% gen SchemaGen.FieldsF [6] eq_def)]; exact tot_outOfFuel⟩
  | f + 1 =>
    have ih := tot_tyF_fieldsF f
    have ih₁ := ih.1
    have ih₂ := ih.2
    ⟨fun iS sz m d i c ks ats => by
      rw [tyFGen, (worker% gen SchemaGen.TyF [6] eq_def)]
      rcases sz with _ | s <;> rcases m <;> rcases d <;> rcases i <;> rcases c <;>
        tot_search' [tot_fact% ih₁, tot_fact% ih₂, tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr],
     fun iS sz m d i c ks ats => by
      rw [fieldsFGen, (worker% gen SchemaGen.FieldsF [6] eq_def)]
      rcases sz with _ | s <;> rcases m <;> rcases d <;> rcases i <;> rcases c <;>
        tot_search' [tot_fact% ih₁, tot_fact% ih₂, tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr]⟩

theorem tot_tyF (fuel iS sz : Nat) (m d i c : Bool) (ks ats : List EntityType) :
    Tot (tyFGen fuel iS sz m d i c ks ats) := (tot_tyF_fieldsF fuel).1 iS sz m d i c ks ats

theorem tot_fieldsF (fuel iS sz : Nat) (m d i c : Bool) (ks ats : List EntityType) :
    Tot (fieldsFGen fuel iS sz m d i c ks ats) := (tot_tyF_fieldsF fuel).2 iS sz m d i c ks ats

noncomputable abbrev recTyFGen := worker% gen SchemaGen.RecTyF [6] (G := SGen)
noncomputable abbrev tagsFGen := worker% gen SchemaGen.TagsF [5] (G := SGen)
theorem tot_recTyF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : List EntityType) (a5 : List EntityType), Tot (recTyFGen fuel iS sz a0 a1 a2 a3 a4 a5)
  | 0, _, _, _, _, _, _, _, _ => by rw [recTyFGen, (worker% gen SchemaGen.RecTyF [6] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5 => by
    rw [recTyFGen, (worker% gen SchemaGen.RecTyF [6] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a3 <;> tot_search' [tot_fact% (tot_recTyF f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode]

theorem tot_tagsF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType), Tot (tagsFGen fuel iS sz a0 a1 a2 a3 a4)
  | 0, _, _, _, _, _, _, _ => by rw [tagsFGen, (worker% gen SchemaGen.TagsF [5] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4 => by
    rw [tagsFGen, (worker% gen SchemaGen.TagsF [5] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> tot_search' [tot_fact% (tot_tagsF f), tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_recTyF]


/-! ## Entities -/

noncomputable abbrev ancElemGen := worker% gen SchemaGen.AncElem [4] (G := SGen)
noncomputable abbrev ancElemsGen := worker% gen SchemaGen.AncElems [4] (G := SGen)
noncomputable abbrev parentsFGen := worker% gen SchemaGen.ParentsF [8] (G := SGen)
noncomputable abbrev entsFGen := worker% gen SchemaGen.EntsF [12] (G := SGen)
noncomputable abbrev entsAllGen := worker% gen SchemaGen.EntsAll [7] (G := SGen)
theorem tot_ancElem : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityType) (a2 : List EntityType) (a3 : List EntityType), Tot (ancElemGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [ancElemGen, (worker% gen SchemaGen.AncElem [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [ancElemGen, (worker% gen SchemaGen.AncElem [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> tot_search' [tot_fact% (tot_ancElem f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode]

theorem tot_ancElems : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List EntityType) (a2 : List EntityType) (a3 : List EntityType), Tot (ancElemsGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [ancElemsGen, (worker% gen SchemaGen.AncElems [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [ancElemsGen, (worker% gen SchemaGen.AncElems [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> tot_search' [tot_fact% (tot_ancElems f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_ancElem]

theorem tot_parentsF : ∀ (fuel iS sz : Nat) (a0 : HierMode) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType) (a5 : List EntityType) (a6 : List EntityType) (a7 : List EntityType), Tot (parentsFGen fuel iS sz a0 a1 a2 a3 a4 a5 a6 a7)
  | 0, _, _, _, _, _, _, _, _, _, _ => by rw [parentsFGen, (worker% gen SchemaGen.ParentsF [8] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6, a7 => by
    rw [parentsFGen, (worker% gen SchemaGen.ParentsF [8] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a6 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_parentsF f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_ancElem, tot_fact% tot_ancElems]

theorem tot_entsF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : HierMode) (a5 : List EntityType) (a6 : List EntityType) (a7 : List EntityType) (a8 : List EntityType) (a9 : List EntityType) (a10 : List EntityType) (a11 : List (EntityType × Bool)), Tot (entsFGen fuel iS sz a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _, _ => by rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11 => by
    rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]
    rcases sz with _ | s <;> rcases a11 with _ | ⟨⟨_, _ | _⟩, _⟩ <;> tot_search' [tot_fact% (tot_entsF f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF]

theorem tot_entsAll : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (a5 : HierMode) (a6 : Skeleton), Tot (entsAllGen fuel iS sz a0 a1 a2 a3 a4 a5 a6)
  | 0, _, _, _, _, _, _, _, _, _ => by rw [entsAllGen, (worker% gen SchemaGen.EntsAll [7] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6 => by
    rw [entsAllGen, (worker% gen SchemaGen.EntsAll [7] eq_def)]
    rcases sz with _ | s <;> tot_search' [tot_fact% (tot_entsAll f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF]


/-! ## Actions -/

noncomputable abbrev notInUIDGen := worker% gen SchemaGen.NotInUID [0] (G := SGen)
theorem tot_notInUID : ∀ (fuel iS sz : Nat) (a0 : List EntityUID), Tot (notInUIDGen fuel iS sz a0)
  | 0, _, _, _ => by rw [notInUIDGen, (worker% gen SchemaGen.NotInUID [0] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0 => by
    rw [notInUIDGen, (worker% gen SchemaGen.NotInUID [0] eq_def)]
    rcases sz with _ | s <;> rcases a0 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_notInUID f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode]


noncomputable abbrev aElemGen := worker% gen SchemaGen.AElem [5] (G := SGen)
noncomputable abbrev aElemsGen := worker% gen SchemaGen.AElems [5] (G := SGen)
noncomputable abbrev aCandsGen := worker% gen SchemaGen.ACands [4] (G := SGen)
noncomputable abbrev aParentsGen := worker% gen SchemaGen.AParents [7] (G := SGen)
noncomputable abbrev appliesFGen := worker% gen SchemaGen.AppliesF [4] (G := SGen)
noncomputable abbrev appliesBoundedGen := worker% gen SchemaGen.AppliesBounded [5] (G := SGen)
noncomputable abbrev appliesNEGen := worker% gen SchemaGen.AppliesNE [5] (G := SGen)
noncomputable abbrev appliesNEFGen := worker% gen SchemaGen.AppliesNEF [6] (G := SGen)
noncomputable abbrev principalsFGen := worker% gen SchemaGen.PrincipalsF [5] (G := SGen)
noncomputable abbrev rawResourcesGen := worker% gen SchemaGen.RawResources [6] (G := SGen)
noncomputable abbrev resourcesFGen := worker% gen SchemaGen.ResourcesF [7] (G := SGen)
noncomputable abbrev actsBGen := worker% gen SchemaGen.ActsB [11] (G := SGen)
noncomputable abbrev actsRGen := worker% gen SchemaGen.ActsR [11, 12] (G := SGen)
noncomputable abbrev actsAllBGen := worker% gen SchemaGen.ActsAllB [6] (G := SGen)
noncomputable abbrev actsAllRGen := worker% gen SchemaGen.ActsAllR [6, 7] (G := SGen)
noncomputable abbrev reqFreeGen := worker% gen SchemaGen.ReqFree [4] (G := SGen)
theorem tot_aElem : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List (EntityUID × Nat)) (a3 : Nat) (a4 : List EntityUID), Tot (aElemGen fuel iS sz a0 a1 a2 a3 a4)
  | 0, _, _, _, _, _, _, _ => by rw [aElemGen, (worker% gen SchemaGen.AElem [5] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4 => by
    rw [aElemGen, (worker% gen SchemaGen.AElem [5] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> tot_search' [tot_fact% (tot_aElem f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode]

theorem tot_aElems : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List (EntityUID × Nat)) (a3 : Nat) (a4 : List EntityUID), Tot (aElemsGen fuel iS sz a0 a1 a2 a3 a4)
  | 0, _, _, _, _, _, _, _ => by rw [aElemsGen, (worker% gen SchemaGen.AElems [5] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4 => by
    rw [aElemsGen, (worker% gen SchemaGen.AElems [5] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> tot_search' [tot_fact% (tot_aElems f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem]

theorem tot_aCands : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : List (EntityUID × Nat)) (a2 : Nat) (a3 : List EntityUID), Tot (aCandsGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [aCandsGen, (worker% gen SchemaGen.ACands [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [aCandsGen, (worker% gen SchemaGen.ACands [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> tot_search' [tot_fact% (tot_aCands f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems]

theorem tot_aParents : ∀ (fuel iS sz : Nat) (a0 : HierMode) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : List (EntityUID × Nat)) (a5 : Nat) (a6 : List EntityUID), Tot (aParentsGen fuel iS sz a0 a1 a2 a3 a4 a5 a6)
  | 0, _, _, _, _, _, _, _, _, _ => by rw [aParentsGen, (worker% gen SchemaGen.AParents [7] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6 => by
    rw [aParentsGen, (worker% gen SchemaGen.AParents [7] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a3 <;> tot_search' [tot_fact% (tot_aParents f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands]

theorem tot_appliesF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType), Tot (appliesFGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [appliesFGen, (worker% gen SchemaGen.AppliesF [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [appliesFGen, (worker% gen SchemaGen.AppliesF [4] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> tot_search' [tot_fact% (tot_appliesF f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents]

theorem tot_appliesBounded : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (a4 : Nat), Tot (appliesBoundedGen fuel iS sz a0 a1 a2 a3 a4)
  | 0, _, _, _, _, _, _, _ => by rw [appliesBoundedGen, (worker% gen SchemaGen.AppliesBounded [5] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4 => by
    rw [appliesBoundedGen, (worker% gen SchemaGen.AppliesBounded [5] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a4 with _ | _ <;> tot_search' [tot_fact% (tot_appliesBounded f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF]

theorem tot_appliesNE : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (a4 : Nat), Tot (appliesNEGen fuel iS sz a0 a1 a2 a3 a4)
  | 0, _, _, _, _, _, _, _ => by rw [appliesNEGen, (worker% gen SchemaGen.AppliesNE [5] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4 => by
    rw [appliesNEGen, (worker% gen SchemaGen.AppliesNE [5] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a4 with _ | _ <;> tot_search' [tot_fact% (tot_appliesNE f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded]

theorem tot_appliesNEF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType) (a5 : Nat), Tot (appliesNEFGen fuel iS sz a0 a1 a2 a3 a4 a5)
  | 0, _, _, _, _, _, _, _, _ => by rw [appliesNEFGen, (worker% gen SchemaGen.AppliesNEF [6] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5 => by
    rw [appliesNEFGen, (worker% gen SchemaGen.AppliesNEF [6] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a5 with _ | _ <;> tot_search' [tot_fact% (tot_appliesNEF f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE]

theorem tot_principalsF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType), Tot (principalsFGen fuel iS sz a0 a1 a2 a3 a4)
  | 0, _, _, _, _, _, _, _ => by rw [principalsFGen, (worker% gen SchemaGen.PrincipalsF [5] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4 => by
    rw [principalsFGen, (worker% gen SchemaGen.PrincipalsF [5] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> tot_search' [tot_fact% (tot_principalsF f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF]

theorem tot_rawResources : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (a4 : Nat) (a5 : List EntityType), Tot (rawResourcesGen fuel iS sz a0 a1 a2 a3 a4 a5)
  | 0, _, _, _, _, _, _, _, _ => by rw [rawResourcesGen, (worker% gen SchemaGen.RawResources [6] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5 => by
    rw [rawResourcesGen, (worker% gen SchemaGen.RawResources [6] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a4 with _ | _ <;> rcases a5 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_rawResources f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF]

theorem tot_resourcesF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType) (a5 : Nat) (a6 : List EntityType), Tot (resourcesFGen fuel iS sz a0 a1 a2 a3 a4 a5 a6)
  | 0, _, _, _, _, _, _, _, _, _ => by rw [resourcesFGen, (worker% gen SchemaGen.ResourcesF [7] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6 => by
    rw [resourcesFGen, (worker% gen SchemaGen.ResourcesF [7] eq_def)]
    rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a5 with _ | _ <;> rcases a6 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_resourcesF f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources]

theorem tot_actsB : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : HierMode) (a5 : List EntityType) (a6 : List EntityType) (a7 : List EntityUID) (a8 : List (EntityUID × Nat)) (a9 : Nat) (a10 : List (EntityUID × Nat)), Tot (actsBGen fuel iS sz a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by rw [actsBGen, (worker% gen SchemaGen.ActsB [11] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 => by
    rw [actsBGen, (worker% gen SchemaGen.ActsB [11] eq_def)]
    rcases sz with _ | s <;> rcases a10 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_actsB f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF]

theorem tot_actsR : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : HierMode) (a5 : List EntityType) (a6 : List EntityType) (a7 : List EntityUID) (a8 : List (EntityUID × Nat)) (a9 : Nat) (a10 : List (EntityUID × Nat)), Tot (actsRGen fuel iS sz a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10)
  | 0, _, _, _, _, _, _, _, _, _, _, _, _, _ => by rw [actsRGen, (worker% gen SchemaGen.ActsR [11, 12] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10 => by
    rw [actsRGen, (worker% gen SchemaGen.ActsR [11, 12] eq_def)]
    rcases sz with _ | s <;> rcases a10 with _ | ⟨_, _⟩ <;> tot_search' [tot_fact% (tot_actsR f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB]

theorem tot_actsAllB : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : HierMode) (a4 : Skeleton) (a5 : Nat), Tot (actsAllBGen fuel iS sz a0 a1 a2 a3 a4 a5)
  | 0, _, _, _, _, _, _, _, _ => by rw [actsAllBGen, (worker% gen SchemaGen.ActsAllB [6] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5 => by
    rw [actsAllBGen, (worker% gen SchemaGen.ActsAllB [6] eq_def)]
    rcases sz with _ | s <;> tot_search' [tot_fact% (tot_actsAllB f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR]

theorem tot_actsAllR : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : HierMode) (a4 : Skeleton) (a5 : Nat), Tot (actsAllRGen fuel iS sz a0 a1 a2 a3 a4 a5)
  | 0, _, _, _, _, _, _, _, _ => by rw [actsAllRGen, (worker% gen SchemaGen.ActsAllR [6, 7] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5 => by
    rw [actsAllRGen, (worker% gen SchemaGen.ActsAllR [6, 7] eq_def)]
    rcases sz with _ | s <;> tot_search' [tot_fact% (tot_actsAllR f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB]

theorem tot_reqFree : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType), Tot (reqFreeGen fuel iS sz a0 a1 a2 a3)
  | 0, _, _, _, _, _, _ => by rw [reqFreeGen, (worker% gen SchemaGen.ReqFree [4] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3 => by
    rw [reqFreeGen, (worker% gen SchemaGen.ReqFree [4] eq_def)]
    rcases sz with _ | s <;> tot_search' [tot_fact% (tot_reqFree f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR]


/-! ## The schema generator -/

noncomputable abbrev genTypeEnvFGen := worker% gen SchemaGen.GenTypeEnvF [6, 8] (G := SGen)
theorem tot_genTypeEnvF : ∀ (fuel iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : Bool) (a5 : Bool) (a6 : Nat), Tot (genTypeEnvFGen fuel iS sz a0 a1 a2 a3 a4 a5 a6)
  | 0, _, _, _, _, _, _, _, _, _ => by rw [genTypeEnvFGen, (worker% gen SchemaGen.GenTypeEnvF [6, 8] eq_def)]; exact tot_outOfFuel
  | f + 1, iS, sz, a0, a1, a2, a3, a4, a5, a6 => by
    rw [genTypeEnvFGen, (worker% gen SchemaGen.GenTypeEnvF [6, 8] eq_def)]
    rcases sz with _ | s <;> rcases a3 <;> tot_search' [tot_fact% (tot_genTypeEnvF f), tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree, tot_fact% tot_run_lt, tot_fact% tot_run_kindOf, tot_fact% tot_gen_eq, tot_fact% tot_arbString, tot_fact% tot_arbListString, tot_fact% tot_arbName, tot_fact% tot_arbMode]



/-! ## Sureness: the skeleton -/

theorem sok_run_lt {n : Nat} (hn : 0 < n) :
    sok (Specimen.TotalFor.run (P := fun k => k < n) : SGen Nat) = 1 := by
  show sok (Specimen.Backtrack.backtrack ((List.range n).map fun x =>
    (1, fun _ => if x < n then (pure x : SGen Nat) else Specimen.Fail.fail))) = 1
  refine sok_backtrack_of_sure (fun p hp => ?_) ⟨(1, fun _ => if 0 < n then pure 0 else Specimen.Fail.fail),
    List.mem_map.mpr ⟨0, List.mem_range.mpr hn, rfl⟩, Nat.one_pos, by simp [hn]⟩
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
  dsimp only
  split
  · exact total_of_sok (sok_pure _)
  · exact tot_fail

theorem sok_total_pickAtET (a0 : List EntityType) :
    ∀ a1, a1 ≤ a0.length → sok ((worker% total SchemaGen.PickAtET [2] (Gₘ := SGen)) a0 a1) = 1 := by
  induction a0 with
  | nil =>
    intro a1 h
    obtain rfl : a1 = 0 := by simpa using h
    rw [(worker% total SchemaGen.PickAtET [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    refine sok_backtrack_of_sure (fun p hp => ?_) ⟨_, List.mem_cons_self, by norm_num, by simp [sok_pure]⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> tot_br []
  | cons x xs ih =>
    intro a1 h
    have htot := fun a => tot_total_pickAtET xs a
    rw [(worker% total SchemaGen.PickAtET [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    rcases a1 with _ | _ | i
    · refine sok_backtrack_of_sure (fun p hp => ?_) ⟨_, List.mem_cons_self, by norm_num, by simp [sok_pure]⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
    · refine sok_backtrack_of_sure (fun p hp => ?_)
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by norm_num, ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
      · dsimp only
        refine sok_backtrack_of_sure (fun p hp => ?_) ⟨_, List.mem_cons_self, by norm_num, by simp [sok_pure]⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
    · have hi : i + 1 ≤ xs.length := by simp at h; omega
      refine sok_backtrack_of_sure (fun p hp => ?_)
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by norm_num, ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
      · dsimp only
        refine sok_backtrack_of_sure (fun p hp => ?_)
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by norm_num, ?_⟩
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
        · dsimp only
          exact sok_bind_one (ih _ hi) fun _ => sok_pure _


theorem sok_total_pickAtUID (a0 : List EntityUID) :
    ∀ a1, a1 ≤ a0.length → sok ((worker% total SchemaGen.PickAtUID [2] (Gₘ := SGen)) a0 a1) = 1 := by
  induction a0 with
  | nil =>
    intro a1 h
    obtain rfl : a1 = 0 := by simpa using h
    rw [(worker% total SchemaGen.PickAtUID [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    refine sok_backtrack_of_sure (fun p hp => ?_) ⟨_, List.mem_cons_self, by norm_num, by simp [sok_pure]⟩
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> dsimp only <;> tot_br []
  | cons x xs ih =>
    intro a1 h
    have htot := fun a => tot_total_pickAtUID xs a
    rw [(worker% total SchemaGen.PickAtUID [2] eq_def)]
    simp only [Specimen.Total.orElseW]
    rcases a1 with _ | _ | i
    · refine sok_backtrack_of_sure (fun p hp => ?_) ⟨_, List.mem_cons_self, by norm_num, by simp [sok_pure]⟩
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
      rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
    · refine sok_backtrack_of_sure (fun p hp => ?_)
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by norm_num, ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
      · dsimp only
        refine sok_backtrack_of_sure (fun p hp => ?_) ⟨_, List.mem_cons_self, by norm_num, by simp [sok_pure]⟩
        simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
    · have hi : i + 1 ≤ xs.length := by simp at h; omega
      refine sok_backtrack_of_sure (fun p hp => ?_)
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by norm_num, ?_⟩
      · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
        rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
      · dsimp only
        refine sok_backtrack_of_sure (fun p hp => ?_)
          ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by norm_num, ?_⟩
        · simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
          rcases hp with rfl | rfl <;> dsimp only <;> tot_br [htot _]
        · dsimp only
          exact sok_bind_one (ih _ hi) fun _ => sok_pure _


/-- A pick succeeds surely: its index is in range. -/
theorem sok_run_pickET (a0 : List EntityType) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.PickET a0 o) : SGen _) = 1 := by
  show sok ((worker% total SchemaGen.PickET [1] (Gₘ := SGen)) a0) = 1
  rw [(worker% total SchemaGen.PickET [1] eq_def)]
  refine sok_bind_one_of_support (sok_run_lt (Nat.succ_pos _)) fun i hi => ?_
  exact sok_bind_one (sok_total_pickAtET a0 i
    (Nat.lt_add_one_iff.mp
      ((Specimen.Correctness.produces_run_iff (P := fun k => k < a0.length + 1)).mp hi))) fun _ => sok_pure _

theorem sok_run_pickUID (a0 : List EntityUID) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.PickUID a0 o) : SGen _) = 1 := by
  show sok ((worker% total SchemaGen.PickUID [1] (Gₘ := SGen)) a0) = 1
  rw [(worker% total SchemaGen.PickUID [1] eq_def)]
  refine sok_bind_one_of_support (sok_run_lt (Nat.succ_pos _)) fun i hi => ?_
  exact sok_bind_one (sok_total_pickAtUID a0 i
    (Nat.lt_add_one_iff.mp
      ((Specimen.Correctness.produces_run_iff (P := fun k => k < a0.length + 1)).mp hi))) fun _ => sok_pure _

/-- `Ranked n us` draws a rank below `n` for each of `us`: surely when there are at most `n`. -/
theorem sok_total_ranked : ∀ (n : Nat) (us : List EntityUID), us.length ≤ n →
    sok ((worker% total SchemaGen.Ranked [2] (Gₘ := SGen)) n us) = 1
  | n, [], _ => by rw [(worker% total SchemaGen.Ranked [2] eq_def)]; sok_struct []
  | n, u :: us, h => by
    have ih := sok_total_ranked n us (by simp at h; omega)
    have hn : 0 < n := by simp at h; omega
    rw [(worker% total SchemaGen.Ranked [2] eq_def)]
    sok_struct [ih, sok_run_lt hn]

theorem sok_run_ranked_length (us : List EntityUID) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.Ranked us.length us o) : SGen _) = 1 :=
  sok_total_ranked _ us le_rfl

theorem sok_rawNamesNE_false (f iS sz : Nat) (b : Bool) : sok (rawNamesNEGen (f + 1) iS sz false b) = 1 := by
  rw [rawNamesNEGen, (worker% gen SchemaGen.RawNamesNE [2] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]

theorem sok_rawNamesNE_true (f iS sz : Nat) (b : Bool) :
    sok (rawNamesNEGen (f + 2) iS (sz + 1) true b) = 1 := by
  rw [rawNamesNEGen, (worker% gen SchemaGen.RawNamesNE [2] eq_def)]
  sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_gen_nameIf, sok_fact% (sok_rawNamesNE_false f)]

theorem sok_gen_rawNamesNE_false (b : Bool) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun x => RawNamesNE false b x) (G := SGen) s l) = 1 :=
  sok_rawNamesNE_false s l s b

theorem sok_gen_rawNamesNE_true (b : Bool) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun x => RawNamesNE true b x) (G := SGen) (s + 1) l) = 1 :=
  sok_rawNamesNE_true s l s b

/-! ## Sureness: total programs -/

theorem sok_total_anyMode  : sok ((worker% total SchemaGen.AnyMode [0] (Gₘ := SGen)) ) = 1 := by
  rw [(worker% total SchemaGen.AnyMode [0] eq_def)]
  sok_struct []

theorem sok_run_anyMode  :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.AnyMode  o) : SGen _) = 1 := sok_total_anyMode 

theorem sok_total_boolIf (a0 : Bool) : sok ((worker% total SchemaGen.BoolIf [1] (Gₘ := SGen)) a0) = 1 := by
  rw [(worker% total SchemaGen.BoolIf [1] eq_def)]
  sok_struct []

theorem sok_run_boolIf (a0 : Bool) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.BoolIf a0 o) : SGen _) = 1 := sok_total_boolIf a0

theorem sok_total_shadowArrET (a0 : Bool) (a1 : List EntityType) : sok ((worker% total SchemaGen.ShadowArrET [2] (Gₘ := SGen)) a0 a1) = 1 := by
  rw [(worker% total SchemaGen.ShadowArrET [2] eq_def)]
  sok_struct []

theorem sok_run_shadowArrET (a0 : Bool) (a1 : List EntityType) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.ShadowArrET a0 a1 o) : SGen _) = 1 := sok_total_shadowArrET a0 a1

theorem sok_total_shadowArrUID (a0 : Bool) (a1 : List EntityUID) : sok ((worker% total SchemaGen.ShadowArrUID [2] (Gₘ := SGen)) a0 a1) = 1 := by
  rw [(worker% total SchemaGen.ShadowArrUID [2] eq_def)]
  sok_struct []

theorem sok_run_shadowArrUID (a0 : Bool) (a1 : List EntityUID) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.ShadowArrUID a0 a1 o) : SGen _) = 1 := sok_total_shadowArrUID a0 a1

theorem sok_total_keyArrET (a0 : Bool) (a1 : List EntityType) : sok ((worker% total SchemaGen.KeyArrET [2] (Gₘ := SGen)) a0 a1) = 1 := by
  rw [(worker% total SchemaGen.KeyArrET [2] eq_def)]
  sok_struct []

theorem sok_run_keyArrET (a0 : Bool) (a1 : List EntityType) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.KeyArrET a0 a1 o) : SGen _) = 1 := sok_total_keyArrET a0 a1

theorem sok_total_keyArrUID (a0 : Bool) (a1 : List EntityUID) : sok ((worker% total SchemaGen.KeyArrUID [2] (Gₘ := SGen)) a0 a1) = 1 := by
  rw [(worker% total SchemaGen.KeyArrUID [2] eq_def)]
  sok_struct []

theorem sok_run_keyArrUID (a0 : Bool) (a1 : List EntityUID) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.KeyArrUID a0 a1 o) : SGen _) = 1 := sok_total_keyArrUID a0 a1

theorem sok_total_setArrET (a0 : Bool) (a1 : List EntityType) : sok ((worker% total SchemaGen.SetArrET [2] (Gₘ := SGen)) a0 a1) = 1 := by
  rw [(worker% total SchemaGen.SetArrET [2] eq_def)]
  sok_struct []

theorem sok_run_setArrET (a0 : Bool) (a1 : List EntityType) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.SetArrET a0 a1 o) : SGen _) = 1 := sok_total_setArrET a0 a1

theorem sok_total_setArrUID (a0 : Bool) (a1 : List EntityUID) : sok ((worker% total SchemaGen.SetArrUID [2] (Gₘ := SGen)) a0 a1) = 1 := by
  rw [(worker% total SchemaGen.SetArrUID [2] eq_def)]
  sok_struct []

theorem sok_run_setArrUID (a0 : Bool) (a1 : List EntityUID) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.SetArrUID a0 a1 o) : SGen _) = 1 := sok_total_setArrUID a0 a1

theorem sok_total_setArrStr (a0 : Bool) (a1 : List String) : sok ((worker% total SchemaGen.SetArrStr [2] (Gₘ := SGen)) a0 a1) = 1 := by
  rw [(worker% total SchemaGen.SetArrStr [2] eq_def)]
  sok_struct []

theorem sok_run_setArrStr (a0 : Bool) (a1 : List String) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.SetArrStr a0 a1 o) : SGen _) = 1 := sok_total_setArrStr a0 a1

theorem sok_total_attrArr (a0 : Bool) (a1 : Bool) (a2 : List (Attr × QualifiedType)) : sok ((worker% total SchemaGen.AttrArr [3] (Gₘ := SGen)) a0 a1 a2) = 1 := by
  rw [(worker% total SchemaGen.AttrArr [3] eq_def)]
  sok_struct []

theorem sok_run_attrArr (a0 : Bool) (a1 : Bool) (a2 : List (Attr × QualifiedType)) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.AttrArr a0 a1 a2 o) : SGen _) = 1 := sok_total_attrArr a0 a1 a2

theorem sok_total_typesOf : ∀ (a0 : List EntityUID), sok ((worker% total SchemaGen.TypesOf [1] (Gₘ := SGen)) a0) = 1
  | [] => by rw [(worker% total SchemaGen.TypesOf [1] eq_def)]; sok_struct []
  | (x :: xs) => by
    have ih := sok_total_typesOf xs
    rw [(worker% total SchemaGen.TypesOf [1] eq_def)]
    sok_struct [ih, sok_run_lt _]

theorem sok_run_typesOf (a0 : List EntityUID) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.TypesOf a0 o) : SGen _) = 1 := sok_total_typesOf a0

theorem sok_total_stdNames : ∀ (a0 : List (EntityType × Bool)), sok ((worker% total SchemaGen.StdNames [1] (Gₘ := SGen)) a0) = 1
  | [] => by rw [(worker% total SchemaGen.StdNames [1] eq_def)]; sok_struct []
  | (⟨x, false⟩ :: xs) => by
    have ih := sok_total_stdNames xs
    rw [(worker% total SchemaGen.StdNames [1] eq_def)]
    sok_struct [ih, sok_run_lt _]
  | (⟨x, true⟩ :: xs) => by
    have ih := sok_total_stdNames xs
    rw [(worker% total SchemaGen.StdNames [1] eq_def)]
    sok_struct [ih, sok_run_lt _]

theorem sok_run_stdNames (a0 : List (EntityType × Bool)) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.StdNames a0 o) : SGen _) = 1 := sok_total_stdNames a0

theorem sok_total_enumNames : ∀ (a0 : List (EntityType × Bool)), sok ((worker% total SchemaGen.EnumNames [1] (Gₘ := SGen)) a0) = 1
  | [] => by rw [(worker% total SchemaGen.EnumNames [1] eq_def)]; sok_struct []
  | (⟨x, false⟩ :: xs) => by
    have ih := sok_total_enumNames xs
    rw [(worker% total SchemaGen.EnumNames [1] eq_def)]
    sok_struct [ih, sok_run_lt _]
  | (⟨x, true⟩ :: xs) => by
    have ih := sok_total_enumNames xs
    rw [(worker% total SchemaGen.EnumNames [1] eq_def)]
    sok_struct [ih, sok_run_lt _]

theorem sok_run_enumNames (a0 : List (EntityType × Bool)) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.EnumNames a0 o) : SGen _) = 1 := sok_total_enumNames a0

theorem sok_total_kinds : ∀ (a0 : List EntityType), sok ((worker% total SchemaGen.Kinds [1] (Gₘ := SGen)) a0) = 1
  | [] => by rw [(worker% total SchemaGen.Kinds [1] eq_def)]; sok_struct []
  | (x :: xs) => by
    have ih := sok_total_kinds xs
    rw [(worker% total SchemaGen.Kinds [1] eq_def)]
    sok_struct [ih, sok_run_lt _]

theorem sok_run_kinds (a0 : List EntityType) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.Kinds a0 o) : SGen _) = 1 := sok_total_kinds a0

theorem sok_total_subET : ∀ (a0 : List EntityType), sok ((worker% total SchemaGen.SubET [1] (Gₘ := SGen)) a0) = 1
  | [] => by rw [(worker% total SchemaGen.SubET [1] eq_def)]; sok_struct []
  | (x :: xs) => by
    have ih := sok_total_subET xs
    rw [(worker% total SchemaGen.SubET [1] eq_def)]
    sok_struct [ih, sok_run_lt _]

theorem sok_run_subET (a0 : List EntityType) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.SubET a0 o) : SGen _) = 1 := sok_total_subET a0

theorem sok_total_subUID : ∀ (a0 : List EntityUID), sok ((worker% total SchemaGen.SubUID [1] (Gₘ := SGen)) a0) = 1
  | [] => by rw [(worker% total SchemaGen.SubUID [1] eq_def)]; sok_struct []
  | (x :: xs) => by
    have ih := sok_total_subUID xs
    rw [(worker% total SchemaGen.SubUID [1] eq_def)]
    sok_struct [ih, sok_run_lt _]

theorem sok_run_subUID (a0 : List EntityUID) :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.SubUID a0 o) : SGen _) = 1 := sok_total_subUID a0

theorem sok_total_kindOf  : sok ((worker% total SchemaGen.KindOf [0] (Gₘ := SGen)) ) = 1 := by
  rw [(worker% total SchemaGen.KindOf [0] eq_def)]
  sok_struct []

theorem sok_run_kindOf  :
    sok (Specimen.TotalFor.run (P := fun o => SchemaGen.KindOf  o) : SGen _) = 1 := sok_total_kindOf 



/-! ## Sureness: the skeleton, with names and actions -/

theorem sok_namesF_true (f l sz : Nat) (m i : Bool) : sok (namesFGen (f + 1) (l + 1) sz m true i) = 1 := by
  rw [namesFGen, (worker% gen SchemaGen.NamesF [3] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_gen_rawNamesNE_true, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_namesF_false (f iS sz : Nat) (m i : Bool) : sok (namesFGen (f + 1) iS sz m false i) = 1 := by
  rw [namesFGen, (worker% gen SchemaGen.NamesF [3] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_gen_rawNamesNE_false, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_rawUidsNE_false (f iS sz : Nat) (a i : Bool) (ks : List EntityType) :
    sok (rawUidsNEGen (f + 1) iS sz false a i ks) = 1 := by
  rw [rawUidsNEGen, (worker% gen SchemaGen.RawUidsNE [4] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]

theorem sok_rawUidsNE_true (f iS sz : Nat) (a i : Bool) (ks : List EntityType) :
    sok (rawUidsNEGen (f + 2) iS (sz + 1) true a i ks) = 1 := by
  rw [rawUidsNEGen, (worker% gen SchemaGen.RawUidsNE [4] eq_def)]
  sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_gen_actTyOK, sok_fact% sok_arbString, sok_fact% (sok_rawUidsNE_false f)]

theorem sok_gen_rawUidsNE_true (a i : Bool) (ks : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun x => RawUidsNE true a i ks x) (G := SGen) (s + 1) l) = 1 :=
  sok_rawUidsNE_true s l s a i ks

theorem sok_gen_rawUidsNE_false (a i : Bool) (ks : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun x => RawUidsNE false a i ks x) (G := SGen) s l) = 1 :=
  sok_rawUidsNE_false s l s a i ks

-- The search tries each `sure` fact at every branch; on Lean 4.36 one that does not apply (its flag
-- `true` against the branch's `false`) is rejected only after the worker is unfolded.
set_option maxHeartbeats 3000000 in
theorem sok_uidsF (f l sz : Nat) (m a d i : Bool) (ks : List EntityType) :
    sok (uidsFGen (f + 1) (l + 1) sz m a d i ks) = 1 := by
  rw [uidsFGen, (worker% gen SchemaGen.UidsF [5, 6, 7] eq_def)]
  rcases sz with _ | s <;> rcases d
  all_goals sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]
    sure [sok_fact% sok_gen_rawUidsNE_true, sok_fact% sok_gen_rawUidsNE_false, sok_fact% sok_run_ranked_length, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_gen_namesF_true (m i : Bool) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun ks => NamesF m true i ks) (G := SGen) s (l + 1)) = 1 :=
  sok_namesF_true s l s m i

theorem sok_gen_namesF_false (m i : Bool) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun ks => NamesF m false i ks) (G := SGen) s l) = 1 :=
  sok_namesF_false s l s m i

theorem sok_gen_uidsF (m a d i : Bool) (ks : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun p : List EntityUID × List EntityType × List (EntityUID × Nat) =>
      UidsF m a d i ks p.1 p.2.1 p.2.2) (G := SGen) s (l + 1)) = 1 :=
  sok_uidsF s l s m a d i ks

/-- **The skeleton is drawn surely**, at any flags, once the leaf size allows a name. -/
theorem sok_skelF (f l sz : Nat) (m a d i : Bool) : sok (skelFGen (f + 1) (l + 1) sz m a d i) = 1 := by
  rw [skelFGen, (worker% gen SchemaGen.SkelF [4] eq_def)]
  rcases sz with _ | s <;> rcases d <;> rcases i
  all_goals sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]
    sure [sok_fact% sok_gen_namesF_true, sok_fact% sok_gen_namesF_false, sok_fact% sok_gen_uidsF, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]


/-! ## Sureness: entity entries -/

theorem sok_tyF (f iS sz : Nat) (m d i c : Bool) (ks ats : List EntityType) :
    sok (tyFGen (f + 1) iS sz m d i c ks ats) = 1 := by
  rw [tyFGen, (worker% gen SchemaGen.TyF [6] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_fieldsF (f iS sz : Nat) (m d i c : Bool) (ks ats : List EntityType) :
    sok (fieldsFGen (f + 1) iS sz m d i c ks ats) = 1 := by
  rw [fieldsFGen, (worker% gen SchemaGen.FieldsF [6] eq_def)]
  rcases sz with _ | s <;> rcases m <;> rcases d <;> rcases i <;> rcases c <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_recTyF (f iS sz : Nat) (m d i c : Bool) (ks ats : List EntityType) :
    sok (recTyFGen (f + 1) iS sz m d i c ks ats) = 1 := by
  rw [recTyFGen, (worker% gen SchemaGen.RecTyF [6] eq_def)]
  rcases sz with _ | s <;> rcases m <;> rcases d <;> rcases i <;> rcases c <;>
    sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_fieldsF, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_tagsF (f iS sz : Nat) (m d i : Bool) (ks ats : List EntityType) :
    sok (tagsFGen (f + 1) iS sz m d i ks ats) = 1 := by
  rw [tagsFGen, (worker% gen SchemaGen.TagsF [5] eq_def)]
  rcases sz with _ | s <;> rcases m <;> rcases d <;> rcases i <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_rawStrs (f iS sz : Nat) : sok (rawStrsGen (f + 1) iS sz) = 1 := by
  rw [rawStrsGen, (worker% gen SchemaGen.RawStrs [0] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]

theorem sok_rawStrsNE (f iS sz : Nat) (e : Bool) : sok (rawStrsNEGen (f + 1) iS sz e) = 1 := by
  rw [rawStrsNEGen, (worker% gen SchemaGen.RawStrsNE [1] eq_def)]
  rcases sz with _ | s <;> rcases e <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_rawStrs, sok_fact% sok_arbString]

theorem sok_eidsF (f iS sz : Nat) (m e : Bool) : sok (eidsFGen (f + 1) iS sz m e) = 1 := by
  rw [eidsFGen, (worker% gen SchemaGen.EidsF [2] eq_def)]
  rcases sz with _ | s <;> rcases m <;> rcases e <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_rawStrsNE, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_parentsF (f iS sz : Nat) (r : HierMode) (m d : Bool) (ks sks eks seen seenStd : List EntityType) :
    sok (parentsFGen (f + 1) iS sz r m d ks sks eks seen seenStd) = 1 := by
  rw [parentsFGen, (worker% gen SchemaGen.ParentsF [8] eq_def)]
  rcases sz with _ | s <;> rcases r <;> rcases m <;> rcases d <;> rcases seen with _ | ⟨_, _⟩ <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_pickET, sok_fact% sok_run_pickUID, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

/-- The entries are drawn surely when the size allows one per name (each entry takes one). -/
theorem sok_entsF : ∀ (kinds : List (EntityType × Bool)) (f iS sz : Nat) (m e d i : Bool) (r : HierMode)
    (ks sks eks ats seen seenStd : List EntityType), kinds.length ≤ sz → sz ≤ f →
    sok (entsFGen (f + 1) iS sz m e d i r ks sks eks ats seen seenStd kinds) = 1
  | [], f, iS, sz, m, e, d, i, r, ks, sks, eks, ats, seen, seenStd, _, _ => by
    rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]
    rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]
  | (x, b) :: kinds, f, iS, sz, m, e, d, i, r, ks, sks, eks, ats, seen, seenStd, hl, hf => by
    obtain ⟨s, rfl⟩ : ∃ s, sz = s + 1 := ⟨sz - 1, by simp at hl; omega⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ih := fun iS seen seenStd =>
      sok_entsF kinds f iS s m e d i r ks sks eks ats seen seenStd (by simp at hl; omega) (by omega)
    rw [entsFGen, (worker% gen SchemaGen.EntsF [12] eq_def)]
    rcases b <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% ih, sok_fact% sok_parentsF,
      sok_fact% sok_recTyF, sok_fact% sok_tagsF, sok_fact% sok_eidsF, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]


/-! ## Lengths: a skeleton drawn at leaf size `l` has at most `l` names and actions -/

theorem length_le_of_nodup_sub {α : Type} {xs ys : List α} (hn : ys.Nodup) (hs : ∀ y ∈ ys, y ∈ xs) :
    ys.length ≤ xs.length :=
  (List.subperm_of_subset hn hs).length_le

theorem rawNamesNE_len : ∀ (f iS sz : Nat) (ne i : Bool),
    succObs.spec (rawNamesNEGen f iS sz ne i) (fun xs => xs.length ≤ sz)
  | 0, _, _, _, _ => by rw [rawNamesNEGen, (worker% gen SchemaGen.RawNamesNE [2] eq_def)]; walk
  | f + 1, iS, sz, ne, i => by
    have ih : ∀ (iS sz : Nat) (ne i : Bool), succObs.spec ((worker% gen SchemaGen.RawNamesNE [2])
        f iS sz ne i : SGen _) (fun xs => xs.length ≤ sz) := rawNamesNE_len f
    rw [rawNamesNEGen, (worker% gen SchemaGen.RawNamesNE [2] eq_def)]
    rcases sz with _ | s <;> rcases ne <;> walk [ih] <;> simp only [List.length_cons, List.length_nil] <;> omega

theorem rawUidsNE_len : ∀ (f iS sz : Nat) (d a i : Bool) (ks : List EntityType),
    succObs.spec (rawUidsNEGen f iS sz d a i ks) (fun xs => xs.length ≤ sz)
  | 0, _, _, _, _, _, _ => by rw [rawUidsNEGen, (worker% gen SchemaGen.RawUidsNE [4] eq_def)]; walk
  | f + 1, iS, sz, d, a, i, ks => by
    have ih : ∀ (iS sz : Nat) (d a i : Bool) (ks : List EntityType), succObs.spec
        ((worker% gen SchemaGen.RawUidsNE [4]) f iS sz d a i ks : SGen _) (fun xs => xs.length ≤ sz) :=
      rawUidsNE_len f
    rw [rawUidsNEGen, (worker% gen SchemaGen.RawUidsNE [4] eq_def)]
    rcases sz with _ | s <;> rcases d <;> walk [ih] <;> simp only [List.length_cons, List.length_nil] <;> omega


theorem gen_rawNamesNE_len (ne i : Bool) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun x => RawNamesNE ne i x) (G := SGen) s l)
      (fun xs => xs.length ≤ s) := rawNamesNE_len (s + 1) l s ne i

theorem gen_rawUidsNE_len (d a i : Bool) (ks : List EntityType) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun x => RawUidsNE d a i ks x) (G := SGen) s l)
      (fun xs => xs.length ≤ s) := rawUidsNE_len (s + 1) l s d a i ks

theorem _root_.Cedar.Validation.Relational.SchemaGen.KeyArrET.length_le {m xs ys} (h : KeyArrET m xs ys) : ys.length ≤ xs.length :=
  length_le_of_nodup_sub h.nodup h.sub
theorem _root_.Cedar.Validation.Relational.SchemaGen.KeyArrUID.length_le {m xs ys} (h : KeyArrUID m xs ys) : ys.length ≤ xs.length :=
  length_le_of_nodup_sub h.nodup h.sub
theorem _root_.Cedar.Validation.Relational.SchemaGen.ShadowArrET.length_le {i xs ys} (h : ShadowArrET i xs ys) : ys.length ≤ xs.length := by
  cases h <;> simp [unshadowET, List.length_filter_le]
theorem _root_.Cedar.Validation.Relational.SchemaGen.ShadowArrUID.length_le {i xs ys} (h : ShadowArrUID i xs ys) : ys.length ≤ xs.length := by
  cases h <;> simp [unshadowUID, List.length_filter_le]

theorem namesF_len : ∀ (f iS sz : Nat) (m ne i : Bool),
    succObs.spec (namesFGen f iS sz m ne i) (fun ks => ks.length ≤ iS)
  | 0, _, _, _, _, _ => by rw [namesFGen, (worker% gen SchemaGen.NamesF [3] eq_def)]; walk
  | f + 1, iS, sz, m, ne, i => by
    rw [namesFGen, (worker% gen SchemaGen.NamesF [3] eq_def)]
    rcases sz with _ | s <;> walk [gen_rawNamesNE_len] <;>
      exact (by assumption : ShadowArrET _ _ _).length_le.trans
        ((by assumption : KeyArrET _ _ _).length_le.trans (by assumption))

theorem uidsF_len : ∀ (f iS sz : Nat) (m a d i : Bool) (ks : List EntityType),
    succObs.spec (uidsFGen f iS sz m a d i ks) (fun p => p.1.length ≤ iS ∧ p.2.2.length ≤ iS)
  | 0, _, _, _, _, _, _, _ => by rw [uidsFGen, (worker% gen SchemaGen.UidsF [5, 6, 7] eq_def)]; walk
  | f + 1, iS, sz, m, a, d, i, ks => by
    rw [uidsFGen, (worker% gen SchemaGen.UidsF [5, 6, 7] eq_def)]
    rcases sz with _ | s <;> walk [gen_rawUidsNE_len] <;>
    · have hu := (by assumption : ShadowArrUID _ _ _).length_le.trans
        ((by assumption : KeyArrUID _ _ _).length_le.trans (by assumption))
      first
        | exact hu
        | (have hr := congrArg List.length (by assumption : Ranked _ _ _).keys
           simp only [List.length_map, id] at hr; omega)

theorem gen_namesF_len (m ne i : Bool) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun ks => NamesF m ne i ks) (G := SGen) s l)
      (fun ks => ks.length ≤ l) := namesF_len (s + 1) l s m ne i

theorem gen_uidsF_len (m a d i : Bool) (ks : List EntityType) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun p : List EntityUID × List EntityType × List (EntityUID × Nat) =>
      UidsF m a d i ks p.1 p.2.1 p.2.2) (G := SGen) s l) (fun p => p.1.length ≤ l ∧ p.2.2.length ≤ l) :=
  uidsF_len (s + 1) l s m a d i ks

/-- **A skeleton drawn at leaf size `l` has at most `l` names, and at most `l` actions.** -/
@[simp] theorem skel_kinds (ks kinds sks eks uids ats ranked) :
    (Skeleton.mk ks kinds sks eks uids ats ranked).kinds = kinds := rfl
@[simp] theorem skel_uids (ks kinds sks eks uids ats ranked) :
    (Skeleton.mk ks kinds sks eks uids ats ranked).uids = uids := rfl
@[simp] theorem skel_ranked (ks kinds sks eks uids ats ranked) :
    (Skeleton.mk ks kinds sks eks uids ats ranked).ranked = ranked := rfl

theorem skelF_len : ∀ (f iS sz : Nat) (m a d i : Bool),
    succObs.spec (skelFGen f iS sz m a d i)
      (fun sk => sk.kinds.length ≤ iS ∧ sk.uids.length ≤ iS ∧ sk.ranked.length ≤ iS)
  | 0, _, _, _, _, _, _ => by rw [skelFGen, (worker% gen SchemaGen.SkelF [4] eq_def)]; walk
  | f + 1, iS, sz, m, a, d, i => by
    rw [skelFGen, (worker% gen SchemaGen.SkelF [4] eq_def)]
    rcases sz with _ | s <;> walk [gen_namesF_len, gen_uidsF_len] <;>
    (try simp only []) <;>
    first
      | omega
      | exact (‹_ ≤ _ ∧ _ ≤ _›).1
      | exact (‹_ ≤ _ ∧ _ ≤ _›).2
      | (have hk := congrArg List.length (by assumption : Kinds _ _).keys
         simp only [List.length_map, id] at hk; omega)


/-! ## Sureness: the entities, closed -/

theorem _root_.Cedar.Validation.Relational.SchemaGen.EntsF.keys
    {m e d i r ks sks eks ats seen seenStd kinds ents}
    (h : EntsF m e d i r ks sks eks ats seen seenStd kinds ents) :
    ents.map Prod.fst = kinds.map Prod.fst := by
  induction h <;> simp_all

/-- With distinct keys, the closure producer succeeds surely: its checks pass (`isClosed_closeAll`). -/
theorem sok_closeGen_ents (c m : Bool) {g : List (EntityType × EntitySchemaEntry)}
    (hnd : (g.map Prod.fst).Nodup) :
    sok (closeGen entAncs entWith (isClosed entAncs) c m g : SGen _) = 1 := by
  have ht : ∀ s, sok (closeTry entAncs entWith (isClosed entAncs) s g : SGen _) = 1 := fun s => by
    unfold closeTry; rw [ite_eq_left (isClosed_closeAll setsAncs_ent s hnd)]; exact sok_pure _
  have ho : ∀ s, sok (closeOr entAncs entWith (isClosed entAncs) s g : SGen _) = 1 := fun s => by
    unfold closeOr; split <;> exact sok_pure _
  unfold closeGen
  rcases c <;> rcases m
  · refine sok_frequency (by simp) fun p hp _ => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sok_pure _
    · exact ho _
    · exact ho _
  · refine sok_frequency (by simp) fun p hp _ => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact sok_pure _
    · exact ho _
  · refine sok_frequency (by simp) fun p hp _ => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact ht _
  · exact ht _

theorem sok_gen_entsF (m e d i : Bool) (r : HierMode) (ks sks eks ats seen seenStd : List EntityType)
    (kinds : List (EntityType × Bool)) (s l : Nat) (h : kinds.length ≤ s) :
    sok (BacktrackGenFor.gen
      (P := fun pre => EntsF m e d i r ks sks eks ats seen seenStd kinds pre) (G := SGen) s l) = 1 :=
  sok_entsF kinds s l s m e d i r ks sks eks ats seen seenStd h le_rfl

theorem gen_entsF_sound (m e d i : Bool) (r : HierMode) (ks sks eks ats seen seenStd : List EntityType)
    (kinds : List (EntityType × Bool)) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen
      (P := fun pre => EntsF m e d i r ks sks eks ats seen seenStd kinds pre) (G := SGen) s l)
      (fun pre => EntsF m e d i r ks sks eks ats seen seenStd kinds pre) :=
  (worker% gen SchemaGen.EntsF [12] sound) (s + 1) l s m e d i r ks sks eks ats seen seenStd kinds

/-- **The entities are drawn surely**, closed or not, when the leaf size allows one per name and the
names are distinct. -/
theorem sok_entsAll (f iS sz : Nat) (m e d c i : Bool) (r : HierMode) (sk : Skeleton)
    (hlen : sk.kinds.length ≤ iS) (hnd : (sk.kinds.map Prod.fst).Nodup) :
    sok (entsAllGen (f + 1) iS sz m e d c i r sk) = 1 := by
  rw [entsAllGen, (worker% gen SchemaGen.EntsAll [7] eq_def)]
  rcases sz with _ | s <;>
  · refine sok_backtrack_one _ (by simp [Specimen.Backtrack.sumWeights]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    refine sok_bind_one_of_support (sok_gen_entsF _ _ _ _ _ _ _ _ _ _ _ _ _ _ hlen) fun pre hpre => ?_
    have hkeys := (gen_entsF_sound _ _ _ _ _ _ _ _ _ _ _ _ _ _ pre hpre).keys
    exact sok_bind_one (sok_closeGen_ents c m (by simp only [id]; rw [hkeys]; exact hnd)) fun _ => sok_pure _

/-! ## Sureness: action entries -/

theorem sok_appliesF (f iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) : sok (appliesFGen (f + 1) iS sz a0 a1 a2 a3) = 1 := by
  rw [appliesFGen, (worker% gen SchemaGen.AppliesF [4] eq_def)]
  rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_gen_appliesF (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.AppliesF a0 a1 a2 a3 o) (G := SGen) s l) = 1 :=
  sok_appliesF s l s a0 a1 a2 a3

theorem sok_appliesBounded (f iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (a4 : Nat) : sok (appliesBoundedGen (f + 1) iS sz a0 a1 a2 a3 a4) = 1 := by
  rw [appliesBoundedGen, (worker% gen SchemaGen.AppliesBounded [5] eq_def)]
  rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a4 with _ | _ <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf, sok_fact% sok_gen_appliesF]

theorem sok_gen_appliesBounded (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (a4 : Nat) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.AppliesBounded a0 a1 a2 a3 a4 o) (G := SGen) s l) = 1 :=
  sok_appliesBounded s l s a0 a1 a2 a3 a4

theorem sok_principalsF (f iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType) : sok (principalsFGen (f + 1) iS sz a0 a1 a2 a3 a4) = 1 := by
  rw [principalsFGen, (worker% gen SchemaGen.PrincipalsF [5] eq_def)]
  rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf, sok_fact% sok_gen_appliesF, sok_fact% sok_gen_appliesBounded]

theorem sok_gen_principalsF (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.PrincipalsF a0 a1 a2 a3 a4 o) (G := SGen) s l) = 1 :=
  sok_principalsF s l s a0 a1 a2 a3 a4

theorem sok_rawResources (f iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (a4 : Nat) (a5 : List EntityType) : sok (rawResourcesGen (f + 1) iS sz a0 a1 a2 a3 a4 a5) = 1 := by
  rw [rawResourcesGen, (worker% gen SchemaGen.RawResources [6] eq_def)]
  rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a5 with _ | ⟨_, _⟩ <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf, sok_fact% sok_gen_appliesF, sok_fact% sok_gen_appliesBounded, sok_fact% sok_gen_principalsF]

theorem sok_gen_rawResources (a0 : Bool) (a1 : Bool) (a2 : List EntityType) (a3 : List EntityType) (a4 : Nat) (a5 : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.RawResources a0 a1 a2 a3 a4 a5 o) (G := SGen) s l) = 1 :=
  sok_rawResources s l s a0 a1 a2 a3 a4 a5

theorem sok_resourcesF (f iS sz : Nat) (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType) (a5 : Nat) (a6 : List EntityType) : sok (resourcesFGen (f + 1) iS sz a0 a1 a2 a3 a4 a5 a6) = 1 := by
  rw [resourcesFGen, (worker% gen SchemaGen.ResourcesF [7] eq_def)]
  rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf, sok_fact% sok_gen_appliesF, sok_fact% sok_gen_appliesBounded, sok_fact% sok_gen_principalsF, sok_fact% sok_gen_rawResources]

theorem sok_gen_resourcesF (a0 : Bool) (a1 : Bool) (a2 : Bool) (a3 : List EntityType) (a4 : List EntityType) (a5 : Nat) (a6 : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.ResourcesF a0 a1 a2 a3 a4 a5 a6 o) (G := SGen) s l) = 1 :=
  sok_resourcesF s l s a0 a1 a2 a3 a4 a5 a6

theorem sok_aParents (f iS sz : Nat) (a0 : HierMode) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : List (EntityUID × Nat)) (a5 : Nat) (a6 : List EntityUID) : sok (aParentsGen (f + 1) iS sz a0 a1 a2 a3 a4 a5 a6) = 1 := by
  rw [aParentsGen, (worker% gen SchemaGen.AParents [7] eq_def)]
  rcases sz with _ | s <;> rcases a0 <;> rcases a1 <;> rcases a2 <;> rcases a3 <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% sok_run_pickET, sok_fact% sok_run_pickUID, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf, sok_fact% sok_gen_appliesF, sok_fact% sok_gen_appliesBounded, sok_fact% sok_gen_principalsF, sok_fact% sok_gen_rawResources, sok_fact% sok_gen_resourcesF]

theorem sok_gen_aParents (a0 : HierMode) (a1 : Bool) (a2 : Bool) (a3 : Bool) (a4 : List (EntityUID × Nat)) (a5 : Nat) (a6 : List EntityUID) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.AParents a0 a1 a2 a3 a4 a5 a6 o) (G := SGen) s l) = 1 :=
  sok_aParents s l s a0 a1 a2 a3 a4 a5 a6



theorem sok_gen_recTyF (m d i c : Bool) (ks ats : List EntityType) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.RecTyF m d i c ks ats o) (G := SGen) s l) = 1 :=
  sok_recTyF s l s m d i c ks ats

/-- The remaining actions are drawn surely when the size allows one per action. -/
theorem sok_actsB : ∀ (todo : List (EntityUID × Nat)) (f iS sz : Nat) (m a d i : Bool) (r : HierMode)
    (ks ats : List EntityType) (uids : List EntityUID) (ranked : List (EntityUID × Nat)) (b : Nat),
    todo.length ≤ sz → sz ≤ f → sok (actsBGen (f + 1) iS sz m a d i r ks ats uids ranked b todo) = 1
  | [], f, iS, sz, m, a, d, i, r, ks, ats, uids, ranked, b, _, _ => by
    rw [actsBGen, (worker% gen SchemaGen.ActsB [11] eq_def)]
    rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]
  | (u, k) :: todo, f, iS, sz, m, a, d, i, r, ks, ats, uids, ranked, b, hl, hf => by
    obtain ⟨s, rfl⟩ : ∃ s, sz = s + 1 := ⟨sz - 1, by simp at hl; omega⟩
    obtain ⟨f, rfl⟩ : ∃ f', f = f' + 1 := ⟨f - 1, by omega⟩
    have ih := fun iS b => sok_actsB todo f iS s m a d i r ks ats uids ranked b (by simp at hl; omega) (by omega)
    rw [actsBGen, (worker% gen SchemaGen.ActsB [11] eq_def)]
    sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% ih, sok_fact% sok_gen_recTyF, sok_fact% sok_gen_appliesF, sok_fact% sok_gen_appliesBounded, sok_fact% sok_gen_principalsF, sok_fact% sok_gen_rawResources, sok_fact% sok_gen_resourcesF, sok_fact% sok_gen_aParents, sok_fact% sok_recTyF, sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

/-! ## Sureness: the request and the action closure -/

theorem sok_gen_defined_ne (ets : List EntityType) (h : ets ≠ []) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun et => Schema.DefinedEntityType ets et) (G := SGen) s l) = 1 := by
  dsimp only [BacktrackGenFor.gen]
  simp only [show ets.isEmpty = false from by simpa using h, Bool.false_eq_true, ↓reduceIte]
  refine sok_bind_one_of_support (sok_chooseNat _ _ _) fun i hi => ?_
  have := (chooseNat_range hi).2
  rw [List.getElem?_eq_getElem (by have := List.length_pos_of_ne_nil h; omega)]
  exact sok_pure _


/-- A name to refer to, at `decl`: an entity type, or without `idents` an action type. -/
def RefOK (i : Bool) (ks ats : List EntityType) : Prop := ks ≠ [] ∨ (i = false ∧ ats ≠ [])

theorem sok_refIf_true (f iS sz : Nat) (i : Bool) (ks ats : List EntityType) (h : RefOK i ks ats) :
    sok (refIfGen (f + 1) iS sz true i ks ats) = 1 := by
  rw [refIfGen, (worker% gen SchemaGen.RefIf [4] eq_def)]
  rcases h with h | ⟨rfl, h⟩
  · rcases sz with _ | s <;> rcases i
    all_goals sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% (sok_gen_defined_ne ks h)]
  · rcases sz with _ | s
    all_goals sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% (sok_gen_defined_ne ats h)]

theorem sok_gen_refIf_true (i : Bool) (ks ats : List EntityType) (h : RefOK i ks ats) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.RefIf true i ks ats o) (G := SGen) s l) = 1 :=
  sok_refIf_true s l s i ks ats h

theorem sok_appliesNE (f iS sz : Nat) (i : Bool) (ks ats : List EntityType) (h : RefOK i ks ats) (n : Nat)
    (hn : 1 ≤ n) : sok (appliesNEGen (f + 1) iS sz true i ks ats n) = 1 := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [appliesNEGen, (worker% gen SchemaGen.AppliesNE [5] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% (sok_gen_refIf_true i ks ats h), sok_fact% sok_gen_appliesBounded]

theorem sok_gen_appliesNE (i : Bool) (ks ats : List EntityType) (h : RefOK i ks ats) (n : Nat) (hn : 1 ≤ n) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.AppliesNE true i ks ats n o) (G := SGen) s l) = 1 :=
  sok_appliesNE s l s i ks ats h n hn

theorem sok_appliesNEF (f iS sz : Nat) (m i : Bool) (ks ats : List EntityType) (h : RefOK i ks ats) (n : Nat)
    (hn : 1 ≤ n) : sok (appliesNEFGen (f + 1) iS sz m true i ks ats n) = 1 := by
  rw [appliesNEFGen, (worker% gen SchemaGen.AppliesNEF [6] eq_def)]
  rcases sz with _ | s <;> sok_search [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree] sure [sok_fact% (sok_gen_appliesNE i ks ats h n hn), sok_fact% sok_run_anyMode, sok_fact% sok_run_attrArr, sok_fact% sok_run_boolIf, sok_fact% sok_run_enumNames, sok_fact% sok_run_keyArrET, sok_fact% sok_run_keyArrUID, sok_fact% sok_run_kindOf, sok_fact% sok_run_kinds, sok_fact% sok_run_ranked_length, sok_fact% sok_run_setArrET, sok_fact% sok_run_setArrStr, sok_fact% sok_run_setArrUID, sok_fact% sok_run_shadowArrET, sok_fact% sok_run_shadowArrUID, sok_fact% sok_run_stdNames, sok_fact% sok_run_subET, sok_fact% sok_run_subUID, sok_fact% sok_run_typesOf]

theorem sok_gen_appliesNEF (m i : Bool) (ks ats : List EntityType) (h : RefOK i ks ats) (n : Nat) (hn : 1 ≤ n) (s l : Nat) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.AppliesNEF m true i ks ats n o) (G := SGen) s l) = 1 :=
  sok_appliesNEF s l s m i ks ats h n hn

theorem sok_gen_actsB (m a d i : Bool) (r : HierMode) (ks ats : List EntityType) (uids : List EntityUID)
    (ranked : List (EntityUID × Nat)) (b : Nat) (todo : List (EntityUID × Nat)) (s l : Nat)
    (h : todo.length ≤ s) :
    sok (BacktrackGenFor.gen (P := fun o => SchemaGen.ActsB m a d i r ks ats uids ranked b todo o)
      (G := SGen) s l) = 1 :=
  sok_actsB todo s l s m a d i r ks ats uids ranked b h le_rfl

theorem gen_appliesNEF_sound (m d i : Bool) (ks ats : List EntityType) (n s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun o => SchemaGen.AppliesNEF m d i ks ats n o) (G := SGen) s l)
      (fun o => SchemaGen.AppliesNEF m d i ks ats n o) :=
  (worker% gen SchemaGen.AppliesNEF [6] sound) (s + 1) l s m d i ks ats n

/-- **The request is placed surely** on the first action left, when there is a name to refer to,
an environment of the budget for it, and size for the actions after it. -/
theorem sok_actsR_cons (f iS sz : Nat) (m a i : Bool) (r : HierMode) (ks ats : List EntityType)
    (uids : List EntityUID) (ranked : List (EntityUID × Nat)) (b : Nat) (u : EntityUID) (k : Nat)
    (todo : List (EntityUID × Nat)) (h : RefOK i ks ats) (hb : 1 ≤ b) (hl : todo.length ≤ iS) :
    sok (actsRGen (f + 1) iS sz m a true i r ks ats uids ranked b ((u, k) :: todo)) = 1 := by
  rw [actsRGen, (worker% gen SchemaGen.ActsR [11, 12] eq_def)]
  rcases sz with _ | s <;>
  · simp only [List.filterMap_cons, List.filterMap_nil, ↓reduceIte]
    refine sok_backtrack_of_sure ?_ ?_
    · try simp only [List.mem_cons, or_false, forall_eq_or_imp, forall_eq, List.not_mem_nil,
          ]
      repeat' apply And.intro
      all_goals tot_walk [tot_fact% tot_run_pickET, tot_fact% tot_run_pickUID, tot_fact% tot_run_aCands, tot_fact% tot_arbAttr, tot_fact% tot_run_anyMode, tot_fact% tot_run_boolIf, tot_fact% tot_run_shadowArrET, tot_fact% tot_run_shadowArrUID, tot_fact% tot_run_keyArrET, tot_fact% tot_run_keyArrUID, tot_fact% tot_run_setArrET, tot_fact% tot_run_setArrUID, tot_fact% tot_run_setArrStr, tot_fact% tot_run_attrArr, tot_fact% tot_run_lowerOf, tot_fact% tot_run_typesOf, tot_fact% tot_run_ranked, tot_fact% tot_run_stdNames, tot_fact% tot_run_enumNames, tot_fact% tot_run_kinds, tot_fact% tot_run_subET, tot_fact% tot_run_subUID, tot_fact% tot_boolIf, tot_fact% tot_rawStrs, tot_fact% tot_kindOf, tot_fact% tot_subET, tot_fact% tot_subUID, tot_fact% tot_setArrET, tot_fact% tot_setArrStr, tot_fact% tot_setArrUID, tot_fact% tot_keyArrET, tot_fact% tot_keyArrUID, tot_fact% tot_shadowArrET, tot_fact% tot_shadowArrUID, tot_fact% tot_typesOf, tot_fact% tot_ranked, tot_fact% tot_lowerOf, tot_fact% tot_stdNames, tot_fact% tot_enumNames, tot_fact% tot_anyMode, tot_fact% tot_rawStrsNE, tot_fact% tot_kinds, tot_fact% tot_gen_nameIf, tot_fact% tot_gen_actTyOK, tot_fact% tot_arbUID, tot_fact% tot_gen_closeEnts, tot_fact% tot_gen_closeActs, tot_fact% tot_gen_definedUID, tot_fact% tot_gen_defined, tot_fact% tot_rawNamesNE, tot_fact% tot_namesF, tot_fact% tot_rawUidsNE, tot_fact% tot_uidsF, tot_fact% tot_skelF, tot_fact% tot_eidsF, tot_fact% tot_refIf, tot_fact% tot_tyRefIf, tot_fact% tot_refAny, tot_fact% tot_attrArr, tot_fact% tot_tyF, tot_fact% tot_fieldsF, tot_fact% tot_recTyF, tot_fact% tot_tagsF, tot_fact% tot_ancElem, tot_fact% tot_ancElems, tot_fact% tot_parentsF, tot_fact% tot_entsF, tot_fact% tot_entsAll, tot_fact% tot_notInUID, tot_fact% tot_aElem, tot_fact% tot_aElems, tot_fact% tot_aCands, tot_fact% tot_aParents, tot_fact% tot_appliesF, tot_fact% tot_appliesBounded, tot_fact% tot_appliesNE, tot_fact% tot_appliesNEF, tot_fact% tot_principalsF, tot_fact% tot_rawResources, tot_fact% tot_resourcesF, tot_fact% tot_actsB, tot_fact% tot_actsR, tot_fact% tot_actsAllB, tot_fact% tot_actsAllR, tot_fact% tot_reqFree]
    · refine ⟨_, List.mem_cons_self, by norm_num, ?_⟩
      dsimp only
      refine sok_bind_one_of_support (sok_gen_appliesNEF _ _ _ _ h _ hb _ _) fun ps hps => ?_
      have hps' := (gen_appliesNEF_sound _ _ _ _ _ _ _ _ ps hps).ok
      refine sok_bind_one (sok_gen_defined_ne ps hps'.2.2.2 _ _) fun p => ?_
      refine sok_bind_one (sok_gen_recTyF _ _ _ _ _ _ _ _) fun ctx => ?_
      have hpos := List.length_pos_of_ne_nil hps'.2.2.2
      refine sok_bind_one_of_support (sok_gen_appliesNEF _ _ _ _ h _ (Nat.div_pos hps'.2.2.1 hpos) _ _)
        fun rs hrs => ?_
      have hrs' := (gen_appliesNEF_sound _ _ _ _ _ _ _ _ rs hrs).ok
      refine sok_bind_one (sok_gen_actsB _ _ _ _ _ _ _ _ _ _ _ _ _ hl) fun acts => ?_
      refine sok_bind_one (sok_gen_defined_ne rs hrs'.2.2.2 _ _) fun res => ?_
      exact sok_bind_one (sok_gen_aParents _ _ _ _ _ _ _ _ _) fun ancs => sok_pure _


/-! ## Acyclic actions: parents rank lower -/

theorem _root_.Cedar.Validation.Relational.SchemaGen.AParents.lower {r m d ranked k uids ps}
    (h : AParents r m d true ranked k uids ps) (hd : d = true) : ∀ y ∈ ps, y ∈ lowerOf ranked k := by
  subst hd
  cases h
  case denseLowerT h₁ h₂ => exact fun y hy => subUID_sub h₁ y (h₂.sub y hy)
  case freeT raw h₁ h₂ =>
    intro y hy
    have hy := h₂.sub y hy
    simp only [id] at hy
    clear h₂
    induction h₁ with
    | nil => cases hy
    | cons x xs hx _ ih =>
      rcases List.mem_cons.mp hy with rfl | hy
      · cases hx
        case declT hc hm =>
          cases hc
          case lowerT hl => cases hl; exact definedUID_iff_mem.mp hm
      · exact ih hy
  case sparseLowerT h | chainLowerT h => exact fun y hy => (h.ok (m := m)).1 y hy
  case flatT => exact fun _ h => absurd h List.not_mem_nil

theorem _root_.Cedar.Validation.Relational.SchemaGen.ActsB.lower {m i r ks ats uids ranked b todo acts}
    (h : ActsB m true true i r ks ats uids ranked b todo acts) (ht : ∀ x ∈ todo, x ∈ ranked) :
    ∀ q ∈ acts, ∃ k, (q.1, k) ∈ ranked ∧ ∀ p ∈ actAncs q.2, p ∈ lowerOf ranked k := by
  induction h with
  | nil => simp
  | cons b u k todo ps rs ancs ctx acts _ _ ha _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨k, ht _ List.mem_cons_self, ha.lower rfl⟩
    · exact ih (fun x hx => ht x (List.mem_cons_of_mem _ hx)) q hq

/-- Where every given parent ranks below its child, the hierarchy has no cycle. -/
theorem acyclic_of_ranked {g : List (EntityUID × ActionSchemaEntry)} {ranked : List (EntityUID × Nat)}
    (hnd : (ranked.map Prod.fst).Nodup)
    (hg : ∀ q ∈ g, ∃ k, (q.1, k) ∈ ranked ∧ ∀ p ∈ actAncs q.2, p ∈ lowerOf ranked k) :
    ∀ t, ¬ Relation.TransGen (Edge actAncs g) t t := by
  have huniq : ∀ {x j j'}, (x, j) ∈ ranked → (x, j') ∈ ranked → j = j' := fun h h' =>
    congrArg Prod.snd (List.inj_on_of_nodup_map hnd h h' rfl)
  have hstep : ∀ {a c}, Edge actAncs g a c → ∃ ka kc, (a, ka) ∈ ranked ∧ (c, kc) ∈ ranked ∧ kc < ka := by
    intro a c he
    obtain ⟨q, hq, rfl, hc⟩ := lookupAncs_mem actAncs he
    obtain ⟨k, hk, hl⟩ := hg q hq
    obtain ⟨j, hj, hjk⟩ := mem_lowerOf.mp (hl c hc)
    exact ⟨k, j, hk, hj, hjk⟩
  have hpath : ∀ {a c}, Relation.TransGen (Edge actAncs g) a c →
      ∃ ka kc, (a, ka) ∈ ranked ∧ (c, kc) ∈ ranked ∧ kc < ka := by
    intro a c h
    induction h with
    | single he => exact hstep he
    | tail _ he ih =>
      obtain ⟨ka, kb, ha, hb, hlt⟩ := ih
      obtain ⟨kb', kc, hb', hc, hlt'⟩ := hstep he
      have := huniq hb hb'
      exact ⟨ka, kc, ha, hc, by omega⟩
  intro t h
  obtain ⟨k, k', hk, hk', hlt⟩ := hpath h
  have := huniq hk hk'
  omega

/-- With distinct keys and, under `wfActs`, no cycle, the action closure producer succeeds surely. -/
theorem sok_closeGen_acts (a m : Bool) {g : List (EntityUID × ActionSchemaEntry)}
    (hnd : (g.map Prod.fst).Nodup) (hacyc : a = true → ∀ t, ¬ Relation.TransGen (Edge actAncs g) t t) :
    sok (closeGen actAncs actWith (fun g => isClosed actAncs g && isIrrefl actAncs g) a m g : SGen _) = 1 := by
  have ho : ∀ s, sok (closeOr actAncs actWith (fun g => isClosed actAncs g && isIrrefl actAncs g) s g : SGen _) = 1 :=
    fun s => by unfold closeOr; split <;> exact sok_pure _
  unfold closeGen
  rcases a <;> rcases m
  · refine sok_frequency (by simp) fun p hp _ => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl | rfl
    · exact sok_pure _
    · exact ho _
    · exact ho _
  · refine sok_frequency (by simp) fun p hp _ => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl
    · exact sok_pure _
    · exact ho _
  all_goals
    have ht : ∀ s, sok (closeTry actAncs actWith (fun g => isClosed actAncs g && isIrrefl actAncs g) s g : SGen _) = 1 :=
      fun s => by
        unfold closeTry
        rw [ite_eq_left (by simp only [isClosed_closeAll setsAncs_act s hnd, isIrrefl_closeAll setsAncs_act s hnd (hacyc rfl), Bool.and_self])]
        exact sok_pure _
  · refine sok_frequency (by simp) fun p hp _ => ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hp
    rcases hp with rfl | rfl <;> exact ht _
  · exact ht _

theorem gen_actsR_sound (m a d i : Bool) (r : HierMode) (ks ats : List EntityType) (uids : List EntityUID)
    (ranked : List (EntityUID × Nat)) (b : Nat) (todo : List (EntityUID × Nat)) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen
      (P := fun (o : List (EntityUID × ActionSchemaEntry) × RequestType) => SchemaGen.ActsR m a d i r ks ats uids ranked b todo o.1 o.2) (G := SGen) s l)
      (fun (o : List (EntityUID × ActionSchemaEntry) × RequestType) => SchemaGen.ActsR m a d i r ks ats uids ranked b todo o.1 o.2) :=
  (worker% gen SchemaGen.ActsR [11, 12] sound) (s + 1) l s m a d i r ks ats uids ranked b todo

theorem sok_gen_actsR_cons (m a i : Bool) (r : HierMode) (ks ats : List EntityType)
    (uids : List EntityUID) (ranked : List (EntityUID × Nat)) (b : Nat) (u : EntityUID) (k : Nat)
    (todo : List (EntityUID × Nat)) (h : RefOK i ks ats) (hb : 1 ≤ b) (s l : Nat) (hl : todo.length ≤ l) :
    sok (BacktrackGenFor.gen
      (P := fun (o : List (EntityUID × ActionSchemaEntry) × RequestType) => SchemaGen.ActsR m a true i r ks ats uids ranked b ((u, k) :: todo) o.1 o.2)
      (G := SGen) s l) = 1 :=
  sok_actsR_cons s l s m a i r ks ats uids ranked b u k todo h hb hl

/-- **The action entries are drawn surely**: given a name to refer to, a request environment, at least
one action, size for them, and distinct action UIDs. -/
theorem sok_actsAllR (f iS sz : Nat) (m a i : Bool) (r : HierMode) (sk : Skeleton) (b : Nat)
    (h : RefOK i sk.ks sk.ats) (hb : 1 ≤ b) (hne : sk.ranked ≠ []) (hlen : sk.ranked.length ≤ iS)
    (hrks : sk.ranked.map Prod.fst = sk.uids) (hnd : sk.uids.Nodup) :
    sok (actsAllRGen (f + 1) iS sz m a i r sk b) = 1 := by
  obtain ⟨⟨u, k⟩, todo, hrk⟩ := List.exists_cons_of_ne_nil hne
  rw [actsAllRGen, (worker% gen SchemaGen.ActsAllR [6, 7] eq_def)]
  rcases sz with _ | s <;>
  · refine sok_backtrack_one _ (by simp [Specimen.Backtrack.sumWeights]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    rw [hrk] at hlen ⊢
    refine sok_bind_one_of_support (sok_gen_actsR_cons _ _ _ _ _ _ _ _ _ u k todo h hb _ _
      (by simp only [List.length_cons] at hlen; omega)) fun pre hpre => ?_
    have hR := gen_actsR_sound _ _ _ _ _ _ _ _ _ _ _ _ _ pre hpre
    rw [← hrk] at hR
    have hkeys := (hR.ok hrks).1
    have hnd' : ((id pre.1).map Prod.fst).Nodup := by simp only [id]; rw [hkeys, hrks]; exact hnd
    refine sok_bind_one (sok_closeGen_acts a m hnd' fun ha t => ?_) fun _ => sok_pure _
    subst ha
    exact acyclic_of_ranked (hrks ▸ hnd) (hR.toB.lower fun x hx => hx) t

/-! ## The skeleton has a name and an action -/

theorem unshadowET_ne {xs : List EntityType} (h : xs ≠ []) : unshadowET xs ≠ [] := by
  unfold unshadowET
  by_cases hu : ∃ x ∈ xs, x.path.isEmpty = true
  · obtain ⟨x, hx, hp⟩ := hu
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, by simp [hp]⟩)
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs h
    refine List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, Bool.and_eq_true,
      beq_iff_eq, not_and]
    exact .inr fun y hy hp => absurd ⟨y, hy, hp⟩ hu

theorem unshadowUID_ne {xs : List EntityUID} (h : xs ≠ []) : unshadowUID xs ≠ [] := by
  unfold unshadowUID
  by_cases hu : ∃ x ∈ xs, x.ty.path.isEmpty = true
  · obtain ⟨x, hx, hp⟩ := hu
    exact List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, by simp [hp]⟩)
  · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs h
    refine List.ne_nil_of_mem (List.mem_filter.mpr ⟨hx, ?_⟩)
    simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, List.any_eq_false, Bool.and_eq_true,
      beq_iff_eq, not_and]
    exact .inr fun y hy hp => absurd ⟨y, hy, hp⟩ hu

theorem _root_.Cedar.Validation.Relational.SchemaGen.KeyArrET.ne {m xs ys} (h : KeyArrET m xs ys)
    (hne : xs ≠ []) : ys ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne
  cases h
  all_goals first
    | exact List.ne_nil_of_mem (mem_canonicalize.mpr hx)
    | exact List.ne_nil_of_mem (mem_dedupKeep.mpr hx)

theorem _root_.Cedar.Validation.Relational.SchemaGen.KeyArrUID.ne {m xs ys} (h : KeyArrUID m xs ys)
    (hne : xs ≠ []) : ys ≠ [] := by
  obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil xs hne
  cases h
  all_goals first
    | exact List.ne_nil_of_mem (mem_canonicalize.mpr hx)
    | exact List.ne_nil_of_mem (mem_dedupKeep.mpr hx)

theorem _root_.Cedar.Validation.Relational.SchemaGen.ShadowArrET.ne {i xs ys} (h : ShadowArrET i xs ys)
    (hne : xs ≠ []) : ys ≠ [] := by
  cases h
  all_goals first | exact hne | exact unshadowET_ne hne

theorem _root_.Cedar.Validation.Relational.SchemaGen.ShadowArrUID.ne {i xs ys} (h : ShadowArrUID i xs ys)
    (hne : xs ≠ []) : ys ≠ [] := by
  cases h
  all_goals first | exact hne | exact unshadowUID_ne hne

/-- At `wfRest`, the skeleton has an action, and with `idents` an entity type name. -/
theorem _root_.Cedar.Validation.Relational.SchemaGen.SkelF.ne {m a i sk} (h : SkelF m a true i sk) :
    sk.uids ≠ [] ∧ (i = true → sk.ks ≠ []) := by
  cases h
  case mk hn _ _ _ hu =>
    refine ⟨?_, fun hi => ?_⟩
    · cases hu
      case mk rawU u₁ hr hk hs _ _ =>
        cases hr
        exact hs.ne (hk.ne (by simp))
    · subst hi
      cases hn
      case mk rawN ks₁ hr hk hs =>
        cases hr
        exact hs.ne (hk.ne (by simp))

theorem gen_skelF_sound (m a d i : Bool) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun sk => SchemaGen.SkelF m a d i sk) (G := SGen) s l)
      (fun sk => SchemaGen.SkelF m a d i sk) :=
  (worker% gen SchemaGen.SkelF [4] sound) (s + 1) l s m a d i

/-- **The schema generator never fails at `wfRest`**, given a request environment in the budget and
a leaf size of at least one (a name and an action to draw). -/
theorem sok_genTypeEnvF_decl (m a e c i : Bool) (b s l : Nat) (hb : 1 ≤ b) (hl : 1 ≤ l) :
    sok (BacktrackGenFor.gen
      (P := fun p : HierMode × TypeEnv => GenTypeEnvF m a e true c i p.1 b p.2) (G := SGen) s l) = 1 := by
  obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
  show sok (genTypeEnvFGen (s + 1) (l + 1) s m a e true c i b) = 1
  rw [genTypeEnvFGen, (worker% gen SchemaGen.GenTypeEnvF [6, 8] eq_def)]
  rcases s with _ | s <;>
  · refine sok_backtrack_one _ (by simp [Specimen.Backtrack.sumWeights]) ?_
    simp only [List.mem_cons, List.mem_nil_iff, or_false, forall_eq]
    refine sok_bind_one (sok_run_anyMode) fun r => ?_
    refine sok_bind_one_of_support (sok_skelF _ _ _ _ _ _ _) fun sk hsk => ?_
    have hS := gen_skelF_sound _ _ _ _ _ _ sk hsk
    have hlen := skelF_len _ _ _ _ _ _ _ sk hsk
    have hinv := hS.inv
    have hne := hS.ne
    refine sok_bind_one (sok_actsAllR _ _ _ _ _ _ _ _ b ?_ hb ?_ hlen.2.2 hinv.ranked_keys hinv.uids_nodup)
      fun p => ?_
    · rcases i
      · exact .inr ⟨rfl, by simp only [id]; rw [hinv.ats_eq]; simpa using hne.1⟩
      · exact .inl (hne.2 rfl)
    · intro h
      have hk := hinv.ranked_keys
      simp only [id] at h
      rw [h, List.map_nil] at hk
      exact hne.1 hk.symm
    · rcases p with ⟨acts, reqty⟩
      refine sok_bind_one (sok_entsAll _ _ _ _ _ _ _ _ _ _ hlen.1 ?_) fun _ => sok_pure _
      simp only [id]; rw [hinv.kinds_keys]; exact hinv.ks_nodup

end Cedar.Validation.Relational.SchemaGen.SureF

#print axioms Cedar.Validation.Relational.SchemaGen.SureF.sok_genTypeEnvF_decl
