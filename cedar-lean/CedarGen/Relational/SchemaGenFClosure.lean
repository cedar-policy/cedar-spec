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

import CedarGen.Relational.SchemaGenFFacts
import Mathlib.Logic.Relation

/-! # The closure computes reachability

`closeAll` (one `closeStep` per entry) gives each entry, as its ancestors, exactly the names reachable
from it through the given hierarchy (`mem_closeAll_iff`): so its result is transitively closed
(`isClosed_closeAll`), and irreflexive when the given hierarchy has no cycle (`isIrrefl_closeAll`).

Each step gives an entry its ancestors' ancestors, so after `j` steps an entry has every name reachable
through any `j` intermediate names (`ReachVia`), as Warshall's algorithm does after `j` of them; one
step per entry reaches through all of them. -/

namespace Cedar.Validation.Relational.SchemaGen

open Cedar.Data

section Closure
variable {α β : Type} [DecidableEq α] [LT α] [StrictLT α] [DecidableLT α]
variable (get : β → List α) (set : β → List α → β)

/-! ## Membership in one step -/

theorem mem_addAnc_iff {s : Bool} {acc : List α} {x y : α} :
    y ∈ addAnc s acc x ↔ y ∈ acc ∨ y = x := by
  refine ⟨mem_addAnc, fun h => ?_⟩
  unfold addAnc
  split
  · rcases h with h | rfl
    · exact h
    · assumption
  · split
    · rcases h with h | rfl
      · exact (List.insertCanonical_equiv x acc).1 (List.mem_cons_of_mem _ h)
      · exact (List.insertCanonical_equiv y acc).1 List.mem_cons_self
    · rcases h with h | rfl
      · exact List.mem_append_left _ h
      · exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem mem_foldl_addAnc_iff {s : Bool} : ∀ {xs acc : List α} {y : α},
    y ∈ xs.foldl (addAnc s) acc ↔ y ∈ acc ∨ y ∈ xs
  | [], _, _ => by simp
  | x :: xs, acc, y => by
    rw [List.foldl_cons, mem_foldl_addAnc_iff, mem_addAnc_iff]
    simp only [List.mem_cons]
    tauto

theorem lookupAncs_of_mem {g : List (α × β)} (hnd : (g.map Prod.fst).Nodup) {p : α × β}
    (hp : p ∈ g) : lookupAncs get g p.1 = get p.2 := by
  unfold lookupAncs
  have : g.find? (fun q => decide (q.1 = p.1)) = some p := by
    induction g with
    | nil => cases hp
    | cons q g ih =>
      simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
      rcases List.mem_cons.mp hp with rfl | hp
      · simp
      · have hne : q.1 ≠ p.1 := fun h => hnd.1 ⟨p, hp, h.symm⟩
        simp only [List.find?_cons, hne, decide_false]
        exact ih hnd.2 hp
  rw [this]

theorem lookupAncs_of_not_mem {g : List (α × β)} {t : α} (ht : t ∉ g.map Prod.fst) :
    lookupAncs get g t = [] := by
  unfold lookupAncs
  have : g.find? (fun q => decide (q.1 = t)) = none := by
    refine List.find?_eq_none.mpr fun q hq h => ht ?_
    simp only [decide_eq_true_eq] at h
    exact List.mem_map.mpr ⟨q, hq, h⟩
  rw [this]

theorem key_of_mem_lookupAncs {g : List (α × β)} {t x : α} (h : x ∈ lookupAncs get g t) :
    t ∈ g.map Prod.fst := by
  obtain ⟨q, hq, rfl, -⟩ := lookupAncs_mem get h
  exact List.mem_map.mpr ⟨q, hq, rfl⟩

/-- `set` stores the ancestors it is given, or (an enumeration) none, then having had none. -/
def SetsAncs : Prop := ∀ e l, get (set e l) = l ∨ (get (set e l) = [] ∧ get e = [])

variable {get set}

theorem nodup_closeStep (s : Bool) {g : List (α × β)} (hnd : (g.map Prod.fst).Nodup) :
    ((closeStep get set s g).map Prod.fst).Nodup := by
  rw [closeStep_map_fst]; exact hnd

/-- One step: an entry's ancestors, and its ancestors' ancestors. -/
theorem mem_lookupAncs_closeStep (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) (t x : α) :
    x ∈ lookupAncs get (closeStep get set s g) t ↔
      x ∈ lookupAncs get g t ∨ ∃ a ∈ lookupAncs get g t, x ∈ lookupAncs get g a := by
  by_cases ht : t ∈ g.map Prod.fst
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    let L := ((get p.2).flatMap (lookupAncs get g)).foldl (addAnc s) (get p.2)
    have hp' : (p.1, set p.2 L) ∈ closeStep get set s g := by
      unfold closeStep; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    rw [lookupAncs_of_mem get (nodup_closeStep s hnd) hp', lookupAncs_of_mem get hnd hp]
    rcases hs p.2 L with h | ⟨h, h₀⟩
    · rw [h, mem_foldl_addAnc_iff]
      simp only [List.mem_flatMap]
    · rw [h, h₀]; simp
  · rw [lookupAncs_of_not_mem get (by rwa [closeStep_map_fst]), lookupAncs_of_not_mem get ht]
    simp

/-! ## Reachability -/

/-- The hierarchy's edges: `b` is a given ancestor of `a`. -/
def Edge (get : β → List α) (g : List (α × β)) (a b : α) : Prop := b ∈ lookupAncs get g a

/-- `x` reachable from `t` through intermediate names among `S`. -/
inductive ReachVia (E : α → α → Prop) (S : List α) : α → α → Prop where
  | edge : ∀ {t x}, E t x → ReachVia E S t x
  | via : ∀ {t k x}, k ∈ S → ReachVia E S t k → ReachVia E S k x → ReachVia E S t x

theorem ReachVia.mono {E : α → α → Prop} {S S' : List α} (hS : ∀ k ∈ S, k ∈ S') {t x : α}
    (h : ReachVia E S t x) : ReachVia E S' t x := by
  induction h with
  | edge h => exact .edge h
  | via hk _ _ ih₁ ih₂ => exact .via (hS _ hk) ih₁ ih₂

/-- A path through `k :: S` avoids `k`, or goes to `k` and on from it, each through `S`. -/
theorem ReachVia.cons {E : α → α → Prop} {k : α} {S : List α} {t x : α}
    (h : ReachVia E (k :: S) t x) :
    ReachVia E S t x ∨ (ReachVia E S t k ∧ ReachVia E S k x) := by
  induction h with
  | edge h => exact .inl (.edge h)
  | @via t m x hm _ _ ih₁ ih₂ =>
    rcases List.mem_cons.mp hm with rfl | hm
    · have h₁ : ReachVia E S t m := ih₁.elim id (·.1)
      have h₂ : ReachVia E S m x := ih₂.elim id (·.2)
      exact .inr ⟨h₁, h₂⟩
    · rcases ih₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases ih₂ with h₂ | ⟨h₂, h₂'⟩
      · exact .inl (.via hm h₁ h₂)
      · exact .inr ⟨.via hm h₁ h₂, h₂'⟩
      · exact .inr ⟨h₁, .via hm h₁' h₂⟩
      · exact .inr ⟨h₁, h₂'⟩

/-- Every path is through the entries' names: only an entry has an edge out. -/
theorem reachVia_keys {g : List (α × β)} {t x : α}
    (h : Relation.TransGen (Edge get g) t x) : ReachVia (Edge get g) (g.map Prod.fst) t x := by
  induction h with
  | single h => exact .edge h
  | tail _ h ih => exact .via (key_of_mem_lookupAncs get h) ih (.edge h)

/-! ## The closure -/

theorem nodup_iterate (s : Bool) {g : List (α × β)} (hnd : (g.map Prod.fst).Nodup) :
    ∀ k, (((closeStep get set s)^[k] g).map Prod.fst).Nodup
  | 0 => hnd
  | k + 1 => by rw [Function.iterate_succ_apply']; exact nodup_closeStep s (nodup_iterate s hnd k)

theorem lookupAncs_iterate_mono (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) {t x : α} :
    ∀ {j k}, j ≤ k → x ∈ lookupAncs get ((closeStep get set s)^[j] g) t →
      x ∈ lookupAncs get ((closeStep get set s)^[k] g) t := by
  intro j k hjk h
  induction hjk with
  | refl => exact h
  | step _ ih =>
    rw [Function.iterate_succ_apply', mem_lookupAncs_closeStep hs s (nodup_iterate s hnd _)]
    exact .inl ih

/-- What the steps give is reachable. -/
theorem reach_of_mem_iterate (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) :
    ∀ k {t x : α}, x ∈ lookupAncs get ((closeStep get set s)^[k] g) t →
      Relation.TransGen (Edge get g) t x
  | 0, _, _, h => .single h
  | k + 1, t, x, h => by
    rw [Function.iterate_succ_apply', mem_lookupAncs_closeStep hs s (nodup_iterate s hnd k)] at h
    rcases h with h | ⟨a, ha, hx⟩
    · exact reach_of_mem_iterate hs s hnd k h
    · exact (reach_of_mem_iterate hs s hnd k ha).trans (reach_of_mem_iterate hs s hnd k hx)

/-- After as many steps as intermediate names, everything reachable through them. -/
theorem mem_iterate_of_reachVia (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) :
    ∀ (S : List α) {t x : α}, ReachVia (Edge get g) S t x →
      x ∈ lookupAncs get ((closeStep get set s)^[S.length] g) t
  | [], _, _, h => by
    cases h with
    | edge h => exact h
    | via hk => cases hk
  | k :: S, t, x, h => by
    rw [List.length_cons, Function.iterate_succ_apply',
      mem_lookupAncs_closeStep hs s (nodup_iterate s hnd _)]
    rcases h.cons with h | ⟨h₁, h₂⟩
    · exact .inl (mem_iterate_of_reachVia hs s hnd S h)
    · exact .inr ⟨k, mem_iterate_of_reachVia hs s hnd S h₁, mem_iterate_of_reachVia hs s hnd S h₂⟩

/-- **The closure is reachability.** With distinct keys, a name is an ancestor of `t` in the closure
exactly when it is reachable from `t` through the given hierarchy. -/
theorem mem_closeAll_iff (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) (t x : α) :
    x ∈ lookupAncs get (closeAll get set s g) t ↔ Relation.TransGen (Edge get g) t x := by
  unfold closeAll
  refine ⟨reach_of_mem_iterate hs s hnd _, fun h => ?_⟩
  have := mem_iterate_of_reachVia hs s hnd _ (reachVia_keys h)
  rwa [List.length_map] at this

theorem nodup_closeAll (s : Bool) {g : List (α × β)} (hnd : (g.map Prod.fst).Nodup) :
    ((closeAll get set s g).map Prod.fst).Nodup := by
  rw [closeAll_map_fst]; exact hnd

/-- **The closure is closed.** -/
theorem isClosed_closeAll (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) : isClosed get (closeAll get set s g) = true := by
  refine (isClosed_iff get _).mpr fun p hp q hq hqp x hx => ?_
  have hnd' := nodup_closeAll (get := get) (set := set) s hnd
  rw [← lookupAncs_of_mem get hnd' hp] at hqp ⊢
  rw [← lookupAncs_of_mem get hnd' hq] at hx
  rw [mem_closeAll_iff hs s hnd] at hqp hx ⊢
  exact hqp.trans hx

/-- **The closure of an acyclic hierarchy is irreflexive.** -/
theorem isIrrefl_closeAll (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) (hacyc : ∀ t, ¬ Relation.TransGen (Edge get g) t t) :
    isIrrefl get (closeAll get set s g) = true := by
  refine (isIrrefl_iff get _).mpr fun p hp h => hacyc p.1 ?_
  rw [← lookupAncs_of_mem get (nodup_closeAll s hnd) hp, mem_closeAll_iff hs s hnd] at h
  exact h

/-- **A forest closes to chains.** If every entry has at most one given ancestor, every entry of the
closure has none, or one parent `p` with exactly `p` and `p`'s own ancestors. -/
theorem closeAll_forest (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) (hone : ∀ q ∈ g, get q.2 = [] ∨ ∃ p, get q.2 = [p]) :
    ∀ q ∈ closeAll get set s g, get q.2 = [] ∨
      ∃ p ∈ get q.2, ∀ x, x ∈ get q.2 ↔ x = p ∨ x ∈ lookupAncs get (closeAll get set s g) p := by
  intro q hq
  have hnd' := nodup_closeAll (get := get) (set := set) s hnd
  have hkey : q.1 ∈ g.map Prod.fst := by
    rw [← closeAll_map_fst get set s g]; exact List.mem_map.mpr ⟨q, hq, rfl⟩
  obtain ⟨q₀, hq₀, hq₀k⟩ := List.mem_map.mp hkey
  have hedge : ∀ y, Edge get g q.1 y ↔ y ∈ get q₀.2 := by
    intro y; unfold Edge; rw [← hq₀k, lookupAncs_of_mem get hnd hq₀]
  have hmem : ∀ x, x ∈ get q.2 ↔ Relation.TransGen (Edge get g) q.1 x := by
    intro x; rw [← lookupAncs_of_mem get hnd' hq, mem_closeAll_iff hs s hnd]
  rcases hone q₀ hq₀ with h | ⟨p, h⟩
  · refine .inl (List.eq_nil_iff_forall_not_mem.mpr fun x hx => ?_)
    obtain ⟨y, hy, -⟩ := Relation.TransGen.head'_iff.mp ((hmem x).mp hx)
    rw [hedge, h] at hy; cases hy
  · have hp : ∀ y, Edge get g q.1 y ↔ y = p := by intro y; rw [hedge, h]; simp
    refine .inr ⟨p, (hmem p).mpr (.single ((hp p).mpr rfl)), fun x => ?_⟩
    rw [hmem, Relation.TransGen.head'_iff, mem_closeAll_iff hs s hnd]
    constructor
    · rintro ⟨y, hy, hyx⟩
      rw [hp] at hy; subst hy
      rcases Relation.reflTransGen_iff_eq_or_transGen.mp hyx with rfl | h
      · exact .inl rfl
      · exact .inr h
    · rintro (rfl | h)
      · exact ⟨x, (hp x).mpr rfl, .refl⟩
      · exact ⟨p, (hp p).mpr rfl, h.to_reflTransGen⟩

/-! ## Duplicate-free closures, and depths -/

theorem nodup_insertCanonical : ∀ {x : α} {xs : List α}, xs.Nodup → x ∉ xs →
    (List.insertCanonical id x xs).Nodup
  | x, [], _, _ => by simp [List.insertCanonical]
  | x, hd :: tl, hnd, hx => by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd hx
    unfold List.insertCanonical
    simp only [id]
    split
    · exact List.nodup_cons.mpr ⟨by simp [hx.1, hx.2], List.nodup_cons.mpr hnd⟩
    · split
      · refine List.nodup_cons.mpr ⟨fun h => ?_, nodup_insertCanonical hnd.2 hx.2⟩
        rcases List.mem_cons.mp (List.insertCanonical_subset id x tl h) with h | h
        · exact hx.1 h.symm
        · exact hnd.1 h
      · exact List.nodup_cons.mpr ⟨hx.2, hnd.2⟩

theorem nodup_addAnc {s : Bool} {acc : List α} {x : α} (h : acc.Nodup) : (addAnc s acc x).Nodup := by
  unfold addAnc
  split
  · exact h
  · split
    · exact nodup_insertCanonical h ‹_›
    · exact List.nodup_append.mpr ⟨h, List.nodup_singleton _, fun a ha b hb hab => by
      rw [List.mem_singleton] at hb; subst hb; subst hab; exact ‹a ∉ acc› ha⟩

theorem nodup_foldl_addAnc {s : Bool} : ∀ {xs acc : List α}, acc.Nodup → (xs.foldl (addAnc s) acc).Nodup
  | [], _, h => h
  | x :: xs, acc, h => by rw [List.foldl_cons]; exact nodup_foldl_addAnc (nodup_addAnc h)

/-- Every entry's ancestor list is duplicate-free. -/
def AncsNodup (get : β → List α) (g : List (α × β)) : Prop := ∀ q ∈ g, (get q.2).Nodup

theorem ancsNodup_closeStep (hs : SetsAncs get set) (s : Bool) {g : List (α × β)} (h : AncsNodup get g) :
    AncsNodup get (closeStep get set s g) := by
  intro q hq
  unfold closeStep at hq
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hq
  rcases hs p.2 (((get p.2).flatMap (lookupAncs get g)).foldl (addAnc s) (get p.2)) with h' | ⟨h', -⟩
  · rw [h']; exact nodup_foldl_addAnc (h p hp)
  · rw [h']; exact List.nodup_nil

theorem ancsNodup_closeAll (hs : SetsAncs get set) (s : Bool) {g : List (α × β)} (h : AncsNodup get g) :
    AncsNodup get (closeAll get set s g) := by
  unfold closeAll
  generalize g.length = n
  induction n with
  | zero => exact h
  | succ n ih => rw [Function.iterate_succ_apply']; exact ancsNodup_closeStep hs s ih

/-- **A closed forest's counts.** With distinct keys, duplicate-free given ancestor lists, at most one
given parent each and no cycle, an entry's closed ancestors number one more than its parent's, or
none without a parent. -/
theorem length_closeAll_forest (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) (hgn : AncsNodup get g)
    (hacyc : ∀ t, ¬ Relation.TransGen (Edge get g) t t) {q : α × β} (hq : q ∈ g)
    (hone : get q.2 = [] ∨ ∃ p, get q.2 = [p]) :
    (lookupAncs get (closeAll get set s g) q.1).length =
      match get q.2 with
      | [p] => (lookupAncs get (closeAll get set s g) p).length + 1
      | _ => 0 := by
  have hnd' := nodup_closeAll (get := get) (set := set) s hnd
  have hedge : ∀ y, Edge get g q.1 y ↔ y ∈ get q.2 := by
    intro y; unfold Edge; rw [lookupAncs_of_mem get hnd hq]
  have hmem : ∀ x, x ∈ lookupAncs get (closeAll get set s g) q.1 ↔ Relation.TransGen (Edge get g) q.1 x :=
    mem_closeAll_iff hs s hnd q.1
  have hnodupL : ∀ t, (lookupAncs get (closeAll get set s g) t).Nodup := by
    intro t
    by_cases ht : t ∈ (closeAll get set s g).map Prod.fst
    · obtain ⟨q', hq', rfl⟩ := List.mem_map.mp ht
      rw [lookupAncs_of_mem get hnd' hq']
      exact ancsNodup_closeAll hs s hgn q' hq'
    · rw [lookupAncs_of_not_mem get ht]; exact List.nodup_nil
  split
  case h_1 p hp =>
    have hpq : ∀ y, Edge get g q.1 y ↔ y = p := by intro y; rw [hedge, hp]; simp
    have hpL : p ∉ lookupAncs get (closeAll get set s g) p := fun h =>
      hacyc p ((mem_closeAll_iff hs s hnd p p).mp h)
    have hperm : (lookupAncs get (closeAll get set s g) q.1).Perm
        (p :: lookupAncs get (closeAll get set s g) p) := by
      refine (List.perm_ext_iff_of_nodup (hnodupL _) (List.nodup_cons.mpr ⟨hpL, hnodupL _⟩)).mpr fun x => ?_
      rw [hmem, List.mem_cons, mem_closeAll_iff hs s hnd p x, Relation.TransGen.head'_iff]
      constructor
      · rintro ⟨y, hy, hyx⟩
        rw [hpq] at hy; subst hy
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hyx with rfl | h
        · exact .inl rfl
        · exact .inr h
      · rintro (rfl | h)
        · exact ⟨x, (hpq x).mpr rfl, .refl⟩
        · exact ⟨p, (hpq p).mpr rfl, h.to_reflTransGen⟩
    rw [hperm.length_eq, List.length_cons]
  case h_2 hne =>
    rw [List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
    intro x hx
    obtain ⟨y, hy, hyx⟩ := Relation.TransGen.head'_iff.mp ((hmem x).mp hx)
    rw [hedge] at hy
    rcases hone with h | ⟨p, h⟩
    · rw [h] at hy; cases hy
    · exact hne p h


/-! ## Parents drawn earlier -/

/-- Each entry's given ancestors are among the names before it (`seen` before the list). -/
def ParentsIn (get : β → List α) : List α → List (α × β) → Prop
  | _, [] => True
  | seen, (x, e) :: rest => (∀ p ∈ get e, p ∈ seen) ∧ ParentsIn get (x :: seen) rest

theorem parentsIn_idx : ∀ {seen : List α} {g : List (α × β)}, ParentsIn get seen g →
    (g.map Prod.fst).Nodup → ∀ q ∈ g, ∀ p ∈ get q.2,
      p ∈ seen ∨ (p ∈ g.map Prod.fst ∧ (g.map Prod.fst).idxOf p < (g.map Prod.fst).idxOf q.1)
  | _, [], _, _ => by simp
  | seen, (x, e) :: rest, ⟨h₁, h₂⟩, hnd => by
    simp only [List.map_cons, List.nodup_cons] at hnd
    intro q hq p hp
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl (h₁ p hp)
    · have hqx : q.1 ≠ x := fun h => hnd.1 (h ▸ List.mem_map.mpr ⟨q, hq, rfl⟩)
      rcases parentsIn_idx h₂ hnd.2 q hq p hp with h | ⟨hm, hlt⟩
      · rcases List.mem_cons.mp h with rfl | h
        · refine .inr ⟨List.mem_cons_self, ?_⟩
          rw [List.map_cons, List.idxOf_cons_self, List.idxOf_cons_ne _ (Ne.symm hqx)]
          omega
        · exact .inl h
      · have hpx : p ≠ x := fun h => hnd.1 (h ▸ hm)
        refine .inr ⟨List.mem_cons_of_mem _ hm, ?_⟩
        rw [List.map_cons, List.idxOf_cons_ne _ (Ne.symm hpx), List.idxOf_cons_ne _ (Ne.symm hqx)]
        omega

/-- **Parents drawn earlier make no cycle.** -/
theorem acyclic_of_parentsIn {g : List (α × β)} (h : ParentsIn get [] g) (hnd : (g.map Prod.fst).Nodup) :
    ∀ t, ¬ Relation.TransGen (Edge get g) t t := by
  have hstep : ∀ {a c}, Edge get g a c →
      (g.map Prod.fst).idxOf c < (g.map Prod.fst).idxOf a := by
    intro a c he
    obtain ⟨q, hq, rfl, hc⟩ := lookupAncs_mem get he
    rcases parentsIn_idx h hnd q hq c hc with h | ⟨-, h⟩
    · cases h
    · exact h
  have hpath : ∀ {a c}, Relation.TransGen (Edge get g) a c →
      (g.map Prod.fst).idxOf c < (g.map Prod.fst).idxOf a := by
    intro a c h
    induction h with
    | single he => exact hstep he
    | tail _ he ih => exact (hstep he).trans ih
  exact fun t h => lt_irrefl _ (hpath h)

/-! ## Depths -/

/-- An entry's depth, its parent's (by `D`) plus one, or none without a parent. -/
def depStep (get : β → List α) (D : α → ℕ) (e : β) : ℕ :=
  match get e with
  | [p] => D p + 1
  | _ => 0

/-- The entries' depths, summed, each from those before (`D` giving the depths of the names before). -/
def depSum (get : β → List α) : (α → ℕ) → List (α × β) → ℕ
  | _, [] => 0
  | D, (x, e) :: rest => depStep get D e + depSum get (Function.update D x (depStep get D e)) rest

/-- At most one given parent each. -/
def AtMostOne (get : β → List α) (g : List (α × β)) : Prop := ∀ q ∈ g, get q.2 = [] ∨ ∃ p, get q.2 = [p]

/-- **Closed counts are depths.** Over a forest with parents drawn earlier, the closed ancestor
lists' lengths sum to the depths'. -/
theorem sum_length_closeAll (hs : SetsAncs get set) (s : Bool) {g : List (α × β)}
    (hnd : (g.map Prod.fst).Nodup) (hgn : AncsNodup get g) (hone : AtMostOne get g)
    (hpar : ParentsIn get [] g) :
    ((closeAll get set s g).map fun q => (get q.2).length).sum = depSum get (fun _ => 0) g := by
  have hacyc := acyclic_of_parentsIn hpar hnd
  set L : α → ℕ := fun t => (lookupAncs get (closeAll get set s g) t).length with hL
  have hnd' := nodup_closeAll (get := get) (set := set) s hnd
  have hlhs : ((closeAll get set s g).map fun q => (get q.2).length) = (g.map Prod.fst).map L := by
    rw [← closeAll_map_fst get set s g, List.map_map]
    refine List.map_congr_left fun q hq => ?_
    simp only [Function.comp, hL, lookupAncs_of_mem get hnd' hq]
  rw [hlhs]
  have key : ∀ (Q : List (α × β)) (seen : List α) (D : α → ℕ), (∀ q ∈ Q, q ∈ g) →
      (∀ y ∈ seen, D y = L y) → ParentsIn get seen Q → ((Q.map Prod.fst).map L).sum = depSum get D Q := by
    intro Q
    induction Q with
    | nil => intros; rfl
    | cons q Q ih =>
      obtain ⟨x, e⟩ := q
      intro seen D hQ hD hP
      have hxg : (x, e) ∈ g := hQ _ List.mem_cons_self
      have hstep : depStep get D e = L x := by
        have hlen := length_closeAll_forest hs s hnd hgn hacyc hxg (hone _ hxg)
        simp only at hlen
        unfold depStep
        rw [hL]; simp only; rw [hlen]
        split
        · next p hp => rw [hD p (hP.1 p (by rw [hp]; exact List.mem_singleton_self _))]
        · rfl
      simp only [List.map_cons, List.sum_cons, depSum]
      rw [hstep, ih (x :: seen) _ (fun q hq => hQ q (List.mem_cons_of_mem _ hq)) ?_ hP.2]
      intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · simp
      · by_cases hyx : y = x
        · subst hyx; simp
        · rw [Function.update_of_ne hyx]; exact hD y hy
  exact key g [] _ (fun _ h => h) (fun _ h => by cases h) hpar

end Closure

theorem setsAncs_ent : SetsAncs entAncs entWith := by
  intro e l
  cases e with
  | standard e => exact .inl rfl
  | enum _ => exact .inr ⟨rfl, rfl⟩

theorem setsAncs_act : SetsAncs actAncs actWith := fun _ _ => .inl rfl

end Cedar.Validation.Relational.SchemaGen
