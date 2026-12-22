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

public import Cedar.Validation.Linker
public import Cedar.Thm.Data.Map
public import Cedar.Thm.Data.MapUnion
public import Cedar.Thm.Data.Relation
import all Cedar.Validation.Linker
import all Cedar.Data.Set
import all Cedar.Data.Map

/-!
# Correctness of `closeAncestors`

`Cedar.Validation.closeAncestors` closes a map from vertices to sets of parents under the parent
relation. We prove that the set it computes for a vertex `x` is exactly the set of vertices
reachable from `x` through the parent edges of the input (`ancestorEdge_closeAncestors`), and that
the sets it computes are well-formed when the input sets are (`closeAncestors_wf`). A parent that is
not a key of the map has no parents of its own.
-/

namespace Cedar.Validation

open Cedar.Data

set_option linter.unusedSectionVars false

variable {α : Type} [LT α] [DecidableLT α] [StrictLT α] [DecidableEq α]


/-- `y` is listed as an ancestor of `x` in `m`. -/
@[expose] public def AncestorEdge (m : Map α (Set α)) (x y : α) : Prop :=
  y ∈ (m.find? x).getD ∅

/-- The loop of `closeAncestors` without its early exit, which is easier to reason about. -/
@[expose] public def closeIter : Nat → Map α (Set α) → Map α (Set α)
  | 0, m => m
  | n + 1, m => closeIter n (closeAncestorsRound m)

/-- Once a round changes nothing, no later round changes anything either. -/
public theorem closeIter_of_closeAncestorsRound_eq {m : Map α (Set α)}
    (h : closeAncestorsRound m = m) (n : Nat) : closeIter n m = m := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show closeIter n (closeAncestorsRound m) = m
    rw [h]
    exact ih

/-- The early exit in `closeAncestorsIter` does not change its result. -/
public theorem closeAncestors_eq_closeIter (m : Map α (Set α)) :
    closeAncestors m = closeIter m.size m := by
  unfold closeAncestors
  generalize m.size = n
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    show (if closeAncestorsRound m = m then m else closeAncestorsIter n (closeAncestorsRound m)) =
      closeIter (n + 1) m
    split
    · next h => exact (closeIter_of_closeAncestorsRound_eq h (n + 1)).symm
    · exact ih _

public theorem ancestorEdge_closeRound {m : Map α (Set α)} {x y : α} :
    AncestorEdge (closeAncestorsRound m) x y ↔
      AncestorEdge m x y ∨ ∃ a, AncestorEdge m x a ∧ AncestorEdge m a y := by
  unfold closeAncestorsRound
  simp only [AncestorEdge, Map.find?_mapOnValues]
  cases m.find? x with
  | none => simp [EmptyCollection.emptyCollection, Set.not_mem_empty]
  | some s =>
    simp only [Option.map_some, Option.getD_some, Set.foldl,
      List.mem_foldl_union_iff_mem_or_exists, Set.mem_elts_iff_mem_set]

/-- One round halves the length of every walk. -/
public theorem walk_closeRound {m : Map α (Set α)} {x y : α}
    {srcs : List α}
    (h : Relation.Walk (AncestorEdge m) x y srcs) :
    (∃ srcs', Relation.Walk (AncestorEdge (closeAncestorsRound m)) x y srcs' ∧
      2 * srcs'.length ≤ srcs.length + 1) ∧
    (∀ w, AncestorEdge m w x →
      ∃ srcs', Relation.Walk (AncestorEdge (closeAncestorsRound m)) w y srcs' ∧
        2 * srcs'.length ≤ srcs.length + 2) := by
  induction h with
  | @single x y hxy =>
    exact ⟨⟨[x], .single (ancestorEdge_closeRound.mpr (.inl hxy)), by simp⟩,
      fun w hwx => ⟨[w], .single (ancestorEdge_closeRound.mpr (.inr ⟨x, hwx, hxy⟩)), by simp⟩⟩
  | @cons x z y srcs hxz _ ih =>
    refine ⟨?_, fun w hwx => ?_⟩
    · obtain ⟨srcs', w', hlen⟩ := ih.2 x hxz
      exact ⟨srcs', w', by simp only [List.length_cons]; omega⟩
    · obtain ⟨srcs', w', hlen⟩ := ih.1
      exact ⟨w :: srcs', .cons (ancestorEdge_closeRound.mpr (.inr ⟨x, hwx, hxz⟩)) w',
        by simp only [List.length_cons]; omega⟩

/-- `n` rounds turn every walk of length at most `2 ^ n` into an edge. -/
public theorem walk_closeIter {n : Nat} {m : Map α (Set α)}
    {x y : α} {srcs : List α}
    (h : Relation.Walk (AncestorEdge m) x y srcs) (hlen : srcs.length ≤ 2 ^ n) :
    AncestorEdge (closeIter n m) x y := by
  induction n generalizing m srcs with
  | zero =>
    cases h with
    | single h => exact h
    | cons _ w => cases w <;> simp at hlen
  | succ n ih =>
    obtain ⟨srcs', w', hlen'⟩ := (walk_closeRound h).1
    exact ih w' (by rw [Nat.pow_succ] at hlen; omega)

/-- Every edge added by a round is a path in the original map. -/
public theorem closeRound_sound {m : Map α (Set α)} {x y : α}
    (h : Relation.TransGen (AncestorEdge (closeAncestorsRound m)) x y) :
    Relation.TransGen (AncestorEdge m) x y := by
  have hedge : ∀ {a b}, AncestorEdge (closeAncestorsRound m) a b →
      Relation.TransGen (AncestorEdge m) a b :=
    fun h => (ancestorEdge_closeRound.mp h).elim .single fun ⟨_, h₁, h₂⟩ => .tail (.single h₁) h₂
  induction h with
  | single h => exact hedge h
  | tail _ h ih => exact ih.trans (hedge h)

public theorem closeIter_sound {n : Nat} {m : Map α (Set α)}
    {x y : α} (h : AncestorEdge (closeIter n m) x y) :
    Relation.TransGen (AncestorEdge m) x y := by
  induction n generalizing m with
  | zero => exact .single h
  | succ n ih => exact closeRound_sound (ih h)

/-- A vertex with an edge is a key. -/
public theorem AncestorEdge.key {m : Map α (Set α)} {x y : α}
    (h : AncestorEdge m x y) : x ∈ m.toList.map Prod.fst := by
  unfold AncestorEdge at h
  cases hx : m.find? x with
  | none => simp [hx, EmptyCollection.emptyCollection, Set.not_mem_empty] at h
  | some s => exact List.mem_map.mpr ⟨(x, s), Map.find?_mem_toList hx, rfl⟩

/-- `closeAncestors` lists exactly the ancestors reachable in its input. -/
public theorem ancestorEdge_closeAncestors {m : Map α (Set α)}
    {x y : α} :
    AncestorEdge (closeAncestors m) x y ↔ Relation.TransGen (AncestorEdge m) x y := by
  rw [closeAncestors_eq_closeIter]
  refine ⟨closeIter_sound, fun h => ?_⟩
  obtain ⟨_, w⟩ := Relation.Walk.of_transGen h
  obtain ⟨srcs, hnodup, -, w⟩ := w.nodup
  apply walk_closeIter w
  have hkeys : srcs ⊆ m.toList.map Prod.fst := fun v hv =>
    let ⟨_, hv⟩ := w.source_edge v hv
    hv.key
  have hlen := hnodup.length_le_of_subset hkeys
  simp only [List.length_map] at hlen
  exact Nat.le_of_lt (Nat.lt_of_le_of_lt hlen Nat.lt_two_pow_self)

/-- Every set in a map is well-formed. -/
@[expose] public def AllWellFormed (m : Map α (Set α)) : Prop :=
  ∀ x, ((m.find? x).getD ∅).WellFormed

/-- A round preserves well-formedness of every set. -/
public theorem closeRound_wf {m : Map α (Set α)} (hm : AllWellFormed m) :
    AllWellFormed (closeAncestorsRound m) := by
  intro x
  unfold closeAncestorsRound
  simp only [Map.find?_mapOnValues]
  cases hx : m.find? x with
  | none => exact Set.empty_wf
  | some s =>
    have hs := hm x
    simp only [hx, Option.getD_some] at hs
    exact List.foldl_union_wf hs λ a _ => hm a

public theorem closeIter_wf (n : Nat) {m : Map α (Set α)}
    (hm : AllWellFormed m) :
    AllWellFormed (closeIter n m) := by
  induction n generalizing m with
  | zero => exact hm
  | succ n ih => exact ih (closeRound_wf hm)

/-- Every set computed by `closeAncestors` is well-formed if every input set is. -/
public theorem closeAncestors_wf {m : Map α (Set α)} (hm : AllWellFormed m) :
    AllWellFormed (closeAncestors m) := by
  rw [closeAncestors_eq_closeIter]
  exact closeIter_wf _ hm

end Cedar.Validation
