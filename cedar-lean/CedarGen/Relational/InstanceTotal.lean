/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

import CedarGen.Relational.InstanceComplete

/-! # Total instances of the hand-written relations

A hand-written relation is total as its instances say (`specimen.emitTotal`): a check by `Decidable`,
a search by `TotalFor`. Each check's `DecOpt` answers alike at every size, so it is `Decidable` by
`decidableOfDecOptAll`; each search's values are found among its inputs', so it is a `TotalFor` of
those candidates (`TotalFor.ofCandidates`), each solution as likely as another. -/

namespace Cedar.Validation.Relational

open Cedar.Spec Cedar.Data Cedar.Validation Specimen Specimen.Correctness

/-! ## Checks -/

instance : Decidable (CapMem x k c) := decidableOfDecOptAll _
instance : Decidable (CapTagMem x e c) := decidableOfDecOptAll _
instance : Decidable (CapAttrMem x a c) := decidableOfDecOptAll _
instance [DecidableEq α] [DecidableEq β] {k : α} {v : β} {m : Map α β} : Decidable (MapContains k v m) :=
  decidableOfDecOptAll _
instance [DecidableEq α] {k : α} {m : Map α β} : Decidable (MapNotContainsKey (α := α) (β := β) k m) :=
  decidableOfDecOptAll _
instance [DecidableEq α] {x : α} {s : Data.Set α} : Decidable (SetContains x s) := decidableOfDecOptAll _
instance [DecidableEq v] {a : EntityType} {b : String} {va : v} {m : Map EntityUID v} :
    Decidable (MapContainsPairKey a b va m) := decidableOfDecOptAll _
instance : Decidable (MapContainsAncestors ety ancs ets) := decidableOfDecOptAll _
instance : Decidable (MapContainsAttrs ety attrs ets) := decidableOfDecOptAll _
instance : Decidable (MapContainsTagType ety ty ets) := decidableOfDecOptAll _
instance : Decidable (MapContainsNoTags ety ets) := decidableOfDecOptAll _
instance : Decidable (MapContainsEnum ety eids ets) := decidableOfDecOptAll _
instance : Decidable (ActionInSet acts uid₁ xs) := decidableOfDecOptAll _
instance : Decidable (ValidDecimal s) := decidableOfDecOptAll _
instance : Decidable (ValidIP s) := decidableOfDecOptAll _
instance : Decidable (ValidDatetime s) := decidableOfDecOptAll _
instance : Decidable (ValidDuration s) := decidableOfDecOptAll _
instance : Decidable (BothLit x₁ x₂) := decidableOfDecOptAll _
instance : Decidable (IsActionLitMem x₁ x₂ acts) := decidableOfDecOptAll _
instance : Decidable (IsActionLitMemSet x₁ x₂ acts) := decidableOfDecOptAll _
instance : Decidable (NotFf b) := decidableOfDecOptAll _
instance : Decidable (BoolTypeNeq a b) := decidableOfDecOptAll _
instance : Decidable (CapMerge c₁ c₂ c) := decidableOfDecOptAll _
instance : Decidable (KeyAbove lb a) := decidableOfDecOptAll _
instance : Decidable (MaybeActionDescendentOf acts ety₁ ety₂) := decidableOfDecOptAll _
instance : Decidable (SortsTo axs axs') := decidableOfDecOptAll _

/-! ## Searches -/

theorem MapContains.mem {k : α} {v : β} {m : Map α β} (h : MapContains k v m) : (k, v) ∈ m.1 := by
  induction h <;> simp_all

theorem SetContains.mem {x : α} {s : Data.Set α} (h : SetContains x s) : x ∈ s.elts := by
  induction h <;> simp_all [Data.Set.elts]

-- capabilities
instance {a : Attr} {c : Capabilities} : TotalFor Expr (fun x => CapAttrMem x a c) :=
  .ofCandidates (c.map (·.1)) (by candidates)
instance {x : Expr} {c : Capabilities} : TotalFor Attr (fun a => CapAttrMem x a c) :=
  .ofCandidates (c.filterMap fun | (_, .attr a) => some a | _ => none) (by candidates)
instance {c : Capabilities} : TotalFor (Expr × Attr) (fun p => CapAttrMem p.1 p.2 c) :=
  .ofCandidates (c.filterMap fun | (x, .attr a) => some (x, a) | _ => none) (by candidates)
instance {c : Capabilities} : TotalFor (Expr × Expr) (fun p => CapTagMem p.1 p.2 c) :=
  .ofCandidates (c.filterMap fun | (x, .tag e) => some (x, e) | _ => none) (by candidates)

-- maps and sets
instance [DecidableEq α] [DecidableEq β] {v : β} {m : Map α β} : TotalFor α (fun k => MapContains k v m) :=
  .ofCandidates (m.1.map (·.1)) fun _ h => List.mem_map.mpr ⟨_, h.mem, rfl⟩
instance [DecidableEq α] [DecidableEq β] {k : α} {m : Map α β} : TotalFor β (fun v => MapContains k v m) :=
  .ofCandidates (m.1.map (·.2)) fun _ h => List.mem_map.mpr ⟨_, h.mem, rfl⟩
instance [DecidableEq α] [DecidableEq β] {m : Map α β} : TotalFor (α × β) (fun p => MapContains p.1 p.2 m) :=
  .ofCandidates m.1 fun _ h => h.mem
instance [DecidableEq α] {s : Data.Set α} : TotalFor α (fun x => SetContains x s) :=
  .ofCandidates s.elts fun _ h => h.mem
instance [DecidableEq v] {a : EntityType} {m : Map EntityUID v} :
    TotalFor (String × v) (fun p => MapContainsPairKey a p.1 p.2 m) :=
  .ofCandidates (m.1.map fun (uid, x) => (uid.eid, x)) fun ⟨_, _⟩ h => by dsimp only at h; induction h <;> simp_all
instance [DecidableEq v] {m : Map EntityUID v} :
    TotalFor (EntityType × String × v) (fun p => MapContainsPairKey p.1 p.2.1 p.2.2 m) :=
  .ofCandidates (m.1.map fun (uid, x) => (uid.ty, uid.eid, x)) fun ⟨_, _, _⟩ h => by dsimp only at h; induction h <;> simp_all

-- the entity schema
instance {ety : EntityType} {ets : EntitySchema} : TotalFor (Data.Set EntityType) (fun ancs => MapContainsAncestors ety ancs ets) :=
  .ofCandidates (ets.1.filterMap fun | (_, .standard e) => some e.ancestors | _ => none) (by candidates)
instance {attrs : RecordType} {ets : EntitySchema} : TotalFor EntityType (fun ety => MapContainsAttrs ety attrs ets) :=
  .ofCandidates (ets.1.map (·.1)) (by candidates)
instance {ety : EntityType} {ets : EntitySchema} : TotalFor RecordType (fun attrs => MapContainsAttrs ety attrs ets) :=
  .ofCandidates (ets.1.filterMap fun | (_, .standard e) => some e.attrs | _ => none) (by candidates)
instance {ets : EntitySchema} : TotalFor (EntityType × RecordType) (fun p => MapContainsAttrs p.1 p.2 ets) :=
  .ofCandidates (ets.1.filterMap fun | (ety, .standard e) => some (ety, e.attrs) | _ => none) fun ⟨_, _⟩ h => by
    dsimp only at h; induction h <;> simp_all <;> split <;> simp_all
instance {ty : CedarType} {ets : EntitySchema} : TotalFor EntityType (fun ety => MapContainsTagType ety ty ets) :=
  .ofCandidates (ets.1.map (·.1)) (by candidates)
instance {ety : EntityType} {ets : EntitySchema} : TotalFor CedarType (fun ty => MapContainsTagType ety ty ets) :=
  .ofCandidates (ets.1.filterMap fun | (_, .standard ⟨_, _, some ty⟩) => some ty | _ => none) (by candidates)
instance {ets : EntitySchema} : TotalFor (EntityType × CedarType) (fun p => MapContainsTagType p.1 p.2 ets) :=
  .ofCandidates (ets.1.filterMap fun | (ety, .standard ⟨_, _, some ty⟩) => some (ety, ty) | _ => none) (by candidates)
instance {ets : EntitySchema} : TotalFor EntityType (fun ety => MapContainsNoTags ety ets) :=
  .ofCandidates (ets.1.map (·.1)) (by candidates)
instance {ety : EntityType} {ets : EntitySchema} : TotalFor (Data.Set String) (fun eids => MapContainsEnum ety eids ets) :=
  .ofCandidates (ets.1.filterMap fun | (_, .enum eids) => some eids | _ => none) (by candidates)
instance {ets : EntitySchema} : TotalFor (EntityType × Data.Set String) (fun p => MapContainsEnum p.1 p.2 ets) :=
  .ofCandidates (ets.1.filterMap fun | (ety, .enum eids) => some (ety, eids) | _ => none) (by candidates)

-- actions
instance {acts : ActionSchema} {ety₁ : EntityType} :
    TotalFor EntityType (fun ety₂ => MaybeActionDescendentOf acts ety₁ ety₂) :=
  .ofCandidates (acts.1.flatMap fun (_, e) => e.ancestors.elts.map (·.ty)) fun _ h => by
    cases h with
    | mk uid entry anc hm hs => exact List.mem_flatMap.mpr ⟨(uid, entry), hm.mem, List.mem_map.mpr ⟨anc, hs.mem, rfl⟩⟩

-- Boolean types: all of them
instance : TotalFor BoolType NotFf := .ofCandidates [.tt, .anyBool, .ff] (by candidates)
instance {b : BoolType} : TotalFor BoolType (fun a => BoolTypeNeq a b) := .ofCandidates [.tt, .anyBool, .ff] (by candidates)
instance {a : BoolType} : TotalFor BoolType (fun b => BoolTypeNeq a b) := .ofCandidates [.tt, .anyBool, .ff] (by candidates)
instance : TotalFor (BoolType × BoolType) (fun p => BoolTypeNeq p.1 p.2) :=
  .ofCandidates ([.tt, .anyBool, .ff].flatMap fun a => [.tt, .anyBool, .ff].map (a, ·)) (by candidates)

-- record literals: the one sorted list
/-- `ax` inserted by key into `l`, as `InsertSortedField` does. -/
def insertField (ax : Attr × Expr) : List (Attr × Expr) → List (Attr × Expr)
  | [] => [ax]
  | (a', x') :: r => if ax.1 < a' then ax :: (a', x') :: r else (a', x') :: insertField ax r

theorem InsertSortedField.eq {ax : Attr × Expr} {l l' : List (Attr × Expr)} (h : InsertSortedField ax l l') :
    l' = insertField ax l := by
  induction h with
  | nil => rfl
  | here _ _ _ _ _ hlt => simp [insertField, hlt]
  | there _ _ _ _ _ _ hlt _ ih => simp [insertField, ih, String.lt_asymm hlt]

/-- `axs` sorted by key, as `SortsTo` does. -/
def sortFields : List (Attr × Expr) → List (Attr × Expr)
  | [] => []
  | ax :: r => insertField ax (sortFields r)

theorem SortsTo.eq {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') : axs' = sortFields axs := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ hi ih => rw [hi.eq, ih]; rfl

instance {axs : List (Attr × Expr)} : TotalFor (List (Attr × Expr)) (fun axs' => SortsTo axs axs') :=
  .ofCandidates [sortFields axs] fun _ h => by simp [h.eq]

-- capability merges: the subsequences, and the interleavings
/-- Every subsequence of `l`. -/
def subseqs : List α → List (List α)
  | [] => [[]]
  | x :: r => (subseqs r).map (x :: ·) ++ subseqs r

/-- Every interleaving of `c₁` and `c₂` sharing equal heads, as `CapMerge` merges them. -/
def merges [DecidableEq α] : List α → List α → List (List α)
  | [], [] => [[]]
  | x :: r, [] => (merges r []).map (x :: ·)
  | [], y :: s => (merges [] s).map (y :: ·)
  | x :: r, y :: s => (merges r (y :: s)).map (x :: ·) ++ (merges (x :: r) s).map (y :: ·) ++
      (if x = y then (merges r s).map (x :: ·) else [])

theorem CapMerge.mem_subseqs {c₁ c₂ c : Capabilities} (h : CapMerge c₁ c₂ c) : c₁ ∈ subseqs c ∧ c₂ ∈ subseqs c := by
  induction h <;> simp_all [Relational.subseqs]

theorem CapMerge.mem_merges {c₁ c₂ c : Capabilities} (h : CapMerge c₁ c₂ c) : c ∈ merges c₁ c₂ := by
  induction h with
  | nil => simp [Relational.merges]
  | left x k c₁ c₂ _ _ ih => cases c₂ <;> simp_all [Relational.merges]
  | right x k c₁ c₂ _ _ ih => cases c₁ <;> simp_all [Relational.merges]
  | both => simp_all [Relational.merges]

instance {c₁ c₂ : Capabilities} : TotalFor Capabilities (fun c => CapMerge c₁ c₂ c) :=
  .ofCandidates (merges c₁ c₂) fun _ h => h.mem_merges
instance {c₁ c : Capabilities} : TotalFor Capabilities (fun c₂ => CapMerge c₁ c₂ c) :=
  .ofCandidates (subseqs c) fun _ h => h.mem_subseqs.2
instance {c : Capabilities} : TotalFor (Capabilities × Capabilities) (fun p => CapMerge p.1 p.2 c) :=
  .ofCandidates ((subseqs c).flatMap fun a => (subseqs c).map (a, ·)) fun ⟨_, _⟩ h => by
    have := h.mem_subseqs; simp_all

end Cedar.Validation.Relational
