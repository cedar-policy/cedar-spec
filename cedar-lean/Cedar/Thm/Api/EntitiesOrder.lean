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

public import Cedar.Data
public import Cedar.Frontend.Json.Entities
public import Cedar.Thm.Data.LT
public import Cedar.Thm.Data.Map
import all Cedar.Data.List
import all Cedar.Frontend.Json.Entities

/-!
# Lists of entries that are permutations of each other build the same map

`Cedar.Data.Map.make` sorts a list of entries by key and, for entries with the same key, keeps one of
them. We prove that two lists of entries that are permutations of each other build the same map when
the keys of the entries are distinct (`Map.make_eq_of_perm`), and that the keys of a list are
distinct when `Map.make` keeps all its entries (`nodup_keys_of_length_make`).
-/

namespace Cedar.Thm

open Cedar.Data

/-- Every key of `x :: ys` is the key of an entry of `insertCanonical f x ys`. -/
theorem insertCanonical_key_mem {α β} [LT β] [StrictLT β] [DecidableLT β] [DecidableEq β]
  (f : α → β) (x : α) (ys : List α) (w : α) :
  w ∈ x :: ys → ∃ y ∈ List.insertCanonical f x ys, f y = f w
:= by
  induction ys with
  | nil =>
    intro h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h
    exact ⟨w, by simp [List.insertCanonical], rfl⟩
  | cons hd tl ih =>
    intro h
    unfold List.insertCanonical
    by_cases h₁ : f x < f hd
    · simp only [h₁, ↓reduceIte]
      rcases List.mem_cons.mp h with h | h
      · exact ⟨x, by simp, by rw [h]⟩
      · exact ⟨w, List.mem_cons.mpr (Or.inr h), rfl⟩
    · by_cases h₂ : f x > f hd
      · simp only [h₁, h₂, ↓reduceIte]
        rcases List.mem_cons.mp h with h | h
        · have ⟨y, hy, hf⟩ := ih (by rw [h]; exact List.mem_cons_self)
          exact ⟨y, List.mem_cons.mpr (Or.inr hy), hf⟩
        · rcases List.mem_cons.mp h with h | h
          · exact ⟨hd, List.mem_cons_self, by rw [h]⟩
          · have ⟨y, hy, hf⟩ := ih (List.mem_cons.mpr (Or.inr h))
            exact ⟨y, List.mem_cons.mpr (Or.inr hy), hf⟩
      · have heq : f x = f hd := StrictLT.if_not_lt_gt_then_eq (f x) (f hd) h₁ h₂
        simp only [h₁, h₂, ↓reduceIte]
        rcases List.mem_cons.mp h with h | h
        · exact ⟨x, List.mem_cons_self, by rw [h]⟩
        · rcases List.mem_cons.mp h with h | h
          · exact ⟨x, List.mem_cons_self, by rw [h, heq]⟩
          · exact ⟨w, List.mem_cons.mpr (Or.inr h), rfl⟩

/-- Inserting `x` in a list `ys` that is sorted by `f` gives a list as long as `ys` when `ys` has an
entry with the key of `x`, and a list one longer than `ys` otherwise. -/
theorem insertCanonical_length {α β} [LT β] [StrictLT β] [DecidableLT β] [DecidableEq β]
  (f : α → β) (x : α) (ys : List α) :
  ys.SortedBy f →
  ((∃ y ∈ ys, f y = f x) → (List.insertCanonical f x ys).length = ys.length) ∧
  ((¬ ∃ y ∈ ys, f y = f x) → (List.insertCanonical f x ys).length = ys.length + 1)
:= by
  induction ys with
  | nil =>
    intro _
    exact ⟨fun ⟨y, hy, _⟩ => absurd hy (by simp), fun _ => by simp [List.insertCanonical]⟩
  | cons hd tl ih =>
    intro hs
    have hlt := List.sortedBy_implies_head_lt_tail hs
    have ih' := ih (List.tail_sortedBy hs)
    unfold List.insertCanonical
    by_cases h₁ : f x < f hd
    · simp only [h₁, ↓reduceIte, List.length_cons]
      refine ⟨?_, fun _ => trivial⟩
      intro ⟨y, hy, hf⟩
      rcases List.mem_cons.mp hy with h | h
      · rw [h] at hf; rw [hf] at h₁; exact absurd h₁ (StrictLT.irreflexive _)
      · have := hlt y h
        rw [hf] at this
        exact absurd h₁ (StrictLT.asymmetric _ _ this)
    · by_cases h₂ : f x > f hd
      · simp only [h₁, h₂, ↓reduceIte, List.length_cons]
        constructor
        · intro ⟨y, hy, hf⟩
          rcases List.mem_cons.mp hy with h | h
          · rw [h] at hf; rw [hf] at h₂; exact absurd h₂ (StrictLT.irreflexive _)
          · have := ih'.1 ⟨y, h, hf⟩
            omega
        · intro hne
          have := ih'.2 (fun ⟨y, hy, hf⟩ => hne ⟨y, List.mem_cons.mpr (Or.inr hy), hf⟩)
          omega
      · have heq : f x = f hd := StrictLT.if_not_lt_gt_then_eq (f x) (f hd) h₁ h₂
        simp only [h₁, h₂, ↓reduceIte, List.length_cons]
        exact ⟨fun _ => trivial, fun hne => absurd ⟨hd, List.mem_cons_self, heq.symm⟩ hne⟩

/-- The canonical form of `xs` is not longer than `xs`. -/
theorem canonicalize_length_le {α β} [LT β] [StrictLT β] [DecidableLT β] [DecidableEq β]
  (f : α → β) (xs : List α) :
  (List.canonicalize f xs).length ≤ xs.length
:= by
  induction xs with
  | nil => simp [List.canonicalize]
  | cons x tl ih =>
    unfold List.canonicalize
    have hs := List.canonicalize_sortedBy f tl
    by_cases h : ∃ y ∈ List.canonicalize f tl, f y = f x
    · have := (insertCanonical_length f x _ hs).1 h
      simp only [List.length_cons]; omega
    · have := (insertCanonical_length f x _ hs).2 h
      simp only [List.length_cons]; omega

/-- Every key of `xs` is the key of an entry of the canonical form of `xs`. -/
theorem canonicalize_key_mem {α β} [LT β] [StrictLT β] [DecidableLT β] [DecidableEq β]
  (f : α → β) (xs : List α) (w : α) :
  w ∈ xs → ∃ y ∈ List.canonicalize f xs, f y = f w
:= by
  induction xs with
  | nil => intro h; simp only [List.not_mem_nil] at h
  | cons x tl ih =>
    intro h
    unfold List.canonicalize
    rcases List.mem_cons.mp h with h | h
    · exact insertCanonical_key_mem f x _ w (by rw [h]; exact List.mem_cons_self)
    · have ⟨y, hy, hf⟩ := ih h
      have ⟨y', hy', hf'⟩ := insertCanonical_key_mem f x (List.canonicalize f tl) y
        (List.mem_cons.mpr (Or.inr hy))
      exact ⟨y', hy', by rw [hf', hf]⟩

/-- If the canonical form of `xs` has as many entries as `xs`, then the keys of `xs` are distinct. -/
theorem nodup_keys_of_length_canonicalize {α β} [LT β] [StrictLT β] [DecidableLT β] [DecidableEq β]
  (f : α → β) (xs : List α) :
  (List.canonicalize f xs).length = xs.length →
  (xs.map f).Nodup
:= by
  induction xs with
  | nil => intro _; exact List.nodup_nil
  | cons x tl ih =>
    intro h
    unfold List.canonicalize at h
    have hle := canonicalize_length_le f tl
    have hs := List.canonicalize_sortedBy f tl
    by_cases hex : ∃ y ∈ List.canonicalize f tl, f y = f x
    · have := (insertCanonical_length f x _ hs).1 hex
      simp only [List.length_cons] at h
      omega
    · have h₁ := (insertCanonical_length f x _ hs).2 hex
      have hnd := ih (by simp only [List.length_cons] at h; omega)
      simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, hnd⟩
      intro hmem
      have ⟨z, hz, hfz⟩ := List.mem_map.mp hmem
      have ⟨y, hy, hfy⟩ := canonicalize_key_mem f tl z hz
      exact hex ⟨y, hy, by rw [hfy, hfz]⟩

/-- The first entry of a list with a given property is the same in permutations of the list, when at
most one entry has the property. -/
theorem find?_perm_of_unique {α} (p : α → Bool) {l₁ l₂ : List α} (hp : l₁.Perm l₂) :
  (∀ a ∈ l₁, ∀ b ∈ l₁, p a = true → p b = true → a = b) →
  l₁.find? p = l₂.find? p
:= by
  induction hp with
  | nil => intro _; rfl
  | cons x hp ih =>
    intro hu
    simp only [List.find?_cons]
    cases hpx : p x with
    | true => rfl
    | false =>
      simp only
      exact ih (fun a ha b hb => hu a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb))
  | swap x y l =>
    intro hu
    simp only [List.find?_cons]
    cases hx : p x <;> cases hy : p y <;> simp only []
    have := hu y (by simp) x (by simp) hy hx
    rw [this]
  | trans h₁ h₂ ih₁ ih₂ =>
    intro hu
    rw [ih₁ hu]
    exact ih₂ (fun a ha b hb => hu a (h₁.mem_iff.mpr ha) b (h₁.mem_iff.mpr hb))

/-- Two entries of a list with the same key are equal when the keys of the list are distinct. -/
theorem eq_of_nodup_map {α β} (f : α → β) (l : List α) (a b : α) :
  (l.map f).Nodup → a ∈ l → b ∈ l → f a = f b → a = b
:= by
  induction l with
  | nil => intro _ ha; simp only [List.not_mem_nil] at ha
  | cons x tl ih =>
    intro hnd ha hb hf
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp ha with ha' | ha' <;> rcases List.mem_cons.mp hb with hb' | hb'
    · rw [ha', hb']
    · exfalso; subst ha'; rw [hf] at hnd
      exact hnd.1 (List.mem_map.mpr ⟨b, hb', rfl⟩)
    · exfalso; subst hb'; rw [← hf] at hnd
      exact hnd.1 (List.mem_map.mpr ⟨a, ha', rfl⟩)
    · exact ih hnd.2 ha' hb' hf

/-- **Permutations with distinct keys build the same map.** For every lists of entries `xs` and `ys`
that are permutations of each other, if the keys of `xs` are distinct, then `Map.make xs` is
`Map.make ys`. -/
public theorem Map.make_eq_of_perm {α β} [DecidableEq α] [LT α] [DecidableLT α] [StrictLT α]
  (xs ys : List (α × β)) :
  xs.Perm ys →
  (xs.map Prod.fst).Nodup →
  Map.make xs = Map.make ys
:= by
  intro hp hnd
  apply Map.find?_ext (Map.make_wf xs) (Map.make_wf ys)
  intro k
  rw [Map.make_find?_eq_list_find?, Map.make_find?_eq_list_find?]
  rw [find?_perm_of_unique (fun x => x.fst == k) hp]
  intro a ha b hb hka hkb
  have h1 : a.fst = b.fst := by
    simp only [beq_iff_eq] at hka hkb
    rw [hka, hkb]
  exact eq_of_nodup_map Prod.fst xs a b hnd ha hb h1

/-- **`Map.make` keeps all its entries only if the keys are distinct.** For every list of entries
`xs`, if `Map.make xs` has as many entries as `xs`, then the keys of `xs` are distinct. -/
public theorem Map.nodup_keys_of_length_make {α β} [DecidableEq α] [LT α] [DecidableLT α] [StrictLT α]
  (xs : List (α × β)) :
  (Map.make xs).toList.length = xs.length →
  (xs.map Prod.fst).Nodup
:= by
  intro h
  rw [Map.toList_make_eq_canonicalize] at h
  exact nodup_keys_of_length_canonicalize Prod.fst xs h

/-- The results of `mapM f` on permutations of a list are permutations of each other: if `mapM f`
succeeds on `l₁` with `r₁`, it succeeds on every permutation `l₂` of `l₁`, with a permutation of
`r₁`. -/
public theorem mapM_perm {α β ε : Type} (f : α → Except ε β) {l₁ l₂ : List α}
  (hp : l₁.Perm l₂) {r₁ : List β} :
  l₁.mapM f = .ok r₁ → ∃ r₂, l₂.mapM f = .ok r₂ ∧ r₁.Perm r₂
:= by
  induction hp generalizing r₁ with
  | nil => intro h; exact ⟨r₁, h, List.Perm.refl _⟩
  | @cons x l₁' l₂' _ ih =>
    intro h
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hx : f x with
    | error e => simp [hx] at h
    | ok b =>
      cases hl : List.mapM f l₁' with
      | error e => simp [hx, hl] at h
      | ok bs =>
        simp only [hx, hl, pure, Except.pure, Except.ok.injEq] at h
        subst h
        have ⟨r₂, hr₂, hpr⟩ := ih hl
        refine ⟨b :: r₂, ?_, hpr.cons b⟩
        simp only [List.mapM_cons, bind, Except.bind, hx, hr₂, pure, Except.pure]
  | swap x y l =>
    intro h
    simp only [List.mapM_cons, bind, Except.bind] at h
    cases hy : f y with
    | error e => simp [hy] at h
    | ok by' =>
      cases hx : f x with
      | error e => simp [hy, hx] at h
      | ok bx =>
        cases hl : List.mapM f l with
        | error e => simp [hy, hx, hl] at h
        | ok bs =>
          simp only [hy, hx, hl, pure, Except.pure, Except.ok.injEq] at h
          subst h
          refine ⟨bx :: by' :: bs, ?_, List.Perm.swap _ _ _⟩
          simp only [List.mapM_cons, bind, Except.bind, hy, hx, hl, pure, Except.pure]
  | trans _ _ ih₁ ih₂ =>
    intro h
    have ⟨r₂, h₂, p₂⟩ := ih₁ h
    have ⟨r₃, h₃, p₃⟩ := ih₂ h₂
    exact ⟨r₃, h₃, p₂.trans p₃⟩

/-- A list of pairs has *one value per key* when two of its entries with the same key have the same
value. -/
def OneValuePerKey {α β : Type} (l : List (α × β)) : Prop :=
  ∀ (k : α) (v v' : β), (k, v) ∈ l → (k, v') ∈ l → v = v'

theorem oneValuePerKey_perm {α β : Type} {l₁ l₂ : List (α × β)} :
  l₁.Perm l₂ →
  OneValuePerKey l₁ →
  OneValuePerKey l₂
:= λ hp h k v v' h₁ h₂ => h k v v' (hp.mem_iff.mpr h₁) (hp.mem_iff.mpr h₂)

/-- If no entry of `l` differs from the first entry with its uid, `l` has one value per key. -/
theorem oneValuePerKey_of_find?_none (l : List (Spec.EntityUID × Spec.EntityData)) :
  l.find? (λ (u, d) =>
    match l.find? (·.1 == u) with
    | some (_, d₀) => d != d₀
    | none => false) = none →
  OneValuePerKey l
:= by
  intro hn k v v' h₁ h₂
  have hall := List.find?_eq_none.mp hn
  have first : ∀ w, (k, w) ∈ l → ∃ d₀, l.find? (·.1 == k) = some (k, d₀) ∧ w = d₀ := by
    intro w hw
    have hnp := hall (k, w) hw
    cases hf : l.find? (·.1 == k) with
    | none =>
      have := List.find?_eq_none.mp hf (k, w) hw
      simp at this
    | some e =>
      have hk : e.1 = k := by simpa using List.find?_some hf
      have ⟨k', d₀⟩ := e
      simp only at hk
      subst hk
      simp only [hf, bne_iff_ne, ne_eq, Classical.not_not] at hnp
      exact ⟨d₀, rfl, hnp⟩
  have ⟨d₁, hf₁, e₁⟩ := first v h₁
  have ⟨d₂, hf₂, e₂⟩ := first v' h₂
  rw [hf₁] at hf₂
  simp only [Option.some.injEq, Prod.mk.injEq, true_and] at hf₂
  rw [e₁, e₂, hf₂]

/-- If `l` has one value per key, no entry of `l` differs from the first entry with its uid. -/
theorem find?_none_of_oneValuePerKey (l : List (Spec.EntityUID × Spec.EntityData)) :
  OneValuePerKey l →
  l.find? (λ (u, d) =>
    match l.find? (·.1 == u) with
    | some (_, d₀) => d != d₀
    | none => false) = none
:= by
  intro h
  refine List.find?_eq_none.mpr ?_
  intro ⟨u, d⟩ hx
  cases hf : l.find? (·.1 == u) with
  | none => simp [hf]
  | some e =>
    have hk : e.1 = u := by simpa using List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    have ⟨u', d₀⟩ := e
    simp only at hk
    rw [hk] at hm
    have hd := h u d d₀ hx hm
    simp [hf, hd]

/-- Two permutations of a list with one value per key build the same `Map`. -/
theorem make_eq_of_perm_oneValuePerKey {l₁ l₂ : List (Spec.EntityUID × Spec.EntityData)} :
  l₁.Perm l₂ →
  OneValuePerKey l₁ →
  Map.make l₁ = Map.make l₂
:= by
  intro hp hc
  apply Map.find?_ext (Map.make_wf _) (Map.make_wf _)
  intro k
  rw [Map.make_find?_eq_list_find?, Map.make_find?_eq_list_find?]
  cases h₁ : l₁.find? (λ x => x.fst == k) with
  | none =>
    have h₂ : l₂.find? (λ x => x.fst == k) = none :=
      List.find?_eq_none.mpr λ x hx => List.find?_eq_none.mp h₁ x (hp.mem_iff.mpr hx)
    rw [h₂]
  | some e₁ =>
    have hm₁ := List.mem_of_find?_eq_some h₁
    have hk₁ : e₁.fst = k := by simpa using List.find?_some h₁
    cases h₂ : l₂.find? (λ x => x.fst == k) with
    | none =>
      have := List.find?_eq_none.mp h₂ e₁ (hp.mem_iff.mp hm₁)
      simp [hk₁] at this
    | some e₂ =>
      have hm₂ := hp.mem_iff.mpr (List.mem_of_find?_eq_some h₂)
      have hk₂ : e₂.fst = k := by simpa using List.find?_some h₂
      have ⟨k₁, v₁⟩ := e₁
      have ⟨k₂, v₂⟩ := e₂
      simp only at hk₁ hk₂
      rw [hk₁] at hm₁
      rw [hk₂] at hm₂
      simp only [Option.map_some, Option.some.injEq]
      exact hc k v₁ v₂ hm₁ hm₂

/-- **The order of the array of entities does not matter.** For every arrays of JSON values `a` and
`b` whose lists of elements are permutations of each other, if `entitiesOfJson (.arr a)` returns the
store `m`, then `entitiesOfJson (.arr b)` returns `m`. A permutation of the array does not change
the store that is read, and does not turn a successful read into a failure. -/
public theorem entitiesOfJson_perm (a b : Array Lean.Json) (m : Spec.Entities) :
  a.toList.Perm b.toList →
  Frontend.Json.entitiesOfJson (.arr a) = .ok m →
  Frontend.Json.entitiesOfJson (.arr b) = .ok m
:= by
  intro hp h
  unfold Frontend.Json.entitiesOfJson at h ⊢
  simp only [bind, Except.bind] at h ⊢
  cases hd : a.toList.mapM Frontend.Json.decodeEntity with
  | error e => simp only [hd] at h; contradiction
  | ok es₁ =>
    have ⟨es₂, hd₂, hpe⟩ := mapM_perm _ hp hd
    simp only [hd, hd₂] at h ⊢
    split at h
    · contradiction
    · rename_i hnone
      simp only [Except.ok.injEq] at h
      subst h
      have hc₁ := oneValuePerKey_of_find?_none es₁ hnone
      have hn₂ := find?_none_of_oneValuePerKey es₂ (oneValuePerKey_perm hpe hc₁)
      split
      · rename_i hx
        have hc := hx.symm.trans hn₂
        simp at hc
      · exact congrArg Except.ok (make_eq_of_perm_oneValuePerKey hpe hc₁).symm

end Cedar.Thm
