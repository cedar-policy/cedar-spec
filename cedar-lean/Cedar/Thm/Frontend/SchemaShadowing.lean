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

public import Cedar.Api.Schema
public import Cedar.Frontend.SchemaResolve
import all Cedar.Api.Schema
import all Cedar.Frontend.SchemaResolve

/-!
# Shadowing and name resolution in the schema reader

This file states what the reader of the Cedar schema format (`Cedar.Api.Schema.fromCedarStr?`) does
with a name that is declared in more than one namespace. The reader is specified in
`Cedar/Frontend/SchemaResolve.lean`, which follows `from_schema_fragments` of the Rust
implementation of Cedar. The rules are those of RFC 70 (no shadowing of the empty namespace) and of
RFC 24 and RFC 52 (resolution of names). Every theorem below is proved, and none uses
`native_decide`.

**Definitions.** The *declared type names* of a schema fragment are the fully qualified names of the
entity types and the common types that the fragment declares (`declaredTypeNames`). Its *declared
actions* are the fully qualified actions that it declares (`declaredActions`). A name is *qualified*
if it has a namespace and *unqualified* otherwise. A name *has the segment `__cedar`* if `__cedar` is
its identifier or one of the segments of its namespace. A reference `r` written inside the namespace
`N` has the *candidates* `N::r` and then `r`, if `r` is unqualified and `N` is not empty, and only `r`
otherwise (`candidates`). The reference resolves to the first candidate that is a definition of the
right kind (`resolveName`).

**Results.**
1. `checkShadowing_ok_iff`: the check of RFC 70 succeeds exactly when no unqualified declared name
   has the identifier of a qualified declared name without the segment `__cedar`, and no action whose
   entity type is unqualified has the action id of an action whose entity type is qualified. This
   statement is the definition `NoShadowing`.
2. `no_ambiguity_types` and `no_ambiguity_actions`: when there is no shadowing, at most one
   candidate of a reference is declared by the user, so the priority of the candidates does not
   matter for the declarations of the user.
3. `resolveName_stable`: when a namespace block with entity types and common types is added to a
   fragment and the result has no shadowing, a reference that resolved to a declared type name
   still resolves to it.
4. `aliases_iff`, `builtin_resolves_in_empty_namespace` and `builtin_alias_shadowed`: the names
   `Bool`, `Long`, `String`, `ipaddr`, `decimal`, `datetime` and `duration` are aliases of the
   builtin types in the empty namespace unless the fragment declares the name there, and a
   declaration of the same name in a namespace `N` replaces the alias inside `N`.
5. `action_type_in_namespace`: inside a namespace that declares an action, the type `Action` is
   the type of the actions of that namespace, even if the empty namespace also declares an action.
6. `resolve_no_shadowing` and `fromCedarStr?_no_shadowing`: a schema text that the reader accepts
   is read as a fragment without shadowing.

**Shadowing that the check of RFC 70 does not report.** The check compares only the entity types,
common types and actions that the user declares. A declaration of the user can replace two other
kinds of definition without an error. For each example below, the Rust implementation of Cedar gives
the same result (`cedar check-parse` and `cedar validate`), and `UnitTest/SchemaText.lean` tests the
Lean reader on it.
- The builtin aliases. The alias `Long` of the empty namespace is not a declaration of the user.
  The schema `namespace N { entity Long; entity E { a: Long }; }` is accepted, and the type of `a` is
  `N::Long`, not `__cedar::Long`. The theorems are `builtin_alias_shadowed` and
  `builtin_alias_not_checked`.
- The entity types `Action`. The entity type `N::Action` of a namespace that declares an action
  is defined after the check. The schema `action a; namespace N { action b; entity E { x: Action }; }`
  is accepted, and the type of `x` is `N::Action`, so the entity type `Action` of the empty namespace
  cannot be written by that name inside `N`. The theorems are `action_type_in_namespace` and
  `action_type_shadowed`.

For this reason `resolveName_stable` is about declared type names only. Adding an action to `N`
changes what `Action` resolves to in `N` (`action_type_not_stable`), and adding an entity type
`N::Long` changes what `Long` resolves to in `N` (`builtin_alias_not_stable`).

**Limitations.** The theorems are about the fragment of a text and about the definitions of a
fragment. The parser and the translation of the syntax tree to a fragment are not used. The converse
of `fromCedarStr?_no_shadowing` is false, since the reader rejects a text for many other reasons.
-/

namespace Cedar.Thm

open Cedar.Frontend
open Cedar.Frontend.SchemaResolve
open Cedar.Spec (Name EntityUID)

/-- A list `names` of fully qualified entity type names and common type names and a list `actions`
of fully qualified actions have *no shadowing* (RFC 70) if:
- for every unqualified name `u` of `names` and every qualified name `q` of `names` that does not
  have the segment `__cedar`, the identifier of `q` is not the identifier of `u`; and
- for every action `u` of `actions` whose entity type is unqualified and every action `q` of
  `actions` whose entity type is qualified, the action id of `q` is not the action id of `u`.

The names of `names` come from entity types and common types alike, so an entity type `Foo` and a
common type `N::Foo` shadow each other. -/
public def NoShadowing (names : List Name) (actions : List EntityUID) : Prop :=
  (∀ u ∈ names, ∀ q ∈ names, u.path = [] -> q.path ≠ [] -> Name.isReserved q = false -> q.id ≠ u.id) ∧
  (∀ u ∈ actions, ∀ q ∈ actions, u.ty.path = [] -> q.ty.path ≠ [] -> q.eid ≠ u.eid)

/-- **Meaning of the check of RFC 70.** For every list `names` of fully qualified entity type names
and common type names and every list `acts` of fully qualified actions, `checkShadowing names acts`
succeeds if and only if `names` and `acts` have no shadowing. The direction from left to right says
that a text that passes the check has no shadowing, and the direction from right to left says that
the check does not reject a text without shadowing.

Examples. For `entity Foo; namespace N { entity Foo; }` the names are `Foo` and `N::Foo`, and the
check fails. For `type T = Long; namespace N { entity T; }` the check fails, because a common type
and an entity type shadow each other. For `action Act; namespace N { action Act; }` the actions are
`Action::"Act"` and `N::Action::"Act"`, and the check fails. For
`namespace A { entity Foo; } namespace B { entity Foo; }` the check succeeds, since neither name is
unqualified. For `entity Foo; namespace N { entity Bar; }` it succeeds. -/
public theorem checkShadowing_ok_iff (names : List Name) (acts : List EntityUID) :
    checkShadowing names acts = .ok () ↔ NoShadowing names acts
:= by
  unfold checkShadowing NoShadowing
  dsimp only
  split
  · simp only [fail, reduceCtorEq, false_iff]
    rename_i u h
    intro hn
    have hu := List.find?_some h
    have hm := List.mem_of_find?_eq_some h
    simp only [List.mem_filter, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
      Name.isUnqualified, List.isEmpty_iff] at hu hm
    have ⟨q, hq, hid⟩ := hu
    have := hn.1 u hm.1 q hq.1 hm.2 (by simpa using hq.2.1) hq.2.2
    exact this hid
  · rename_i h
    rw [List.find?_eq_none] at h
    split
    · simp only [fail, reduceCtorEq, false_iff]
      rename_i u h'
      intro hn
      have hu := List.find?_some h'
      have hm := List.mem_of_find?_eq_some h'
      simp only [List.mem_filter, List.any_eq_true, Bool.not_eq_true', beq_iff_eq,
        Name.isUnqualified, List.isEmpty_iff] at hu hm
      have ⟨q, hq, hid⟩ := hu
      exact hn.2 u hm.1 q hq.1 hm.2 (by simpa using hq.2) hid
    · rename_i h'
      rw [List.find?_eq_none] at h'
      simp only [true_iff]
      constructor
      · intro u hu q hq hu' hq' hr hid
        have := h u (by simp only [List.mem_filter, Name.isUnqualified, List.isEmpty_iff]; exact ⟨hu, hu'⟩)
        simp only [List.any_eq_true, List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq,
          Name.isUnqualified, not_exists, not_and] at this
        exact this q ⟨hq, by simpa using hq', hr⟩ hid
      · intro u hu q hq hu' hq' hid
        have := h' u (by simp only [List.mem_filter, Name.isUnqualified, List.isEmpty_iff]; exact ⟨hu, hu'⟩)
        simp only [List.any_eq_true, List.mem_filter, Bool.not_eq_true', beq_iff_eq,
          Name.isUnqualified, not_exists, not_and] at this
        exact this q ⟨hq, by simpa using hq'⟩ hid

/-- **No ambiguity between the candidates of a reference.** For every lists `names` and `acts` that
have no shadowing, every namespace `n` and every reference `raw` such that the name `n::raw.id` does
not have the segment `__cedar`: any two candidates of `raw` in `n` that are in `names` are equal.
When `raw` is unqualified, the candidates are `n::raw` and `raw`, so at most one of them is declared
as an entity type or a common type, and the resolution of `raw` to a declared name does not depend on
the order of the candidates.

Example. The text `entity Foo; namespace N { entity Foo; entity E in [Foo]; }` is rejected, because
`Foo` and `N::Foo` are both declared. In `namespace N { entity Foo; entity E in [Foo]; }` the parent
`Foo` of `N::E` is `N::Foo`, and in `entity Foo; namespace N { entity E in [Foo]; }` it is `Foo`.

The hypothesis on `n::raw.id` is needed, because the check ignores a qualified name with the segment
`__cedar`. The translation of a text to a fragment rejects a namespace or a declaration that has the
segment `__cedar`, so the hypothesis excludes only a reference whose identifier is `__cedar`, which
no declaration of an accepted text has. -/
public theorem no_ambiguity_types (names : List Name) (acts : List EntityUID) (n : Name) (raw : Name) :
    NoShadowing names acts ->
    Name.isReserved (qualify (some n) raw.id) = false ->
    ∀ c₁ ∈ candidates (some n) raw, ∀ c₂ ∈ candidates (some n) raw,
      c₁ ∈ names -> c₂ ∈ names -> c₁ = c₂
:= by
  intro hns hr c₁ h₁ c₂ h₂ m₁ m₂
  unfold candidates at h₁ h₂
  by_cases hp : raw.path.isEmpty = true
  · simp only [hp, ite_true, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
    have hp' : raw.path = [] := by simpa using hp
    have hq : (qualify (some n) raw.id).path ≠ [] := by simp [qualify]
    rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂
    · rw [h₁, h₂]
    · exfalso
      rw [h₁] at m₁
      rw [h₂] at m₂
      exact hns.1 raw m₂ _ m₁ hp' hq hr (by simp [qualify])
    · exfalso
      rw [h₁] at m₁
      rw [h₂] at m₂
      exact hns.1 raw m₁ _ m₂ hp' hq hr (by simp [qualify])
    · rw [h₁, h₂]
  · simp only [hp, Bool.false_eq_true, ite_false, List.mem_singleton] at h₁ h₂
    rw [h₁, h₂]

/-- **No ambiguity between the candidates of an action reference.** For every lists `names` and
`acts` that have no shadowing, every namespace `n`, every unqualified entity type name `t` and every
action id `a`: the actions `n::t::"a"` and `t::"a"` are not both in `acts`. A reference to the action
`a` in an `in` clause that has no entity type has the candidates `n::Action::"a"` and `Action::"a"`,
which is the case where `t` is `Action`. Unlike for types, no condition on `__cedar` is needed,
because the check on actions has none.

Example. The text `action a; namespace N { action a; }` is rejected, because `Action::"a"` and
`N::Action::"a"` are both declared. -/
public theorem no_ambiguity_actions (names : List Name) (acts : List EntityUID) (n : Name)
    (t : Name) (a : String) :
    NoShadowing names acts ->
    t.path = [] ->
    ¬ (⟨qualify (some n) t.id, a⟩ ∈ acts ∧ ⟨t, a⟩ ∈ acts)
:= by
  intro hns ht ⟨h1, h2⟩
  exact hns.2 ⟨t, a⟩ h2 ⟨qualify (some n) t.id, a⟩ h1 ht (by simp [qualify]) rfl

/-- An alias is unqualified, and its name is in neither `es` nor `cs`. -/
theorem mem_aliases (es cs : List Name) (c : CommonDef) :
    c ∈ aliases es cs ->
    c.name.path = [] ∧ c.name ∉ es ∧ c.name ∉ cs
:= by
  unfold aliases
  simp only [List.mem_filterMap, List.mem_map]
  intro ⟨id, _, h⟩
  split at h
  · simp at h
  · rename_i hc
    simp only [Option.some.injEq] at h
    subst h
    simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hc
    exact ⟨rfl, hc.1, hc.2⟩

/-- A longer list of names gives fewer aliases. -/
theorem aliases_mono (es es' cs cs' : List Name) (c : CommonDef) :
    (∀ x ∈ es, x ∈ es') -> (∀ x ∈ cs, x ∈ cs') ->
    c ∈ aliases es' cs' -> c ∈ aliases es cs
:= by
  intro hes hcs
  unfold aliases
  simp only [List.mem_filterMap]
  intro ⟨id, hid, h⟩
  refine ⟨id, hid, ?_⟩
  split at h
  · simp at h
  · rename_i hc
    split
    · rename_i hc'
      simp only [Bool.or_eq_true, List.contains_iff_mem, not_or] at hc hc'
      rcases hc' with h1 | h1
      · exact absurd (hes _ h1) hc.1
      · exact absurd (hcs _ h1) hc.2
    · exact h

/-- `d.defines kind p` stated on the lists of `d`. -/
theorem defines_iff (d : Defs) (kind : RefKind) (p : Name) :
    d.defines kind p = true ↔
      match kind with
      | .common => p ∈ d.commons
      | .entity => p ∈ d.entities
      | .commonOrEntity => p ∈ d.commons ∨ p ∈ d.entities
:= by
  cases kind <;> simp [Defs.defines]

/-- The names of the common types that the definitions of `frag` have. -/
theorem mem_defs_commons (frag : SchemaFragment.Fragment) (p : Name) :
    p ∈ (fragmentDefs frag).commons ↔
      p ∈ (userCommonDefs frag).map (·.name) ∨ p ∈ builtinCommons.map (·.name) ∨
      p ∈ (aliases ((userEntityDefs frag).map (·.name)) ((userCommonDefs frag).map (·.name))).map (·.name)
:= by
  simp [fragmentDefs, allCommonDefs,]

/-- The names of the entity types that the definitions of `frag` have. -/
theorem mem_defs_entities (frag : SchemaFragment.Fragment) (p : Name) :
    p ∈ (fragmentDefs frag).entities ↔
      p ∈ (userEntityDefs frag).map (·.name) ∨ p ∈ ((declaredActions frag).map (·.ty)).eraseDups
:= by
  simp [fragmentDefs]

/-- The declarations of `frag ++ [(ns', nd')]` when `nd'` has no actions. -/
theorem userDefs_append (frag : SchemaFragment.Fragment) (ns' : Option Name)
    (nd' : SchemaFragment.NamespaceDefinition) :
    nd'.actions = [] ->
    userCommonDefs (frag ++ [(ns', nd')]) = userCommonDefs frag ++ commonDefs ns' nd' ∧
    userEntityDefs (frag ++ [(ns', nd')]) = userEntityDefs frag ++ entityDefs ns' nd' ∧
    declaredActions (frag ++ [(ns', nd')]) = declaredActions frag
:= by
  intro h
  simp [userCommonDefs, userEntityDefs, declaredActions, userActionDefs, actionDefs, h]

/-- A declared type name that is a definition of `frag` is a definition of
`frag ++ [(ns', nd')]` when `nd'` has no actions. -/
theorem defines_mono (frag : SchemaFragment.Fragment) (ns' : Option Name)
    (nd' : SchemaFragment.NamespaceDefinition) (kind : RefKind) (p : Name) :
    nd'.actions = [] ->
    p ∈ declaredTypeNames frag ->
    (fragmentDefs frag).defines kind p = true ->
    (fragmentDefs (frag ++ [(ns', nd')])).defines kind p = true
:= by
  intro hact hp
  have ⟨hC, hE, hA⟩ := userDefs_append frag ns' nd' hact
  have hcom : p ∈ (fragmentDefs frag).commons -> p ∈ (fragmentDefs (frag ++ [(ns', nd')])).commons := by
    intro h
    rw [mem_defs_commons] at h ⊢
    rw [hC, hE]
    rcases h with h | h | h
    · left; simp only [List.map_append, List.mem_append]; exact Or.inl h
    · right; left; exact h
    · right; right
      have ⟨c, hc, hcp⟩ := List.mem_map.mp h
      have := mem_aliases _ _ c hc
      unfold declaredTypeNames at hp
      simp only [List.mem_append] at hp
      rcases hp with hp | hp
      · exact absurd (hcp ▸ hp) this.2.2
      · exact absurd (hcp ▸ hp) this.2.1
  have hent : p ∈ (fragmentDefs frag).entities -> p ∈ (fragmentDefs (frag ++ [(ns', nd')])).entities := by
    intro h
    rw [mem_defs_entities] at h ⊢
    rw [hE, hA]
    rcases h with h | h
    · left; simp only [List.map_append, List.mem_append]; exact Or.inl h
    · right; exact h
  rw [defines_iff, defines_iff]
  cases kind
  · exact hcom
  · exact hent
  · rintro (h | h)
    · exact Or.inl (hcom h)
    · exact Or.inr (hent h)

/-- A name that is not a definition of `frag` and is not declared by `frag ++ [(ns', nd')]` is not a
definition of `frag ++ [(ns', nd')]`, when `nd'` has no actions. -/
theorem defines_fresh (frag : SchemaFragment.Fragment) (ns' : Option Name)
    (nd' : SchemaFragment.NamespaceDefinition) (kind : RefKind) (c : Name) :
    nd'.actions = [] ->
    c ∉ declaredTypeNames (frag ++ [(ns', nd')]) ->
    (fragmentDefs frag).defines kind c = false ->
    (fragmentDefs (frag ++ [(ns', nd')])).defines kind c = false
:= by
  intro hact hn hd
  have ⟨hC, hE, hA⟩ := userDefs_append frag ns' nd' hact
  unfold declaredTypeNames at hn
  rw [hC, hE] at hn
  simp only [List.map_append, List.mem_append, not_or] at hn
  have hcom : c ∈ (fragmentDefs (frag ++ [(ns', nd')])).commons -> c ∈ (fragmentDefs frag).commons := by
    intro h
    rw [mem_defs_commons] at h ⊢
    rw [hC, hE] at h
    simp only [List.map_append, List.mem_append] at h
    rcases h with (h | h) | h | h
    · left; exact h
    · exact absurd h hn.1.2
    · right; left; exact h
    · right; right
      have ⟨a, ha, hap⟩ := List.mem_map.mp h
      have hsub : a ∈ aliases ((userEntityDefs frag).map (·.name)) ((userCommonDefs frag).map (·.name)) := by
        refine aliases_mono _ _ _ _ a ?_ ?_ ha
        · intro x hx; simp [hx]
        · intro x hx; simp [hx]
      exact List.mem_map.mpr ⟨a, hsub, hap⟩
  have hent : c ∈ (fragmentDefs (frag ++ [(ns', nd')])).entities -> c ∈ (fragmentDefs frag).entities := by
    intro h
    rw [mem_defs_entities] at h ⊢
    rw [hE, hA] at h
    simp only [List.map_append, List.mem_append] at h
    rcases h with (h | h) | h
    · left; exact h
    · exact absurd h hn.2.2
    · right; exact h
  have hd' : ¬ ((fragmentDefs frag).defines kind c = true) := by simp [hd]
  rw [← Bool.not_eq_true]
  intro h'
  apply hd'
  rw [defines_iff] at h' ⊢
  cases kind
  · exact hcom h'
  · exact hent h'
  · rcases h' with h' | h'
    · exact Or.inl (hcom h')
    · exact Or.inr (hent h')

/-- The declared type names of `frag` are declared type names of `frag ++ [(ns', nd')]`. -/
theorem declaredTypeNames_mono (frag : SchemaFragment.Fragment) (ns' : Option Name)
    (nd' : SchemaFragment.NamespaceDefinition) (p : Name) :
    nd'.actions = [] ->
    p ∈ declaredTypeNames frag ->
    p ∈ declaredTypeNames (frag ++ [(ns', nd')])
:= by
  intro hact h
  have ⟨hC, hE, _⟩ := userDefs_append frag ns' nd' hact
  unfold declaredTypeNames at h ⊢
  rw [hC, hE]
  simp only [List.map_append, List.mem_append] at h ⊢
  rcases h with h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inr (Or.inl h)

/-- **Stability of the resolution under a new declaration.** Let `frag` be a fragment, and let
`frag ++ [(ns', nd')]` be the fragment with one more namespace block `nd'` in the namespace `ns'`,
where `nd'` declares entity types and common types and no actions. Suppose that the extended
fragment has no shadowing. Let `raw` be a reference of kind `kind` in the namespace `ns`, such that
if `ns` is a namespace `n`, then `n::raw.id` does not have the segment `__cedar`. If `raw` resolves in
`frag` to a name `p` that `frag` declares as an entity type or a common type, then `raw` resolves to
`p` in the extended fragment. With one declaration in `nd'`, this is the case of one more
declaration.

Example. In `entity Foo; namespace N { entity E in [Foo]; }` the parent `Foo` of `N::E` is `Foo`.
Adding the block `namespace N { entity Bar; }` does not change that. Adding the block
`namespace N { entity Foo; }` is excluded by the hypothesis, because `Foo` and `N::Foo` shadow each
other. Without the hypothesis the resolution would change, since `N::Foo` is the first candidate.

The theorem is about names that the user declares. It does not extend to the builtin aliases
(`builtin_alias_not_stable`) or to the entity type `Action` of a namespace (`action_type_not_stable`).
It does not need the hypothesis that `frag` has no shadowing, which follows from the one on the
extended fragment. -/
public theorem resolveName_stable (frag : SchemaFragment.Fragment) (ns' : Option Name)
    (nd' : SchemaFragment.NamespaceDefinition) (ns : Option Name) (kind : RefKind)
    (raw p : Name) :
    nd'.actions = [] ->
    NoShadowing (declaredTypeNames (frag ++ [(ns', nd')])) (declaredActions (frag ++ [(ns', nd')])) ->
    (∀ n, ns = some n -> Name.isReserved (qualify ns raw.id) = false) ->
    p ∈ declaredTypeNames frag ->
    resolveName (fragmentDefs frag) ns kind raw = some p ->
    resolveName (fragmentDefs (frag ++ [(ns', nd')])) ns kind raw = some p
:= by
  intro hact hns hr hp h
  unfold resolveName at h ⊢
  unfold candidates at h ⊢
  cases ns with
  | none =>
    simp only [List.find?_cons, List.find?_nil] at h ⊢
    split at h
    · rename_i hd
      simp only [Option.some.injEq] at h
      subst h
      rw [defines_mono frag ns' nd' kind raw hact hp hd]
    · simp at h
  | some n =>
    by_cases hpath : raw.path.isEmpty = true
    · simp only [hpath, ite_true, List.find?_cons, List.find?_nil] at h ⊢
      split at h
      · rename_i hd
        simp only [Option.some.injEq] at h
        subst h
        rw [defines_mono frag ns' nd' kind _ hact hp hd]
      · rename_i hd
        split at h
        · rename_i hd'
          simp only [Option.some.injEq] at h
          subst h
          have hq := hr n rfl
          have hfresh : (qualify (some n) raw.id) ∉ declaredTypeNames (frag ++ [(ns', nd')]) := by
            intro hmem
            have := no_ambiguity_types _ _ n raw hns hq (qualify (some n) raw.id) (by simp [candidates, hpath])
              raw (by simp [candidates, hpath]) hmem (declaredTypeNames_mono frag ns' nd' _ hact hp)
            have h2 : (qualify (some n) raw.id).path = [] := by rw [this]; simpa using hpath
            simp [qualify] at h2
          have h1 := defines_fresh frag ns' nd' kind _ hact hfresh (by simpa using hd)
          rw [h1]
          rw [defines_mono frag ns' nd' kind _ hact hp hd']
        · simp at h
    · simp only [hpath, Bool.false_eq_true, ite_false, List.find?_cons, List.find?_nil] at h ⊢
      split at h
      · rename_i hd
        simp only [Option.some.injEq] at h
        subst h
        rw [defines_mono frag ns' nd' kind _ hact hp hd]
      · simp at h

/-- **The builtin aliases of the empty namespace.** For every list `es` of entity type names, every
list `cs` of common type names and every builtin name `id` (`Bool`, `Long`, `String`, `ipaddr`,
`decimal`, `datetime` or `duration`): `aliases es cs` has an alias named `id` in the empty namespace
if and only if neither `es` nor `cs` contains the unqualified name `id`. With the names of the
entity types and of the common types of a fragment, the empty namespace has the alias `Long` exactly
when the fragment declares no entity type and no common type `Long` outside of a namespace block.

Example. In `entity E { a: Long };` the alias `Long` exists, and the type of `a` is
`__cedar::Long`. In `entity Long; entity E { a: Long };` the alias does not exist, and the type of `a`
is the entity type `Long`. The builtin type is then written `__cedar::Long`. (A common type cannot be
named `Long` in a schema text, because `Long` is reserved as the name of a common type.) -/
public theorem aliases_iff (es cs : List Name) (id : String) :
    id ∈ builtinTypes.map (·.1) ->
    ((∃ c ∈ aliases es cs, c.name = ⟨id, []⟩) ↔ (⟨id, []⟩ : Name) ∉ es ∧ (⟨id, []⟩ : Name) ∉ cs)
:= by
  intro hid
  constructor
  · intro ⟨c, hc, hn⟩
    have := mem_aliases es cs c hc
    rw [hn] at this
    exact ⟨this.2.1, this.2.2⟩
  · intro ⟨h1, h2⟩
    unfold aliases
    refine ⟨⟨⟨id, []⟩, none, .type (.entityOrCommon ⟨id, [cedarSegment]⟩)⟩, ?_, rfl⟩
    simp only [List.mem_filterMap]
    refine ⟨id, hid, ?_⟩
    simp only [Bool.or_eq_true, List.contains_iff_mem, h1, h2, or_self, ite_false]

/-- Every alias in `aliases es cs` is a definition of the empty namespace whose type is the builtin
type with the same identifier, written `__cedar::id`. -/
public theorem aliases_ty (es cs : List Name) (c : CommonDef) :
    c ∈ aliases es cs ->
    c.ns = none ∧ c.ty = .type (.entityOrCommon ⟨c.name.id, [cedarSegment]⟩)
:= by
  unfold aliases
  simp only [List.mem_filterMap]
  intro ⟨id, _, h⟩
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    exact ⟨rfl, rfl⟩

/-- The candidate `n::id` of the unqualified reference `id` in `n` is chosen when it is a
definition. -/
theorem resolveName_qualified_first (d : Defs) (n : Name) (kind : RefKind) (id : String) :
    d.defines kind (qualify (some n) id) = true ->
    resolveName d (some n) kind ⟨id, []⟩ = some (qualify (some n) id)
:= by
  intro h
  simp [resolveName, candidates, h]

/-- **Resolution of a builtin name in the empty namespace.** For every fragment `frag` and every
builtin name `id`, the reference `id` in the empty namespace, as an entity type or a common type,
resolves to the name `id`. By `aliases_iff`, that name is a declaration of `frag` if `frag` declares
`id` outside of a namespace block, and the alias of `__cedar::id` otherwise. -/
public theorem builtin_resolves_in_empty_namespace (frag : SchemaFragment.Fragment) (id : String) :
    id ∈ builtinTypes.map (·.1) ->
    resolveName (fragmentDefs frag) none .commonOrEntity ⟨id, []⟩ = some ⟨id, []⟩
:= by
  intro hid
  simp only [resolveName, candidates, List.find?_cons, List.find?_nil]
  have : (fragmentDefs frag).defines .commonOrEntity ⟨id, []⟩ = true := by
    rw [defines_iff]
    by_cases hd : (⟨id, []⟩ : Name) ∈ declaredTypeNames frag
    · unfold declaredTypeNames at hd
      simp only [List.mem_append] at hd
      rcases hd with hd | hd
      · left; rw [mem_defs_commons]; exact Or.inl hd
      · right; rw [mem_defs_entities]; exact Or.inl hd
    · left
      rw [mem_defs_commons]
      right; right
      have ⟨c, hc, hn⟩ := (aliases_iff ((userEntityDefs frag).map (·.name)) ((userCommonDefs frag).map (·.name)) id hid).mpr (by
        unfold declaredTypeNames at hd
        simp only [List.mem_append, not_or] at hd
        exact ⟨hd.2, hd.1⟩)
      exact List.mem_map.mpr ⟨c, hc, hn⟩
  simp [this]

/-- **A declaration in a namespace replaces the alias.** For every fragment `frag`, every namespace
`n` and every builtin name `id`: if `frag` declares an entity type or a common type `n::id`, then the
reference `id` in `n`, as an entity type or a common type, resolves to `n::id`. The alias `id` of the
empty namespace is the second candidate, and it is not used. This holds whether or not the alias
exists, and the check of RFC 70 does not report it (`builtin_alias_not_checked`).

Example. In `namespace N { entity Long; entity E { a: Long }; }` the type of `a` is `N::Long`. The
builtin type is written `__cedar::Long` inside `N`. The Rust implementation accepts this schema and
prints the warning "the name `Long` shadows a builtin Cedar name". -/
public theorem builtin_alias_shadowed (frag : SchemaFragment.Fragment) (n : Name) (id : String) :
    id ∈ builtinTypes.map (·.1) ->
    qualify (some n) id ∈ declaredTypeNames frag ->
    resolveName (fragmentDefs frag) (some n) .commonOrEntity ⟨id, []⟩ = some (qualify (some n) id)
:= by
  intro _ hd
  apply resolveName_qualified_first
  rw [defines_iff]
  unfold declaredTypeNames at hd
  simp only [List.mem_append] at hd
  rcases hd with hd | hd
  · left
    rw [mem_defs_commons]
    exact Or.inl hd
  · right
    rw [mem_defs_entities]
    exact Or.inl hd

/-- **The type `Action` of a namespace.** For every fragment `frag` and every namespace `n`: if `frag`
declares an action whose entity type is `n::Action`, then the reference `Action` in `n`, as an
entity type, resolves to `n::Action`. This holds also if the empty namespace declares an action, in
which case `Action` is defined as well and is shadowed inside `n`. The entity types `Action` and
`n::Action` are defined after the check of RFC 70, so the check does not report the shadowing
(`action_type_shadowed`).

Example. In `action a; namespace N { action b; entity E { x: Action }; }` the type of `x` is
`N::Action`, so the policy `permit(principal is N::E, action, resource) when { principal.x == Action::"a" };`
is impossible for the Rust validator. In `action a; namespace N { entity E { x: Action }; }` the type
of `x` is `Action`. -/
public theorem action_type_in_namespace (frag : SchemaFragment.Fragment) (n : Name) :
    (∃ a ∈ declaredActions frag, a.ty = qualify (some n) "Action") ->
    resolveName (fragmentDefs frag) (some n) .entity ⟨"Action", []⟩ = some (qualify (some n) "Action")
:= by
  intro ⟨a, ha, hty⟩
  apply resolveName_qualified_first
  rw [defines_iff, mem_defs_entities]
  right
  rw [List.mem_eraseDups]
  exact List.mem_map.mpr ⟨a, ha, hty⟩


/-- The entity type `plainEntity` has no parents, no attributes and no tags. -/
def plainEntity : SchemaFragment.EntityType := ⟨.standard [] .empty none, false, []⟩

/-- The action `plainAction` has no parents, and applies to no principal and no resource. -/
def plainAction : SchemaFragment.ActionType := ⟨some ⟨[], [], .empty⟩, none, false, []⟩

/-- The namespace `N`. -/
def nsN : Name := ⟨"N", []⟩

/-- The fragment that the reader gives for `namespace N { entity E; }`. -/
def fragEntityE : SchemaFragment.Fragment := [(some nsN, ⟨[], [("E", plainEntity)], [], []⟩)]

/-- The fragment that the reader gives for `namespace N { entity Long; }`. -/
def fragEntityLong : SchemaFragment.Fragment := [(some nsN, ⟨[], [("Long", plainEntity)], [], []⟩)]

/-- The fragment that the reader gives for `action a;`. -/
def fragActionA : SchemaFragment.Fragment := [(none, ⟨[], [], [("a", plainAction)], []⟩)]

/-- The fragment that the reader gives for `namespace N { action b; }`. -/
def fragActionB : SchemaFragment.Fragment := [(some nsN, ⟨[], [], [("b", plainAction)], []⟩)]

/-- **The alias is not seen by the check.** For the fragment of `namespace N { entity Long; }`: the
check of RFC 70 succeeds, the empty namespace defines the alias `Long`, and the reference `Long` in
`N` resolves to `N::Long`. -/
theorem builtin_alias_not_checked :
    checkShadowing (declaredTypeNames fragEntityLong) (declaredActions fragEntityLong) = .ok () ∧
    (⟨"Long", []⟩ : Name) ∈ (fragmentDefs fragEntityLong).commons ∧
    resolveName (fragmentDefs fragEntityLong) (some nsN) .commonOrEntity ⟨"Long", []⟩ =
      some ⟨"Long", ["N"]⟩
:= by
  refine ⟨rfl, ?_, ?_⟩
  · simp [fragmentDefs, allCommonDefs, aliases, builtinTypes, fragEntityLong, userEntityDefs,
      userCommonDefs, entityDefs, commonDefs, qualify, nsN]
  · simp [resolveName, candidates, Defs.defines, fragmentDefs, fragEntityLong, userEntityDefs,
      entityDefs, qualify, nsN]

/-- **The resolution of a builtin name is not stable.** The reference `Long` in `N` resolves to the
alias `Long` of the empty namespace in the fragment of `namespace N { entity E; }`, and to `N::Long`
once the block `namespace N { entity Long; }` is added. Both fragments pass the check. This does not
contradict `resolveName_stable`, because the alias is not a declared type name. -/
theorem builtin_alias_not_stable :
    resolveName (fragmentDefs fragEntityE) (some nsN) .commonOrEntity ⟨"Long", []⟩ =
      some ⟨"Long", []⟩ ∧
    resolveName (fragmentDefs (fragEntityE ++ fragEntityLong)) (some nsN) .commonOrEntity
      ⟨"Long", []⟩ = some ⟨"Long", ["N"]⟩
:= by
  constructor
  · simp [resolveName, candidates, Defs.defines, fragmentDefs, allCommonDefs, aliases, builtinTypes,
      builtinCommons, cedarSegment, declaredActions, userActionDefs, actionDefs, fragEntityE,
      userEntityDefs, userCommonDefs, entityDefs, commonDefs, qualify, nsN]
  · simp [resolveName, candidates, Defs.defines, fragmentDefs, fragEntityE, fragEntityLong,
      userEntityDefs, entityDefs, qualify, nsN]

/-- **The entity type `Action` of a namespace is not seen by the check.** For the fragment of
`action a; namespace N { action b; }`: the check of RFC 70 succeeds, both `Action` and `N::Action`
are entity types, the reference `Action` in `N` resolves to `N::Action`, and the reference `Action`
in the empty namespace resolves to `Action`. -/
theorem action_type_shadowed :
    checkShadowing (declaredTypeNames (fragActionB ++ fragActionA))
      (declaredActions (fragActionB ++ fragActionA)) = .ok () ∧
    (⟨"Action", []⟩ : Name) ∈ (fragmentDefs (fragActionB ++ fragActionA)).entities ∧
    (⟨"Action", ["N"]⟩ : Name) ∈ (fragmentDefs (fragActionB ++ fragActionA)).entities ∧
    resolveName (fragmentDefs (fragActionB ++ fragActionA)) (some nsN) .entity ⟨"Action", []⟩ =
      some ⟨"Action", ["N"]⟩ ∧
    resolveName (fragmentDefs (fragActionB ++ fragActionA)) none .entity ⟨"Action", []⟩ =
      some ⟨"Action", []⟩
:= by
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩ <;>
  simp [resolveName, candidates, Defs.defines, fragmentDefs, fragActionA, fragActionB,
    declaredActions, userActionDefs, actionDefs, userEntityDefs, entityDefs, qualify, nsN]

/-- **The resolution of `Action` is not stable.** The reference `Action` in `N` resolves to `Action`
in the fragment of `action a; namespace N { entity E; }`, and to `N::Action` once the block
`namespace N { action b; }` is added. This does not contradict `resolveName_stable`, because the added
block declares an action, and `Action` is not a declared type name. -/
theorem action_type_not_stable :
    resolveName (fragmentDefs (fragEntityE ++ fragActionA)) (some nsN) .entity ⟨"Action", []⟩ =
      some ⟨"Action", []⟩ ∧
    resolveName (fragmentDefs (fragEntityE ++ fragActionA ++ fragActionB)) (some nsN) .entity
      ⟨"Action", []⟩ = some ⟨"Action", ["N"]⟩
:= by
  constructor <;>
  simp [resolveName, candidates, Defs.defines, fragmentDefs, fragEntityE, fragActionA, fragActionB,
    declaredActions, userActionDefs, actionDefs, userEntityDefs, entityDefs, qualify, nsN]

/-- **A fragment that resolves has no shadowing.** For every fragment `frag`: if `resolve frag`
returns a partial schema, then the declared type names and the declared actions of `frag` have no
shadowing. -/
public theorem resolve_no_shadowing (frag : SchemaFragment.Fragment) (ps : Cedar.Validation.PartialSchema) :
    resolve frag = .ok ps -> NoShadowing (declaredTypeNames frag) (declaredActions frag)
:= by
  intro h
  rw [← checkShadowing_ok_iff]
  unfold resolve at h
  simp only [bind, Except.bind] at h
  split at h
  · simp at h
  · split at h
    · simp at h
    · rename_i h2
      cases h3 : checkShadowing (declaredTypeNames frag) (declaredActions frag) with
      | error e => simp [h3] at h2
      | ok u => cases u; rfl

/-- **A schema text that the reader accepts has no shadowing.** For every text `src` and every schema
`s`: if `Cedar.Api.Schema.fromCedarStr? src` returns `s`, then `src` is read as a fragment `frag`
(`parseFragment src = .ok frag`) whose declared type names and declared actions have no shadowing.
By `no_ambiguity_types` and `no_ambiguity_actions`, for every namespace `n` and every unqualified
reference `r` in `n`, such a text declares at most one of `n::r` and `r` as an entity type or a
common type, and at most one of `n::Action::"a"` and `Action::"a"` as an action.

The converse is false: the reader rejects `entity A in [B];`, which has no shadowing, because `B` is
not declared. -/
public theorem fromCedarStr?_no_shadowing (src : String) (s : Cedar.Validation.Schema) :
    Cedar.Api.Schema.fromCedarStr? src = .ok s ->
    ∃ frag, SchemaText.parseFragment src = .ok frag ∧
      NoShadowing (declaredTypeNames frag) (declaredActions frag)
:= by
  intro h
  unfold Cedar.Api.Schema.fromCedarStr? at h
  simp only [SchemaText.parseSchema, bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i ps hps
    cases hf : SchemaText.parseFragment src with
    | error e => simp [hf] at hps
    | ok frag =>
      simp only [hf] at hps
      exact ⟨frag, rfl, resolve_no_shadowing frag ps hps⟩

end Cedar.Thm
