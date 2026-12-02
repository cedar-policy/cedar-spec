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

public import Cedar.Spec
public import Cedar.Validation

@[expose] public section

/-!
This file defines `HasType`, a relational version of the typechecker `typeOf`.
`env; c ⊢ˡ x : ty ⊣ cout` says that, given capabilities `c`, the expression `x` has type `ty` in
the environment `env` and produces capabilities `cout`. Each constructor corresponds to a case of
`typeOf`. See `Cedar.Thm.Validation.Relational` for the proof that `⊢ˡ` agrees with `typeOf`.
`HasType` has two flags, which add the checks that `validate` and the parser perform; `⊢ˡ` sets
neither and `⊢ˢ` both. See *Strictness flags* below.

Each relation that `HasType` uses often has a notation, declared just after it, such as
`c₁ ∪ᶜᵃᵖ c₂ ⇝ c` for `CapMerge c₁ c₂ c`. When the relation's own rules use the notation, a
`local` copy is declared before it, with `hygiene false` since the relation does not exist yet,
in a section that ends with the relation.

The definitions are written so that Specimen can derive generators from them. Negative facts that
a generator needs to produce values for get their own relations, such as `PrimNeq`, and conditions
on lists are recursive relations, each with an `_iff` lemma giving the `∀ x ∈ xs` form.
-/

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-! ## Structural helpers -/

section

set_option hygiene false in
local notation:50 b₁:70 " ≠ᵇᵒᵒˡ " b₂:70 => BoolTypeNeq b₁ b₂

/-- Two distinct Boolean types. -/
inductive BoolTypeNeq : BoolType → BoolType → Prop where
  | ttFf : .tt ≠ᵇᵒᵒˡ .ff
  | ttAny : .tt ≠ᵇᵒᵒˡ .anyBool
  | ffTt : .ff ≠ᵇᵒᵒˡ .tt
  | ffAny : .ff ≠ᵇᵒᵒˡ .anyBool
  | anyTt : .anyBool ≠ᵇᵒᵒˡ .tt
  | anyFf : .anyBool ≠ᵇᵒᵒˡ .ff

end

/-- `b₁ ≠ᵇᵒᵒˡ b₂` is `BoolTypeNeq b₁ b₂`. Two distinct Boolean types. -/
notation:50 b₁:70 " ≠ᵇᵒᵒˡ " b₂:70 => BoolTypeNeq b₁ b₂

section

set_option hygiene false in
local notation:50 p₁:70 " ≠ᵖʳⁱᵐ " p₂:70 => PrimNeq p₁ p₂

/-- Two distinct primitive values. -/
inductive PrimNeq : Prim → Prim → Prop where
  | boolInt : ∀ b i, .bool b ≠ᵖʳⁱᵐ .int i
  | boolString : ∀ b s, .bool b ≠ᵖʳⁱᵐ .string s
  | boolEntity : ∀ b uid, .bool b ≠ᵖʳⁱᵐ .entityUID uid
  | intBool : ∀ i b, .int i ≠ᵖʳⁱᵐ .bool b
  | intString : ∀ i s, .int i ≠ᵖʳⁱᵐ .string s
  | intEntity : ∀ i uid, .int i ≠ᵖʳⁱᵐ .entityUID uid
  | stringBool : ∀ s b, .string s ≠ᵖʳⁱᵐ .bool b
  | stringInt : ∀ s i, .string s ≠ᵖʳⁱᵐ .int i
  | stringEntity : ∀ s uid, .string s ≠ᵖʳⁱᵐ .entityUID uid
  | entityBool : ∀ uid b, .entityUID uid ≠ᵖʳⁱᵐ .bool b
  | entityInt : ∀ uid i, .entityUID uid ≠ᵖʳⁱᵐ .int i
  | entityString : ∀ uid s, .entityUID uid ≠ᵖʳⁱᵐ .string s
  | boolBool : ∀ b₁ b₂, b₁ ≠ b₂ → .bool b₁ ≠ᵖʳⁱᵐ .bool b₂
  | intInt : ∀ i₁ i₂, i₁ ≠ i₂ → .int i₁ ≠ᵖʳⁱᵐ .int i₂
  | stringString : ∀ s₁ s₂, s₁ ≠ s₂ → .string s₁ ≠ᵖʳⁱᵐ .string s₂
  | entityEntity : ∀ uid₁ uid₂, uid₁ ≠ uid₂ → .entityUID uid₁ ≠ᵖʳⁱᵐ .entityUID uid₂

end

/-- `p₁ ≠ᵖʳⁱᵐ p₂` is `PrimNeq p₁ p₂`. Two distinct primitive values. -/
notation:50 p₁:70 " ≠ᵖʳⁱᵐ " p₂:70 => PrimNeq p₁ p₂

section

set_option hygiene false in
local notation:50 t₁:70 " ⊔ " t₂:70 " ⇝ " t:70 => Lub t₁ t₂ t

mutual

/-- `Lub ty₁ ty₂ ty` holds when `ty₁ ⊔ ty₂ = some ty` (`lub?`). -/
inductive Lub : CedarType → CedarType → CedarType → Prop where
  | boolSame : ∀ b, .bool b ⊔ .bool b ⇝ .bool b
  | boolDiff : ∀ b₁ b₂, b₁ ≠ᵇᵒᵒˡ b₂ → .bool b₁ ⊔ .bool b₂ ⇝ .bool .anyBool
  | int : .int ⊔ .int ⇝ .int
  | string : .string ⊔ .string ⇝ .string
  | entity : ∀ ety, .entity ety ⊔ .entity ety ⇝ .entity ety
  | ext : ∀ xty, .ext xty ⊔ .ext xty ⇝ .ext xty
  | set : ∀ s₁ s₂ s, s₁ ⊔ s₂ ⇝ s → .set s₁ ⊔ .set s₂ ⇝ .set s
  | record : ∀ r₁ r₂ r, LubRecord r₁ r₂ r → .record (.mk r₁) ⊔ .record (.mk r₂) ⇝ .record (.mk r)

/-- `lubQualifiedType`: the least upper bound of two qualified types. -/
inductive LubQualified : QualifiedType → QualifiedType → QualifiedType → Prop where
  | optional : ∀ t₁ t₂ t, t₁ ⊔ t₂ ⇝ t → LubQualified (.optional t₁) (.optional t₂) (.optional t)
  | required : ∀ t₁ t₂ t, t₁ ⊔ t₂ ⇝ t → LubQualified (.required t₁) (.required t₂) (.required t)

/-- `lubRecordType`: the pointwise least upper bound of two record types with the same keys
    in the same order. -/
inductive LubRecord : List (Attr × QualifiedType) → List (Attr × QualifiedType) → List (Attr × QualifiedType) → Prop where
  | nil : LubRecord [] [] []
  | cons : ∀ k v₁ v₂ v r₁ r₂ r, LubQualified v₁ v₂ v → LubRecord r₁ r₂ r → LubRecord ((k, v₁) :: r₁) ((k, v₂) :: r₂) ((k, v) :: r)

end

end

/-- `t₁ ⊔ t₂ ⇝ t` is `Lub t₁ t₂ t`. `Lub ty₁ ty₂ ty` holds when `ty₁ ⊔ ty₂ = some ty` (`lub?`). -/
notation:50 t₁:70 " ⊔ " t₂:70 " ⇝ " t:70 => Lub t₁ t₂ t

section

set_option hygiene false in
local notation:50 t₁:70 " ⊔? " t₂:70 => LubCompat t₁ t₂
set_option hygiene false in
local notation:50 r₁:70 " ⊔?ʳᵉᶜᵈ " r₂:70 => LubCompatRecord r₁ r₂

mutual

/-- Two types have a least upper bound (`(ty₁ ⊔ ty₂).isSome`), without naming it. -/
inductive LubCompat : CedarType → CedarType → Prop where
  | bool : ∀ b₁ b₂, .bool b₁ ⊔? .bool b₂
  | int : .int ⊔? .int
  | string : .string ⊔? .string
  | entity : ∀ ety, .entity ety ⊔? .entity ety
  | ext : ∀ xty, .ext xty ⊔? .ext xty
  | set : ∀ s₁ s₂, s₁ ⊔? s₂ → .set s₁ ⊔? .set s₂
  | record : ∀ r₁ r₂, r₁ ⊔?ʳᵉᶜᵈ r₂ → .record (.mk r₁) ⊔? .record (.mk r₂)

/-- The record case of `LubCompat`. -/
inductive LubCompatRecord : List (Attr × QualifiedType) → List (Attr × QualifiedType) → Prop where
  | nil : [] ⊔?ʳᵉᶜᵈ []
  | consReq : ∀ k t₁ t₂ r₁ r₂, t₁ ⊔? t₂ → r₁ ⊔?ʳᵉᶜᵈ r₂ →
      ((k, .required t₁) :: r₁) ⊔?ʳᵉᶜᵈ ((k, .required t₂) :: r₂)
  | consOpt : ∀ k t₁ t₂ r₁ r₂, t₁ ⊔? t₂ → r₁ ⊔?ʳᵉᶜᵈ r₂ →
      ((k, .optional t₁) :: r₁) ⊔?ʳᵉᶜᵈ ((k, .optional t₂) :: r₂)
end

end

/-- `t₁ ⊔? t₂` is `LubCompat t₁ t₂`. Two types have a least upper bound (`(ty₁ ⊔ ty₂).isSome`),
    without naming it. -/
notation:50 t₁:70 " ⊔? " t₂:70 => LubCompat t₁ t₂

/-- `r₁ ⊔?ʳᵉᶜᵈ r₂` is `LubCompatRecord r₁ r₂`. The record case of `LubCompat`. -/
notation:50 r₁:70 " ⊔?ʳᵉᶜᵈ " r₂:70 => LubCompatRecord r₁ r₂

/-! ## Map and set membership -/

section

set_option hygiene false in
local notation:50 k:70 " ↦ " v:70 " ∈ " m:70 => MapContains k v m

/-- `k` is bound to `v` somewhere in the map, not necessarily by its first binding. On a map with
    distinct keys this agrees with `find?`. -/
inductive MapContains {α β : Type} : α → β → Map α β → Prop where
  | here : ∀ k v rest, k ↦ v ∈ .mk ((k, v) :: rest)
  | there : ∀ k v k' v' rest, k ↦ v ∈ .mk rest → k ↦ v ∈ .mk ((k', v') :: rest)

end

/-- `k ↦ v ∈ m` is `MapContains k v m`. `k` is bound to `v` somewhere in the map, not necessarily by
    its first binding. On a map with distinct keys this agrees with `find?`. -/
notation:50 k:70 " ↦ " v:70 " ∈ " m:70 => MapContains k v m

section

set_option hygiene false in
local notation:50 k:70 " ↦ " "_" " ∉ " m:70 => MapNotContainsKey k m

/-- `k` is not a key of the map. -/
inductive MapNotContainsKey {α β : Type} [DecidableEq α] : α → Map α β → Prop where
  | empty : ∀ k, k ↦ _ ∉ .mk []
  | skip : ∀ k k' v' rest, k ≠ k' → k ↦ _ ∉ .mk rest → k ↦ _ ∉ .mk ((k', v') :: rest)

end

/-- `k ↦ _ ∉ m` is `MapNotContainsKey k m`. `k` is not a key of the map. -/
notation:50 k:70 " ↦ " "_" " ∉ " m:70 => MapNotContainsKey k m

section

set_option hygiene false in
local notation:50 x:70 " ∈ˢᵉᵗ " s:70 => SetContains x s

/-- `x` is an element of the set. -/
inductive SetContains {α : Type} : α → Set α → Prop where
  | here : ∀ x rest, x ∈ˢᵉᵗ .mk (x :: rest)
  | there : ∀ x y rest, x ∈ˢᵉᵗ .mk rest → x ∈ˢᵉᵗ .mk (y :: rest)

end

/-- `x ∈ˢᵉᵗ s` is `SetContains x s`. `x` is an element of the set. -/
notation:50 x:70 " ∈ˢᵉᵗ " s:70 => SetContains x s

section

set_option hygiene false in
local notation:50 "⟨" a ", " b "⟩" " ↦ᵘⁱᵈ " v:70 " ∈ " m:70 => MapContainsPairKey a b v m

/-- The map has a binding `⟨a, b⟩ ↦ va` for an entity UID with type `a` and eid `b`. An entry
    before it is skipped by `nextA` when its type differs and by `nextB` when only its eid does, so
    each binding has one derivation. -/
inductive MapContainsPairKey {v} : EntityType → String → v → Map EntityUID v → Prop where
  | here : ∀ {a b va m}, ⟨a, b⟩ ↦ᵘⁱᵈ va ∈ Map.mk ((⟨a, b⟩, va) :: m)
  | nextA : ∀ {a a' b va m b' v'}, a ≠ a' → ⟨a, b⟩ ↦ᵘⁱᵈ va ∈ Map.mk m →
      ⟨a, b⟩ ↦ᵘⁱᵈ va ∈ Map.mk ((⟨a', b'⟩, v') :: m)
  | nextB : ∀ {b b' a va m v'}, b ≠ b' → ⟨a, b⟩ ↦ᵘⁱᵈ va ∈ Map.mk m →
      ⟨a, b⟩ ↦ᵘⁱᵈ va ∈ Map.mk ((⟨a, b'⟩, v') :: m)

end

/-- `⟨a, b⟩ ↦ᵘⁱᵈ v ∈ m` is `MapContainsPairKey a b v m`. The map has a binding `⟨a, b⟩ ↦ va` for an
    entity UID with type `a` and eid `b`. An entry before it is skipped by `nextA` when its type
    differs and by `nextB` when only its eid does, so each binding has one derivation. -/
notation:50 "⟨" a ", " b "⟩" " ↦ᵘⁱᵈ " v:70 " ∈ " m:70 => MapContainsPairKey a b v m

/-! ## Entity UID validity -/

section

set_option hygiene false in
local notation:50 "⟨" ety ", " eid "⟩" " ∈ᵘⁱᵈ[" ets ", " acts "]" => ValidEntityUID ety eid ets acts

/-- `⟨ety, eid⟩` is a valid entity UID (`EntitySchema.isValidEntityUID` or
    `ActionSchema.contains`): `ety` is a standard entity type, an enumerated entity type with
    `eid` among its members, or `⟨ety, eid⟩` is an action. -/
inductive ValidEntityUID : EntityType → String → EntitySchema → ActionSchema → Prop where
  | standard : ∀ ety eid entry ets acts, ety ↦ EntitySchemaEntry.standard entry ∈ ets →
      ⟨ety, eid⟩ ∈ᵘⁱᵈ[ets, acts]
  | enum : ∀ ety eid eids ets acts, ety ↦ EntitySchemaEntry.enum eids ∈ ets →
      eid ∈ˢᵉᵗ eids → ⟨ety, eid⟩ ∈ᵘⁱᵈ[ets, acts]
  | action : ∀ ety eid ets acts entry, ⟨ety, eid⟩ ↦ᵘⁱᵈ entry ∈ acts →
      ⟨ety, eid⟩ ∈ᵘⁱᵈ[ets, acts]

end

/-- `⟨ety, eid⟩ ∈ᵘⁱᵈ[ets, acts]` is `ValidEntityUID ety eid ets acts`. `⟨ety, eid⟩` is a valid
    entity UID (`EntitySchema.isValidEntityUID` or `ActionSchema.contains`): `ety` is a standard
    entity type, an enumerated entity type with `eid` among its members, or `⟨ety, eid⟩` is an
    action. -/
notation:50 "⟨" ety ", " eid "⟩" " ∈ᵘⁱᵈ[" ets ", " acts "]" => ValidEntityUID ety eid ets acts

section

set_option hygiene false in
local notation:50 ety:70 " ∈ᵗʸᵖ[" ets ", " acts "]" => ValidEntityType ety ets acts

/-- `ety` is a key of the entity schema or the type of an action, as in `typeOf`. Some `HasType`
    rules state it for the entity type of an operand, although the operand's typing implies it, so
    that a generator can take the type from the schema. -/
inductive ValidEntityType : EntityType → EntitySchema → ActionSchema → Prop where
  | inSchema : ∀ ety entry ets acts, ety ↦ entry ∈ ets → ety ∈ᵗʸᵖ[ets, acts]
  | isAction : ∀ ety eid entry ets acts, ⟨ety, eid⟩ ↦ᵘⁱᵈ entry ∈ acts → ety ∈ᵗʸᵖ[ets, acts]

end

/-- `ety ∈ᵗʸᵖ[ets, acts]` is `ValidEntityType ety ets acts`. `ety` is a key of the entity schema or
    the type of an action, as in `typeOf`. Some `HasType` rules state it for the entity type of an
    operand, although the operand's typing implies it, so that a generator can take the type from
    the schema. -/
notation:50 ety:70 " ∈ᵗʸᵖ[" ets ", " acts "]" => ValidEntityType ety ets acts

/-! ## Capabilities -/

/-- `(x, k) ∈ c`. -/
inductive CapMem : Expr → Key → Capabilities → Prop where
  | here : ∀ x k rest, CapMem x k ((x, k) :: rest)
  | there : ∀ x k x' k' rest, CapMem x k rest → CapMem x k ((x', k') :: rest)

section

set_option hygiene false in
local notation:50 c:70 " ⊩ " x:70 " ∋ᵗᵃᵍ " t:70 => CapTagMem x t c

/-- `(x, .tag e) ∈ c`: the tag `e` of `x` is known to exist. -/
inductive CapTagMem : Expr → Expr → Capabilities → Prop where
  | here : ∀ x e rest, ((x, .tag e) :: rest) ⊩ x ∋ᵗᵃᵍ e
  | there : ∀ x e x' k' rest, rest ⊩ x ∋ᵗᵃᵍ e → ((x', k') :: rest) ⊩ x ∋ᵗᵃᵍ e

end

/-- `c ⊩ x ∋ᵗᵃᵍ t` is `CapTagMem x t c`. `(x, .tag e) ∈ c`: the tag `e` of `x` is known to exist. -/
notation:50 c:70 " ⊩ " x:70 " ∋ᵗᵃᵍ " t:70 => CapTagMem x t c

section

set_option hygiene false in
local notation:50 c:70 " ⊩ " x:70 " ∋ᵃᵗᵗ " a:70 => CapAttrMem x a c

/-- `(x, .attr a) ∈ c`: the attribute `a` of `x` is known to exist. -/
inductive CapAttrMem : Expr → Attr → Capabilities → Prop where
  | here : ∀ x a rest, ((x, .attr a) :: rest) ⊩ x ∋ᵃᵗᵗ a
  | there : ∀ x a x' k' rest, rest ⊩ x ∋ᵃᵗᵗ a → ((x', k') :: rest) ⊩ x ∋ᵃᵗᵗ a

end

/-- `c ⊩ x ∋ᵃᵗᵗ a` is `CapAttrMem x a c`. `(x, .attr a) ∈ c`: the attribute `a` of `x` is known to
    exist. -/
notation:50 c:70 " ⊩ " x:70 " ∋ᵃᵗᵗ " a:70 => CapAttrMem x a c

section

set_option hygiene false in
local notation:50 c₁:70 " ∪ᶜᵃᵖ " c₂:70 " ⇝ " c:70 => CapMerge c₁ c₂ c

/-- `CapMerge c₁ c₂ c`: `c` interleaves `c₁` and `c₂`, possibly sharing equal heads. Every
    such `c` has the same elements as `c₁ ∪ c₂`, which is all `typeOf` relies on. -/
inductive CapMerge : Capabilities → Capabilities → Capabilities → Prop where
  | nil : [] ∪ᶜᵃᵖ [] ⇝ []
  | left : ∀ x k c₁ c₂ c, c₁ ∪ᶜᵃᵖ c₂ ⇝ c → ((x, k) :: c₁) ∪ᶜᵃᵖ c₂ ⇝ ((x, k) :: c)
  | right : ∀ x k c₁ c₂ c, c₁ ∪ᶜᵃᵖ c₂ ⇝ c → c₁ ∪ᶜᵃᵖ ((x, k) :: c₂) ⇝ ((x, k) :: c)
  | both : ∀ x k c₁ c₂ c, c₁ ∪ᶜᵃᵖ c₂ ⇝ c → ((x, k) :: c₁) ∪ᶜᵃᵖ ((x, k) :: c₂) ⇝ ((x, k) :: c)

end

/-- `c₁ ∪ᶜᵃᵖ c₂ ⇝ c` is `CapMerge c₁ c₂ c`. `CapMerge c₁ c₂ c`: `c` interleaves `c₁` and `c₂`,
    possibly sharing equal heads. Every such `c` has the same elements as `c₁ ∪ c₂`, which is all
    `typeOf` relies on. -/
notation:50 c₁:70 " ∪ᶜᵃᵖ " c₂:70 " ⇝ " c:70 => CapMerge c₁ c₂ c

section

set_option hygiene false in
local notation:50 c₁:70 " ⊆ᶜᵃᵖ " c₂:70 => CapSubset c₁ c₂

/-- Every capability of the first list is in the second. -/
inductive CapSubset : Capabilities → Capabilities → Prop where
  | nil : ∀ {c}, [] ⊆ᶜᵃᵖ c
  | cons : ∀ x k rest c, CapMem x k c → rest ⊆ᶜᵃᵖ c → ((x, k) :: rest) ⊆ᶜᵃᵖ c

end

/-- `c₁ ⊆ᶜᵃᵖ c₂` is `CapSubset c₁ c₂`. Every capability of the first list is in the second. -/
notation:50 c₁:70 " ⊆ᶜᵃᵖ " c₂:70 => CapSubset c₁ c₂

/-- The capabilities of `c₁` that are also in `c₂` (`c₁ ∩ c₂`). -/
def capIntersect (c₁ c₂ : Capabilities) : Capabilities :=
  c₁.filter (fun (x, k) => c₂.any (fun (x', k') => x' == x && k' == k))

/-! ## Attribute access helpers -/

section

set_option hygiene false in
local notation:50 c:51 " ⊢ʰᵃˢ[" k "] " "(" x " : " rty ") " a:max " : " ty " ⊣ " ci:51 =>
  HasAttrInRecord rty x a c k ty ci

/-- `hasAttrInRecord`: `x has a` for a receiver of record type `rty` that declares `a`. -/
inductive HasAttrInRecord : RecordType → Expr → Attr → Capabilities → Bool → CedarType →
    Capabilities → Prop where
  -- `CapAttrMem` determines `a`; `id a` marks it as known in the `MapContains` premise.
  | foundInCaps : ∀ rty x a c knownToExist qty, c ⊩ x ∋ᵃᵗᵗ a → id a ↦ qty ∈ rty →
      c ⊢ʰᵃˢ[knownToExist] (x : rty) a : .bool .tt ⊣ []
  | foundRequiredKnown : ∀ rty x a c ty, a ↦ .required ty ∈ rty →
      c ⊢ʰᵃˢ[true] (x : rty) a : .bool .tt ⊣ []
  | foundNotKnown : ∀ rty x a c qty, a ↦ qty ∈ rty → ¬ c ⊩ x ∋ᵃᵗᵗ a →
      c ⊢ʰᵃˢ[false] (x : rty) a : .bool .anyBool ⊣ [(x, .attr a)]
  | foundOptionalKnown : ∀ rty x a c ty, a ↦ .optional ty ∈ rty → ¬ c ⊩ x ∋ᵃᵗᵗ a →
      c ⊢ʰᵃˢ[true] (x : rty) a : .bool .anyBool ⊣ [(x, .attr a)]

end

/-- `c ⊢ʰᵃˢ[k] (x : rty) a : ty ⊣ ci` is `HasAttrInRecord rty x a c k ty ci`. `hasAttrInRecord`:
    `x has a` for a receiver of record type `rty` that declares `a`. -/
notation:50 c:51 " ⊢ʰᵃˢ[" k "] " "(" x " : " rty ") " a:max " : " ty " ⊣ " ci:51 =>
  HasAttrInRecord rty x a c k ty ci

section

set_option hygiene false in
local notation:50 c:51 " ⊢ᵍᵉᵗ " "(" x " : " rty ") " a:max " : " aty:51 =>
  GetAttrInRecord rty x a c aty

/-- `getAttrInRecord`: `x.a` for a receiver of record type `rty`. -/
inductive GetAttrInRecord : RecordType → Expr → Attr → Capabilities → CedarType → Prop where
  | required : ∀ rty x a c aty, a ↦ .required aty ∈ rty → c ⊢ᵍᵉᵗ (x : rty) a : aty
  -- `CapAttrMem` determines `a`; `id a` marks it as known in the `MapContains` premise.
  | optional : ∀ rty x a c aty, c ⊩ x ∋ᵃᵗᵗ a → id a ↦ .optional aty ∈ rty →
    c ⊢ᵍᵉᵗ (x : rty) a : aty

end

/-- `c ⊢ᵍᵉᵗ (x : rty) a : aty` is `GetAttrInRecord rty x a c aty`. `getAttrInRecord`: `x.a` for a
    receiver of record type `rty`. -/
notation:50 c:51 " ⊢ᵍᵉᵗ " "(" x " : " rty ") " a:max " : " aty:51 => GetAttrInRecord rty x a c aty

/-! ## Entity schema lookups -/

section

set_option hygiene false in
local notation:50 ety:70 " ↦ᵃⁿᶜ " ancs:70 " ∈ " ets:70 => MapContainsAncestors ety ancs ets

/-- The standard entity type `ety` has ancestor types `ancs`. -/
inductive MapContainsAncestors : EntityType → Set EntityType → EntitySchema → Prop where
  | here : ∀ ety ancs attrs tags rest,
    ety ↦ᵃⁿᶜ ancs ∈ .mk ((ety, .standard ⟨ancs, attrs, tags⟩) :: rest)
  | there : ∀ ety ancs k' v' rest,
    ety ↦ᵃⁿᶜ ancs ∈ .mk rest →
    ety ↦ᵃⁿᶜ ancs ∈ .mk ((k', v') :: rest)

end

/-- `ety ↦ᵃⁿᶜ ancs ∈ ets` is `MapContainsAncestors ety ancs ets`. The standard entity type `ety` has
    ancestor types `ancs`. -/
notation:50 ety:70 " ↦ᵃⁿᶜ " ancs:70 " ∈ " ets:70 => MapContainsAncestors ety ancs ets

section

set_option hygiene false in
local notation:50 ety:70 " ↦ᵃᵗᵗ " rty:70 " ∈ " ets:70 => MapContainsAttrs ety rty ets

/-- The standard entity type `ety` has attributes `attrs` (`EntitySchema.attrs?`). -/
inductive MapContainsAttrs : EntityType → RecordType → EntitySchema → Prop where
  | here : ∀ ety ancs attrs tags rest,
    ety ↦ᵃᵗᵗ attrs ∈ .mk ((ety, .standard ⟨ancs, attrs, tags⟩) :: rest)
  | there : ∀ ety attrs k' v' rest,
    ety ↦ᵃᵗᵗ attrs ∈ .mk rest →
    ety ↦ᵃᵗᵗ attrs ∈ .mk ((k', v') :: rest)

end

/-- `ety ↦ᵃᵗᵗ rty ∈ ets` is `MapContainsAttrs ety rty ets`. The standard entity type `ety` has
    attributes `attrs` (`EntitySchema.attrs?`). -/
notation:50 ety:70 " ↦ᵃᵗᵗ " rty:70 " ∈ " ets:70 => MapContainsAttrs ety rty ets

section

set_option hygiene false in
local notation:50 ety:70 " ↦ᵗᵃᵍ " ty:70 " ∈ " ets:70 => MapContainsTagType ety ty ets

/-- The standard entity type `ety` has tags of type `ty` (`EntitySchema.tags?`). -/
inductive MapContainsTagType : EntityType → CedarType → EntitySchema → Prop where
  | here : ∀ ety ty ancs attrs rest,
    ety ↦ᵗᵃᵍ ty ∈ .mk ((ety, .standard ⟨ancs, attrs, .some ty⟩) :: rest)
  | there : ∀ ety ty k' v' rest,
    ety ↦ᵗᵃᵍ ty ∈ .mk rest →
    ety ↦ᵗᵃᵍ ty ∈ .mk ((k', v') :: rest)

end

/-- `ety ↦ᵗᵃᵍ ty ∈ ets` is `MapContainsTagType ety ty ets`. The standard entity type `ety` has tags
    of type `ty` (`EntitySchema.tags?`). -/
notation:50 ety:70 " ↦ᵗᵃᵍ " ty:70 " ∈ " ets:70 => MapContainsTagType ety ty ets

section

set_option hygiene false in
local notation:50 ety:70 " ↦ᵗᵃᵍ " "_" " ∉ " ets:70 => MapContainsNoTags ety ets

/-- The standard entity type `ety` has no tags. -/
inductive MapContainsNoTags : EntityType → EntitySchema → Prop where
  | here : ∀ ety ancs attrs rest,
    ety ↦ᵗᵃᵍ _ ∉ .mk ((ety, .standard ⟨ancs, attrs, .none⟩) :: rest)
  | there : ∀ ety k' v' rest,
    ety ↦ᵗᵃᵍ _ ∉ .mk rest →
    ety ↦ᵗᵃᵍ _ ∉ .mk ((k', v') :: rest)

end

/-- `ety ↦ᵗᵃᵍ _ ∉ ets` is `MapContainsNoTags ety ets`. The standard entity type `ety` has no
    tags. -/
notation:50 ety:70 " ↦ᵗᵃᵍ " "_" " ∉ " ets:70 => MapContainsNoTags ety ets

section

set_option hygiene false in
local notation:50 ety:70 " ↦ᵉⁿᵘᵐ " eids:70 " ∈ " ets:70 => MapContainsEnum ety eids ets

/-- `ety` is an enumerated entity type with members `eids`, by its first binding. -/
inductive MapContainsEnum : EntityType → Set String → EntitySchema → Prop where
  | here : ∀ ety eids rest,
    ety ↦ᵉⁿᵘᵐ eids ∈ .mk ((ety, .enum eids) :: rest)
  | there : ∀ ety eids k' v' rest,
    k' ≠ ety →
    ety ↦ᵉⁿᵘᵐ eids ∈ .mk rest →
    ety ↦ᵉⁿᵘᵐ eids ∈ .mk ((k', v') :: rest)

end

/-- `ety ↦ᵉⁿᵘᵐ eids ∈ ets` is `MapContainsEnum ety eids ets`. `ety` is an enumerated entity type
    with members `eids`, by its first binding. -/
notation:50 ety:70 " ↦ᵉⁿᵘᵐ " eids:70 " ∈ " ets:70 => MapContainsEnum ety eids ets

/-! ## Entity ancestry -/

section

set_option hygiene false in
local notation:50 e₁:70 " ≼?[" acts "] " e₂:70 => MaybeActionDescendentOf acts e₁ e₂

/-- Some action of entity type `ety₁` has an ancestor of entity type `ety₂`. Mirrors
    `ActionSchema.maybeDescendentOf`, which `TypeEnv.descendentOf` consults for an entity
    type that the entity schema does not declare (an action type). -/
inductive MaybeActionDescendentOf : ActionSchema → EntityType → EntityType → Prop where
  | mk : ∀ acts uid entry anc,
    uid ↦ entry ∈ acts →
    anc ∈ˢᵉᵗ entry.ancestors →
    uid.ty ≼?[acts] anc.ty

end

/-- `ety₁ ≼?[acts] ety₂` is `MaybeActionDescendentOf acts ety₁ ety₂`. Some action of entity type
    `ety₁` has an ancestor of entity type `ety₂`. Mirrors `ActionSchema.maybeDescendentOf`, which
    `TypeEnv.descendentOf` consults for an entity type that the entity schema does not declare (an
    action type). -/
notation:50 e₁:70 " ≼?[" acts "] " e₂:70 => MaybeActionDescendentOf acts e₁ e₂

section

set_option hygiene false in
local notation:50 e₁:70 " ≼[" ets ", " acts "] " e₂:70 => DescendentOf ets acts e₁ e₂

/-- `TypeEnv.descendentOf`: an entity of type `ety₁` may be a member of one of type `ety₂`. -/
inductive DescendentOf : EntitySchema → ActionSchema → EntityType → EntityType → Prop where
  | refl : ∀ ets acts ety, ety ≼[ets, acts] ety
  | ancestor : ∀ ets acts ety₁ ety₂ ancs,
    ety₁ ↦ᵃⁿᶜ ancs ∈ ets →
    ety₂ ∈ˢᵉᵗ ancs →
    ety₁ ≼[ets, acts] ety₂
  -- An action type (not in `ets`) descends from `ety₂` when some action of that type has
  -- an ancestor of type `ety₂`.
  | action : ∀ ets acts ety₁ ety₂,
    ety₁ ↦ _ ∉ ets →
    ety₁ ≼?[acts] ety₂ →
    ety₁ ≼[ets, acts] ety₂

end

/-- `ety₁ ≼[ets, acts] ety₂` is `DescendentOf ets acts ety₁ ety₂`. `TypeEnv.descendentOf`: an entity
    of type `ety₁` may be a member of one of type `ety₂`. -/
notation:50 e₁:70 " ≼[" ets ", " acts "] " e₂:70 => DescendentOf ets acts e₁ e₂

section

set_option hygiene false in
local notation:50 e₁:70 " ⋠[" ets ", " acts "] " e₂:70 => NotDescendentOf ets acts e₁ e₂

/-- `TypeEnv.descendentOf` is false: `ety₁` is a declared (standard or enumerated) entity type
    other than `ety₂` that does not list `ety₂` among its ancestor types. -/
inductive NotDescendentOf : EntitySchema → ActionSchema → EntityType → EntityType → Prop where
  | diff : ∀ ets acts ety₁ ety₂ ancs,
    ety₁ ≠ ety₂ →
    ety₁ ↦ᵃⁿᶜ ancs ∈ ets →
    Not (ety₂ ∈ˢᵉᵗ ancs) →
    ety₁ ⋠[ets, acts] ety₂
  -- An enum entity type has no ancestors, so it descends from nothing but itself.
  | enum : ∀ ets acts ety₁ ety₂ eids,
    ety₁ ≠ ety₂ →
    ety₁ ↦ᵉⁿᵘᵐ eids ∈ ets →
    ety₁ ⋠[ets, acts] ety₂

end

/-- `ety₁ ⋠[ets, acts] ety₂` is `NotDescendentOf ets acts ety₁ ety₂`. `TypeEnv.descendentOf` is
    false: `ety₁` is a declared (standard or enumerated) entity type other than `ety₂` that does not
    list `ety₂` among its ancestor types. -/
notation:50 e₁:70 " ⋠[" ets ", " acts "] " e₂:70 => NotDescendentOf ets acts e₁ e₂

/-! ## Action hierarchy -/

section

set_option hygiene false in
local notation:50 u₁:70 " ≼[" acts "] " u₂:70 => ActionDescendentOf acts u₁ u₂

/-- `ActionSchema.descendentOf uid₁ uid₂` for an action `uid₁`: `uid₁` is `uid₂` or lists it
    among its ancestors. -/
inductive ActionDescendentOf : ActionSchema → EntityUID → EntityUID → Prop where
  | refl : ∀ acts uid entry, uid ↦ entry ∈ acts → uid ≼[acts] uid
  | ancestor : ∀ acts uid₁ uid₂ entry,
    uid₁ ↦ entry ∈ acts →
    uid₂ ∈ˢᵉᵗ entry.ancestors →
    uid₁ ≼[acts] uid₂

end

/-- `uid₁ ≼[acts] uid₂` is `ActionDescendentOf acts uid₁ uid₂`.
    `ActionSchema.descendentOf uid₁ uid₂` for an action `uid₁`: `uid₁` is `uid₂` or lists it among
    its ancestors. -/
notation:50 u₁:70 " ≼[" acts "] " u₂:70 => ActionDescendentOf acts u₁ u₂

section

set_option hygiene false in
local notation:50 uid:70 " ≼*[" acts "] " xs:70 => ActionInSet acts uid xs

/-- Some literal entity in the set `xs` is an action-descendent target of `uid₁`.
Mirrors the functional `uids.any (acts.descendentOf uid₁ ·)` used by `typeOfInₛ`:
`x in [set]` is `tt` iff the set actually *contains* an ancestor of `x`. -/
inductive ActionInSet : ActionSchema → EntityUID → List Expr → Prop where
  | here : ∀ acts uid₁ uid₂ rest,
      uid₁ ≼[acts] uid₂ →
      uid₁ ≼*[acts] (.lit (.entityUID uid₂) :: rest)
  | there : ∀ acts uid₁ x rest,
      uid₁ ≼*[acts] rest →
      uid₁ ≼*[acts] (x :: rest)

end

/-- `uid ≼*[acts] xs` is `ActionInSet acts uid xs`. Some literal entity in the set `xs` is an
    action-descendent target of `uid₁`. Mirrors the functional `uids.any (acts.descendentOf uid₁ ·)`
    used by `typeOfInₛ`: `x in [set]` is `tt` iff the set actually *contains* an ancestor of `x`. -/
notation:50 uid:70 " ≼*[" acts "] " xs:70 => ActionInSet acts uid xs

section

set_option hygiene false in
local notation:50 u₁:70 " ⋠[" acts "] " u₂:70 => NotActionDescendentOf acts u₁ u₂

/-- `ActionSchema.descendentOf uid₁ uid₂` is false for an action `uid₁`. -/
inductive NotActionDescendentOf : ActionSchema → EntityUID → EntityUID → Prop where
  | diff : ∀ acts uid₁ uid₂ entry,
    uid₁ ≠ uid₂ →
    uid₁ ↦ entry ∈ acts →
    Not (uid₂ ∈ˢᵉᵗ entry.ancestors) →
    uid₁ ⋠[acts] uid₂

end

/-- `uid₁ ⋠[acts] uid₂` is `NotActionDescendentOf acts uid₁ uid₂`.
    `ActionSchema.descendentOf uid₁ uid₂` is false for an action `uid₁`. -/
notation:50 u₁:70 " ⋠[" acts "] " u₂:70 => NotActionDescendentOf acts u₁ u₂

/-! ## Tags -/

section

set_option hygiene false in
local notation:50 ety:70 " ↦ᵗᵃᵍˢ " ty:70 " ∈ " ets:70 => HasTagSchema ets ety ty

/-- Entities of type `ety` have tags of type `ty`. -/
inductive HasTagSchema : EntitySchema → EntityType → CedarType → Prop where
  | mk : ∀ ets ety ty,
    ety ↦ᵗᵃᵍ ty ∈ ets →
    ety ↦ᵗᵃᵍˢ ty ∈ ets

end

/-- `ety ↦ᵗᵃᵍˢ ty ∈ ets` is `HasTagSchema ets ety ty`. Entities of type `ety` have tags of type
    `ty`. -/
notation:50 ety:70 " ↦ᵗᵃᵍˢ " ty:70 " ∈ " ets:70 => HasTagSchema ets ety ty

section

set_option hygiene false in
local notation:50 ety:70 " ↦ᵗᵃᵍˢ " "_" " ∉ " ets:70 => NoTags ets ety

/-- Entities of the declared entity type `ety` have no tags. -/
inductive NoTags : EntitySchema → EntityType → Prop where
  | none : ∀ ets ety,
    ety ↦ᵗᵃᵍ _ ∉ ets →
    ety ↦ᵗᵃᵍˢ _ ∉ ets
  -- An enum entity type carries no tags (`tags?` returns the empty tag set).
  | enum : ∀ ets ety eids,
    ety ↦ᵉⁿᵘᵐ eids ∈ ets →
    ety ↦ᵗᵃᵍˢ _ ∉ ets

end

/-- `ety ↦ᵗᵃᵍˢ _ ∉ ets` is `NoTags ets ety`. Entities of the declared entity type `ety` have no
    tags. -/
notation:50 ety:70 " ↦ᵗᵃᵍˢ " "_" " ∉ " ets:70 => NoTags ets ety

/-- A nonempty list of `ipaddr` types. -/
inductive IpAddrTypes : List CedarType → Prop where
  | one : IpAddrTypes [.ext .ipAddr]
  | cons : ∀ tys, IpAddrTypes tys → IpAddrTypes (.ext .ipAddr :: tys)

/-! ## Set literals -/

section

set_option hygiene false in
local notation:50 acc:70 " ⊔* " tys:70 " ⇝ " ty:70 => AllLub acc tys ty

/-- `AllLub acc tys ty`: folding `⊔` over `tys` starting from `acc` gives `ty`
    (`tys.foldlM lub? acc = some ty`). -/
inductive AllLub : CedarType → List CedarType → CedarType → Prop where
  | nil : ∀ ty, ty ⊔* [] ⇝ ty
  | cons : ∀ acc hd tl lubTy result, acc ⊔ hd ⇝ lubTy → lubTy ⊔* tl ⇝ result →
    acc ⊔* (hd :: tl) ⇝ result

end

/-- `acc ⊔* tys ⇝ ty` is `AllLub acc tys ty`. `AllLub acc tys ty`: folding `⊔` over `tys` starting
    from `acc` gives `ty` (`tys.foldlM lub? acc = some ty`). -/
notation:50 acc:70 " ⊔* " tys:70 " ⇝ " ty:70 => AllLub acc tys ty

/-! ## Extension function calls -/

/-- The string parses as a decimal. -/
inductive ValidDecimal : String → Prop where
  | mk : ∀ s d, Cedar.Spec.Ext.Decimal.decimal s = some d → ValidDecimal s

/-- The string parses as an IP address or range. -/
inductive ValidIP : String → Prop where
  | mk : ∀ s ip, Cedar.Spec.Ext.IPAddr.ip s = some ip → ValidIP s

/-- The string parses as a datetime. -/
inductive ValidDatetime : String → Prop where
  | mk : ∀ s dt, Cedar.Spec.Ext.Datetime.parse s = some dt → ValidDatetime s

/-- The string parses as a duration. -/
inductive ValidDuration : String → Prop where
  | mk : ∀ s dur, Cedar.Spec.Ext.Datetime.Duration.parse s = some dur → ValidDuration s

/-! ## Literal operands -/

/-- Both expressions are literals. `typeOf` decides `==` on two literals exactly. -/
inductive BothLit : Expr → Expr → Prop where
  | mk : ∀ p₁ p₂, BothLit (.lit p₁) (.lit p₂)

/-- `x₁` is an action literal and `x₂` an entity literal: `typeOf` types `x₁ in x₂` using the
    action hierarchy. -/
inductive IsActionLitMem : Expr → Expr → ActionSchema → Prop where
  | mk : ∀ uid₁ uid₂ acts entry,
    uid₁ ↦ entry ∈ acts →
    IsActionLitMem (.lit (.entityUID uid₁)) (.lit (.entityUID uid₂)) acts

/-- The entity-literal expressions for a list of UIDs. -/
inductive EntityUIDLits : List EntityUID → List Expr → Prop where
  | nil : EntityUIDLits [] []
  | cons : ∀ uid uids xs, EntityUIDLits uids xs →
      EntityUIDLits (uid :: uids) (.lit (.entityUID uid) :: xs)

theorem entityUIDLits_iff {xs : List Expr} :
    (∃ uids, EntityUIDLits uids xs) ↔ ∀ x ∈ xs, ∃ uid, x = .lit (.entityUID uid) := by
  constructor
  · rintro ⟨_, h⟩; induction h <;> simp_all
  · intro h
    induction xs with
    | nil => exact ⟨[], .nil⟩
    | cons x xs ih =>
      obtain ⟨uid, rfl⟩ := h x (by simp)
      obtain ⟨uids, hs⟩ := ih fun y hy => h y (by simp [hy])
      exact ⟨uid :: uids, .cons uid uids xs hs⟩

/-- `x₁` is an action literal and `x₂` a set of entity literals: `typeOf` types `x₁ in x₂`
    using the action hierarchy. -/
inductive IsActionLitMemSet : Expr → Expr → ActionSchema → Prop where
  | mk : ∀ uid₁ uids xs acts entry,
    uid₁ ↦ entry ∈ acts →
    EntityUIDLits uids xs →
    IsActionLitMemSet (.lit (.entityUID uid₁)) (.set xs) acts

/-! ## Record literals: key order

`SortsTo` sorts a record literal's attributes by key, as `Map.make` does, and holds only when the
keys are distinct. -/

section

set_option hygiene false in
local notation:50 lb:70 " <ᵏᵉʸ " a:70 => KeyAbove lb a

/-- `KeyAbove lb a` holds when `a` strictly exceeds the lower bound `lb` (`none` acts as −∞).
    The comparison is `<` on `Attr = String` (lexicographic by codepoint). -/
inductive KeyAbove : Option Attr → Attr → Prop where
  | none : ∀ a, none <ᵏᵉʸ a
  | some : ∀ b a, b < a → some b <ᵏᵉʸ a

end

/-- `lb <ᵏᵉʸ a` is `KeyAbove lb a`. `KeyAbove lb a` holds when `a` strictly exceeds the lower bound
    `lb` (`none` acts as −∞). The comparison is `<` on `Attr = String` (lexicographic by
    codepoint). -/
notation:50 lb:70 " <ᵏᵉʸ " a:70 => KeyAbove lb a

/-- `InsertSortedField ax axs axs'`: inserting `ax` into `axs` by key gives `axs'`. Mirrors
    `List.insertCanonical Prod.fst`, except that there is no rule for a key already in `axs`. -/
inductive InsertSortedField : (Attr × Expr) → List (Attr × Expr) → List (Attr × Expr) → Prop where
  | nil : ∀ a x, InsertSortedField (a, x) [] [(a, x)]
  | here : ∀ a x a' x' axs,
    a < a' →
    InsertSortedField (a, x) ((a', x') :: axs) ((a, x) :: (a', x') :: axs)
  | there : ∀ a x a' x' axs axs',
    a' < a →
    InsertSortedField (a, x) axs axs' →
    InsertSortedField (a, x) ((a', x') :: axs) ((a', x') :: axs')

section

set_option hygiene false in
local notation:50 axs:70 " ⇝ˢᵒʳᵗ " axs':70 => SortsTo axs axs'

/-- `SortsTo axs axs'`: `axs'` is `axs` sorted by key, by insertion sort with strict `<`
    (mirroring `List.canonicalize Prod.fst`), so the keys of `axs` are distinct. -/
inductive SortsTo : List (Attr × Expr) → List (Attr × Expr) → Prop where
  | nil : [] ⇝ˢᵒʳᵗ []
  | cons : ∀ ax axs axs' axs'',
    axs ⇝ˢᵒʳᵗ axs' →
    InsertSortedField ax axs' axs'' →
    (ax :: axs) ⇝ˢᵒʳᵗ axs''

end

/-- `axs ⇝ˢᵒʳᵗ axs'` is `SortsTo axs axs'`. `SortsTo axs axs'`: `axs'` is `axs` sorted by key, by
    insertion sort with strict `<` (mirroring `List.canonicalize Prod.fst`), so the keys of `axs`
    are distinct. -/
notation:50 axs:70 " ⇝ˢᵒʳᵗ " axs':70 => SortsTo axs axs'

/-! ## Attribute steps on an already-typed receiver -/

/-- A Boolean type other than `.ff`. -/
inductive NotFf : BoolType → Prop where
  | tt : NotFf .tt
  | anyBool : NotFf .anyBool

/-- `env; c ⊢ʰᵃˢ (x : ty) a : b ⊣ ci` is `HasAttrOn env ty x a c b ci`. `typeOfHasAttr`: `x has a`,
    for a receiver `x` of type `ty`, has type `.bool b` and earns capabilities `ci`. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ʰᵃˢ ") term:max ppSpace term:max " : " term " ⊣ "
  term:51 : term
set_option hygiene false in
macro_rules
  | `($env; $c ⊢ʰᵃˢ ($x : $ty) $a : $b ⊣ $ci) =>
    `(Cedar.Validation.Relational.HasAttrOn $env $ty $x $a $c $b $ci)

/-- `typeOfHasAttr`: `x has a`, for a receiver `x` of type `ty`, has type `.bool b` and earns
    capabilities `ci`. -/
inductive HasAttrOn : TypeEnv → CedarType → Expr → Attr → Capabilities → BoolType →
    Capabilities → Prop where
  | record : ∀ env rty x a c b ci,
    c ⊢ʰᵃˢ[true] (x : rty) a : .bool b ⊣ ci →
    env; c ⊢ʰᵃˢ (x : .record rty) a : b ⊣ ci
  | recordNotFound : ∀ env rts x a c,
    a ↦ _ ∉ .mk rts →
    env; c ⊢ʰᵃˢ (x : .record (.mk rts)) a : .ff ⊣ []
  | entity : ∀ ets acts reqty ety rty x a c b ci,
    ety ↦ᵃᵗᵗ rty ∈ ets →
    c ⊢ʰᵃˢ[false] (x : rty) a : .bool b ⊣ ci →
    ⟨ets, acts, reqty⟩; c ⊢ʰᵃˢ (x : .entity ety) a : b ⊣ ci
  | entityNotFound : ∀ ets acts reqty ety rty x a c,
    ety ↦ᵃᵗᵗ rty ∈ ets →
    a ↦ _ ∉ rty →
    ⟨ets, acts, reqty⟩; c ⊢ʰᵃˢ (x : .entity ety) a : .ff ⊣ []
  -- An enum entity type has no attributes (`attrs?` gives the empty record).
  | enum : ∀ ets acts reqty ety eids x a c,
    ety ↦ᵉⁿᵘᵐ eids ∈ ets →
    ⟨ets, acts, reqty⟩; c ⊢ʰᵃˢ (x : .entity ety) a : .ff ⊣ []
  -- Action entities have no attributes.
  | action : ∀ ets acts reqty ety eid entry x a c,
    ety ↦ _ ∉ ets →
    ⟨ety, eid⟩ ↦ᵘⁱᵈ entry ∈ acts →
    ⟨ets, acts, reqty⟩; c ⊢ʰᵃˢ (x : .entity ety) a : .ff ⊣ []

@[app_unexpander HasAttrOn]
meta def unexpandHasAttrOn : Lean.PrettyPrinter.Unexpander
  | `($_ $env $ty $x $a $c $b $ci) => `($env; $c ⊢ʰᵃˢ ($x : $ty) $a : $b ⊣ $ci)
  | _ => throw ()

/-- `env; c ⊢ᵍᵉᵗ (x : ty) a : aty` is `GetAttrOn env ty x a c aty`. `typeOfGetAttr`: `x.a`, for a
    receiver `x` of type `ty`, has type `aty`. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ᵍᵉᵗ ") term:max ppSpace term:max " : " term:51 : term
set_option hygiene false in
macro_rules
  | `($env; $c ⊢ᵍᵉᵗ ($x : $ty) $a : $aty) =>
    `(Cedar.Validation.Relational.GetAttrOn $env $ty $x $a $c $aty)

/-- `typeOfGetAttr`: `x.a`, for a receiver `x` of type `ty`, has type `aty`. -/
inductive GetAttrOn : TypeEnv → CedarType → Expr → Attr → Capabilities → CedarType → Prop where
  | record : ∀ env rty x a c aty,
    c ⊢ᵍᵉᵗ (x : rty) a : aty →
    env; c ⊢ᵍᵉᵗ (x : .record rty) a : aty
  | entity : ∀ ets acts reqty ety rty x a c aty,
    ety ↦ᵃᵗᵗ rty ∈ ets →
    c ⊢ᵍᵉᵗ (x : rty) a : aty →
    ⟨ets, acts, reqty⟩; c ⊢ᵍᵉᵗ (x : .entity ety) a : aty

@[app_unexpander GetAttrOn]
meta def unexpandGetAttrOn : Lean.PrettyPrinter.Unexpander
  | `($_ $env $ty $x $a $c $aty) => `($env; $c ⊢ᵍᵉᵗ ($x : $ty) $a : $aty)
  | _ => throw ()

/-- `env; c ⊢ᵉˣᵗ (x : ty) a as : b ⊣ ci` is `ExtHasAttrChain env ty x a as c b ci`.
    `typeOfExtHasAttr`: `x has a.as` for a receiver of type `ty`. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ᵉˣᵗ ") term:max ppSpace term:max ppSpace term:max " : "
  term " ⊣ " term:51 : term
set_option hygiene false in
macro_rules
  | `($env; $c ⊢ᵉˣᵗ ($x : $ty) $a $as : $b ⊣ $ci) =>
    `(Cedar.Validation.Relational.ExtHasAttrChain $env $ty $x $a $as $c $b $ci)

/-- `typeOfExtHasAttr`: `x has a.as` for a receiver of type `ty`. -/
inductive ExtHasAttrChain : TypeEnv → CedarType → Expr → Attr → List Attr → Capabilities →
    BoolType → Capabilities → Prop where
  | last : ∀ env ty x a c b ci,
    env; c ⊢ʰᵃˢ (x : ty) a : b ⊣ ci →
    env; c ⊢ᵉˣᵗ (x : ty) a [] : b ⊣ ci
  | absent : ∀ env ty x a a' as c ci,
    env; c ⊢ʰᵃˢ (x : ty) a : .ff ⊣ ci →
    env; c ⊢ᵉˣᵗ (x : ty) a (a' :: as) : .ff ⊣ ci
  | restFf : ∀ env ty x a a' as c hb ci cc tyNext cr,
    env; c ⊢ʰᵃˢ (x : ty) a : hb ⊣ ci →
    NotFf hb →
    c ∪ᶜᵃᵖ ci ⇝ cc →
    env; cc ⊢ᵍᵉᵗ (x : ty) a : tyNext →
    env; cc ⊢ᵉˣᵗ (.getAttr x a : tyNext) a' as : .ff ⊣ cr →
    env; c ⊢ᵉˣᵗ (x : ty) a (a' :: as) : .ff ⊣ []
  | restTt : ∀ env ty x a a' as c hb ci cc tyNext cr cout,
    env; c ⊢ʰᵃˢ (x : ty) a : hb ⊣ ci →
    NotFf hb →
    c ∪ᶜᵃᵖ ci ⇝ cc →
    env; cc ⊢ᵍᵉᵗ (x : ty) a : tyNext →
    env; cc ⊢ᵉˣᵗ (.getAttr x a : tyNext) a' as : .tt ⊣ cr →
    ci ∪ᶜᵃᵖ cr ⇝ cout →
    env; c ⊢ᵉˣᵗ (x : ty) a (a' :: as) : hb ⊣ cout
  | restAnyBool : ∀ env ty x a a' as c hb ci cc tyNext cr cout,
    env; c ⊢ʰᵃˢ (x : ty) a : hb ⊣ ci →
    NotFf hb →
    c ∪ᶜᵃᵖ ci ⇝ cc →
    env; cc ⊢ᵍᵉᵗ (x : ty) a : tyNext →
    env; cc ⊢ᵉˣᵗ (.getAttr x a : tyNext) a' as : .anyBool ⊣ cr →
    ci ∪ᶜᵃᵖ cr ⇝ cout →
    env; c ⊢ᵉˣᵗ (x : ty) a (a' :: as) : .anyBool ⊣ cout

@[app_unexpander ExtHasAttrChain]
meta def unexpandExtHasAttrChain : Lean.PrettyPrinter.Unexpander
  | `($_ $env $ty $x $a $as $c $b $ci) => `($env; $c ⊢ᵉˣᵗ ($x : $ty) $a $as : $b ⊣ $ci)
  | _ => throw ()

/-! ## Syntactic conditions on expressions -/

/-! ### Declared entities (`checkEntities`) -/

section

set_option hygiene false in
local notation:50 x:70 " ∈ᵈᵉᶜ[" ets ", " acts "]" => EntitiesDeclared ets acts x
set_option hygiene false in
local notation:50 xs:70 " ∈ᵈᵉᶜ*[" ets ", " acts "]" => EntitiesDeclaredList ets acts xs
set_option hygiene false in
local notation:50 axs:70 " ∈ᶠˡᵈ[" ets ", " acts "]" => EntitiesDeclaredRecord ets acts axs

mutual
/-- `checkEntities` succeeds: every entity literal is valid and every `is` type declared. -/
inductive EntitiesDeclared : EntitySchema → ActionSchema → Expr → Prop where
  | litBool : ∀ ets acts b, .lit (.bool b) ∈ᵈᵉᶜ[ets, acts]
  | litInt : ∀ ets acts i, .lit (.int i) ∈ᵈᵉᶜ[ets, acts]
  | litString : ∀ ets acts s, .lit (.string s) ∈ᵈᵉᶜ[ets, acts]
  | litEntity : ∀ ets acts ety eid, ⟨ety, eid⟩ ∈ᵘⁱᵈ[ets, acts] →
      .lit (.entityUID ⟨ety, eid⟩) ∈ᵈᵉᶜ[ets, acts]
  | var : ∀ ets acts v, .var v ∈ᵈᵉᶜ[ets, acts]
  | ite : ∀ ets acts a b c, a ∈ᵈᵉᶜ[ets, acts] → b ∈ᵈᵉᶜ[ets, acts] →
      c ∈ᵈᵉᶜ[ets, acts] → .ite a b c ∈ᵈᵉᶜ[ets, acts]
  | and : ∀ ets acts a b, a ∈ᵈᵉᶜ[ets, acts] → b ∈ᵈᵉᶜ[ets, acts] →
      .and a b ∈ᵈᵉᶜ[ets, acts]
  | or : ∀ ets acts a b, a ∈ᵈᵉᶜ[ets, acts] → b ∈ᵈᵉᶜ[ets, acts] →
      .or a b ∈ᵈᵉᶜ[ets, acts]
  | is : ∀ ets acts ety a, ety ∈ᵗʸᵖ[ets, acts] → a ∈ᵈᵉᶜ[ets, acts] →
      .unaryApp (.is ety) a ∈ᵈᵉᶜ[ets, acts]
  | not : ∀ ets acts a, a ∈ᵈᵉᶜ[ets, acts] → .unaryApp .not a ∈ᵈᵉᶜ[ets, acts]
  | neg : ∀ ets acts a, a ∈ᵈᵉᶜ[ets, acts] → .unaryApp .neg a ∈ᵈᵉᶜ[ets, acts]
  | isEmpty : ∀ ets acts a, a ∈ᵈᵉᶜ[ets, acts] →
      .unaryApp .isEmpty a ∈ᵈᵉᶜ[ets, acts]
  | like : ∀ ets acts p a, a ∈ᵈᵉᶜ[ets, acts] →
      .unaryApp (.like p) a ∈ᵈᵉᶜ[ets, acts]
  | binaryApp : ∀ ets acts op a b, a ∈ᵈᵉᶜ[ets, acts] → b ∈ᵈᵉᶜ[ets, acts] →
      .binaryApp op a b ∈ᵈᵉᶜ[ets, acts]
  | getAttr : ∀ ets acts a k, a ∈ᵈᵉᶜ[ets, acts] → .getAttr a k ∈ᵈᵉᶜ[ets, acts]
  | hasAttr : ∀ ets acts a k, a ∈ᵈᵉᶜ[ets, acts] → .hasAttr a k ∈ᵈᵉᶜ[ets, acts]
  | extHasAttr : ∀ ets acts a k ks, a ∈ᵈᵉᶜ[ets, acts] →
      .extHasAttr a k ks ∈ᵈᵉᶜ[ets, acts]
  | set : ∀ ets acts xs, xs ∈ᵈᵉᶜ*[ets, acts] → .set xs ∈ᵈᵉᶜ[ets, acts]
  | record : ∀ ets acts axs, axs ∈ᶠˡᵈ[ets, acts] →
      .record axs ∈ᵈᵉᶜ[ets, acts]
  | call : ∀ ets acts f xs, xs ∈ᵈᵉᶜ*[ets, acts] →
      .call f xs ∈ᵈᵉᶜ[ets, acts]

/-- `EntitiesDeclared` for each expression of a list. -/
inductive EntitiesDeclaredList : EntitySchema → ActionSchema → List Expr → Prop where
  | nil : ∀ ets acts, [] ∈ᵈᵉᶜ*[ets, acts]
  | cons : ∀ ets acts x xs, x ∈ᵈᵉᶜ[ets, acts] → xs ∈ᵈᵉᶜ*[ets, acts] →
      (x :: xs) ∈ᵈᵉᶜ*[ets, acts]

/-- `EntitiesDeclared` for each field of a record literal. -/
inductive EntitiesDeclaredRecord : EntitySchema → ActionSchema → List (Attr × Expr) → Prop where
  | nil : ∀ ets acts, [] ∈ᶠˡᵈ[ets, acts]
  | cons : ∀ ets acts a x axs, x ∈ᵈᵉᶜ[ets, acts] → axs ∈ᶠˡᵈ[ets, acts] →
      ((a, x) :: axs) ∈ᶠˡᵈ[ets, acts]
end

end

/-- `x ∈ᵈᵉᶜ[ets, acts]` is `EntitiesDeclared ets acts x`. `checkEntities` succeeds: every entity
    literal is valid and every `is` type declared. -/
notation:50 x:70 " ∈ᵈᵉᶜ[" ets ", " acts "]" => EntitiesDeclared ets acts x

/-- `xs ∈ᵈᵉᶜ*[ets, acts]` is `EntitiesDeclaredList ets acts xs`. `EntitiesDeclared` for each
    expression of a list. -/
notation:50 xs:70 " ∈ᵈᵉᶜ*[" ets ", " acts "]" => EntitiesDeclaredList ets acts xs

/-- `axs ∈ᶠˡᵈ[ets, acts]` is `EntitiesDeclaredRecord ets acts axs`. `EntitiesDeclared` for each
    field of a record literal. -/
notation:50 axs:70 " ∈ᶠˡᵈ[" ets ", " acts "]" => EntitiesDeclaredRecord ets acts axs

/-! ### The image of the parser -/

/-- Cedar's reserved identifiers, and the reserved name component `__cedar`. -/
def reservedIdents : List String :=
  ["true", "false", "if", "then", "else", "in", "is", "like", "has", "__cedar"]

/-- A Cedar identifier, `[_a-zA-Z][_a-zA-Z0-9]*`, not reserved (Rust's `is_normalized_ident`). -/
def isCedarIdent (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') && cs.all (fun c => c.isAlphanum || c == '_') &&
      !(reservedIdents.contains s)

/-- The attributes of an extended `has` as the parser writes them: identifiers, unless there is
    only one. -/
def extHasAttrsParsed (a : Attr) (as : List Attr) : Bool :=
  as.isEmpty || (a :: as).all isCedarIdent

/-- Each name is a Cedar identifier (`isCedarIdent`). -/
inductive Idents : List Attr → Prop where
  | nil : Idents []
  | cons : ∀ a as, isCedarIdent a = true → Idents as → Idents (a :: as)

/-- `extHasAttrsParsed`: the attributes of an extended `has` as the parser writes them,
    identifiers unless there is only one. -/
inductive ExtHasParsed : Attr → List Attr → Prop where
  | single : ∀ a, ExtHasParsed a []
  | path : ∀ a a' as, Idents (a :: a' :: as) → ExtHasParsed a (a' :: as)

/-- The extension functions the parser applies as functions (`decimal("1.0")`); the others are
    methods (`x.lessThan(y)`). -/
inductive FunctionStyle : ExtFun → Prop where
  | decimal : FunctionStyle .decimal
  | ip : FunctionStyle .ip
  | datetime : FunctionStyle .datetime
  | duration : FunctionStyle .duration

/-- The arguments of a call to `f` as the parser writes them: a method has its receiver. -/
inductive CallArgsParsed : ExtFun → List Expr → Prop where
  | function : ∀ f xs, FunctionStyle f → CallArgsParsed f xs
  | method : ∀ f x xs, CallArgsParsed f (x :: xs)

/-- The keys of a record literal are distinct. -/
inductive DistinctKeys : List (Attr × Expr) → Prop where
  | nil : DistinctKeys []
  | cons : ∀ a x axs, a ↦ _ ∉ .mk axs → DistinctKeys axs → DistinctKeys ((a, x) :: axs)

mutual
/-- The expression is one the parser can produce: distinct record keys, identifier
    extended-`has` paths, and method calls with a receiver. -/
inductive ParserImage : Expr → Prop where
  | lit : ∀ p, ParserImage (.lit p)
  | var : ∀ v, ParserImage (.var v)
  | ite : ∀ a b c, ParserImage a → ParserImage b → ParserImage c →
      ParserImage (.ite a b c)
  | and : ∀ a b, ParserImage a → ParserImage b → ParserImage (.and a b)
  | or : ∀ a b, ParserImage a → ParserImage b → ParserImage (.or a b)
  | unaryApp : ∀ op a, ParserImage a → ParserImage (.unaryApp op a)
  | binaryApp : ∀ op a b, ParserImage a → ParserImage b →
      ParserImage (.binaryApp op a b)
  | getAttr : ∀ a k, ParserImage a → ParserImage (.getAttr a k)
  | hasAttr : ∀ a k, ParserImage a → ParserImage (.hasAttr a k)
  | extHasAttr : ∀ a k ks, ExtHasParsed k ks → ParserImage a →
      ParserImage (.extHasAttr a k ks)
  | set : ∀ xs, ParserImageList xs → ParserImage (.set xs)
  | record : ∀ axs, DistinctKeys axs → ParserImageFields axs →
      ParserImage (.record axs)
  | call : ∀ f xs, CallArgsParsed f xs → ParserImageList xs → ParserImage (.call f xs)

/-- Every expression of the list is in the parser's image. -/
inductive ParserImageList : List Expr → Prop where
  | nil : ParserImageList []
  | cons : ∀ x xs, ParserImage x → ParserImageList xs → ParserImageList (x :: xs)

/-- Every field's expression is in the parser's image. -/
inductive ParserImageFields : List (Attr × Expr) → Prop where
  | nil : ParserImageFields []
  | cons : ∀ a x axs, ParserImage x → ParserImageFields axs → ParserImageFields ((a, x) :: axs)
end

theorem parserImageList_iff {xs : List Expr} : ParserImageList xs ↔ ∀ x ∈ xs, ParserImage x := by
  constructor
  · intro h
    induction xs with
    | nil => simp
    | cons x xs ih => cases h with | cons _ _ hx hxs => simp_all
  · intro h
    induction xs with
    | nil => exact .nil
    | cons x xs ih => exact .cons x xs (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem parserImageFields_iff {axs : List (Attr × Expr)} :
    ParserImageFields axs ↔ ∀ x ∈ axs.map Prod.snd, ParserImage x := by
  constructor
  · intro h
    induction axs with
    | nil => simp
    | cons ax axs ih =>
      cases h with
      | cons _ _ _ hx hxs =>
        simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]; exact ⟨hx, ih hxs⟩
  · intro h
    induction axs with
    | nil => exact .nil
    | cons ax axs ih =>
      exact .cons ax.1 ax.2 axs (h ax.2 (by simp)) (ih fun y hy => h y (by simp_all))

/-! ## Strictness flags

`HasType decl syn`: `decl = .declared` requires declared entities (`checkEntities`) and
`syn = .parsed` the parser's image (`ParserImage`), including in the operands `typeOf` skips.
With `.unchecked` and `.any`, `HasType` is `typeOf`. -/

/-- Whether `HasType` also requires the entity types and UIDs an expression mentions to be
    declared, as `checkEntities` does. -/
inductive EntityCheck where
  /-- They must be declared, including in operands `typeOf` skips. -/
  | declared
  /-- No requirement beyond `typeOf`'s. -/
  | unchecked
deriving DecidableEq, Repr

/-- Whether `HasType` also requires the expression to be one the parser can produce. -/
inductive SyntaxCheck where
  /-- It must satisfy `ParserImage`, including in operands `typeOf` skips. -/
  | parsed
  /-- Any expression. -/
  | any
deriving DecidableEq, Repr

/-- The target type `T` of an `is` test. With `.declared` it must be a declared entity type
    (`checkEntities`); with `.unchecked` it is arbitrary (`typeOf` does not check it). -/
inductive IsTargetOf : EntityCheck → TypeEnv → EntityType → Prop where
  | strict : ∀ b env T, T ∈ᵗʸᵖ[env.ets, env.acts] → IsTargetOf b env T
  | lax : ∀ env T, IsTargetOf .unchecked env T

/-- `EntitiesDeclared ets acts x` with `.declared`; nothing with `.unchecked`. -/
inductive DeclIf : EntityCheck → EntitySchema → ActionSchema → Expr → Prop where
  | yes : ∀ b ets acts x, x ∈ᵈᵉᶜ[ets, acts] → DeclIf b ets acts x
  | no : ∀ ets acts x, DeclIf .unchecked ets acts x

/-- The attributes of an extended `has` are `ExtHasParsed` with `.parsed`; arbitrary with
    `.any`. -/
inductive ExtHasIf : SyntaxCheck → Attr → List Attr → Prop where
  | yes : ∀ b a as, ExtHasParsed a as → ExtHasIf b a as
  | no : ∀ a as, ExtHasIf .any a as

/-- The arguments of a call are `CallArgsParsed` with `.parsed`; arbitrary with `.any`. -/
inductive CallArgsIf : SyntaxCheck → ExtFun → List Expr → Prop where
  | yes : ∀ b f xs, CallArgsParsed f xs → CallArgsIf b f xs
  | no : ∀ f xs, CallArgsIf .any f xs

/-- The keys of a record literal are distinct with `.parsed`; arbitrary with `.any`. -/
inductive DistinctKeysIf : SyntaxCheck → List (Attr × Expr) → Prop where
  | yes : ∀ b axs, DistinctKeys axs → DistinctKeysIf b axs
  | no : ∀ axs, DistinctKeysIf .any axs

section

variable (decl : EntityCheck) (syn : SyntaxCheck)

set_option hygiene false in
local notation:50 env:51 " ⊢ᵈᵉᵃᵈ " x:51 => DeadOperand env x

mutual
/-- An operand that `typeOf` skips (short-circuited, or the untaken branch of an `if`), so it
    need not be well typed. It must still meet the syntactic conditions the flags select:
    `EntitiesDeclared` with `.declared` and `ParserImage` with `.parsed` (`deadOperand_iff`).
    Each rule combines the rules of the two for its form, and states their conditions through
    the flag guards `DeclIf`, `IsTargetOf`, `ExtHasIf`, `DistinctKeysIf` and `CallArgsIf`. -/
inductive DeadOperand : TypeEnv → Expr → Prop where
  | lit : ∀ env p, DeclIf decl env.ets env.acts (.lit p) → env ⊢ᵈᵉᵃᵈ .lit p
  | var : ∀ env v, env ⊢ᵈᵉᵃᵈ .var v
  | ite : ∀ env a b c, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ b → env ⊢ᵈᵉᵃᵈ c → env ⊢ᵈᵉᵃᵈ .ite a b c
  | and : ∀ env a b, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ b → env ⊢ᵈᵉᵃᵈ .and a b
  | or : ∀ env a b, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ b → env ⊢ᵈᵉᵃᵈ .or a b
  | is : ∀ env ety a, IsTargetOf decl env ety → env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .unaryApp (.is ety) a
  | not : ∀ env a, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .unaryApp .not a
  | neg : ∀ env a, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .unaryApp .neg a
  | isEmpty : ∀ env a, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .unaryApp .isEmpty a
  | like : ∀ env p a, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .unaryApp (.like p) a
  | binaryApp : ∀ env op a b, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ b → env ⊢ᵈᵉᵃᵈ .binaryApp op a b
  | getAttr : ∀ env a k, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .getAttr a k
  | hasAttr : ∀ env a k, env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .hasAttr a k
  | extHasAttr : ∀ env a k ks, ExtHasIf syn k ks → env ⊢ᵈᵉᵃᵈ a → env ⊢ᵈᵉᵃᵈ .extHasAttr a k ks
  | set : ∀ env xs, DeadOperandList env xs → env ⊢ᵈᵉᵃᵈ .set xs
  | record : ∀ env axs, DistinctKeysIf syn axs → DeadOperandFields env axs → env ⊢ᵈᵉᵃᵈ .record axs
  | call : ∀ env f xs, CallArgsIf syn f xs → DeadOperandList env xs → env ⊢ᵈᵉᵃᵈ .call f xs

/-- `DeadOperand` for each expression of a list. -/
inductive DeadOperandList : TypeEnv → List Expr → Prop where
  | nil : ∀ env, DeadOperandList env []
  | cons : ∀ env x xs, env ⊢ᵈᵉᵃᵈ x → DeadOperandList env xs → DeadOperandList env (x :: xs)

/-- `DeadOperand` for each field of a record literal. -/
inductive DeadOperandFields : TypeEnv → List (Attr × Expr) → Prop where
  | nil : ∀ env, DeadOperandFields env []
  | cons : ∀ env a x axs, env ⊢ᵈᵉᵃᵈ x → DeadOperandFields env axs →
      DeadOperandFields env ((a, x) :: axs)
end

end

/-! ## The typing relation -/

section

variable (decl : EntityCheck) (syn : SyntaxCheck)

/-- `env; c ⊢ x : ty ⊣ cout` is `HasType decl syn x c env ty cout`. `env; c ⊢ x : ty ⊣ cout`: under
    `c`, `x` has type `ty` and produces `cout`. At the section's flags. `atomic` makes the parser
    back out of a `;` that is not followed by `c ⊢`, so `;` still separates tactics. -/
local syntax:50 term:51 atomic("; " term:51 " ⊢ ") term " : " term " ⊣ " term:51 : term
set_option hygiene false in
local macro_rules | `($env; $c ⊢ $x : $ty ⊣ $cout) => `(HasType $x $c $env $ty $cout)

/-- `env; c ⊢* xs : tys` is `HasTypeList decl syn xs c env tys`. Typing a list of expressions. -/
local syntax:50 term:51 atomic("; " term:51 " ⊢* ") term " : " term:51 : term
set_option hygiene false in
local macro_rules | `($env; $c ⊢* $xs : $tys) => `(HasTypeList $xs $c $env $tys)

/-- `env; c ⊢ᶜᵃˡˡ xfn xs : ty` is `HasTypeExtCall decl syn xfn xs c env ty`. `typeOfCall`: the type
    of an extension function call. Constructors take a string literal that parses (`ValidDecimal`,
    ...); for the other functions each argument type is stated as a `HasType` premise. -/
local syntax:50 term:51 atomic("; " term:51 " ⊢ᶜᵃˡˡ ") term:max ppSpace term:max " : " term:51 :
  term
set_option hygiene false in
local macro_rules | `($env; $c ⊢ᶜᵃˡˡ $f $xs : $ty) => `(HasTypeExtCall $f $xs $c $env $ty)

/-- `env; c ⊢ᶠˡᵈ axs : atys` is `HasTypeFields decl syn axs c env atys`. Typing the attributes of a
    record literal in source order, duplicate keys included, as `typeOf` does (`mapM₂`): each
    attribute `a` with type `ty` contributes `(a, .required ty)`. -/
local syntax:50 term:51 atomic("; " term:51 " ⊢ᶠˡᵈ ") term " : " term:51 : term
set_option hygiene false in
local macro_rules | `($env; $c ⊢ᶠˡᵈ $axs : $atys) => `(HasTypeFields $axs $c $env $atys)

/-- `env; c ⊢ᵒʳᵈ[lb] axs : atys` is `HasTypeRecord decl syn lb axs c env atys`. Typing a record's
    attributes in strictly increasing key order. All keys are above `lb`. -/
local syntax:50 term:51 atomic("; " term:51 " ⊢ᵒʳᵈ[") term "] " term " : " term:51 : term
set_option hygiene false in
local macro_rules | `($env; $c ⊢ᵒʳᵈ[$lb] $axs : $atys) => `(HasTypeRecord $lb $axs $c $env $atys)

/-- `env; c ⊢ʳᵉᶜᵈ[b] axs : rty` is `RecordTypeOf decl syn b axs c env rty`. `RecordTypeOf`: the
    record literal `axs` has type `rty`, typed in key order (`sorted`) or in source order (`lax`,
    only with `.any`). -/
local syntax:50 term:51 atomic("; " term:51 " ⊢ʳᵉᶜᵈ[") term "] " term " : " term:51 : term
set_option hygiene false in
local macro_rules | `($env; $c ⊢ʳᵉᶜᵈ[$b] $axs : $rty) => `(RecordTypeOf $b $axs $c $env $rty)

set_option hygiene false in
/-- `env ⊢ᵈᵉᵃᵈ x` is `DeadOperand decl syn env x`, at the section's flags: `x` is an operand
    `typeOf` skips, meeting the syntactic conditions the flags select. -/
local notation:50 env:51 " ⊢ᵈᵉᵃᵈ " x:51 => DeadOperand decl syn env x

mutual

/-- `env; c ⊢ x : ty ⊣ cout`: under `c`, `x` has type `ty` and produces `cout`. -/
inductive HasType : Expr → Capabilities → TypeEnv → CedarType → Capabilities → Prop where
  /- ### Literals -/
  | litBoolTrue :
    ∀ c ets acts reqty,
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.bool true) : .bool .tt ⊣ []
  | litBoolFalse :
    ∀ c ets acts reqty,
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.bool false) : .bool .ff ⊣ []
  | litInt :
    ∀ i c ets acts reqty,
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.int i) : .int ⊣ []
  | litString :
    ∀ s c ets acts reqty,
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.string s) : .string ⊣ []
  | litEntity :
    ∀ ety eid c ets acts reqty,
    ⟨ety, eid⟩ ∈ᵘⁱᵈ[ets, acts] →
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.entityUID ⟨ety, eid⟩) : .entity ety ⊣ []

  /- ### Variables -/
  | varPrincipal :
    ∀ c ets acts princ action resource ctx,
    ⟨ets, acts, ⟨princ, action, resource, ctx⟩⟩; c ⊢ .var .principal : .entity princ ⊣ []
  | varAction :
    ∀ c ets acts princ actionTy actionEid resource ctx,
    ⟨ets, acts, ⟨princ, ⟨actionTy, actionEid⟩, resource, ctx⟩⟩; c ⊢ .var .action
      : .entity actionTy ⊣ []
  | varResource :
    ∀ c ets acts princ action resource ctx,
    ⟨ets, acts, ⟨princ, action, resource, ctx⟩⟩; c ⊢ .var .resource : .entity resource ⊣ []
  | varContext :
    ∀ c ets acts princ action resource ctx,
    ⟨ets, acts, ⟨princ, action, resource, ctx⟩⟩; c ⊢ .var .context : .record ctx ⊣ []

  /- ### Unary: not -/
  | unaryAppNotTt :
    ∀ {oc₁} x₁ c env,
    env; c ⊢ x₁ : .bool .tt ⊣ oc₁ →
    env; c ⊢ .unaryApp .not x₁ : .bool .ff ⊣ []
  | unaryAppNotFf :
    ∀ {oc₁} x₁ c env,
    env; c ⊢ x₁ : .bool .ff ⊣ oc₁ →
    env; c ⊢ .unaryApp .not x₁ : .bool .tt ⊣ []
  | unaryAppNotAny :
    ∀ {oc₁} x₁ c env,
    env; c ⊢ x₁ : .bool .anyBool ⊣ oc₁ →
    env; c ⊢ .unaryApp .not x₁ : .bool .anyBool ⊣ []

  /- ### Unary: neg -/
  | unaryAppNeg :
    ∀ {oc₁} x₁ c env,
    env; c ⊢ x₁ : .int ⊣ oc₁ →
    env; c ⊢ .unaryApp .neg x₁ : .int ⊣ []

  /- ### Unary: isEmpty -/
  | unaryAppIsEmpty :
    ∀ {oc₁} x₁ c env elemTy,
    env; c ⊢ x₁ : .set elemTy ⊣ oc₁ →
    env; c ⊢ .unaryApp .isEmpty x₁ : .bool .anyBool ⊣ []

  /- ### Unary: like -/
  | unaryAppLike :
    ∀ {oc₁} pat x₁ c env,
    env; c ⊢ x₁ : .string ⊣ oc₁ →
    env; c ⊢ .unaryApp (.like pat) x₁ : .bool .anyBool ⊣ []

  /- ### Unary: is (true) -/
  | unaryAppIsTrue :
    ∀ {oc₁} ety x₁ c env,
    IsTargetOf decl env ety →
    env; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    env; c ⊢ .unaryApp (.is ety) x₁ : .bool .tt ⊣ []

  /- ### Unary: is (false) -/
  -- `typeOf` does not require the tested type `ety₁` to be declared, but `validate` runs
  -- `checkEntities` first, which rejects `x is ety₁` for an undeclared `ety₁` (`IsTargetOf`).
  | unaryAppIsFalse :
    ∀ {oc₁} ety₁ ety₂ x₁ c env,
    ety₂ ∈ᵗʸᵖ[env.ets, env.acts] →
    IsTargetOf decl env ety₁ →
    ety₁ ≠ ety₂ →
    env; c ⊢ x₁ : .entity ety₂ ⊣ oc₁ →
    env; c ⊢ .unaryApp (.is ety₁) x₁ : .bool .ff ⊣ []

  /- ### Binary: eq on literals -/
  | binaryAppEqLitSame :
    ∀ {oc₁} p c env ty,
    env; c ⊢ .lit p : ty ⊣ oc₁ →
    env; c ⊢ .binaryApp .eq (.lit p) (.lit p) : .bool .tt ⊣ []
  | binaryAppEqLitDiff :
    ∀ {oc₁ oc₂} p₁ p₂ c env ty₁ ty₂,
    p₁ ≠ᵖʳⁱᵐ p₂ →
    env; c ⊢ .lit p₁ : ty₁ ⊣ oc₁ →
    env; c ⊢ .lit p₂ : ty₂ ⊣ oc₂ →
    env; c ⊢ .binaryApp .eq (.lit p₁) (.lit p₂) : .bool .ff ⊣ []

  /- ### Binary: eq non-literal (lub exists) -/
  | binaryAppEqNonLitLub :
    ∀ {oc₁ oc₂} x₁ x₂ c env t₁ t₂ lubTy,
    t₁ ⊔ t₂ ⇝ lubTy →
    env; c ⊢ x₁ : t₁ ⊣ oc₁ →
    env; c ⊢ x₂ : t₂ ⊣ oc₂ →
    ¬ BothLit x₁ x₂ →
    env; c ⊢ .binaryApp .eq x₁ x₂ : .bool .anyBool ⊣ []

  /- ### Binary: eq entity-entity different -/
  | binaryAppEqEntityDiff :
    ∀ {oc₁ oc₂} x₁ x₂ c env ety₁ ety₂,
    ety₁ ∈ᵗʸᵖ[env.ets, env.acts] →
    ety₂ ∈ᵗʸᵖ[env.ets, env.acts] →
    ety₁ ≠ ety₂ →
    env; c ⊢ x₁ : .entity ety₁ ⊣ oc₁ →
    env; c ⊢ x₂ : .entity ety₂ ⊣ oc₂ →
    ¬ BothLit x₁ x₂ →
    env; c ⊢ .binaryApp .eq x₁ x₂ : .bool .ff ⊣ []

  /- ### Binary: arithmetic -/
  | binaryAppLessInt :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .int ⊣ oc₁ →
    env; c ⊢ x₂ : .int ⊣ oc₂ →
    env; c ⊢ .binaryApp .less x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppLessDatetime :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .ext .datetime ⊣ oc₁ →
    env; c ⊢ x₂ : .ext .datetime ⊣ oc₂ →
    env; c ⊢ .binaryApp .less x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppLessDuration :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .ext .duration ⊣ oc₁ →
    env; c ⊢ x₂ : .ext .duration ⊣ oc₂ →
    env; c ⊢ .binaryApp .less x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppLessEqInt :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .int ⊣ oc₁ →
    env; c ⊢ x₂ : .int ⊣ oc₂ →
    env; c ⊢ .binaryApp .lessEq x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppLessEqDatetime :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .ext .datetime ⊣ oc₁ →
    env; c ⊢ x₂ : .ext .datetime ⊣ oc₂ →
    env; c ⊢ .binaryApp .lessEq x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppLessEqDuration :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .ext .duration ⊣ oc₁ →
    env; c ⊢ x₂ : .ext .duration ⊣ oc₂ →
    env; c ⊢ .binaryApp .lessEq x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppAdd :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .int ⊣ oc₁ →
    env; c ⊢ x₂ : .int ⊣ oc₂ →
    env; c ⊢ .binaryApp .add x₁ x₂ : .int ⊣ []
  | binaryAppSub :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .int ⊣ oc₁ →
    env; c ⊢ x₂ : .int ⊣ oc₂ →
    env; c ⊢ .binaryApp .sub x₁ x₂ : .int ⊣ []
  | binaryAppMul :
    ∀ {oc₁ oc₂} x₁ x₂ c env,
    env; c ⊢ x₁ : .int ⊣ oc₁ →
    env; c ⊢ x₂ : .int ⊣ oc₂ →
    env; c ⊢ .binaryApp .mul x₁ x₂ : .int ⊣ []

  /- ### Binary: set operations -/
  | binaryAppContains :
    ∀ {oc₁ oc₂} x₁ x₂ c env t₂ elemTy,
    t₂ ⊔? elemTy →
    env; c ⊢ x₁ : .set elemTy ⊣ oc₁ →
    env; c ⊢ x₂ : t₂ ⊣ oc₂ →
    env; c ⊢ .binaryApp .contains x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppContainsAll :
    ∀ {oc₁ oc₂} x₁ x₂ c env elemTy₁ elemTy₂,
    elemTy₁ ⊔? elemTy₂ →
    env; c ⊢ x₁ : .set elemTy₁ ⊣ oc₁ →
    env; c ⊢ x₂ : .set elemTy₂ ⊣ oc₂ →
    env; c ⊢ .binaryApp .containsAll x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppContainsAny :
    ∀ {oc₁ oc₂} x₁ x₂ c env elemTy₁ elemTy₂,
    elemTy₁ ⊔? elemTy₂ →
    env; c ⊢ x₁ : .set elemTy₁ ⊣ oc₁ →
    env; c ⊢ x₂ : .set elemTy₂ ⊣ oc₂ →
    env; c ⊢ .binaryApp .containsAny x₁ x₂ : .bool .anyBool ⊣ []

  /- ### Binary: mem (generic — excludes action-literal cases) -/
  -- The `ValidEntityType` premises are implied by the operand typings; see `ValidEntityType`.
  | binaryAppMemEntityEntity :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety₁ ety₂,
    ety₁ ∈ᵗʸᵖ[ets, acts] →
    ety₁ ≼[ets, acts] ety₂ →
    ¬ IsActionLitMem x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety₁ ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .entity ety₂ ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppMemEntitySame :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety,
    ety ∈ᵗʸᵖ[ets, acts] →
    ¬ IsActionLitMem x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .entity ety ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppMemEntitySet :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety₁ ety₂,
    ety₁ ∈ᵗʸᵖ[ets, acts] →
    ety₁ ≼[ets, acts] ety₂ →
    ¬ IsActionLitMemSet x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety₁ ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .set (.entity ety₂) ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .anyBool ⊣ []
  | binaryAppMemEntitySetSame :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety,
    ety ∈ᵗʸᵖ[ets, acts] →
    ¬ IsActionLitMemSet x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .set (.entity ety) ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .anyBool ⊣ []

  /- ### Binary: mem — false (not descendent, excludes action-literal cases) -/
  | binaryAppMemEntityEntityFf :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety₁ ety₂,
    ety₁ ∈ᵗʸᵖ[ets, acts] →
    ety₂ ∈ᵗʸᵖ[ets, acts] →
    ety₁ ⋠[ets, acts] ety₂ →
    ¬ IsActionLitMem x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety₁ ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .entity ety₂ ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .ff ⊣ []
  | binaryAppMemEntitySetFf :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety₁ ety₂,
    ety₁ ∈ᵗʸᵖ[ets, acts] →
    ety₂ ∈ᵗʸᵖ[ets, acts] →
    ety₁ ⋠[ets, acts] ety₂ →
    ¬ IsActionLitMemSet x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety₁ ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .set (.entity ety₂) ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .ff ⊣ []

  /- ### Binary: mem — false (action-typed operand, non-literal) -/
  -- For an operand type `ety₁` absent from `ets` (an action type), `typeOfInₑ`/`typeOfInₛ`
  -- fall back to `maybeDescendentOf`: `x₁ in x₂` is `.ff` unless some action of type `ety₁`
  -- has an ancestor of type `ety₂`. `NotDescendentOf` walks `ets` entries only, so these are
  -- separate rules.
  | binaryAppMemActionEntityFf :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety₁ ety₂,
    ety₁ ↦ _ ∉ ets →
    ety₁ ≠ ety₂ →
    ¬ ety₁ ≼?[acts] ety₂ →
    ¬ IsActionLitMem x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety₁ ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .entity ety₂ ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .ff ⊣ []
  | binaryAppMemActionSetFf :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety₁ ety₂,
    ety₁ ↦ _ ∉ ets →
    ety₁ ≠ ety₂ →
    ¬ ety₁ ≼?[acts] ety₂ →
    ¬ IsActionLitMemSet x₁ x₂ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety₁ ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .set (.entity ety₂) ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem x₁ x₂ : .bool .ff ⊣ []

  /- ### Binary: mem — true (known action literal hierarchy) -/
  | binaryAppMemActionLitTt :
    ∀ {oc₁ oc₂} uid₁ uid₂ c ets acts reqty,
    uid₁ ≼[acts] uid₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.entityUID uid₁) : .entity uid₁.ty ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.entityUID uid₂) : .entity uid₂.ty ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem (.lit (.entityUID uid₁)) (.lit (.entityUID uid₂))
      : .bool .tt ⊣ []
  | binaryAppMemActionLitFf :
    ∀ {oc₁ oc₂} uid₁ uid₂ c ets acts reqty,
    uid₁ ⋠[acts] uid₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.entityUID uid₁) : .entity uid₁.ty ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.entityUID uid₂) : .entity uid₂.ty ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem (.lit (.entityUID uid₁)) (.lit (.entityUID uid₂))
      : .bool .ff ⊣ []

  /- ### Binary: mem — action literal in set of entity literals (tt if any descendent) -/
  | binaryAppMemActionLitSetTt :
    ∀ {oc₁ oc₂} uid₁ xs c ets acts reqty ety₂,
    IsActionLitMemSet (.lit (.entityUID uid₁)) (.set xs) acts →
    uid₁ ≼*[acts] xs →
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.entityUID uid₁) : .entity uid₁.ty ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ .set xs : .set (.entity ety₂) ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem (.lit (.entityUID uid₁)) (.set xs) : .bool .tt ⊣ []
  /- ### Binary: mem — action literal in set of entity literals (ff if no descendent) -/
  | binaryAppMemActionLitSetFf :
    ∀ {oc₁ oc₂} uid₁ xs c ets acts reqty ety₂,
    IsActionLitMemSet (.lit (.entityUID uid₁)) (.set xs) acts →
    ¬ uid₁ ≼*[acts] xs →
    ⟨ets, acts, reqty⟩; c ⊢ .lit (.entityUID uid₁) : .entity uid₁.ty ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ .set xs : .set (.entity ety₂) ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .mem (.lit (.entityUID uid₁)) (.set xs) : .bool .ff ⊣ []

  /- ### hasAttr — record (attribute found) -/
  | hasAttrRecord :
    ∀ {oc₁} x₁ a c env rty ty caps,
    env; c ⊢ x₁ : .record rty ⊣ oc₁ →
    c ⊢ʰᵃˢ[true] (x₁ : rty) a : ty ⊣ caps →
    env; c ⊢ .hasAttr x₁ a : ty ⊣ caps

  /- ### hasAttr — record (attribute not found) -/
  | hasAttrRecordNotFound :
    ∀ {oc₁} x₁ a c env rty,
    env; c ⊢ x₁ : .record (.mk rty) ⊣ oc₁ →
    a ↦ _ ∉ .mk rty →
    env; c ⊢ .hasAttr x₁ a : .bool .ff ⊣ []

  /- ### hasAttr — entity (attribute found) -/
  | hasAttrEntity :
    ∀ {oc₁} x₁ a c ets acts reqty ety ty caps rty,
    ety ↦ᵃᵗᵗ rty ∈ ets →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    c ⊢ʰᵃˢ[false] (x₁ : rty) a : ty ⊣ caps →
    ⟨ets, acts, reqty⟩; c ⊢ .hasAttr x₁ a : ty ⊣ caps

  /- ### hasAttr — entity (attribute not found) -/
  | hasAttrEntityNotFound :
    ∀ {oc₁} x₁ a c ets acts reqty ety rty,
    ety ↦ᵃᵗᵗ rty ∈ ets →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    a ↦ _ ∉ rty →
    ⟨ets, acts, reqty⟩; c ⊢ .hasAttr x₁ a : .bool .ff ⊣ []

  /- ### hasAttr — enum entity (no attributes) -/
  -- `EntitySchema.attrs?` gives the empty record for an enumerated entity type, so `hasAttr`
  -- on an enum-typed operand is `.bool .ff`.
  | hasAttrEnum :
    ∀ {oc₁} x₁ a c ets acts reqty ety eids,
    ety ↦ᵉⁿᵘᵐ eids ∈ ets →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ .hasAttr x₁ a : .bool .ff ⊣ []

  /- ### hasAttr — action-typed entity (no attributes) -/
  -- An action type is absent from `ets`, so `typeOfHasAttr` takes its `actionType?` branch:
  -- `hasAttr` on an action-typed operand is `.bool .ff` (action attributes not allowed).
  | hasAttrActionFf :
    ∀ {oc₁} x₁ a c ets acts reqty ety eid entry,
    ety ↦ _ ∉ ets →
    ⟨ety, eid⟩ ↦ᵘⁱᵈ entry ∈ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ .hasAttr x₁ a : .bool .ff ⊣ []

  /- ### Extended has: `x₁ has a.as` -/
  | extHasAttr :
    ∀ x₁ a as c env ty₁ oc b cout,
    env; c ⊢ x₁ : ty₁ ⊣ oc →
    env; c ⊢ᵉˣᵗ (x₁ : ty₁) a as : b ⊣ cout →
    ExtHasIf syn a as →
    env; c ⊢ .extHasAttr x₁ a as : .bool b ⊣ cout

  /- ### getAttr — record -/
  | getAttrRecord :
    ∀ {oc₁} x₁ a c env rty ty,
    env; c ⊢ x₁ : .record rty ⊣ oc₁ →
    c ⊢ᵍᵉᵗ (x₁ : rty) a : ty →
    env; c ⊢ .getAttr x₁ a : ty ⊣ []

  /- ### getAttr — entity -/
  | getAttrEntity :
    ∀ {oc₁} x₁ a c ets acts reqty ety ty rty,
    ety ↦ᵃᵗᵗ rty ∈ ets →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    c ⊢ᵍᵉᵗ (x₁ : rty) a : ty →
    ⟨ets, acts, reqty⟩; c ⊢ .getAttr x₁ a : ty ⊣ []

  /- ### hasTag — entity has tags, not in capabilities -/
  -- `typeOfHasTag` gives `.tt` when the capability `(x₁, .tag x₂)` is available (`hasTagTt`).
  | hasTagAnyBool :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety ty,
    ety ↦ᵗᵃᵍˢ ty ∈ ets →
    ¬ c ⊩ x₁ ∋ᵗᵃᵍ x₂ →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .string ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .hasTag x₁ x₂ : .bool .anyBool ⊣ [(x₁, .tag x₂)]

  /- ### hasTag — entity has tags, already in capabilities -/
  -- `CapTagMem` determines `x₁` and `x₂`; `id` marks them as known in the typing premises.
  | hasTagTt :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety ty,
    c ⊩ x₁ ∋ᵗᵃᵍ x₂ →
    ety ↦ᵗᵃᵍˢ ty ∈ ets →
    ⟨ets, acts, reqty⟩; c ⊢ id x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ id x₂ : .string ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .hasTag x₁ x₂ : .bool .tt ⊣ []

  /- ### hasTag — entity has no tags -/
  | hasTagFf :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety,
    ety ↦ᵗᵃᵍˢ _ ∉ ets →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .string ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .hasTag x₁ x₂ : .bool .ff ⊣ []

  /- ### hasTag — action-typed entity (no tags) -/
  -- An action type is absent from `ets`, so `typeOfHasTag` takes its `actionType?` branch:
  -- `hasTag` on an action-typed operand is `.bool .ff` (action tags not allowed).
  | hasTagActionFf :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety eid entry,
    ety ↦ _ ∉ ets →
    ⟨ety, eid⟩ ↦ᵘⁱᵈ entry ∈ acts →
    ⟨ets, acts, reqty⟩; c ⊢ x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ x₂ : .string ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .hasTag x₁ x₂ : .bool .ff ⊣ []

  /- ### getTag — entity with tags, capability present -/
  -- `CapTagMem` determines `x₁` and `x₂`; `id` marks them as known in the typing premises.
  | getTag :
    ∀ {oc₁ oc₂} x₁ x₂ c ets acts reqty ety ty,
    c ⊩ x₁ ∋ᵗᵃᵍ x₂ →
    ety ↦ᵗᵃᵍˢ ty ∈ ets →
    ⟨ets, acts, reqty⟩; c ⊢ id x₁ : .entity ety ⊣ oc₁ →
    ⟨ets, acts, reqty⟩; c ⊢ id x₂ : .string ⊣ oc₂ →
    ⟨ets, acts, reqty⟩; c ⊢ .binaryApp .getTag x₁ x₂ : ty ⊣ []

  /- ### ite — condition true (`typeOf` skips the untaken branch `x₃`) -/
  | iteTt :
    ∀ x₁ x₂ x₃ c env c₁ c_c₁ t₂ c₂ cout,
    env; c ⊢ x₁ : .bool .tt ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : t₂ ⊣ c₂ →
    c₁ ∪ᶜᵃᵖ c₂ ⇝ cout →
    env ⊢ᵈᵉᵃᵈ x₃ →
    env; c ⊢ .ite x₁ x₂ x₃ : t₂ ⊣ cout

  /- ### ite — condition false (`typeOf` skips the untaken branch `x₂`) -/
  | iteFf :
    ∀ x₁ x₂ x₃ c env c₁ t₃ c₃,
    env; c ⊢ x₁ : .bool .ff ⊣ c₁ →
    env; c ⊢ x₃ : t₃ ⊣ c₃ →
    env ⊢ᵈᵉᵃᵈ x₂ →
    env; c ⊢ .ite x₁ x₂ x₃ : t₃ ⊣ c₃

  /- ### ite — condition anyBool -/
  | iteAnyBool :
    ∀ x₁ x₂ x₃ c env c₁ c_c₁ t₂ c₂ t₃ c₃ lubTy c₁₂,
    env; c ⊢ x₁ : .bool .anyBool ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : t₂ ⊣ c₂ →
    env; c ⊢ x₃ : t₃ ⊣ c₃ →
    t₂ ⊔ t₃ ⇝ lubTy →
    c₁ ∪ᶜᵃᵖ c₂ ⇝ c₁₂ →
    env; c ⊢ .ite x₁ x₂ x₃ : lubTy ⊣ (capIntersect c₁₂ c₃)

  /- ### and — short-circuit (`typeOf` skips `x₂`) -/
  | andShort :
    ∀ x₁ x₂ c env c₁,
    env; c ⊢ x₁ : .bool .ff ⊣ c₁ →
    env ⊢ᵈᵉᵃᵈ x₂ →
    env; c ⊢ .and x₁ x₂ : .bool .ff ⊣ []

  /- ### and — tt then ff -/
  | andTtFf :
    ∀ x₁ x₂ c env c₁ c_c₁ c₂,
    env; c ⊢ x₁ : .bool .tt ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : .bool .ff ⊣ c₂ →
    env; c ⊢ .and x₁ x₂ : .bool .ff ⊣ []

  /- ### and — tt then tt -/
  | andTtTt :
    ∀ x₁ x₂ c env c₁ c_c₁ c₂ cout,
    env; c ⊢ x₁ : .bool .tt ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : .bool .tt ⊣ c₂ →
    c₁ ∪ᶜᵃᵖ c₂ ⇝ cout →
    env; c ⊢ .and x₁ x₂ : .bool .tt ⊣ cout

  /- ### and — tt then anyBool -/
  | andTtAny :
    ∀ x₁ x₂ c env c₁ c_c₁ c₂ cout,
    env; c ⊢ x₁ : .bool .tt ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : .bool .anyBool ⊣ c₂ →
    c₁ ∪ᶜᵃᵖ c₂ ⇝ cout →
    env; c ⊢ .and x₁ x₂ : .bool .anyBool ⊣ cout

  /- ### and — anyBool then ff -/
  | andAnyFf :
    ∀ x₁ x₂ c env c₁ c_c₁ c₂,
    env; c ⊢ x₁ : .bool .anyBool ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : .bool .ff ⊣ c₂ →
    env; c ⊢ .and x₁ x₂ : .bool .ff ⊣ []

  /- ### and — anyBool then tt -/
  | andAnyTt :
    ∀ x₁ x₂ c env c₁ c_c₁ c₂ cout,
    env; c ⊢ x₁ : .bool .anyBool ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : .bool .tt ⊣ c₂ →
    c₁ ∪ᶜᵃᵖ c₂ ⇝ cout →
    env; c ⊢ .and x₁ x₂ : .bool .anyBool ⊣ cout

  /- ### and — anyBool then anyBool -/
  | andAnyAny :
    ∀ x₁ x₂ c env c₁ c_c₁ c₂ cout,
    env; c ⊢ x₁ : .bool .anyBool ⊣ c₁ →
    c ∪ᶜᵃᵖ c₁ ⇝ c_c₁ →
    env; c_c₁ ⊢ x₂ : .bool .anyBool ⊣ c₂ →
    c₁ ∪ᶜᵃᵖ c₂ ⇝ cout →
    env; c ⊢ .and x₁ x₂ : .bool .anyBool ⊣ cout

  /- ### or — short-circuit (`typeOf` skips `x₂`) -/
  | orShort :
    ∀ x₁ x₂ c env c₁,
    env; c ⊢ x₁ : .bool .tt ⊣ c₁ →
    env ⊢ᵈᵉᵃᵈ x₂ →
    env; c ⊢ .or x₁ x₂ : .bool .tt ⊣ []

  /- ### or — ff then b₂ -/
  | orFfThen :
    ∀ x₁ x₂ c env c₁ b₂ c₂,
    env; c ⊢ x₁ : .bool .ff ⊣ c₁ →
    env; c ⊢ x₂ : .bool b₂ ⊣ c₂ →
    env; c ⊢ .or x₁ x₂ : .bool b₂ ⊣ c₂

  /- ### or — anyBool then tt -/
  | orAnyTt :
    ∀ x₁ x₂ c env c₁ c₂,
    env; c ⊢ x₁ : .bool .anyBool ⊣ c₁ →
    env; c ⊢ x₂ : .bool .tt ⊣ c₂ →
    env; c ⊢ .or x₁ x₂ : .bool .tt ⊣ []

  /- ### or — anyBool then ff -/
  | orAnyFf :
    ∀ x₁ x₂ c env c₁ c₂,
    env; c ⊢ x₁ : .bool .anyBool ⊣ c₁ →
    env; c ⊢ x₂ : .bool .ff ⊣ c₂ →
    env; c ⊢ .or x₁ x₂ : .bool .anyBool ⊣ c₁

  /- ### or — anyBool then anyBool -/
  | orAnyAny :
    ∀ x₁ x₂ c env c₁ c₂,
    env; c ⊢ x₁ : .bool .anyBool ⊣ c₁ →
    env; c ⊢ x₂ : .bool .anyBool ⊣ c₂ →
    env; c ⊢ .or x₁ x₂ : .bool .anyBool ⊣ (capIntersect c₁ c₂)

  /- ### Set literal -/
  | set :
    ∀ {oc₁} x xs c env ty tyList lubTy,
    env; c ⊢ x : ty ⊣ oc₁ →
    env; c ⊢* xs : tyList →
    ty ⊔* tyList ⇝ lubTy →
    env; c ⊢ .set (x :: xs) : .set lubTy ⊣ []

  /- ### Record literal -/
  -- `RecordTypeOf` is indexed by `syn`: distinct keys are required exactly when `syn` is set.
  | record :
    ∀ axs c env rty,
    env; c ⊢ʳᵉᶜᵈ[syn] axs : rty →
    env; c ⊢ .record axs : .record rty ⊣ []

  /- ### Extension function call -/
  | callExt : ∀ xfn args c env ty,
    env; c ⊢ᶜᵃˡˡ xfn args : ty →
    env; c ⊢ .call xfn args : ty ⊣ []

/-- Typing a list of expressions. -/
inductive HasTypeList : List Expr → Capabilities → TypeEnv → List CedarType → Prop where
  | nil :
    ∀ c env,
    env; c ⊢* [] : []
  | cons :
    ∀ {oc₁} x xs c env ty tys,
    env; c ⊢ x : ty ⊣ oc₁ →
    env; c ⊢* xs : tys →
    env; c ⊢* (x :: xs) : (ty :: tys)

/-- Typing a record's attributes in strictly increasing key order. -/
inductive HasTypeRecord : Option Attr → List (Attr × Expr) → Capabilities → TypeEnv →
  List (Attr × QualifiedType) → Prop where
  | nil :
    ∀ lb c env,
    env; c ⊢ᵒʳᵈ[lb] [] : []
  | cons :
    ∀ {oc₁} lb a x axs c env ty atyList,
    lb <ᵏᵉʸ a →
    env; c ⊢ x : ty ⊣ oc₁ →
    env; c ⊢ᵒʳᵈ[some a] axs : atyList →
    env; c ⊢ᵒʳᵈ[lb] ((a, x) :: axs) : ((a, .required ty) :: atyList)

/-- `typeOfCall`: the type of an extension function call. Constructors take a string literal
    that parses (`ValidDecimal`, ...); for the other functions each argument type is stated
    as a `HasType` premise. -/
inductive HasTypeExtCall : ExtFun → List Expr → Capabilities → TypeEnv → CedarType → Prop where
  /- Construction: fn applied to a string literal. -/
  | decimal  : ∀ s c env, ValidDecimal s  → env; c ⊢ᶜᵃˡˡ .decimal [.lit (.string s)] : .ext .decimal
  | ip       : ∀ s c env, ValidIP s       → env; c ⊢ᶜᵃˡˡ .ip [.lit (.string s)] : .ext .ipAddr
  | datetime : ∀ s c env, ValidDatetime s →
      env; c ⊢ᶜᵃˡˡ .datetime [.lit (.string s)] : .ext .datetime
  | duration : ∀ s c env, ValidDuration s →
      env; c ⊢ᶜᵃˡˡ .duration [.lit (.string s)] : .ext .duration
  /- Methods: argument types stated directly as `HasType` premises. -/
  | lessThan : ∀ {oc₁ oc₂} a b c env,
    env; c ⊢ a : .ext .decimal ⊣ oc₁ → env; c ⊢ b : .ext .decimal ⊣ oc₂ →
    env; c ⊢ᶜᵃˡˡ .lessThan [a, b] : .bool .anyBool
  | lessThanOrEqual : ∀ {oc₁ oc₂} a b c env,
    env; c ⊢ a : .ext .decimal ⊣ oc₁ → env; c ⊢ b : .ext .decimal ⊣ oc₂ →
    env; c ⊢ᶜᵃˡˡ .lessThanOrEqual [a, b] : .bool .anyBool
  | greaterThan : ∀ {oc₁ oc₂} a b c env,
    env; c ⊢ a : .ext .decimal ⊣ oc₁ → env; c ⊢ b : .ext .decimal ⊣ oc₂ →
    env; c ⊢ᶜᵃˡˡ .greaterThan [a, b] : .bool .anyBool
  | greaterThanOrEqual : ∀ {oc₁ oc₂} a b c env,
    env; c ⊢ a : .ext .decimal ⊣ oc₁ → env; c ⊢ b : .ext .decimal ⊣ oc₂ →
    env; c ⊢ᶜᵃˡˡ .greaterThanOrEqual [a, b] : .bool .anyBool
  | isIpv4 : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .ipAddr ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .isIpv4 [a] : .bool .anyBool
  | isIpv6 : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .ipAddr ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .isIpv6 [a] : .bool .anyBool
  | isLoopback : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .ipAddr ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .isLoopback [a] : .bool .anyBool
  | isMulticast : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .ipAddr ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .isMulticast [a] : .bool .anyBool
  /- `isInRange` takes an address and one or more ranges. The range types are chosen
     first (`IpAddrTypes`) and the ranges typed against them. -/
  | isInRange : ∀ {oc₁} a xs c env tys,
    env; c ⊢ a : .ext .ipAddr ⊣ oc₁ → IpAddrTypes tys → env; c ⊢* xs : tys →
    env; c ⊢ᶜᵃˡˡ .isInRange (a :: xs) : .bool .anyBool
  | offset : ∀ {oc₁ oc₂} a b c env,
    env; c ⊢ a : .ext .datetime ⊣ oc₁ → env; c ⊢ b : .ext .duration ⊣ oc₂ →
    env; c ⊢ᶜᵃˡˡ .offset [a, b] : .ext .datetime
  | durationSince : ∀ {oc₁ oc₂} a b c env,
    env; c ⊢ a : .ext .datetime ⊣ oc₁ → env; c ⊢ b : .ext .datetime ⊣ oc₂ →
    env; c ⊢ᶜᵃˡˡ .durationSince [a, b] : .ext .duration
  | toDate : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .datetime ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .toDate [a] : .ext .datetime
  | toTime : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .datetime ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .toTime [a] : .ext .duration
  | toMilliseconds : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .duration ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .toMilliseconds [a] : .int
  | toSeconds : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .duration ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .toSeconds [a] : .int
  | toMinutes : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .duration ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .toMinutes [a] : .int
  | toHours : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .duration ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .toHours [a] : .int
  | toDays : ∀ {oc₁} a c env,
    env; c ⊢ a : .ext .duration ⊣ oc₁ →
    env; c ⊢ᶜᵃˡˡ .toDays [a] : .int

/-- `RecordTypeOf`: the record literal `axs` has type `rty`, typed in key order (`sorted`) or in
    source order (`lax`, only with `.any`). -/
inductive RecordTypeOf : SyntaxCheck → List (Attr × Expr) → Capabilities → TypeEnv →
    RecordType → Prop where
  | sorted :
    ∀ b axs axs' c env atyList,
    axs ⇝ˢᵒʳᵗ axs' →
    env; c ⊢ᵒʳᵈ[none] axs' : atyList →
    env; c ⊢ʳᵉᶜᵈ[b] axs : .mk atyList
  | lax :
    ∀ axs c env atys,
    env; c ⊢ᶠˡᵈ axs : atys →
    env; c ⊢ʳᵉᶜᵈ[.any] axs : Map.make atys

/-- Typing the attributes of a record literal in source order, duplicate keys included, as
    `typeOf` does (`mapM₂`): each attribute `a` with type `ty` contributes `(a, .required ty)`. -/
inductive HasTypeFields : List (Attr × Expr) → Capabilities → TypeEnv →
    List (Attr × QualifiedType) → Prop where
  | nil :
    ∀ c env,
    env; c ⊢ᶠˡᵈ [] : []
  | cons :
    ∀ {oc₁} a x axs c env ty atys,
    env; c ⊢ x : ty ⊣ oc₁ →
    env; c ⊢ᶠˡᵈ axs : atys →
    env; c ⊢ᶠˡᵈ ((a, x) :: axs) : ((a, .required ty) :: atys)

end

end

/-- `env; c ⊢ˡ x : ty ⊣ cout` is `HasType .unchecked .any x c env ty cout`.
    `env; c ⊢ x : ty ⊣ cout`: under `c`, `x` has type `ty` and produces `cout`. Lax typing, the
    relation `typeOf` implements. As inside the definition, `atomic` keeps `;` usable as a tactic
    separator. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ˡ ") term " : " term " ⊣ " term:51 : term
/-- `env; c ⊢ˢ x : ty ⊣ cout` is `HasType .declared .parsed x c env ty cout`.
    `env; c ⊢ x : ty ⊣ cout`: under `c`, `x` has type `ty` and produces `cout`. Strict typing,
    adding `checkEntities` and the parser's checks. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ˢ ") term " : " term " ⊣ " term:51 : term
/-- `env; c ⊢[decl, syn] x : ty ⊣ cout` is `HasType decl syn x c env ty cout`.
    `env; c ⊢ x : ty ⊣ cout`: under `c`, `x` has type `ty` and produces `cout`. -/
syntax:50 term:51 atomic("; " term:51 " ⊢[") term ", " term "] " term " : " term " ⊣ " term:51 :
term

macro_rules
  | `($env; $c ⊢ˡ $x : $ty ⊣ $cout) =>
    `(HasType EntityCheck.unchecked SyntaxCheck.any $x $c $env $ty $cout)
  | `($env; $c ⊢ˢ $x : $ty ⊣ $cout) =>
    `(HasType EntityCheck.declared SyntaxCheck.parsed $x $c $env $ty $cout)
  | `($env; $c ⊢[$decl, $syn] $x : $ty ⊣ $cout) => `(HasType $decl $syn $x $c $env $ty $cout)

/-- `env; c ⊢ˡ* xs : tys` is `HasTypeList .unchecked .any xs c env tys`. Typing a list of
    expressions. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ˡ* ") term " : " term:51 : term
/-- `env; c ⊢ˢ* xs : tys` is `HasTypeList .declared .parsed xs c env tys`. Typing a list of
    expressions. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ˢ* ") term " : " term:51 : term
/-- `env; c ⊢*[decl, syn] xs : tys` is `HasTypeList decl syn xs c env tys`. Typing a list of
    expressions. -/
syntax:50 term:51 atomic("; " term:51 " ⊢*[") term ", " term "] " term " : " term:51 :
  term

macro_rules
  | `($env; $c ⊢ˡ* $xs : $tys) =>
    `(HasTypeList EntityCheck.unchecked SyntaxCheck.any $xs $c $env $tys)
  | `($env; $c ⊢ˢ* $xs : $tys) =>
    `(HasTypeList EntityCheck.declared SyntaxCheck.parsed $xs $c $env $tys)
  | `($env; $c ⊢*[$decl, $syn] $xs : $tys) => `(HasTypeList $decl $syn $xs $c $env $tys)

/-- `env ⊢ᵈᵉᵃᵈ[decl, syn] x` is `DeadOperand decl syn env x`: `x` is an operand `typeOf` skips,
    meeting the syntactic conditions the flags select. -/
notation:50 env:51 " ⊢ᵈᵉᵃᵈ[" decl ", " syn "] " x:51 => DeadOperand decl syn env x

/-- `env; c ⊢ᶜᵃˡˡ[decl, syn] xfn xs : ty` is `HasTypeExtCall decl syn xfn xs c env ty`.
    `typeOfCall`: the type of an extension function call. Constructors take a string literal that
    parses (`ValidDecimal`, ...); for the other functions each argument type is stated as a
    `HasType` premise. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ᶜᵃˡˡ[") term ", " term "] " term:max ppSpace term:max " : "
  term:51 : term
/-- `env; c ⊢ᶠˡᵈ[decl, syn] axs : atys` is `HasTypeFields decl syn axs c env atys`. Typing the
    attributes of a record literal in source order, duplicate keys included, as `typeOf` does (
    `mapM₂`): each attribute `a` with type `ty` contributes `(a, .required ty)`. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ᶠˡᵈ[") term ", " term "] " term " : " term:51 : term
/-- `env; c ⊢ᵒʳᵈ[decl, syn, lb] axs : atys` is `HasTypeRecord decl syn lb axs c env atys`. Typing a
    record's attributes in strictly increasing key order. All keys are above `lb`. -/
syntax:50 term:51 atomic("; " term:51 " ⊢ᵒʳᵈ[") term ", " term ", " term "] " term " : "
  term:51 : term
/-- `env; c ⊢ʳᵉᶜᵈ[decl, syn, b] axs : rty` is `RecordTypeOf decl syn b axs c env rty`.
    `RecordTypeOf`: the record literal `axs` has type `rty`, typed in key order (`sorted`) or in
    source order (`lax`, only with `.any`). -/
syntax:50 term:51 atomic("; " term:51 " ⊢ʳᵉᶜᵈ[") term ", " term ", " term "] " term " : "
  term:51 : term

macro_rules
  | `($env; $c ⊢ᶜᵃˡˡ[$decl, $syn] $f $xs : $ty) => `(HasTypeExtCall $decl $syn $f $xs $c $env $ty)
  | `($env; $c ⊢ᶠˡᵈ[$decl, $syn] $axs : $atys) => `(HasTypeFields $decl $syn $axs $c $env $atys)
  | `($env; $c ⊢ᵒʳᵈ[$decl, $syn, $lb] $axs : $atys) =>
    `(HasTypeRecord $decl $syn $lb $axs $c $env $atys)
  | `($env; $c ⊢ʳᵉᶜᵈ[$decl, $syn, $b] $axs : $rty) =>
    `(RecordTypeOf $decl $syn $b $axs $c $env $rty)

/-- The last component of a constructor name, to recognise the lax and strict flags whether or
    not the delaborator qualifies them. -/
meta def flagName : Lean.Syntax → String
  | .ident _ _ (.str _ s) _ => s
  | _ => ""

/-- A flag constructor written as `.unchecked`, `.any`, ... rather than in full. -/
meta def shortFlag (t : Lean.TSyntax `term) : Lean.PrettyPrinter.UnexpandM (Lean.TSyntax `term) :=
  match flagName t with
  | n@"unchecked" | n@"declared" | n@"any" | n@"parsed" =>
    pure ⟨Lean.mkNode ``Lean.Parser.Term.dotIdent #[Lean.mkAtom ".", Lean.mkIdent (.mkSimple n)]⟩
  | _ => pure t

@[app_unexpander HasTypeExtCall] meta def unexpandHasTypeExtCall : Lean.PrettyPrinter.Unexpander
  | `($_ $decl $syn $f $xs $c $env $ty) => do
    `($env; $c ⊢ᶜᵃˡˡ[$(← shortFlag decl), $(← shortFlag syn)] $f $xs : $ty)
  | _ => throw ()

@[app_unexpander HasTypeFields] meta def unexpandHasTypeFields : Lean.PrettyPrinter.Unexpander
  | `($_ $decl $syn $axs $c $env $atys) => do
    `($env; $c ⊢ᶠˡᵈ[$(← shortFlag decl), $(← shortFlag syn)] $axs : $atys)
  | _ => throw ()

@[app_unexpander HasTypeRecord] meta def unexpandHasTypeRecord : Lean.PrettyPrinter.Unexpander
  | `($_ $decl $syn $lb $axs $c $env $atys) => do
    `($env; $c ⊢ᵒʳᵈ[$(← shortFlag decl), $(← shortFlag syn), $lb] $axs : $atys)
  | _ => throw ()

@[app_unexpander RecordTypeOf] meta def unexpandRecordTypeOf : Lean.PrettyPrinter.Unexpander
  | `($_ $decl $syn $b $axs $c $env $rty) => do
    `($env; $c ⊢ʳᵉᶜᵈ[$(← shortFlag decl), $(← shortFlag syn), $(← shortFlag b)] $axs : $rty)
  | _ => throw ()

@[app_unexpander HasType] meta def unexpandHasType : Lean.PrettyPrinter.Unexpander
  | `($_ $decl $syn $x $c $env $ty $cout) =>
    match flagName decl, flagName syn with
    | "unchecked", "any" => `($env; $c ⊢ˡ $x : $ty ⊣ $cout)
    | "declared", "parsed" => `($env; $c ⊢ˢ $x : $ty ⊣ $cout)
    | _, _ => do `($env; $c ⊢[$(← shortFlag decl), $(← shortFlag syn)] $x : $ty ⊣ $cout)
  | _ => throw ()

@[app_unexpander HasTypeList] meta def unexpandHasTypeList : Lean.PrettyPrinter.Unexpander
  | `($_ $decl $syn $xs $c $env $tys) =>
    match flagName decl, flagName syn with
    | "unchecked", "any" => `($env; $c ⊢ˡ* $xs : $tys)
    | "declared", "parsed" => `($env; $c ⊢ˢ* $xs : $tys)
    | _, _ => do `($env; $c ⊢*[$(← shortFlag decl), $(← shortFlag syn)] $xs : $tys)
  | _ => throw ()

end Cedar.Validation.Relational
