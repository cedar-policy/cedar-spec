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

public import Cedar.Thm.Validation.Relational.CapsCongr
public import Cedar.Thm.Validation.Relational.Flags
import Batteries.Data.List.Lemmas
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Entities
import all Cedar.Spec.Value
import all Cedar.Validation.Subtyping
import all Cedar.Validation.Typechecker
import all Cedar.Validation.TypedExpr
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # Completeness of the relational typing spec

Every successful run of `typeOf` is witnessed by `⊢ˡ` (`typeOf_complete`), giving
`hasType_iff_typeOf_ok` with `hasType_sound`. -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-- `obtain_bind pat := h` destructs `h : (do let v ← res; f v) = .ok r` into `res = .ok v` and
    `f v = .ok r`, replacing `h`. -/
local macro "obtain_bind " pat:Lean.Parser.Tactic.rcasesPatMed " := " h:ident : tactic =>
  `(tactic| (replace $h:ident := do_eq_ok.mp $h; obtain $pat:rcasesPatMed := $h))

/-! ## Reverse bridges: from functional lookups to relational witnesses -/

/-- List membership gives `MapContains`. -/
theorem mem_mapContains {α β : Type} {k : α} {v : β} {l : List (α × β)} (h : (k, v) ∈ l) :
    MapContains k v (Map.mk l) :=
  mem_toList_mapContains h

/-- `Map.find? = some` gives `MapContains` (reverse of `mapContains_find?_nodup`). -/
theorem find?_mapContains {α β : Type} [LT α] [DecidableLT α] [DecidableEq α]
    {m : Map α β} {k : α} {v : β} (h : m.find? k = some v) : MapContains k v m := by
  obtain ⟨l⟩ := m
  exact mem_mapContains (Map.find?_mem_toList h)

/-- `MapContains` on an `EntityUID` key gives `MapContainsPairKey` (some entry, possibly a
    duplicate-key head). -/
theorem mapContainsPairKey_of_mapContains {v : Type} {ety : EntityType} {eid : String}
    {entry : v} {acts : Map EntityUID v} (h : MapContains ⟨ety, eid⟩ entry acts) :
    ∃ e, MapContainsPairKey ety eid e acts := by
  induction h with
  | here => exact ⟨entry, MapContainsPairKey.here⟩
  | there k' _ _ _ ih =>
    obtain ⟨e, he⟩ := ih
    obtain ⟨a', b'⟩ := k'
    by_cases ha : ety = a'
    · by_cases hb : eid = b'
      · subst ha; subst hb; exact ⟨_, MapContainsPairKey.here⟩
      · subst ha; exact ⟨e, MapContainsPairKey.nextB hb he⟩
    · exact ⟨e, MapContainsPairKey.nextA ha he⟩

/-- Reverse of `mapContainsPairKey_actionType?`: an `actionType?` type has *some* action UID. -/
theorem actionType?_mapContainsPairKey {ety : EntityType} {acts : ActionSchema}
    (h : ActionSchema.actionType? acts ety = true) :
    ∃ eid entry, MapContainsPairKey ety eid entry acts := by
  simp only [ActionSchema.actionType?, Set.any, Map.keys, Map.toList, List.any_eq_true,
    beq_iff_eq] at h
  obtain ⟨u, hmem, hty⟩ := h
  obtain ⟨⟨u', entry⟩, hpair_mem, hpair_fst⟩ := List.mem_map.mp hmem
  subst hpair_fst
  obtain ⟨ety', eid'⟩ := u'
  subst hty
  obtain ⟨e, hpk⟩ := mapContainsPairKey_of_mapContains (mem_toList_mapContains hpair_mem)
  exact ⟨eid', e, hpk⟩

/-- `EntitySchema.isValidEntityUID` gives `ValidEntityUID` (standard/enum witnesses). -/
theorem validEntityUID_of_isValid {ets : EntitySchema} {acts : ActionSchema} {uid : EntityUID}
    (h : ets.isValidEntityUID uid = true) :
    ValidEntityUID uid.ty uid.eid ets acts := by
  simp only [EntitySchema.isValidEntityUID] at h
  split at h
  · next entry hfind =>
    have hmc := find?_mapContains hfind
    cases entry with
    | standard s => exact ValidEntityUID.standard _ _ _ _ _ hmc
    | enum eids =>
      simp only [EntitySchemaEntry.isValidEntityEID] at h
      exact ValidEntityUID.enum _ _ _ _ _ hmc ((setContains_iff_contains).mpr h)
  · simp at h

/-- The entity-literal validity test of `typeOfLit` and `checkEntities` gives `ValidEntityUID`. -/
theorem validEntityUID_of_checkEntities {ets : EntitySchema} {acts : ActionSchema}
    {uid : EntityUID} (h : (ets.isValidEntityUID uid || acts.contains uid) = true) :
    ValidEntityUID uid.ty uid.eid ets acts := by
  rcases Bool.or_eq_true_iff.mp h with hv | hc
  · exact validEntityUID_of_isValid hv
  · simp only [ActionSchema.contains, Option.isSome_iff_exists] at hc
    obtain ⟨entry, hfind⟩ := hc
    obtain ⟨e, hpk⟩ := mapContainsPairKey_of_mapContains (find?_mapContains hfind)
    exact ValidEntityUID.action uid.ty uid.eid ets acts e hpk

/-- `≠` on `BoolType` gives `BoolTypeNeq` (reverse of `boolTypeNeq_ne`). -/
theorem boolTypeNeq_of_ne {b₁ b₂ : BoolType} (h : b₁ ≠ b₂) : BoolTypeNeq b₁ b₂ := by
  cases b₁ <;> cases b₂ <;> first | exact absurd rfl h | constructor

/-- `lub? = some` gives `Lub` (reverse of `lub_sound`), with the `LubQualified`/`LubRecord`
    reverses proved simultaneously by functional induction on `lub?`. -/
theorem lub?_lub (ty₁ ty₂ : CedarType) : ∀ {t}, lub? ty₁ ty₂ = some t → Lub ty₁ ty₂ t := by
  induction ty₁, ty₂ using lub?.induct
    (motive_1 := fun q₁ q₂ => ∀ {q}, lubQualifiedType q₁ q₂ = some q → LubQualified q₁ q₂ q)
    (motive_3 := fun r₁ r₂ => ∀ {r}, lubRecordType r₁ r₂ = some r → LubRecord r₁ r₂ r) with
  | case1 b₁ b₂ =>
    intro t h; simp only [lub?, Option.some.injEq] at h; subst h
    by_cases hb : b₁ = b₂
    · subst hb; simp only [lubBool, ↓reduceIte]; exact Lub.boolSame _
    · simp only [lubBool, hb, ↓reduceIte]; exact Lub.boolDiff _ _ (boolTypeNeq_of_ne hb)
  | case2 s₁ s₂ ih =>
    intro t h; simp only [lub?] at h
    obtain ⟨s, hs, rfl⟩ := do_some.mp h
    exact Lub.set _ _ _ (ih hs)
  | case3 r₁ r₂ ih =>
    intro t h; simp only [lub?] at h
    obtain ⟨r, hr, rfl⟩ := do_some.mp h
    exact Lub.record _ _ _ (ih hr)
  | case4 ty₂ hb hs hr =>
    intro t h
    rw [Cedar.Thm.lub_refl] at h; simp only [Option.some.injEq] at h; subst h
    cases ty₂ with
    | int => exact Lub.int
    | string => exact Lub.string
    | entity ety => exact Lub.entity ety
    | ext xty => exact Lub.ext xty
    | bool b => exact (hb b b rfl rfl).elim
    | set s => exact (hs s s rfl rfl).elim
    | record m => obtain ⟨kvs⟩ := m; exact (hr kvs kvs rfl rfl).elim
  | case5 a ty₂ hne _ _ _ => intro t h; simp only [lub?] at h; split at h <;> simp_all
  | case6 h => simp only [lubRecordType, Option.some.injEq] at h; subst h; exact LubRecord.nil
  | case7 k₁ v₁ r₁ k₂ v₂ r₂ hbne h => simp [lubRecordType, hbne] at h
  | case8 k₁ v₁ r₁ k₂ v₂ r₂ hbne ihq ihr h =>
    obtain rfl : k₁ = k₂ := by simpa using hbne
    simp only [lubRecordType, ite_eq_right hbne, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨ty, hty, tys, htys, rfl⟩ := h
    exact LubRecord.cons _ _ _ _ _ _ _ (ihq hty) (ihr htys)
  | case9 t ty₂ _ _ h => simp [lubRecordType] at h
  | case10 ty₁ ty₂ ih h =>
    simp only [lubQualifiedType] at h
    obtain ⟨ty, hty, rfl⟩ := do_some.mp h
    exact LubQualified.optional _ _ _ (ih hty)
  | case11 ty₁ ty₂ ih h =>
    simp only [lubQualifiedType] at h
    obtain ⟨ty, hty, rfl⟩ := do_some.mp h
    exact LubQualified.required _ _ _ (ih hty)
  | case12 t q₂ _ _ h => simp [lubQualifiedType] at h

/-! ## Entity-type declaredness invariant -/

/-- A valid entity UID's type is a declared entity type. -/
theorem validEntityUID_validType {ety eid ets acts} (h : ValidEntityUID ety eid ets acts) :
    ValidEntityType ety ets acts := by
  cases h with
  | standard => exact ValidEntityType.inSchema _ _ _ _ (by assumption)
  | enum => exact ValidEntityType.inSchema _ _ _ _ (by assumption)
  | action => exact ValidEntityType.isAction _ _ _ _ _ (by assumption)

/-! ### `lub?` preserves `TypeValid` -/

theorem lub?_typeValid {env : TypeEnv} (ty₁ ty₂ : CedarType) :
    ∀ {t}, lub? ty₁ ty₂ = some t → TypeValid env ty₁ → TypeValid env ty₂ → TypeValid env t := by
  induction ty₁, ty₂ using lub?.induct
    (motive_1 := fun q₁ q₂ => ∀ {q}, lubQualifiedType q₁ q₂ = some q →
      TypeValid env q₁.getType → TypeValid env q₂.getType → TypeValid env q.getType)
    (motive_3 := fun r₁ r₂ => ∀ {r}, lubRecordType r₁ r₂ = some r →
      TypeValid env (.record (Map.mk r₁)) → TypeValid env (.record (Map.mk r₂)) →
        TypeValid env (.record (Map.mk r))) with
  | case1 b₁ b₂ =>
    intro t h _ _; simp only [lub?, Option.some.injEq] at h; subst h; exact TypeValid.bool _
  | case2 s₁ s₂ ih =>
    intro t h hv1 hv2; simp only [lub?] at h
    obtain ⟨s, hs, rfl⟩ := do_some.mp h
    cases hv1 with | set _ hv1 =>
    cases hv2 with | set _ hv2 =>
    exact TypeValid.set _ (ih hs hv1 hv2)
  | case3 r₁ r₂ ih =>
    intro t h hv1 hv2; simp only [lub?] at h
    obtain ⟨r, hr, rfl⟩ := do_some.mp h
    exact ih hr hv1 hv2
  | case4 ty₂ hb hs hr =>
    intro t h _ hv2
    rw [Cedar.Thm.lub_refl] at h; simp only [Option.some.injEq] at h; subst h; exact hv2
  | case5 a ty₂ hne _ _ _ => intro t h _ _; simp only [lub?] at h; split at h <;> simp_all
  | case6 h _ _ =>
    simp only [lubRecordType, Option.some.injEq] at h; subst h; exact TypeValid.record [] .nil
  | case7 k₁ v₁ r₁ k₂ v₂ r₂ hbne h _ _ => simp [lubRecordType, hbne] at h
  | case8 k₁ v₁ r₁ k₂ v₂ r₂ hbne ihq ihr h hvr1 hvr2 =>
    obtain rfl : k₁ = k₂ := by simpa using hbne
    simp only [lubRecordType, ite_eq_right hbne, Option.bind_eq_bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨ty, hty, tys, htys, rfl⟩ := h
    cases hvr1 with | record _ hc1 =>
    cases hvr2 with | record _ hc2 =>
    replace hc1 := typeValidFields_iff.mp hc1; replace hc2 := typeValidFields_iff.mp hc2
    refine TypeValid.record _ (typeValidFields_iff.mpr ?_)
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hpm
    · exact ihq hty (hc1 (k₁, v₁) (by simp)) (hc2 (k₁, v₂) (by simp))
    · have hrec := ihr htys
        (TypeValid.record _ (typeValidFields_iff.mpr fun q hq => hc1 q (by simp [hq])))
        (TypeValid.record _ (typeValidFields_iff.mpr fun q hq => hc2 q (by simp [hq])))
      cases hrec with | record _ hct => exact typeValidFields_iff.mp hct p hpm
  | case9 t ty₂ _ _ h _ _ => simp [lubRecordType] at h
  | case10 ty₁ ty₂ ih h hv1 hv2 =>
    simp only [lubQualifiedType] at h
    obtain ⟨ty, hty, rfl⟩ := do_some.mp h
    exact ih hty hv1 hv2
  | case11 ty₁ ty₂ ih h hv1 hv2 =>
    simp only [lubQualifiedType] at h
    obtain ⟨ty, hty, rfl⟩ := do_some.mp h
    exact ih hty hv1 hv2
  | case12 t q₂ _ _ h _ _ => simp [lubQualifiedType] at h

/-! ### `typeOf`-helper `TypeValid` lemmas (result-type validity) -/

/-- `getAttrInRecord` returns a `TypeValid` type when the receiver record is `TypeValid`. -/
theorem getAttrInRecord_typeValid {env : TypeEnv} {ty rty x a c aty ac}
    (hrec : TypeValid env (.record rty)) (hg : getAttrInRecord ty rty x a c = .ok (aty, ac)) :
    TypeValid env aty := by
  simp only [getAttrInRecord] at hg
  cases hrec with
  | record rts hcomp =>
    replace hcomp := typeValidFields_iff.mp hcomp
    split at hg
    · next hfind =>
      obtain ⟨rfl, _⟩ := ok_inj hg
      simpa [Qualified.getType] using hcomp _ (Map.find?_mem_toList hfind)
    · next hfind =>
      split at hg
      · obtain ⟨rfl, _⟩ := ok_inj hg
        simpa [Qualified.getType] using hcomp _ (Map.find?_mem_toList hfind)
      · nomatch hg
    · nomatch hg

/-- `hasAttrInRecord` always returns a boolean type. -/
theorem hasAttrInRecord_typeValid {env : TypeEnv} {rty x a c k ty c'}
    (h : hasAttrInRecord rty x a c k = .ok (ty, c')) : TypeValid env ty := by
  simp only [hasAttrInRecord] at h
  repeat' split at h
  all_goals obtain ⟨rfl, _⟩ := ok_inj h; exact TypeValid.bool _

/-- `typeOfEq` always returns a boolean type. -/
theorem typeOfEq_typeValid {env : TypeEnv} {ty₁ ty₂ : TypedExpr} {x₁ x₂ tx c'}
    (h : typeOfEq ty₁ ty₂ x₁ x₂ = .ok (tx, c')) : TypeValid env tx.typeOf := by
  simp only [typeOfEq] at h
  repeat' split at h
  all_goals first | (obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.bool _) | nomatch h

/-- `typeOfHasTag` always returns a boolean type. -/
theorem typeOfHasTag_typeValid {env : TypeEnv} {ety x₁ x₂ c ty c'}
    (h : typeOfHasTag ety x₁ x₂ c env = .ok (ty, c')) : TypeValid env ty := by
  simp only [typeOfHasTag] at h
  repeat' split at h
  all_goals first | (obtain ⟨rfl, _⟩ := ok_inj h; exact TypeValid.bool _) | nomatch h

/-- `typeOfGetTag` returns a `TypeValid` tag type (the schema tag type is declared). -/
theorem typeOfGetTag_typeValid {env : TypeEnv} (hwf : EnvAssumptions env) {ety x₁ x₂ c ty c'}
    (h : typeOfGetTag ety x₁ x₂ c env = .ok (ty, c')) : TypeValid env ty := by
  simp only [typeOfGetTag] at h
  split at h
  · nomatch h
  · next htags =>
    split at h
    · obtain ⟨rfl, _⟩ := ok_inj h
      exact hwf.tags_typeValid htags
    · nomatch h
  · nomatch h

/-- An extension constructor returns the (given, `TypeValid`) type. -/
theorem typeOfConstructor_typeValid {α : Type} {env : TypeEnv} {mk : String → Option α} {xs ty t c'}
    (hty : TypeValid env ty) (h : typeOfConstructor mk xs ty = .ok (t, c')) : TypeValid env t := by
  simp only [typeOfConstructor] at h
  split at h
  · split at h
    · obtain ⟨rfl, _⟩ := ok_inj h; exact hty
    · nomatch h
  · nomatch h

/-- Folding `lub?` over `TypeValid` element types yields a `TypeValid` type. -/
theorem foldlM_lub?_typeValid {env : TypeEnv} :
    ∀ (l : List CedarType) (acc res : CedarType), TypeValid env acc →
      (∀ t ∈ l, TypeValid env t) → l.foldlM lub? acc = some res → TypeValid env res := by
  intro l
  induction l with
  | nil =>
    intro acc res hacc _ h
    simp only [List.foldlM_nil, Option.pure_def, Option.some.injEq] at h; exact h ▸ hacc
  | cons hd tl ih =>
    intro acc res hacc hall h
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hlub, h⟩ := h
    exact ih m res (lub?_typeValid acc hd hlub hacc (hall hd (by simp)))
      (fun t ht => hall t (by simp [ht])) h

/-- `justType` success reflects to a `typeOf` success (recovering the discarded caps). -/
theorem justType_ok {x : Expr} {c : Capabilities} {env : TypeEnv} {tx : TypedExpr}
    (h : justType (typeOf x c env) = .ok tx) : ∃ cc, typeOf x c env = .ok (tx, cc) := by
  obtain ⟨⟨_, cc⟩, hx, rfl⟩ := except_map_eq_ok.mp h
  exact ⟨cc, hx⟩

/-- Every element type produced by `mapM`-ing `typeOf` over a list is `TypeValid`. -/
theorem mapM_all_typeValid {env : TypeEnv} {c : Capabilities} :
    ∀ {xs' : List Expr} {ttl : List TypedExpr},
      (∀ x ∈ xs', ∀ {tx cc}, typeOf x c env = .ok (tx, cc) → TypeValid env tx.typeOf) →
      xs'.mapM (fun x => justType (typeOf x c env)) = .ok ttl →
      ∀ t ∈ ttl.map TypedExpr.typeOf, TypeValid env t := by
  intro xs'
  induction xs' with
  | nil =>
    intro ttl _ hm t ht
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm; subst hm; simp at ht
  | cons x₀ xs'' ih =>
    intro ttl hall hm t ht
    simp only [List.mapM_cons] at hm
    obtain_bind ⟨thd, hx0, hm⟩ := hm
    obtain_bind ⟨ttl', hxs, hm⟩ := hm
    simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
    simp only [List.map_cons, List.mem_cons] at ht
    rcases ht with rfl | ht
    · obtain ⟨cc0, hx02⟩ := justType_ok hx0
      exact hall x₀ (by simp) hx02
    · exact ih (fun x hx => hall x (by simp [hx])) hxs t ht

/-- Every value type produced by `mapM₂`-ing `typeOf` over a record's fields is `TypeValid`. -/
theorem mapM₂_all_typeValid {env : TypeEnv} {c : Capabilities} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × TypedExpr)},
      (∀ ax ∈ axs, ∀ {tx cc}, typeOf ax.2 c env = .ok (tx, cc) → TypeValid env tx.typeOf) →
      axs.mapM (fun ax => (typeOf ax.2 c env).map (fun r => (ax.1, r.1))) = .ok atys →
      ∀ p ∈ atys, TypeValid env p.2.typeOf := by
  intro axs
  induction axs with
  | nil =>
    intro atys _ hm p hp
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm; subst hm; simp at hp
  | cons ax₀ axs'' ih =>
    intro atys hall hm p hp
    simp only [List.mapM_cons] at hm
    obtain_bind ⟨ahd, ha0, hm⟩ := hm
    obtain_bind ⟨atys', has, hm⟩ := hm
    simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨⟨thd, cc⟩, hx0, rfl⟩ := do_ok_eq_ok.mp ha0
      exact hall ax₀ (by simp) hx0
    · exact ih (fun ax hax => hall ax (by simp [hax])) has p hp

/-- `ifLubThenBool` always returns a boolean type. -/
private theorem ifLubThenBool_typeValid {env : TypeEnv} {ty₁ ty₂ ty c}
    (h : ifLubThenBool ty₁ ty₂ = .ok (ty, c)) : TypeValid env ty := by
  simp only [ifLubThenBool] at h
  split at h
  · obtain ⟨rfl, _⟩ := ok_inj h; exact TypeValid.bool _
  · nomatch h

/-- **Type validity of `typeOf`.** On an environment satisfying `EnvAssumptions`, every type
    `typeOf` produces has all its entity components declared. The analogue of Cedar's
    `typechecked_has_well_formed_type`, tracking only entity-declaredness (so it needs no map
    sortedness). -/
theorem typeOf_type_valid {env : TypeEnv} (hwf : EnvAssumptions env) :
    ∀ {x : Expr} {c : Capabilities} {tx : TypedExpr} {c' : Capabilities},
      typeOf x c env = .ok (tx, c') → TypeValid env tx.typeOf := by
  intro x c
  induction x, c using typeOf.induct with
  | case1 c p =>
    intro tx c' h
    obtain ⟨ets, acts, reqty⟩ := env
    simp only [typeOf, typeOfLit] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.bool _
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.bool _
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.int
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.string
    · split at h
      · next uid hcond =>
        obtain ⟨rfl, rfl⟩ := ok_inj h
        exact TypeValid.entity _ (validEntityUID_validType (validEntityUID_of_checkEntities hcond))
      · nomatch h
  | case2 c v =>
    intro tx c' h
    obtain ⟨hp, hr, ha, hctx⟩ := hwf.reqty_valid
    simp only [typeOf, typeOfVar] at h
    split at h <;> obtain ⟨rfl, rfl⟩ := ok_inj h
    · exact TypeValid.entity _ hp
    · exact TypeValid.entity _ ha
    · exact TypeValid.entity _ hr
    · exact hctx
  | case3 c x₁ x₂ x₃ ih1 ih2 ih3 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    simp only [typeOfIf] at h
    split at h
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      simp only [TypedExpr.typeOf]; exact ih2 cc1 h2
    · obtain_bind ⟨⟨ty3, cc3⟩, h3, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      simp only [TypedExpr.typeOf]; exact ih3 h3
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      obtain_bind ⟨⟨ty3, cc3⟩, h3, h⟩ := h
      split at h
      · next hlub =>
        obtain ⟨rfl, rfl⟩ := ok_inj h
        simp only [TypedExpr.typeOf]; exact lub?_typeValid _ _ hlub (ih2 cc1 h2) (ih3 h3)
      · nomatch h
    · nomatch h
  | case4 c x₁ x₂ ih1 ih2 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    simp only [typeOfAnd] at h
    split at h
    · next heq => obtain ⟨rfl, rfl⟩ := ok_inj h; rw [heq]; exact TypeValid.bool _
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      split at h <;> first | (obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.bool _) | nomatch h
    · nomatch h
  | case5 c x₁ x₂ ih1 ih2 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    simp only [typeOfOr] at h
    split at h
    · next heq => obtain ⟨rfl, rfl⟩ := ok_inj h; rw [heq]; exact TypeValid.bool _
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      split at h
      · obtain ⟨rfl, rfl⟩ := ok_inj h; simp only [TypedExpr.typeOf]; exact ih2 h2
      · nomatch h
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      split at h <;> first | (obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.bool _) | nomatch h
    · nomatch h
  | case6 c op₁ x₁ ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    simp only [typeOfUnaryApp] at h
    split at h <;> first
      | (obtain ⟨rfl, rfl⟩ := ok_inj h; first | exact TypeValid.bool _ | exact TypeValid.int)
      | nomatch h
  | case7 c op₂ x₁ x₂ ih1 ih2 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
    simp only [typeOfBinaryApp] at h
    split at h <;> first
      | exact typeOfEq_typeValid h
      | (obtain ⟨rfl, rfl⟩ := ok_inj h; first | exact TypeValid.bool _ | exact TypeValid.int)
      | (obtain_bind ⟨⟨_, _⟩, hgt, h⟩ := h
         obtain ⟨rfl, rfl⟩ := ok_inj h
         first
           | exact typeOfGetTag_typeValid hwf hgt
           | exact typeOfHasTag_typeValid hgt
           | exact ifLubThenBool_typeValid hgt)
      | nomatch h
  | case8 c x₁ a ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    simp only [typeOfHasAttr] at h
    repeat' split at h
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := ok_inj h; exact TypeValid.bool _)
      | (obtain_bind ⟨⟨_, _⟩, hh, h⟩ := h
         obtain ⟨rfl, rfl⟩ := ok_inj h
         exact hasAttrInRecord_typeValid hh)
      | nomatch h
  | case9 c x₁ a as ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain_bind ⟨⟨bty, cc2⟩, h2, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    exact TypeValid.bool _
  | case10 c x₁ a ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    simp only [typeOfGetAttr] at h
    split at h
    · next rty heqty =>
      obtain_bind ⟨⟨aty, ac⟩, hg, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      simp only [TypedExpr.typeOf]; exact getAttrInRecord_typeValid (heqty ▸ ih1 h1) hg
    · split at h
      · next rty hattr =>
        obtain_bind ⟨⟨aty, ac⟩, hg, h⟩ := h
        obtain ⟨rfl, rfl⟩ := ok_inj h
        simp only [TypedExpr.typeOf]; exact getAttrInRecord_typeValid (hwf.attrs_typeValid hattr) hg
      · nomatch h
    · nomatch h
  | case11 c xs ih =>
    intro tx c' h
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env))] at h
    obtain_bind ⟨tys, hm, h⟩ := h
    cases xs with
    | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm; subst hm
      nomatch h
    | cons x₀ xs' =>
      simp only [List.mapM_cons] at hm
      obtain_bind ⟨thd, hx0, hm⟩ := hm
      obtain_bind ⟨ttl, hxs', hm⟩ := hm
      simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
      simp only [typeOfSet] at h
      split at h
      · next lubty hfold =>
        obtain ⟨rfl, rfl⟩ := ok_inj h
        obtain ⟨cc0, hx02⟩ := justType_ok hx0
        exact TypeValid.set _ (foldlM_lub?_typeValid _ thd.typeOf lubty (ih x₀ (by simp) hx02)
          (mapM_all_typeValid (fun x hx => ih x (by simp [hx])) hxs') hfold)
      · nomatch h
  | case12 c axs ih =>
    intro tx c' h
    simp only [typeOf,
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c env).map (fun r => (p.1, r.1)))] at h
    obtain_bind ⟨atys, hm, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    have hcomp : ∀ p ∈ atys, TypeValid env p.2.typeOf :=
      mapM₂_all_typeValid (fun ax hax _ _ htyp =>
        ih ax.1 ax.2 (List.sizeOf_snd_lt_sizeOf_list hax) htyp) hm
    refine TypeValid.record _ (typeValidFields_iff.mpr ?_)
    intro q hq
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (Map.mem_make_mem_list hq)
    exact hcomp p hp
  | case13 c xfn xs ih =>
    intro tx c' h
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env))] at h
    obtain_bind ⟨tys, hm, h⟩ := h
    simp only [typeOfCall, typeOfIsInRange] at h
    repeat' split at h
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := ok_inj h
         first | exact TypeValid.bool _ | exact TypeValid.int | exact TypeValid.ext _)
      | (obtain_bind ⟨⟨_, _⟩, hcon, h⟩ := h
         obtain ⟨rfl, rfl⟩ := ok_inj h
         exact typeOfConstructor_typeValid (TypeValid.ext _) hcon)
      | nomatch h

/-- **Entity-type declaredness.** A successful `typeOf` under `EnvAssumptions` only produces
    entity types declared in the schema (standard/enum in `ets`, or an action in `acts`). -/
theorem typeOf_entityType_declared {env : TypeEnv} (hwf : EnvAssumptions env)
    {x : Expr} {c : Capabilities} {tx : TypedExpr} {c' : Capabilities} {ety : EntityType}
    (hty : typeOf x c env = .ok (tx, c')) (hety : tx.typeOf = .entity ety) :
    ValidEntityType ety env.ets env.acts := by
  have hv := typeOf_type_valid hwf hty
  rw [hety] at hv
  cases hv with | entity _ hvet => exact hvet

/-- The set-element analogue of `typeOf_entityType_declared`: a successful `typeOf`
    producing `.set (.entity ety)` has its element type `ety` declared. -/
theorem typeOf_setElem_entityType_declared {env : TypeEnv} (hwf : EnvAssumptions env)
    {x : Expr} {c : Capabilities} {tx : TypedExpr} {c' : Capabilities} {ety : EntityType}
    (hty : typeOf x c env = .ok (tx, c')) (hety : tx.typeOf = .set (.entity ety)) :
    ValidEntityType ety env.ets env.acts := by
  have hv := typeOf_type_valid hwf hty
  rw [hety] at hv
  cases hv with | set _ hv2 => cases hv2 with | entity _ hvet => exact hvet

/-! ## Reverse bridges for the list/set/record/call cases -/

/-- Reverse of `allLub_foldlM`: a successful `foldlM lub?` yields an `AllLub` witness. -/
theorem allLub_of_foldlM {acc : CedarType} {l : List CedarType} {result : CedarType}
    (h : l.foldlM lub? acc = some result) : AllLub acc l result := by
  induction l generalizing acc with
  | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h; exact AllLub.nil acc
  | cons hd tl ih =>
    simp only [List.foldlM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨m, hl, h⟩ := h
    exact AllLub.cons acc hd tl m result (lub?_lub acc hd hl) (ih h)

/-- Reverse of the `set`/`call` element pass: a successful `mapM (justType ∘ typeOf)`,
    with a per-element `HasType` witness, yields a `HasTypeList`. -/
theorem hasTypeList_of_mapM {xs : List Expr} {c : Capabilities} {env : TypeEnv}
    (hty : ∀ x ∈ xs, ∀ {tx : TypedExpr} {cc : Capabilities},
      typeOf x c env = .ok (tx, cc) → ∃ cout, HasType .unchecked .any x c env tx.typeOf cout)
    {tys : List TypedExpr}
    (hm : xs.mapM (fun x => justType (typeOf x c env)) = .ok tys) :
    HasTypeList .unchecked .any xs c env (tys.map TypedExpr.typeOf) := by
  induction xs generalizing tys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm; subst hm
    exact HasTypeList.nil c env
  | cons hd tl ih2 =>
    simp only [List.mapM_cons] at hm
    obtain_bind ⟨thd, hhd, hm⟩ := hm
    obtain_bind ⟨ttl, htl, hm⟩ := hm
    simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
    obtain ⟨cc, hhd2⟩ := justType_ok hhd
    obtain ⟨cout, hHT⟩ := hty hd List.mem_cons_self hhd2
    exact HasTypeList.cons hd tl c env thd.typeOf (ttl.map TypedExpr.typeOf) hHT
      (ih2 (fun x hx => hty x (List.mem_cons_of_mem _ hx)) htl)

/-- Reverse of the `record` element pass: a successful `mapM` over the attributes, with
    per-attribute `HasType` witnesses, yields a `HasTypeFields` in source order. -/
theorem hasTypeFields_of_mapM {axs : List (Attr × Expr)} {c : Capabilities} {env : TypeEnv}
    (hty : ∀ ax ∈ axs, ∀ {tx : TypedExpr} {cc : Capabilities},
      typeOf ax.2 c env = .ok (tx, cc) → ∃ cout, HasType .unchecked .any ax.2 c env tx.typeOf cout)
    {atys : List (Attr × TypedExpr)}
    (hm : axs.mapM (fun ax => (typeOf ax.2 c env).map (fun r => (ax.1, r.1))) = .ok atys) :
    HasTypeFields .unchecked .any axs c env
      (atys.map (fun p => (p.1, Qualified.required p.2.typeOf))) := by
  induction axs generalizing atys with
  | nil =>
    simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm; subst hm
    exact HasTypeFields.nil c env
  | cons hd tl ih2 =>
    obtain ⟨a, x⟩ := hd
    simp only [List.mapM_cons] at hm
    obtain_bind ⟨qhd, hx, hm⟩ := hm
    obtain_bind ⟨qtl, htl, hm⟩ := hm
    simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
    obtain ⟨⟨tx, cc⟩, hx2, rfl⟩ := do_ok_eq_ok.mp hx
    obtain ⟨cout, hHT⟩ := hty (a, x) List.mem_cons_self hx2
    exact HasTypeFields.cons a x tl c env tx.typeOf _ hHT
      (ih2 (fun ax hax => hty ax (List.mem_cons_of_mem _ hax)) htl)

/-- Reverse of `typeOfConstructor`: a successful run pins the argument to a single
    string literal whose parse succeeds, and returns the declared type / empty caps. -/
theorem validX_of_typeOfConstructor {α} {mk : String → Option α} {xs : List Expr}
    {ty rty : CedarType} {c' : Capabilities}
    (h : typeOfConstructor mk xs ty = .ok (rty, c')) :
    ∃ s d, xs = [.lit (.string s)] ∧ mk s = some d ∧ rty = ty ∧ c' = [] := by
  simp only [typeOfConstructor] at h
  split at h
  · next s =>
    split at h
    · next d hmk =>
      obtain ⟨rfl, rfl⟩ := ok_inj h
      exact ⟨s, d, rfl, hmk, rfl, rfl⟩
    · nomatch h
  · nomatch h

theorem ipAddrTypes_of_all : ∀ {t : CedarType} {ts : List CedarType},
    (t :: ts).all (· == .ext .ipAddr) = true → IpAddrTypes (t :: ts)
  | t, [], h => by
    simp only [List.all_cons, List.all_nil, Bool.and_true, beq_iff_eq] at h; subst h; exact .one
  | t, t' :: ts, h => by
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, h'⟩ := h
    refine .cons _ (ipAddrTypes_of_all ?_)
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq]; exact h'

/-- Reverse of the `call` typing: a successful `typeOfCall`, with the argument
    expressions typed by a `HasTypeList`, yields a `HasTypeExtCall` witness (and the
    call produces empty capabilities). -/
theorem hasTypeExtCall_of_typeOfCall {xfn : ExtFun} {xs : List Expr} {c : Capabilities}
    {env : TypeEnv} {tys : List TypedExpr} {tx : TypedExpr} {c' : Capabilities}
    (hlist : HasTypeList .unchecked .any xs c env (tys.map TypedExpr.typeOf))
    (h : typeOfCall xfn tys xs = .ok (tx, c')) :
    HasTypeExtCall .unchecked .any xfn xs c env tx.typeOf ∧ c' = [] := by
  simp only [typeOfCall] at h
  generalize hL : tys.map TypedExpr.typeOf = L at hlist h
  split at h
  all_goals first
    | -- methods with fixed argument types
      (obtain ⟨rfl, rfl⟩ := ok_inj h
       refine ⟨?_, rfl⟩
       rcases hlist with _ | ⟨_, _, _, _, _, _, h₁, _ | ⟨_, _, _, _, _, _, h₂, _ | _⟩⟩
       constructor <;> assumption)
    | -- constructors
      (obtain_bind ⟨⟨_, _⟩, hc, h⟩ := h
       obtain ⟨s, d, rfl, hmk, rfl, rfl⟩ := validX_of_typeOfConstructor hc
       obtain ⟨rfl, rfl⟩ := ok_inj h
       exact ⟨by constructor; exact .mk _ _ hmk, rfl⟩)
    | (simp only [err, reduceCtorEq] at h)
    | skip
  -- `isInRange`
  simp only [typeOfIsInRange, hL] at h
  split at h
  · split at h
    · next hall =>
      obtain ⟨rfl, rfl⟩ := ok_inj h
      cases hlist with
      | cons a _ _ _ _ _ hHTa hrest =>
        exact ⟨.isInRange a _ c env _ hHTa (ipAddrTypes_of_all hall) hrest, rfl⟩
    · nomatch h
  · nomatch h

/-! ## Reverse bridges for the binaryApp case -/

/-- `≠` on `Prim` gives `PrimNeq` (reverse of `primNeq_ne`). -/
theorem primNeq_of_ne {p₁ p₂ : Prim} (h : p₁ ≠ p₂) : PrimNeq p₁ p₂ := by
  cases p₁ <;> cases p₂ <;>
    first
      | (constructor; done)
      | (constructor; intro heq; subst heq; exact h rfl)

/- `Lub` gives `LubCompat`: compatibility follows from the existence of a lub. -/
mutual
theorem lubCompat_of_lub {t₁ t₂ t : CedarType} (h : Lub t₁ t₂ t) : LubCompat t₁ t₂ := by
  cases h with
  | boolSame b => exact LubCompat.bool b b
  | boolDiff b₁ b₂ _ => exact LubCompat.bool b₁ b₂
  | int => exact LubCompat.int
  | string => exact LubCompat.string
  | entity ety => exact LubCompat.entity ety
  | ext xty => exact LubCompat.ext xty
  | set s₁ s₂ s hs => exact LubCompat.set s₁ s₂ (lubCompat_of_lub hs)
  | record r₁ r₂ r hr => exact LubCompat.record r₁ r₂ (lubCompatRecord_of_lubRecord hr)
theorem lubCompatRecord_of_lubRecord {r₁ r₂ r : List (Attr × QualifiedType)}
    (h : LubRecord r₁ r₂ r) : LubCompatRecord r₁ r₂ := by
  cases h with
  | nil => exact LubCompatRecord.nil
  | cons k v₁ v₂ v r₁ r₂ r hq hr =>
    cases hq with
    | optional t₁ t₂ t ht =>
      exact LubCompatRecord.consOpt k t₁ t₂ r₁ r₂ (lubCompat_of_lub ht)
        (lubCompatRecord_of_lubRecord hr)
    | required t₁ t₂ t ht =>
      exact LubCompatRecord.consReq k t₁ t₂ r₁ r₂ (lubCompat_of_lub ht)
        (lubCompatRecord_of_lubRecord hr)
end

/-- `lub? = some` gives `LubCompat`. -/
theorem lubCompat_of_lub? {t₁ t₂ t : CedarType} (h : lub? t₁ t₂ = some t) : LubCompat t₁ t₂ :=
  lubCompat_of_lub (lub?_lub t₁ t₂ h)

/-- A successful `ifLubThenBool` gives `LubCompat`, a boolean type and no capabilities. -/
private theorem ifLubThenBool_ok {ty₁ ty₂ ty : CedarType} {c : Capabilities}
    (h : ifLubThenBool ty₁ ty₂ = .ok (ty, c)) :
    LubCompat ty₁ ty₂ ∧ ty = .bool .anyBool ∧ c = ∅ := by
  simp only [ifLubThenBool] at h
  split at h
  · next hlt => obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨lubCompat_of_lub? hlt, rfl, rfl⟩
  · nomatch h

/-- `MapContains` of a standard entry gives `MapContainsAncestors`. -/
theorem mapContainsAncestors_of_standard {ety : EntityType} {ancs : Set EntityType}
    {attrs : RecordType} {tags : Option CedarType} {ets : EntitySchema}
    (h : MapContains ety (.standard ⟨ancs, attrs, tags⟩) ets) : MapContainsAncestors ety ancs ets := by
  induction h with
  | here => exact MapContainsAncestors.here _ _ _ _ _
  | there k' v' rest hmc ih => exact MapContainsAncestors.there _ _ _ _ _ ih

/-- `MapContains` of a standard entry with a tag type gives `MapContainsTagType`. -/
theorem mapContainsTagType_of_standard {ety : EntityType} {ancs : Set EntityType}
    {attrs : RecordType} {ty : CedarType} {ets : EntitySchema}
    (h : MapContains ety (.standard ⟨ancs, attrs, some ty⟩) ets) : MapContainsTagType ety ty ets := by
  induction h with
  | here => exact MapContainsTagType.here _ _ _ _ _
  | there k' v' rest hmc ih => exact MapContainsTagType.there _ _ _ _ _ ih

/-- `MapContains` of a standard entry with no tags gives `MapContainsNoTags`. -/
theorem mapContainsNoTags_of_standard {ety : EntityType} {ancs : Set EntityType}
    {attrs : RecordType} {ets : EntitySchema}
    (h : MapContains ety (.standard ⟨ancs, attrs, none⟩) ets) : MapContainsNoTags ety ets := by
  induction h with
  | here => exact MapContainsNoTags.here _ _ _ _
  | there k' v' rest hmc ih => exact MapContainsNoTags.there _ _ _ _ ih

/-- `EntitySchema.tags? = some (some ty)` gives `HasTagSchema` (the entry is necessarily standard). -/
theorem hasTagSchema_of_tags? {ets : EntitySchema} {ety : EntityType} {ty : CedarType}
    (h : EntitySchema.tags? ets ety = some (some ty)) : HasTagSchema ets ety ty := by
  simp only [EntitySchema.tags?, Option.map_eq_some_iff] at h
  obtain ⟨entry, hfind, hea⟩ := h
  have hmc := find?_mapContains hfind
  cases entry with
  | standard s =>
    obtain ⟨ancs, attrs, tags⟩ := s
    simp only [EntitySchemaEntry.tags?] at hea; subst hea
    exact HasTagSchema.mk ets ety ty (mapContainsTagType_of_standard hmc)
  | enum eids => simp only [EntitySchemaEntry.tags?, reduceCtorEq] at hea

/-- The `typeOf` of an entity literal is `.entity uid.ty`. -/
theorem litEntity_typeOf {uid : EntityUID} {c : Capabilities} {env : TypeEnv}
    {ty : TypedExpr} {cc : Capabilities}
    (h : typeOf (.lit (.entityUID uid)) c env = .ok (ty, cc)) : ty.typeOf = .entity uid.ty := by
  simp only [typeOf, typeOfLit] at h
  split at h
  · obtain ⟨rfl, _⟩ := ok_inj h; rfl
  · nomatch h

/-- `MapContains` (on a distinct-keyed store) gives `Map.contains = true`. -/
theorem mapContains_contains {α β} [LT α] [DecidableLT α] [StrictLT α] [DecidableEq α] [BEq α]
    [LawfulBEq α] {k : α} {v : β} {m : Map α β} (hnd : (m.toList.map Prod.fst).Nodup)
    (h : MapContains k v m) : Map.contains m k = true := by
  simp only [Map.contains, mapContains_find?_nodup h hnd, Option.isSome_some]

/-- `TypeEnv.descendentOf = true` for an operand type that is a *declared entity* (in `ets`) gives
    `DescendentOf` (refl, or an `ets`-ancestor edge). -/
theorem descendentOf_of_true_inSchema {ets : EntitySchema} {acts : ActionSchema}
    {reqty : RequestType} {ety₁ ety₂ : EntityType} {entry : EntitySchemaEntry}
    (hnd : (ets.toList.map Prod.fst).Nodup) (hmc : MapContains ety₁ entry ets)
    (h : TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = true) :
    DescendentOf ets acts ety₁ ety₂ := by
  simp only [TypeEnv.descendentOf] at h
  split at h
  · next he => subst he; exact DescendentOf.refl ets acts ety₁
  · next he =>
    simp only [mapContains_find?_nodup hmc hnd] at h
    cases entry with
    | standard s =>
      obtain ⟨ancs, attrs, tags⟩ := s
      simp only [EntitySchemaEntry.ancestors] at h
      exact DescendentOf.ancestor ets acts ety₁ ety₂ ancs (mapContainsAncestors_of_standard hmc)
        ((setContains_iff_contains).mpr h)
    | enum eids => simp [EntitySchemaEntry.ancestors, Set.contains, Set.empty, Set.elts] at h

/-- `TypeEnv.descendentOf = false` for a *standard* operand type gives `NotDescendentOf`. -/
theorem notDescendentOf_of_false_standard {ets : EntitySchema} {acts : ActionSchema}
    {reqty : RequestType} {ety₁ ety₂ : EntityType} {ancs : Set EntityType} {attrs : RecordType}
    {tags : Option CedarType} (hnd : (ets.toList.map Prod.fst).Nodup)
    (hmc : MapContains ety₁ (.standard ⟨ancs, attrs, tags⟩) ets) (hne : ety₁ ≠ ety₂)
    (h : TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = false) :
    NotDescendentOf ets acts ety₁ ety₂ := by
  simp only [TypeEnv.descendentOf, ite_eq_right hne, mapContains_find?_nodup hmc hnd,
    EntitySchemaEntry.ancestors] at h
  exact NotDescendentOf.diff ets acts ety₁ ety₂ ancs hne (mapContainsAncestors_of_standard hmc)
    (fun hsc => by simp [(setContains_iff_contains).mp hsc] at h)

/-- `ActionSchema.descendentOf = false` (with the source action present, distinct target) gives
    `NotActionDescendentOf`. -/
theorem notActionDescendentOf_of_false {acts : ActionSchema} {uid₁ uid₂ : EntityUID}
    {entry : ActionSchemaEntry} (hnd : (acts.toList.map Prod.fst).Nodup)
    (hmc : MapContains uid₁ entry acts) (hne : uid₁ ≠ uid₂)
    (h : acts.descendentOf uid₁ uid₂ = false) : NotActionDescendentOf acts uid₁ uid₂ := by
  simp only [ActionSchema.descendentOf, beq_iff_eq, ite_eq_right hne,
    mapContains_find?_nodup hmc hnd] at h
  exact NotActionDescendentOf.diff acts uid₁ uid₂ entry hne hmc
    (fun hsc => by simp [(setContains_iff_contains).mp hsc] at h)

/-! ## Reverse bridges for the getAttr/hasAttr cases -/

/-- List-level: if no `(k, v)` occurs, the key is absent (`MapNotContainsKey`). -/
theorem mapNotContainsKey_of_absent {α β} [DecidableEq α] {k : α} {l : List (α × β)}
    (habs : ∀ v, ¬ (k, v) ∈ l) : MapNotContainsKey k (Map.mk l) :=
  mapNotContainsKey_mk_iff.mpr fun hk =>
    have ⟨⟨_, v⟩, hm, hkv⟩ := List.mem_map.mp hk
    habs v (hkv ▸ hm)

/-- `Map.find? = none` gives `MapNotContainsKey` (reverse of `mapNotContainsKey_find?`). -/
theorem mapNotContainsKey_of_find?_none {α β} [LT α] [DecidableLT α] [StrictLT α] [DecidableEq α]
    {k : α} {m : Map α β} (h : m.find? k = none) : MapNotContainsKey k m := by
  obtain ⟨l⟩ := m
  exact mapNotContainsKey_of_absent (by simpa only [Map.toList] using Map.find?_none_all_absent h)

/-- `TypeEnv.descendentOf = true` for an operand type absent from `ets` (an action type) and a
    distinct target gives `DescendentOf.action`: the lookup falls through to `maybeDescendentOf`. -/
theorem descendentOf_of_true_absent {ets : EntitySchema} {acts : ActionSchema}
    {reqty : RequestType} {ety₁ ety₂ : EntityType} (hne : ety₁ ≠ ety₂)
    (hf : ets.find? ety₁ = none) (h : TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = true) :
    DescendentOf ets acts ety₁ ety₂ := by
  simp only [TypeEnv.descendentOf, hne, ↓reduceIte, hf] at h
  exact .action _ _ _ _ (mapNotContainsKey_of_find?_none hf) (maybeActionDescendentOf_iff.mpr h)

/-- `TypeEnv.descendentOf = false` for an operand type absent from `ets` gives no action of that
    type has an ancestor of the target type. -/
theorem not_maybeActionDescendentOf_of_false {ets : EntitySchema} {acts : ActionSchema}
    {reqty : RequestType} {ety₁ ety₂ : EntityType} (hne : ety₁ ≠ ety₂)
    (hf : ets.find? ety₁ = none) (h : TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = false) :
    ¬ MaybeActionDescendentOf acts ety₁ ety₂ := by
  simp only [TypeEnv.descendentOf, hne, ↓reduceIte, hf] at h
  intro hmd
  simp [maybeActionDescendentOf_iff.mp hmd] at h

/-- `MapContains` of a standard entry gives `MapContainsAttrs` (reverse extractor). -/
theorem mapContainsAttrs_of_standard {ety : EntityType} {ancs : Set EntityType} {attrs : RecordType}
    {tags : Option CedarType} {ets : EntitySchema}
    (h : MapContains ety (.standard ⟨ancs, attrs, tags⟩) ets) : MapContainsAttrs ety attrs ets := by
  induction h with
  | here => exact MapContainsAttrs.here _ _ _ _ _
  | there k' v' rest hmc ih => exact MapContainsAttrs.there _ _ _ _ _ ih

/-- `MapContains` of an enum entry (on a distinct-keyed store) gives `MapContainsEnum`. -/
theorem mapContainsEnum_of_mapContains {ety : EntityType} {eids : Set String} {ets : EntitySchema}
    (hnd : (ets.toList.map Prod.fst).Nodup) (h : MapContains ety (.enum eids) ets) :
    MapContainsEnum ety eids ets := by
  induction h with
  | here => exact MapContainsEnum.here _ _ _
  | there k' v' rest hmc ih =>
    simp only [Map.toList, List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    have hkne : k' ≠ ety := fun heq => by
      subst heq; exact hnotin (List.mem_map.mpr ⟨(k', .enum eids), mapContains_mem hmc, rfl⟩)
    exact MapContainsEnum.there ety eids k' v' rest hkne (ih hnd')

/-- A successful generic `in` test gives `DescendentOf`. -/
private theorem descendentOf_of_true {ets : EntitySchema} {acts : ActionSchema}
    {reqty : RequestType} {ety₁ ety₂ : EntityType} (hnd : (ets.toList.map Prod.fst).Nodup)
    (h : TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = true) :
    DescendentOf ets acts ety₁ ety₂ := by
  by_cases heqe : ety₁ = ety₂
  · subst heqe; exact .refl _ _ _
  · cases hf : ets.find? ety₁ with
    | none => exact descendentOf_of_true_absent heqe hf h
    | some entry => exact descendentOf_of_true_inSchema hnd (find?_mapContains hf) h

/-- A failing generic `in` test: the operand type differs from the target, and is either absent
    from `ets` (an action type with no action of the target type as ancestor) or a declared
    non-descendent. -/
private theorem descendentOf_false_cases {ets : EntitySchema} {acts : ActionSchema}
    {reqty : RequestType} {ety₁ ety₂ : EntityType} (hnd : (ets.toList.map Prod.fst).Nodup)
    (h : TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = false) :
    ety₁ ≠ ety₂ ∧ ((MapNotContainsKey ety₁ ets ∧ ¬ MaybeActionDescendentOf acts ety₁ ety₂) ∨
      NotDescendentOf ets acts ety₁ ety₂) := by
  have hne : ety₁ ≠ ety₂ := fun he => by subst he; simp [TypeEnv.descendentOf] at h
  refine ⟨hne, ?_⟩
  cases hf : ets.find? ety₁ with
  | none =>
    exact .inl ⟨mapNotContainsKey_of_find?_none hf, not_maybeActionDescendentOf_of_false hne hf h⟩
  | some entry =>
    have hmc := find?_mapContains hf
    cases entry with
    | standard s =>
      obtain ⟨ancs, attrs, tags⟩ := s
      exact .inr (notDescendentOf_of_false_standard hnd hmc hne h)
    | enum eids =>
      exact .inr (.enum ets acts ety₁ ety₂ eids hne (mapContainsEnum_of_mapContains hnd hmc))

/-- Reverse of `getAttrInRecord`: a successful lookup yields a `GetAttrInRecord` witness
    (and empty output capabilities). -/
theorem getAttrInRecord_of_ok {ty : CedarType} {rty : RecordType} {x : Expr} {a : Attr}
    {c : Capabilities} {aty : CedarType} {ac : Capabilities}
    (h : getAttrInRecord ty rty x a c = .ok (aty, ac)) : GetAttrInRecord rty x a c aty ∧ ac = ∅ := by
  simp only [getAttrInRecord] at h
  split at h
  · next heqf =>
    obtain ⟨rfl, hcap⟩ := ok_inj h
    exact ⟨GetAttrInRecord.required rty x a c _ (find?_mapContains heqf), hcap.symm⟩
  · next heqf =>
    split at h
    · next hcap =>
      obtain ⟨rfl, hac⟩ := ok_inj h
      exact ⟨GetAttrInRecord.optional rty x a c _ (capAttrMem_iff.mpr hcap) (find?_mapContains heqf),
        hac.symm⟩
    · nomatch h
  · nomatch h

/-- Reverse of `hasAttrInRecord` on a *found* attribute: yields a `HasAttrInRecord` witness. -/
theorem hasAttrInRecord_found_of_ok {rty : RecordType} {x : Expr} {a : Attr} {c : Capabilities}
    {k : Bool} {ty : CedarType} {caps : Capabilities} {qty : QualifiedType}
    (hfind : rty.find? a = some qty) (h : hasAttrInRecord rty x a c k = .ok (ty, caps)) :
    HasAttrInRecord rty x a c k ty caps := by
  have hmc : MapContains a qty rty := find?_mapContains hfind
  simp only [hasAttrInRecord, hfind] at h
  split at h
  · next hcond =>
    obtain ⟨rfl, rfl⟩ := ok_inj h
    rcases Bool.or_eq_true_iff.mp hcond with hcap | hreq
    · exact HasAttrInRecord.foundInCaps rty x a c k qty
        (capAttrMem_iff.mpr (by simpa using hcap)) (by simpa using hmc)
    · obtain ⟨hqreq, rfl⟩ := (Bool.and_eq_true _ _).mp hreq
      cases qty with
      | required ty' => exact HasAttrInRecord.foundRequiredKnown rty x a c ty' hmc
      | optional ty' => simp only [Qualified.isRequired, reduceCtorEq] at hqreq
  · next hcond =>
    obtain ⟨rfl, rfl⟩ := ok_inj h
    rw [Bool.not_eq_true, Bool.or_eq_false_iff] at hcond
    obtain ⟨hncapd, hnrq⟩ := hcond
    have hncap' : ¬ CapAttrMem x a c := fun hm => of_decide_eq_false hncapd (capAttrMem_iff.mp hm)
    cases k with
    | false => exact HasAttrInRecord.foundNotKnown rty x a c qty hmc hncap'
    | true =>
      cases qty with
      | optional ty' => exact HasAttrInRecord.foundOptionalKnown rty x a c ty' hmc hncap'
      | required ty' => simp [Qualified.isRequired] at hnrq

/-- `hasAttrInRecord` on an absent attribute is `.ff` with no capabilities. -/
private theorem hasAttrInRecord_absent {rty : RecordType} {x : Expr} {a : Attr} {c : Capabilities}
    {k : Bool} {ty : CedarType} {caps : Capabilities} (hfa : rty.find? a = none)
    (h : hasAttrInRecord rty x a c k = .ok (ty, caps)) : ty = .bool .ff ∧ caps = ∅ := by
  simp only [hasAttrInRecord, hfa] at h
  obtain ⟨rfl, rfl⟩ := ok_inj h
  exact ⟨rfl, rfl⟩

/-- `c ∪ c₁` as a `CapMerge` witness, up to `CapsEquiv`. -/
theorem capsEquiv_union_append {c cc₁ cout₁ : Capabilities} (hce₁ : CapsEquiv cout₁ cc₁) :
    CapsEquiv (c ∪ cc₁) (c ++ cout₁) :=
  (CapsEquiv.union (CapsEquiv.refl c) hce₁.symm).trans
    (capMerge_capsEquiv_union (capMerge_append c cout₁)).symm

/-- A `HasAttrOn` step on a typed receiver gives the matching `hasAttr` typing rule. -/
private theorem hasType_hasAttr_of_hasAttrOn {x₁ : Expr} {a : Attr} {c : Capabilities}
    {env : TypeEnv} {ty : CedarType} {oc : Capabilities} {b : BoolType} {ci : Capabilities}
    (hx : HasType .unchecked .any x₁ c env ty oc) (h : HasAttrOn env ty x₁ a c b ci) :
    HasType .unchecked .any (.hasAttr x₁ a) c env (.bool b) ci := by
  cases h with
  | record _ _ _ _ _ _ _ hin => exact .hasAttrRecord _ _ _ _ _ _ _ hx hin
  | recordNotFound _ _ _ _ _ hnk => exact .hasAttrRecordNotFound _ _ _ _ _ hx hnk
  | entity _ _ _ _ _ _ _ _ _ _ hma hin => exact .hasAttrEntity _ _ _ _ _ _ _ _ _ _ hma hx hin
  | entityNotFound _ _ _ _ _ _ _ _ hma hnk =>
    exact .hasAttrEntityNotFound _ _ _ _ _ _ _ _ hma hx hnk
  | enum _ _ _ _ _ _ _ _ hme => exact .hasAttrEnum _ _ _ _ _ _ _ _ hme hx
  | action _ _ _ _ _ _ _ _ _ hnc hpk => exact .hasAttrActionFf _ _ _ _ _ _ _ _ _ hnc hpk hx

/-- A `GetAttrOn` step on a typed receiver gives the matching `getAttr` typing rule. -/
private theorem hasType_getAttr_of_getAttrOn {x₁ : Expr} {a : Attr} {c : Capabilities}
    {env : TypeEnv} {ty : CedarType} {oc : Capabilities} {aty : CedarType}
    (hx : HasType .unchecked .any x₁ c env ty oc) (h : GetAttrOn env ty x₁ a c aty) :
    HasType .unchecked .any (.getAttr x₁ a) c env aty [] := by
  cases h with
  | record _ _ _ _ _ _ hg => exact .getAttrRecord _ _ _ _ _ _ hx hg
  | entity _ _ _ _ _ _ _ _ _ hma hg => exact .getAttrEntity _ _ _ _ _ _ _ _ _ hma hx hg

/-- An operand typed under the functional context `c ∪ cc₁` is also typed under the relational
    context `c ++ cout₁` for any `cout₁` equivalent to `cc₁`. -/
private theorem hasType_union_append {x : Expr} {c cc₁ cout₁ cc₂ : Capabilities} {env : TypeEnv}
    {ty : CedarType} (hce₁ : CapsEquiv cout₁ cc₁)
    (h : ∃ cout, HasType .unchecked .any x (c ∪ cc₁) env ty cout ∧ CapsEquiv cout cc₂) :
    ∃ cout, HasType .unchecked .any x (c ++ cout₁) env ty cout ∧ CapsEquiv cout cc₂ := by
  obtain ⟨cout, hHT, hce⟩ := h
  obtain ⟨cout', hHT', hce'⟩ := hasType_capsCongr hHT (capsEquiv_union_append hce₁)
  exact ⟨cout', hHT', hce'.symm.trans hce⟩

/-- A boolean type other than `.tt` and `.ff` is `.anyBool`. -/
private theorem eq_anyBool {b : BoolType} (htt : b = .tt → False) (hff : b = .ff → False) :
    b = .anyBool := by
  cases b
  · rfl
  · exact absurd rfl htt
  · exact absurd rfl hff

/-! ## Completeness of the extended `has` chain -/

/-- A successful `typeOfHasAttr` on a receiver of type `tx.typeOf` is a `HasAttrOn` step. -/
theorem hasAttrOn_complete {env : TypeEnv} (hwf : EnvAssumptions env) {tx : TypedExpr}
    {x : Expr} {a : Attr} {c : Capabilities} {tyHas : TypedExpr} {ci : Capabilities}
    (_htw : TyWf tx.typeOf) (h : typeOfHasAttr tx x a c env = .ok (tyHas, ci)) :
    ∃ b, tyHas.typeOf = .bool b ∧ HasAttrOn env tx.typeOf x a c b ci := by
  obtain ⟨ets, acts, reqty⟩ := env
  simp only [typeOfHasAttr] at h
  split at h
  · next rty heqty =>
    rw [heqty]
    obtain_bind ⟨⟨ty', caps⟩, hha, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    cases hfa : rty.find? a with
    | some qty =>
      obtain ⟨b, rfl⟩ := hasAttrInRecord_bool hha
      exact ⟨b, rfl, .record _ _ _ _ _ _ _ (hasAttrInRecord_found_of_ok hfa hha)⟩
    | none =>
      obtain ⟨rfl, rfl⟩ := hasAttrInRecord_absent hfa hha
      obtain ⟨rts⟩ := rty
      exact ⟨.ff, rfl, .recordNotFound _ rts _ _ _ (mapNotContainsKey_of_find?_none hfa)⟩
  · next ety heqty =>
    rw [heqty]
    split at h
    · next rty hattr =>
      obtain_bind ⟨⟨ty', caps⟩, hha, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      simp only [EntitySchema.attrs?, Option.map_eq_some_iff] at hattr
      obtain ⟨entry, hfind, hea⟩ := hattr
      have hmc := find?_mapContains hfind
      cases entry with
      | standard s =>
        obtain ⟨ancs, attrs, tags⟩ := s
        simp only [EntitySchemaEntry.attrs] at hea; subst hea
        have hmca := mapContainsAttrs_of_standard hmc
        cases hfa : attrs.find? a with
        | some qty =>
          obtain ⟨b, rfl⟩ := hasAttrInRecord_bool hha
          exact ⟨b, rfl, .entity _ _ _ _ _ _ _ _ _ _ hmca (hasAttrInRecord_found_of_ok hfa hha)⟩
        | none =>
          obtain ⟨rfl, rfl⟩ := hasAttrInRecord_absent hfa hha
          exact ⟨.ff, rfl,
            .entityNotFound _ _ _ _ _ _ _ _ hmca (mapNotContainsKey_of_find?_none hfa)⟩
      | enum eids =>
        simp only [EntitySchemaEntry.attrs] at hea; subst hea
        obtain ⟨rfl, rfl⟩ := hasAttrInRecord_absent rfl hha
        exact ⟨.ff, rfl,
          .enum _ _ _ _ _ _ _ _ (mapContainsEnum_of_mapContains hwf.ets_keys_nodup hmc)⟩
    · next hattrn =>
      split at h
      · next hact =>
        obtain ⟨rfl, rfl⟩ := ok_inj h
        have hfnone : ets.find? ety = none := by
          simpa only [EntitySchema.attrs?, Option.map_eq_none_iff] using hattrn
        obtain ⟨eid, entry, hpk⟩ := actionType?_mapContainsPairKey hact
        exact ⟨.ff, rfl, .action _ _ _ _ _ _ _ _ _ (mapNotContainsKey_of_find?_none hfnone) hpk⟩
      · nomatch h
  · nomatch h

/-- A successful `typeOfGetAttr` on a receiver of type `tx.typeOf` is a `GetAttrOn` step. -/
theorem getAttrOn_complete {env : TypeEnv} (hwf : EnvAssumptions env) {tx : TypedExpr}
    {x : Expr} {a : Attr} {c : Capabilities} {tyG : TypedExpr} {cg : Capabilities}
    (_htw : TyWf tx.typeOf) (h : typeOfGetAttr tx x a c env = .ok (tyG, cg)) :
    GetAttrOn env tx.typeOf x a c tyG.typeOf ∧ cg = ∅ := by
  obtain ⟨ets, acts, reqty⟩ := env
  simp only [typeOfGetAttr] at h
  split at h
  · next rty heqty =>
    rw [heqty]
    obtain_bind ⟨⟨aty, ac⟩, hg, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    obtain ⟨hgar, rfl⟩ := getAttrInRecord_of_ok hg
    exact ⟨.record _ _ _ _ _ _ hgar, rfl⟩
  · next ety heqty =>
    rw [heqty]
    split at h
    · next rty hattr =>
      obtain_bind ⟨⟨aty, ac⟩, hg, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      simp only [EntitySchema.attrs?, Option.map_eq_some_iff] at hattr
      obtain ⟨entry, hfind, hea⟩ := hattr
      have hmc := find?_mapContains hfind
      cases entry with
      | standard s =>
        obtain ⟨ancs, attrs, tags⟩ := s
        simp only [EntitySchemaEntry.attrs] at hea; subst hea
        obtain ⟨hgar, rfl⟩ := getAttrInRecord_of_ok hg
        exact ⟨.entity _ _ _ _ _ _ _ _ _ (mapContainsAttrs_of_standard hmc) hgar, rfl⟩
      | enum eids =>
        simp only [EntitySchemaEntry.attrs] at hea; subst hea
        simp only [getAttrInRecord, show (Map.empty : RecordType).find? a = none from rfl,
          err, reduceCtorEq] at hg
    · nomatch h
  · nomatch h

/-- A successful `typeOfExtHasAttr` on `a :: as` is witnessed by `ExtHasAttrChain`. -/
theorem extHasAttrChain_complete {env : TypeEnv} (hwf : EnvAssumptions env) :
    ∀ (as : List Attr) {tx : TypedExpr} {x : Expr} {a : Attr} {c : Capabilities}
      {b : BoolType} {c' : Capabilities},
      TyWf tx.typeOf → typeOfExtHasAttr tx x (a :: as) c env = .ok (b, c') →
      ∃ cout, ExtHasAttrChain env tx.typeOf x a as c b cout ∧ CapsEquiv cout c'
  | [], tx, x, a, c, b, c', htw, h => by
    simp only [typeOfExtHasAttr] at h
    obtain_bind ⟨⟨tyHas, ci⟩, hha, h⟩ := h
    obtain ⟨bh, hbh, hon⟩ := hasAttrOn_complete hwf htw hha
    rw [hbh] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨ci, .last _ _ _ _ _ _ _ hon, .refl _⟩
  | a' :: as, tx, x, a, c, b, c', htw, h => by
    simp only [typeOfExtHasAttr] at h
    obtain_bind ⟨⟨tyHas, ci⟩, hha, h⟩ := h
    obtain ⟨bh, hbh, hon⟩ := hasAttrOn_complete hwf htw hha
    rw [hbh] at h
    cases bh
    case ff =>
      simp only [Except.ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact ⟨ci, .absent _ _ _ _ _ _ _ _ hon, .refl _⟩
    -- The attribute may be present: type `x.a` and the rest of the chain under `c ∪ ci`, then
    -- move both onto the relational context `c ++ ci`.
    all_goals
      have hce : CapsEquiv (c ∪ ci) (c ++ ci) := capsEquiv_union_append (.refl ci)
      simp only at h
      obtain_bind ⟨⟨tyNext, cgn⟩, hg, h⟩ := h
      obtain_bind ⟨⟨bty, cr⟩, hr, h⟩ := h
      have hga := getAttrOn_congr (getAttrOn_complete hwf htw hg).1 hce
      rw [typeOfExtHasAttr_capsEquiv hce] at hr
      obtain ⟨coutR, hch, hceR⟩ :=
        extHasAttrChain_complete hwf as (typeOfGetAttr_tyWf hwf htw hg) hr
      cases bty <;> simp only [Except.ok.injEq, Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · exact ⟨ci ++ coutR, .restAnyBool _ _ _ _ _ _ _ _ _ _ _ _ _ hon (by constructor)
          (capMerge_append c ci) hga hch (capMerge_append ci coutR),
          (capsEquiv_union_append hceR).symm⟩
      · exact ⟨ci ++ coutR, .restTt _ _ _ _ _ _ _ _ _ _ _ _ _ hon (by constructor)
          (capMerge_append c ci) hga hch (capMerge_append ci coutR),
          (capsEquiv_union_append hceR).symm⟩
      · exact ⟨[], .restFf _ _ _ _ _ _ _ _ _ _ _ _ hon (by constructor)
          (capMerge_append c ci) hga hch, .refl _⟩

/-- **Completeness of `HasType`** (converse of `hasType_sound`): on an environment satisfying
    `EnvAssumptions`, any successful `typeOf` run is witnessed by a `⊢ˡ`
    derivation with a capability-equivalent output. -/
theorem typeOf_complete {env : TypeEnv} (hwf : EnvAssumptions env) :
    ∀ {x : Expr} {c : Capabilities} {tx : TypedExpr} {c' : Capabilities},
      typeOf x c env = .ok (tx, c') →
      ∃ cout, HasType .unchecked .any x c env tx.typeOf cout ∧ CapsEquiv cout c' := by
  intro x c
  induction x, c using typeOf.induct with
  | case1 c p =>
    intro tx c' h
    obtain ⟨ets, acts, reqty⟩ := env
    simp only [typeOf, typeOfLit] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .litBoolTrue _ _ _ _, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .litBoolFalse _ _ _ _, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .litInt _ _ _ _ _, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .litString _ _ _ _ _, .refl _⟩
    · split at h
      · next uid hcond =>
        obtain ⟨rfl, rfl⟩ := ok_inj h
        exact ⟨[], .litEntity uid.ty uid.eid c ets acts reqty
          (validEntityUID_of_checkEntities hcond), .refl _⟩
      · nomatch h
  | case2 c v =>
    intro tx c' h
    obtain ⟨ets, acts, princ, ⟨actionTy, actionEid⟩, resource, ctx⟩ := env
    simp only [typeOf, typeOfVar] at h
    split at h <;> obtain ⟨rfl, rfl⟩ := ok_inj h
    · exact ⟨[], .varPrincipal _ _ _ _ _ _ _, .refl _⟩
    · exact ⟨[], .varAction _ _ _ _ _ _ _ _, .refl _⟩
    · exact ⟨[], .varResource _ _ _ _ _ _ _, .refl _⟩
    · exact ⟨[], .varContext _ _ _ _ _ _ _, .refl _⟩
  | case3 c x₁ x₂ x₃ ih1 ih2 ih3 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain ⟨cout1, hHT1, hce1⟩ := ih1 h1
    simp only [typeOfIf] at h
    generalize ty1.typeOf = T1 at hHT1 h
    split at h
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      obtain ⟨cout2, hHT2, hce2⟩ := hasType_union_append hce1 (ih2 cc1 h2)
      exact ⟨cout1 ++ cout2, .iteTt x₁ x₂ x₃ c env cout1 _ ty2.typeOf cout2 _ hHT1
        (capMerge_append c cout1) hHT2 (capMerge_append cout1 cout2) (DeadOperand.lax _ _),
        capMerge_capsEquiv (capMerge_append _ _) hce1 hce2⟩
    · obtain_bind ⟨⟨ty3, cc3⟩, h3, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      obtain ⟨cout3, hHT3, hce3⟩ := ih3 h3
      exact ⟨cout3, .iteFf x₁ x₂ x₃ c env cout1 ty3.typeOf cout3 hHT1 hHT3 (DeadOperand.lax _ _),
        hce3⟩
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      obtain_bind ⟨⟨ty3, cc3⟩, h3, h⟩ := h
      obtain ⟨cout2, hHT2, hce2⟩ := hasType_union_append hce1 (ih2 cc1 h2)
      obtain ⟨cout3, hHT3, hce3⟩ := ih3 h3
      split at h
      · next lubTy hlub =>
        obtain ⟨rfl, rfl⟩ := ok_inj h
        exact ⟨capIntersect (cout1 ++ cout2) cout3,
          .iteAnyBool x₁ x₂ x₃ c env cout1 _ ty2.typeOf cout2 ty3.typeOf cout3 lubTy _ hHT1
            (capMerge_append c cout1) hHT2 hHT3 (lub?_lub _ _ hlub) (capMerge_append cout1 cout2),
          (capIntersect_capsEquiv_inter _ _).trans
            (CapsEquiv.inter (capMerge_capsEquiv (capMerge_append _ _) hce1 hce2) hce3)⟩
      · nomatch h
    · nomatch h
  | case4 c x₁ x₂ ih1 ih2 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain ⟨cout1, hHT1, hce1⟩ := ih1 h1
    simp only [typeOfAnd] at h
    generalize hT1 : ty1.typeOf = T1 at hHT1 h
    split at h
    · obtain ⟨rfl, rfl⟩ := ok_inj h
      rw [hT1]
      exact ⟨[], .andShort x₁ x₂ c env cout1 hHT1 (DeadOperand.lax _ _), .refl _⟩
    · next b₁ hb₁ =>
      obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      obtain ⟨cout2, hHT2, hce2⟩ := hasType_union_append hce1 (ih2 cc1 h2)
      have hm₁ := capMerge_append c cout1
      have hm₂ := capMerge_append cout1 cout2
      generalize ty2.typeOf = T2 at hHT2 h
      split at h
      · obtain ⟨rfl, rfl⟩ := ok_inj h
        refine ⟨[], ?_, .refl _⟩
        cases b₁ with
        | ff => exact absurd rfl hb₁
        | tt => exact .andTtFf x₁ x₂ c env cout1 _ cout2 hHT1 hm₁ hHT2
        | anyBool => exact .andAnyFf x₁ x₂ c env cout1 _ cout2 hHT1 hm₁ hHT2
      · obtain ⟨rfl, rfl⟩ := ok_inj h
        refine ⟨cout1 ++ cout2, ?_, capMerge_capsEquiv (capMerge_append _ _) hce1 hce2⟩
        cases b₁ with
        | ff => exact absurd rfl hb₁
        | tt => exact .andTtTt x₁ x₂ c env cout1 _ cout2 _ hHT1 hm₁ hHT2 hm₂
        | anyBool => exact .andAnyTt x₁ x₂ c env cout1 _ cout2 _ hHT1 hm₁ hHT2 hm₂
      · next b₂ hff₂ htt₂ =>
        obtain rfl := eq_anyBool htt₂ hff₂
        obtain ⟨rfl, rfl⟩ := ok_inj h
        refine ⟨cout1 ++ cout2, ?_, capMerge_capsEquiv (capMerge_append _ _) hce1 hce2⟩
        cases b₁ with
        | ff => exact absurd rfl hb₁
        | tt => exact .andTtAny x₁ x₂ c env cout1 _ cout2 _ hHT1 hm₁ hHT2 hm₂
        | anyBool => exact .andAnyAny x₁ x₂ c env cout1 _ cout2 _ hHT1 hm₁ hHT2 hm₂
      · nomatch h
    · nomatch h
  | case5 c x₁ x₂ ih1 ih2 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain ⟨cout1, hHT1, hce1⟩ := ih1 h1
    simp only [typeOfOr] at h
    generalize hT1 : ty1.typeOf = T1 at hHT1 h
    split at h
    · obtain ⟨rfl, rfl⟩ := ok_inj h
      rw [hT1]
      exact ⟨[], .orShort x₁ x₂ c env cout1 hHT1 (DeadOperand.lax _ _), .refl _⟩
    · obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      obtain ⟨cout2, hHT2, hce2⟩ := ih2 h2
      generalize ty2.typeOf = T2 at hHT2 h
      split at h
      · obtain ⟨rfl, rfl⟩ := ok_inj h
        exact ⟨cout2, .orFfThen x₁ x₂ c env cout1 _ cout2 hHT1 hHT2, hce2⟩
      · nomatch h
    · next b₁ htt₁ hff₁ =>
      obtain rfl := eq_anyBool htt₁ hff₁
      obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
      obtain ⟨cout2, hHT2, hce2⟩ := ih2 h2
      generalize ty2.typeOf = T2 at hHT2 h
      split at h
      · obtain ⟨rfl, rfl⟩ := ok_inj h
        exact ⟨[], .orAnyTt x₁ x₂ c env cout1 cout2 hHT1 hHT2, .refl _⟩
      · obtain ⟨rfl, rfl⟩ := ok_inj h
        exact ⟨cout1, .orAnyFf x₁ x₂ c env cout1 cout2 hHT1 hHT2, hce1⟩
      · next b₂ htt₂ hff₂ =>
        obtain rfl := eq_anyBool htt₂ hff₂
        obtain ⟨rfl, rfl⟩ := ok_inj h
        exact ⟨capIntersect cout1 cout2, .orAnyAny x₁ x₂ c env cout1 cout2 hHT1 hHT2,
          (capIntersect_capsEquiv_inter cout1 cout2).trans (CapsEquiv.inter hce1 hce2)⟩
      · nomatch h
    · nomatch h
  | case6 c op₁ x₁ ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain ⟨cout1, hHT1, -⟩ := ih1 h1
    simp only [typeOfUnaryApp] at h
    generalize hT1 : ty1.typeOf = T1 at hHT1 h
    split at h
    · next b =>
      obtain ⟨rfl, rfl⟩ := ok_inj h
      refine ⟨[], ?_, .refl _⟩
      cases b with
      | tt => exact .unaryAppNotTt x₁ c env hHT1
      | ff => exact .unaryAppNotFf x₁ c env hHT1
      | anyBool => exact .unaryAppNotAny x₁ c env hHT1
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .unaryAppNeg x₁ c env hHT1, .refl _⟩
    · next elemTy =>
      obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .unaryAppIsEmpty x₁ c env elemTy hHT1, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .unaryAppLike _ x₁ c env hHT1, .refl _⟩
    · next ety₁ ety₂ =>
      split at h <;> obtain ⟨rfl, rfl⟩ := ok_inj h
      · next hEq =>
        subst hEq
        exact ⟨[], .unaryAppIsTrue ety₁ x₁ c env (IsTargetOf.lax _ _) hHT1, .refl _⟩
      · next hNe =>
        exact ⟨[], .unaryAppIsFalse ety₁ ety₂ x₁ c env (typeOf_entityType_declared hwf h1 hT1)
          (IsTargetOf.lax _ _) hNe hHT1, .refl _⟩
    · nomatch h
  | case7 c op₂ x₁ x₂ ih1 ih2 =>
    intro tx c' h
    obtain ⟨ets, acts, reqty⟩ := env
    have hnd := hwf.ets_keys_nodup
    have hnda := hwf.acts_keys_nodup
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain_bind ⟨⟨ty2, cc2⟩, h2, h⟩ := h
    obtain ⟨cout1, hHT1, -⟩ := ih1 h1
    obtain ⟨cout2, hHT2, -⟩ := ih2 h2
    simp only [typeOfBinaryApp] at h
    generalize hT1 : ty1.typeOf = T1 at hHT1 h
    generalize hT2 : ty2.typeOf = T2 at hHT2 h
    split at h
    · -- eq
      subst hT1 hT2
      simp only [typeOfEq] at h
      split at h
      · next p₁ p₂ =>
        split at h <;> obtain ⟨rfl, rfl⟩ := ok_inj h
        · next hbeq =>
          obtain rfl : p₁ = p₂ := by simpa using hbeq
          exact ⟨[], .binaryAppEqLitSame p₁ c _ _ hHT1, .refl _⟩
        · next hbeq =>
          exact ⟨[], .binaryAppEqLitDiff p₁ p₂ c _ _ _
            (primNeq_of_ne fun he => hbeq (beq_iff_eq.mpr he)) hHT1 hHT2, .refl _⟩
      · next hnotlit =>
        have hnbl : ¬ BothLit x₁ x₂ := fun hbl => by
          cases hbl with | mk p₁ p₂ => exact hnotlit p₁ p₂ rfl rfl
        split at h
        · next lubTy heqlub =>
          obtain ⟨rfl, rfl⟩ := ok_inj h
          exact ⟨[], .binaryAppEqNonLitLub x₁ x₂ c _ _ _ lubTy (lub?_lub _ _ heqlub) hHT1 hHT2 hnbl,
            .refl _⟩
        · next hlubnone =>
          split at h
          · next ety₁ ety₂ heq1 heq2 =>
            obtain ⟨rfl, rfl⟩ := ok_inj h
            have hne : ety₁ ≠ ety₂ := by
              rintro rfl; rw [heq1, heq2] at hlubnone; simp [lub?] at hlubnone
            exact ⟨[], .binaryAppEqEntityDiff x₁ x₂ c _ ety₁ ety₂
              (typeOf_entityType_declared hwf h1 heq1) (typeOf_entityType_declared hwf h2 heq2) hne
              (heq1 ▸ hHT1) (heq2 ▸ hHT2) hnbl, .refl _⟩
          · nomatch h
    · -- mem, entity/entity
      next ety₁ ety₂ =>
      obtain ⟨rfl, rfl⟩ := ok_inj h
      by_cases hal : IsActionLitMem x₁ x₂ acts
      · cases hal with
        | mk uid₁ uid₂ _ entry hmcA =>
        obtain rfl := CedarType.entity.inj (hT1.symm.trans (litEntity_typeOf h1))
        obtain rfl := CedarType.entity.inj (hT2.symm.trans (litEntity_typeOf h2))
        have hc1 : acts.contains uid₁ = true := mapContains_contains hnda hmcA
        have htype : typeOfInₑ uid₁.ty uid₂.ty (.lit (.entityUID uid₁)) (.lit (.entityUID uid₂))
            ⟨ets, acts, reqty⟩ = if acts.descendentOf uid₁ uid₂ then .tt else .ff := by
          simp [typeOfInₑ, actionUID?, entityUID?, hc1]
        rw [htype]
        split
        · next hdesc =>
          exact ⟨[], .binaryAppMemActionLitTt uid₁ uid₂ c ets acts reqty
            (descendentOf_actionDescendentOf hmcA hnda hdesc) hHT1 hHT2, .refl _⟩
        · next hdesc =>
          have hne : uid₁ ≠ uid₂ := by rintro rfl; simp [ActionSchema.descendentOf] at hdesc
          exact ⟨[], .binaryAppMemActionLitFf uid₁ uid₂ c ets acts reqty
            (notActionDescendentOf_of_false hnda hmcA hne (by simpa using hdesc)) hHT1 hHT2,
            .refl _⟩
      · rw [typeOfInₑ_fallback hal]
        have hv1 := typeOf_entityType_declared hwf h1 hT1
        split
        · next hdesc =>
          exact ⟨[], .binaryAppMemEntityEntity x₁ x₂ c ets acts reqty ety₁ ety₂ hv1
            (descendentOf_of_true hnd hdesc) hal hHT1 hHT2, .refl _⟩
        · next hdesc =>
          obtain ⟨hne, ⟨hnk, hnm⟩ | hnot⟩ := descendentOf_false_cases hnd (by simpa using hdesc)
          · exact ⟨[], .binaryAppMemActionEntityFf x₁ x₂ c ets acts reqty ety₁ ety₂ hnk hne hnm hal
              hHT1 hHT2, .refl _⟩
          · exact ⟨[], .binaryAppMemEntityEntityFf x₁ x₂ c ets acts reqty ety₁ ety₂ hv1
              (typeOf_entityType_declared hwf h2 hT2) hnot hal hHT1 hHT2, .refl _⟩
    · -- mem, entity/set entity
      next ety₁ ety₂ =>
      obtain ⟨rfl, rfl⟩ := ok_inj h
      by_cases hal : IsActionLitMemSet x₁ x₂ acts
      · cases hal with
        | mk uid₁ uidsL xs _ entry hmcA hlits =>
        obtain rfl := CedarType.entity.inj (hT1.symm.trans (litEntity_typeOf h1))
        have hal := IsActionLitMemSet.mk uid₁ uidsL xs acts entry hmcA hlits
        have hc1 : acts.contains uid₁ = true := mapContains_contains hnda hmcA
        obtain ⟨uids, huids⟩ := mapM_entityUID?_all_lits (entityUIDLits_iff.mp ⟨_, hlits⟩)
        have htype : typeOfInₛ uid₁.ty ety₂ (.lit (.entityUID uid₁)) (.set xs) ⟨ets, acts, reqty⟩
            = if uids.any (fun u => acts.descendentOf uid₁ u) then .tt else .ff := by
          simp [typeOfInₛ, actionUID?, entityUID?, entityUIDs?, hc1, huids]
        rw [htype]
        split
        · next hany =>
          obtain ⟨u, hu_mem, hu_desc⟩ := List.any_eq_true.mp hany
          exact ⟨[], .binaryAppMemActionLitSetTt uid₁ xs c ets acts reqty ety₂ hal
            (actionInSet_of_mem huids hu_mem (descendentOf_actionDescendentOf hmcA hnda hu_desc))
            hHT1 hHT2, .refl _⟩
        · next hany =>
          exact ⟨[], .binaryAppMemActionLitSetFf uid₁ xs c ets acts reqty ety₂ hal
            (fun ha => hany (actionInSet_any ha huids hnda)) hHT1 hHT2, .refl _⟩
      · rw [typeOfInₛ_fallback hal]
        have hv1 := typeOf_entityType_declared hwf h1 hT1
        split
        · next hdesc =>
          exact ⟨[], .binaryAppMemEntitySet x₁ x₂ c ets acts reqty ety₁ ety₂ hv1
            (descendentOf_of_true hnd hdesc) hal hHT1 hHT2, .refl _⟩
        · next hdesc =>
          obtain ⟨hne, ⟨hnk, hnm⟩ | hnot⟩ := descendentOf_false_cases hnd (by simpa using hdesc)
          · exact ⟨[], .binaryAppMemActionSetFf x₁ x₂ c ets acts reqty ety₁ ety₂ hnk hne hnm hal
              hHT1 hHT2, .refl _⟩
          · exact ⟨[], .binaryAppMemEntitySetFf x₁ x₂ c ets acts reqty ety₁ ety₂ hv1
              (typeOf_setElem_entityType_declared hwf h2 hT2) hnot hal hHT1 hHT2, .refl _⟩
    · -- hasTag
      next ety₁ =>
      obtain_bind ⟨⟨rty, rc⟩, hht, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      simp only [typeOfHasTag] at hht
      split at hht
      · next htags =>
        obtain ⟨rfl, rfl⟩ := ok_inj hht
        simp only [EntitySchema.tags?, Option.map_eq_some_iff] at htags
        obtain ⟨entry, hfind, hea⟩ := htags
        have hmc := find?_mapContains hfind
        refine ⟨[], .hasTagFf x₁ x₂ c ets acts reqty ety₁ ?_ hHT1 hHT2, .refl _⟩
        cases entry with
        | standard s =>
          obtain ⟨ancs, attrs, tags⟩ := s
          simp only [EntitySchemaEntry.tags?] at hea; subst hea
          exact NoTags.none ets ety₁ (mapContainsNoTags_of_standard hmc)
        | enum eids => exact NoTags.enum ets ety₁ eids (mapContainsEnum_of_mapContains hnd hmc)
      · next ty htags =>
        have hhs := hasTagSchema_of_tags? htags
        split at hht <;> obtain ⟨rfl, rfl⟩ := ok_inj hht
        · next hcap =>
          exact ⟨[], .hasTagTt x₁ x₂ c ets acts reqty ety₁ ty (capTagMem_iff.mpr hcap) hhs
            hHT1 hHT2, .refl _⟩
        · next hcap =>
          exact ⟨[(x₁, .tag x₂)], .hasTagAnyBool x₁ x₂ c ets acts reqty ety₁ ty hhs
            (fun hm => hcap (capTagMem_iff.mp hm)) hHT1 hHT2, .refl _⟩
      · next htagsn =>
        split at hht
        · next hact =>
          obtain ⟨rfl, rfl⟩ := ok_inj hht
          have hfnone : ets.find? ety₁ = none := by
            simpa only [EntitySchema.tags?, Option.map_eq_none_iff] using htagsn
          obtain ⟨eid, entry, hpk⟩ := actionType?_mapContainsPairKey hact
          exact ⟨[], .hasTagActionFf x₁ x₂ c ets acts reqty ety₁ eid entry
            (mapNotContainsKey_of_find?_none hfnone) hpk hHT1 hHT2, .refl _⟩
        · nomatch hht
    · -- getTag
      next ety₁ =>
      obtain_bind ⟨⟨rty, rc⟩, hgt, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      simp only [typeOfGetTag] at hgt
      split at hgt
      · nomatch hgt
      · next ty htags =>
        split at hgt
        · next hcap =>
          obtain ⟨rfl, rfl⟩ := ok_inj hgt
          exact ⟨[], .getTag x₁ x₂ c ets acts reqty ety₁ ty (capTagMem_iff.mpr hcap)
            (hasTagSchema_of_tags? htags) hHT1 hHT2, .refl _⟩
        · nomatch hgt
      · nomatch hgt
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .binaryAppLessInt x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .binaryAppLessDatetime x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .binaryAppLessDuration x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .binaryAppLessEqInt x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h
      exact ⟨[], .binaryAppLessEqDatetime x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h
      exact ⟨[], .binaryAppLessEqDuration x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .binaryAppAdd x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .binaryAppSub x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · obtain ⟨rfl, rfl⟩ := ok_inj h; exact ⟨[], .binaryAppMul x₁ x₂ c _ hHT1 hHT2, .refl _⟩
    · -- contains
      next ty₃ =>
      obtain_bind ⟨⟨rt, rc⟩, hlub, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      obtain ⟨hlc, rfl, rfl⟩ := ifLubThenBool_ok hlub
      exact ⟨[], .binaryAppContains x₁ x₂ c _ _ ty₃ hlc hHT1 hHT2, .refl _⟩
    · -- containsAll
      next ty₃ ty₄ =>
      obtain_bind ⟨⟨rt, rc⟩, hlub, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      obtain ⟨hlc, rfl, rfl⟩ := ifLubThenBool_ok hlub
      exact ⟨[], .binaryAppContainsAll x₁ x₂ c _ ty₃ ty₄ hlc hHT1 hHT2, .refl _⟩
    · -- containsAny
      next ty₃ ty₄ =>
      obtain_bind ⟨⟨rt, rc⟩, hlub, h⟩ := h
      obtain ⟨rfl, rfl⟩ := ok_inj h
      obtain ⟨hlc, rfl, rfl⟩ := ifLubThenBool_ok hlub
      exact ⟨[], .binaryAppContainsAny x₁ x₂ c _ ty₃ ty₄ hlc hHT1 hHT2, .refl _⟩
    · nomatch h
  | case8 c x₁ a ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain ⟨cout1, hHT1, -⟩ := ih1 h1
    obtain ⟨b, hb, hon⟩ := hasAttrOn_complete hwf (typeOf_tyWf hwf h1) h
    exact ⟨c', hb ▸ hasType_hasAttr_of_hasAttrOn hHT1 hon, .refl _⟩
  | case9 c x₁ a as ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain ⟨cout1, hHT1, -⟩ := ih1 h1
    obtain_bind ⟨⟨bty, cc2⟩, hc, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    obtain ⟨cout, hch, hce⟩ := extHasAttrChain_complete hwf as (typeOf_tyWf hwf h1) hc
    exact ⟨cout, .extHasAttr _ _ _ _ _ _ _ _ _ hHT1 hch (.no _ _), hce⟩
  | case10 c x₁ a ih1 =>
    intro tx c' h
    simp only [typeOf] at h
    obtain_bind ⟨⟨ty1, cc1⟩, h1, h⟩ := h
    obtain ⟨cout1, hHT1, -⟩ := ih1 h1
    obtain ⟨hon, rfl⟩ := getAttrOn_complete hwf (typeOf_tyWf hwf h1) h
    exact ⟨[], hasType_getAttr_of_getAttrOn hHT1 hon, .refl _⟩
  | case11 c xs ih =>
    intro tx c' h
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env))] at h
    obtain_bind ⟨tys, hm, h⟩ := h
    cases xs with
    | nil =>
      simp only [List.mapM_nil, pure, Except.pure, Except.ok.injEq] at hm; subst hm
      nomatch h
    | cons x₀ xs' =>
      simp only [List.mapM_cons] at hm
      obtain_bind ⟨thd, hx0, hm⟩ := hm
      obtain_bind ⟨ttl, hxs', hm⟩ := hm
      simp only [pure, Except.pure, Except.ok.injEq] at hm; subst hm
      simp only [typeOfSet] at h
      split at h
      · next lubty hfold =>
        obtain ⟨rfl, rfl⟩ := ok_inj h
        obtain ⟨cc0, hx02⟩ := justType_ok hx0
        obtain ⟨cout0, hHT0, -⟩ := ih x₀ List.mem_cons_self hx02
        have hlist := hasTypeList_of_mapM
          (fun x hx _ _ htyp => (ih x (List.mem_cons_of_mem _ hx) htyp).imp fun _ => And.left) hxs'
        exact ⟨[], .set x₀ xs' c env thd.typeOf (ttl.map TypedExpr.typeOf) lubty
          hHT0 hlist (allLub_of_foldlM hfold), .refl _⟩
      · nomatch h
  | case12 c axs ih =>
    intro tx c' h
    simp only [typeOf,
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c env).map (fun r => (p.1, r.1)))] at h
    obtain_bind ⟨atys, hm, h⟩ := h
    obtain ⟨rfl, rfl⟩ := ok_inj h
    have hfields := hasTypeFields_of_mapM
      (fun ax hax _ _ htyp =>
        (ih ax.1 ax.2 (List.sizeOf_snd_lt_sizeOf_list hax) htyp).imp fun _ => And.left) hm
    exact ⟨[], .record axs c env _ (RecordTypeOf.lax _ _ _ _ hfields), .refl _⟩
  | case13 c xfn xs ih =>
    intro tx c' h
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env))] at h
    obtain_bind ⟨tys, hm, h⟩ := h
    have hlist := hasTypeList_of_mapM
      (fun x hx _ _ htyp => (ih x hx htyp).imp fun _ => And.left) hm
    obtain ⟨hExt, rfl⟩ := hasTypeExtCall_of_typeOfCall hlist h
    exact ⟨[], .callExt xfn xs c env tx.typeOf hExt, .refl _⟩

/-- `⊢ˡ` characterizes the typechecker: on an environment satisfying
    `EnvAssumptions`, the relation derives type `ty` for `x` exactly when `typeOf` succeeds with
    a typed expression of type `ty`. Output capabilities agree up to `CapsEquiv` (see
    `hasType_sound` and `typeOf_complete`). -/
theorem hasType_iff_typeOf_ok {env : TypeEnv} (hwf : EnvAssumptions env)
    {x : Expr} {c : Capabilities} {ty : CedarType} :
    (∃ cout, HasType .unchecked .any x c env ty cout) ↔
      (∃ tx c', typeOf x c env = .ok (tx, c') ∧ tx.typeOf = ty) := by
  constructor
  · rintro ⟨cout, hHT⟩
    obtain ⟨tx, c', hok, hty, _⟩ := hasType_sound hwf hHT
    exact ⟨tx, c', hok, hty⟩
  · rintro ⟨tx, c', hok, hty⟩
    obtain ⟨cout, hHT, _⟩ := typeOf_complete hwf hok
    exact ⟨cout, hty ▸ hHT⟩

/-- **Strict completeness.** On an environment satisfying `EnvAssumptions`, every successful run
    of `typeOf` on an expression with declared entities, in the parser's image, is witnessed by
    a `⊢ˢ` derivation (up to `CapsEquiv` on the output capabilities). -/
theorem typeOf_complete_strict {env : TypeEnv} (hwf : EnvAssumptions env) {x : Expr}
    {c : Capabilities} {tx : TypedExpr} {c' : Capabilities} (hok : typeOf x c env = .ok (tx, c'))
    (hd : EntitiesDeclared env.ets env.acts x) (hk : ParserImage x) :
    ∃ cout, HasType .declared .parsed x c env tx.typeOf cout ∧ CapsEquiv cout c' := by
  obtain ⟨cout, hHT, hc⟩ := typeOf_complete hwf hok
  exact ⟨cout, hHT.strengthen hd hk, hc⟩

/-- `⊢ˢ` characterizes the typechecker on expressions meeting the syntactic
    conditions: on an environment satisfying `EnvAssumptions`, the relation derives type `ty`
    for `x` exactly when `typeOf` succeeds with a typed expression of type `ty` and `x` has
    declared entities and is in the parser's image (`ParserImage`). -/
theorem hasType_strict_iff_typeOf_ok {env : TypeEnv} (hwf : EnvAssumptions env)
    {x : Expr} {c : Capabilities} {ty : CedarType} :
    (∃ cout, HasType .declared .parsed x c env ty cout) ↔
      (∃ tx c', typeOf x c env = .ok (tx, c') ∧ tx.typeOf = ty) ∧
        EntitiesDeclared env.ets env.acts x ∧ ParserImage x := by
  constructor
  · rintro ⟨cout, hHT⟩
    exact ⟨(hasType_iff_typeOf_ok hwf).mp ⟨cout, hHT.weaken⟩, hHT.strict_syntax⟩
  · rintro ⟨⟨tx, c', hok, hty⟩, hd, hk⟩
    obtain ⟨cout, hHT, _⟩ := typeOf_complete_strict hwf hok hd hk
    exact ⟨cout, hty ▸ hHT⟩

end Cedar.Validation.Relational
