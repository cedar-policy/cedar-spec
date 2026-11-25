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

import Cedar.TPE
import Cedar.Thm.TPE.Input
import Cedar.Thm.Validation
import Cedar.Thm.WellTyped.Residual

/-!
What TPE believes about the value a residual denotes (`residualState`) is true of
what the residual evaluates to. Everything TPE concludes about `has`, `getAttr`,
`getTag`, and folding partial records back into values follows from this.
-/

namespace Cedar.Thm

open Cedar.Data
open Cedar.Spec
open Cedar.Validation
open Cedar.TPE

variable {env : TypeEnv} {req : Request} {es : Entities} {preq : PartialRequest}
  {pes : PartialEntities} {r : PartialRecord} {m m' : Map Attr Value} {rty : RecordType}

/-! ### Folding a partial record back into a value -/

/-- The record `asValues?` builds has a value exactly where `r` determines one. -/
private theorem find?_as_values (hrwf : r.WellFormed) (hval : r.asValues? rty = .some m') :
  m'.WellFormed ∧ ∀ k, m'.find? k = (r.find? k).bind (·.asValueAt? (rty.find? k))
:= by
  simp only [PartialRecord.asValues?] at hval
  split at hval <;> simp only [Option.some.injEq, reduceCtorEq] at hval
  subst hval
  refine ⟨Map.make_wf _, λ k => ?_⟩
  rw [Map.make_find?_eq_list_find?]
  generalize hL : r.toList.attach₂.filterMap _ = L
  -- an entry of `L` comes from the (unique) entry of `r` with that key
  have hiff : ∀ k v, (k, v) ∈ L ↔ (r.find? k).bind (·.asValueAt? (rty.find? k)) = .some v := by
    intro k v
    subst hL
    simp only [List.mem_filterMap, Option.bind_eq_some_iff, Option.map_eq_some_iff,
      Prod.mk.injEq, List.mem_attach₂_iff]
    constructor
    · rintro ⟨⟨⟨k', s⟩, _⟩, hmem, v', hv', rfl, rfl⟩
      exact ⟨s, (Map.in_list_iff_find?_some hrwf).mp hmem, hv'⟩
    · rintro ⟨s, hs, hv⟩
      have hmem := Map.find?_mem_toList hs
      exact ⟨⟨(k, s), List.sizeOf_snd_lt_sizeOf_list hmem⟩, hmem, v, hv, rfl, rfl⟩
  cases hl : L.find? (·.fst == k) with
  | none =>
    cases hv : (r.find? k).bind (·.asValueAt? (rty.find? k)) with
    | none => rfl
    | some v => simpa using List.find?_eq_none.mp hl _ ((hiff k v).mpr hv)
  | some kv =>
    have hk : kv.fst = k := by simpa using List.find?_some hl
    rw [Option.map_some, ← (hiff k kv.snd).mp (hk ▸ List.mem_of_find?_eq_some hl)]

/--
If a partial record consistent with `m` determines a record, that record is `m`.
Record types are closed: an attribute `r` does not mention must be undeclared
(else `r` would not be concrete), so `m` cannot have it.
-/
theorem as_values_eq {r : PartialRecord} {m m' : Map Attr Value} {rty : RecordType}
  (hrwf : r.WellFormed) (hmwf : m.WellFormed)
  (hinst : InstanceOfType env (.record m) (.record rty))
  (hcons : PartialRecordConsistent r m)
  (hval : r.asValues? rty = .some m') :
  m' = m
:= by
  obtain ⟨hwf', hfind'⟩ := find?_as_values hrwf hval
  have hdet : r.isConcreteAt rty := by
    simp only [PartialRecord.asValues?] at hval; split at hval <;> simp_all
  unfold PartialRecord.isConcreteAt at hdet
  simp only [Bool.and_eq_true] at hdet
  refine Map.find?_ext hwf' hmwf λ k => ?_
  rw [hfind']
  have hc := hcons k
  simp only [PartialRecord.attr] at hc
  cases hfind : r.find? k with
  | none =>
    have hrty : rty.find? k = .none := by
      cases hd : rty.find? k with
      | none => rfl
      | some qty => simpa [hfind] using List.all_eq_true.mp hdet.1 (k, qty) (Map.find?_mem_toList hd)
    simp only [Option.bind_none, absent_attribute_is_absent hinst hrty]
  | some s =>
    rw [hfind, Option.getD_some] at hc
    have hs := attach₂_all_find? hdet.2 hfind
    simp only [Option.bind_some]
    cases s with
    | value v => simp only [AttrState.asValueAt?, hc.value_inv]
    | absent => simp only [AttrState.asValueAt?, hc.absent_inv]
    | present | unknown => simp at hs
    | partialRecord r' =>
      -- by induction, the nested record folds to the nested concrete record
      obtain ⟨m₂, hm₂, hr'wf, hm₂wf, hcons'⟩ := hc.partialRecord_inv
      cases hd : rty.find? k <;>
        simp only [hd, Option.map_none, Option.map_some, Bool.false_eq_true] at hs
      split at hs <;> try simp only [Bool.false_eq_true] at hs
      rename_i qty _ rty' hqt
      rw [Option.some.injEq] at hqt
      obtain ⟨m', hfold⟩ : ∃ m', PartialRecord.asValues? r' rty' = .some m' :=
        ⟨_, by simp only [PartialRecord.asValues?, hs, ite_true]; rfl⟩
      have ih := as_values_eq hr'wf hm₂wf (instance_of_attribute_type hinst hd hqt hm₂) hcons' hfold
      unfold AttrState.asValueAt?
      simp [hqt, hfold, ih, hm₂]
termination_by sizeOf r
decreasing_by
  have := Data.Map.sizeOf_lt_of_find? hfind
  simp only [AttrState.partialRecord.sizeOf_spec] at this
  omega

/-! ### What TPE knows about attributes and tags -/

/-- What the declared type implies about an attribute holds of a record of that type. -/
theorem of_declared_consistent {a : Attr} (hinst : InstanceOfType env (.record m) (.record rty)) :
  AttrStateConsistent (AttrState.ofDeclared (rty.find? a)) (m.find? a)
:= by
  cases hd : rty.find? a with
  | none => simp [AttrState.ofDeclared, absent_attribute_is_absent hinst hd]
  | some qty =>
    cases qty with
    | optional => exact .unknown
    | required =>
      obtain ⟨v, hv⟩ := required_attribute_is_present hinst hd
      simp [AttrState.ofDeclared, hv]

/-- `resolveAttr` returns what `r` states, else what the declared type implies. -/
theorem resolve_attr_consistent {a : Attr} (hinst : InstanceOfType env (.record m) (.record rty))
  (hcons : PartialRecordConsistent r m) :
  AttrStateConsistent (r.resolveAttr a rty) (m.find? a)
:= by
  have hc := hcons a
  simp only [PartialRecord.resolveAttr]
  cases hv : r.attr a <;> rw [hv] at hc
  case unknown => exact of_declared_consistent hinst
  all_goals exact hc

/-- Actions have no attributes or tags. -/
theorem action_attrs_tags_empty {uid : EntityUID}
  (hwf : InstanceOfWellFormedEnvironment req es env) (hact : env.acts.contains uid) :
  es.attrsOrEmpty uid = Map.empty ∧ es.tagsOrEmpty uid = Map.empty
:= by
  obtain ⟨entry, hentry⟩ := Option.isSome_iff_exists.mp hact
  cases hd : es.find? uid with
  | none => simp [Entities.attrsOrEmpty, Entities.tagsOrEmpty, hd]
  | some d =>
    simp only [Entities.attrsOrEmpty, Entities.tagsOrEmpty, hd]
    rcases hwf.2.2.1 uid d hd with ⟨_, hets, _⟩ | ⟨ha, ht, _⟩
    · exact (wf_env_disjoint_ets_acts hwf.1 hets hentry).elim
    · exact ⟨ha, ht⟩

theorem entity_attr_consistent {uid : EntityUID} {a : Attr}
  (hwf : InstanceOfWellFormedEnvironment req es env) (href : EntitiesRefine es pes) :
  AttrStateConsistent (entityAttr env pes uid a) ((es.attrsOrEmpty uid).find? a)
:= by
  simp only [entityAttr]
  split
  case isTrue hact => simp [(action_attrs_tags_empty hwf hact).1]
  split
  case h_2 => simp
  case h_1 ped rty hped hrty =>
    obtain ⟨e, hfind, hattrs, _⟩ := href uid ped hped
    simp only [Entities.attrsOrEmpty, hfind]
    refine resolve_attr_consistent (r := ped.attrs.getD Map.empty)
      (well_typed_entity_attributes hwf hfind hrty) ?_
    cases hpa : ped.attrs <;> simp_all [PartialRecordConsistent, PartialRecord.attr]

theorem entity_tag_consistent {uid : EntityUID} {tag : Tag}
  (hwf : InstanceOfWellFormedEnvironment req es env) (href : EntitiesRefine es pes) :
  AttrStateConsistent (entityTag env pes uid tag) ((es.tagsOrEmpty uid).find? tag)
:= by
  simp only [entityTag]
  split
  case isTrue hact => simp [(action_attrs_tags_empty hwf hact).2]
  split
  case h_2 => simp
  case h_1 r htags =>
    simp only [PartialEntities.tags, PartialEntities.get, Option.bind_eq_some_iff] at htags
    obtain ⟨ped, hped, htags⟩ := htags
    obtain ⟨e, hfind, _, _, ht⟩ := href uid ped hped
    rw [htags, PartialIsValid.some_inv] at ht
    simpa [Entities.tagsOrEmpty, hfind] using ht tag

/-! ### Concrete lookups as `find?` -/

theorem getAttr_record_toOption {a : Attr} : (Spec.getAttr (.record m) a es).toOption = m.find? a
:= by
  simp only [Spec.getAttr, Spec.attrsOf, Except.bind_ok, Map.findOrErr]
  cases m.find? a <;> rfl

/-- A missing entity has no attributes. -/
theorem getAttr_entity_toOption {uid : EntityUID} {a : Attr} :
  (Spec.getAttr (.prim (.entityUID uid)) a es).toOption = (es.attrsOrEmpty uid).find? a
:= by
  simp only [Spec.getAttr, Spec.attrsOf, Entities.attrs, Entities.attrsOrEmpty,
    Map.findOrErr, bind, Except.bind]
  cases es.find? uid with
  | none => simp only [Except.toOption, Map.find?_empty]
  | some d => simp only; cases d.attrs.find? a <;> rfl

theorem getTag_toOption {uid : EntityUID} {t : Tag} :
  (Spec.getTag uid t es).toOption = (es.tagsOrEmpty uid).find? t
:= by
  simp only [Spec.getTag, Entities.tags, Entities.tagsOrEmpty, Map.findOrErr, bind, Except.bind]
  cases es.find? uid with
  | none => simp only [Except.toOption, Map.find?_empty]
  | some d => simp only; cases d.tags.find? t <;> rfl

/-- Whenever `has` succeeds, it agrees with whether reading the attribute does. -/
theorem hasAttr_eq_getAttr_isSome {v x : Value} {a : Attr} (h : Spec.hasAttr v a es = .ok x) :
  x = .prim (.bool (Spec.getAttr v a es).toOption.isSome)
:= by
  simp only [Spec.hasAttr, Spec.attrsOf] at h
  split at h <;> simp_all [getAttr_record_toOption, getAttr_entity_toOption, Map.contains]

/-! ### `residualState` is sound -/

section

variable {x : Residual} {a : Attr}
  (hwf : InstanceOfWellFormedEnvironment req es env)
  (href : RequestAndEntitiesRefine req es preq pes)
include hwf href

/--
If what TPE knows about `x` is sound, so is what it knows about `x`'s attribute
`a`. TPE only knows about attributes of records and entities, on which `has` succeeds.
-/
private theorem attrStateAt_sound_of
  (hwt : Residual.WellTyped env x)
  (ih : AttrStateConsistent (residualState env preq pes x) (x.evaluate req es).toOption) :
  attrStateAt env preq pes x a = .unknown ∨
  ∃ v, x.evaluate req es = .ok v ∧ (Spec.hasAttr v a es).isOk ∧
    AttrStateConsistent (attrStateAt env preq pes x a) (Spec.getAttr v a es).toOption
:= by
  simp only [attrStateAt]
  split
  case h_1 m hst =>
    refine .inr ⟨_, to_option_some.mp (hst ▸ ih).value_inv, rfl, ?_⟩
    rw [getAttr_record_toOption]
    cases m.find? a <;> constructor
  case h_2 uid hst =>
    refine .inr ⟨_, to_option_some.mp (hst ▸ ih).value_inv, rfl, ?_⟩
    rw [getAttr_entity_toOption]
    exact entity_attr_consistent hwf href.2
  case h_3 pr rty hst hty =>
    obtain ⟨m, hm, _, _, hcons⟩ := (hst ▸ ih).partialRecord_inv
    have hev := to_option_some.mp hm
    refine .inr ⟨_, hev, rfl, ?_⟩
    rw [getAttr_record_toOption]
    exact resolve_attr_consistent (hty ▸ residual_well_typed_is_sound hwf hwt hev) hcons
  case h_4 rty hst hty =>
    obtain ⟨v, hv⟩ := (hst ▸ ih).exists_inv rfl
    have hev := to_option_some.mp hv
    have hinst := hty ▸ residual_well_typed_is_sound hwf hwt hev
    obtain ⟨m, rfl⟩ := instance_of_record_type_is_record hinst
    refine .inr ⟨_, hev, rfl, ?_⟩
    rw [getAttr_record_toOption]
    exact of_declared_consistent hinst
  case h_5 => exact .inl rfl

/--
What `residualState` reports about `x` is true of the value `x` evaluates to, by
structural recursion mirroring `residualState`.
-/
theorem residualState_sound
  (x : Residual) (hwt : Residual.WellTyped env x) :
  AttrStateConsistent (residualState env preq pes x) (x.evaluate req es).toOption
:= by
  match x with
  | .val v ty =>
    simp [residualState, Residual.evaluate, Except.toOption]
  | .var .context ty =>
    have hcr := href.1.2.2.2.1
    cases hctx : preq.context <;> simp_all [residualState, Residual.evaluate, Except.toOption]
  | .getAttr x a ty =>
    have hwt' : Residual.WellTyped env x := by cases hwt <;> assumption
    simp only [residualState]
    rcases attrStateAt_sound_of (a := a) hwf href hwt' (residualState_sound x hwt') with
      h | ⟨v, hev, _, h⟩
    · simp [h]
    · simpa only [Residual.evaluate, hev, Except.bind_ok] using h
  | .binaryApp .getTag x₁ x₂ ty =>
    have ⟨hwt₁, hwt₂⟩ : Residual.WellTyped env x₁ ∧ Residual.WellTyped env x₂ := by
      cases hwt; constructor <;> assumption
    have ih₁ := residualState_sound x₁ hwt₁
    have ih₂ := residualState_sound x₂ hwt₂
    simp only [residualState]
    split
    case h_1 hst₁ hst₂ =>
      simp only [Residual.evaluate, to_option_some.mp (hst₁ ▸ ih₁).value_inv,
        to_option_some.mp (hst₂ ▸ ih₂).value_inv, Except.bind_ok, Spec.apply₂, getTag_toOption]
      exact entity_tag_consistent hwf href.2
    case h_2 => simp
  | .var .principal _ | .var .action _ | .var .resource _ | .binaryApp .add _ _ _
  | .binaryApp .sub _ _ _ | .binaryApp .mul _ _ _ | .binaryApp .eq _ _ _ | .binaryApp .mem _ _ _
  | .binaryApp .less _ _ _ | .binaryApp .lessEq _ _ _ | .binaryApp .contains _ _ _
  | .binaryApp .containsAll _ _ _ | .binaryApp .containsAny _ _ _ | .binaryApp .hasTag _ _ _
  | .ite _ _ _ _ | .and _ _ _ | .or _ _ _ | .unaryApp _ _ _
  | .hasAttr _ _ _ | .extHasAttr _ _ _ _ | .set _ _ | .record _ _ | .call _ _ _ | .error _ =>
    simp [residualState]

/-- What TPE knows about attribute `a` of `x` is true of reading it (at any type `ty`). -/
theorem attrStateAt_sound {ty : CedarType}
  (hwt : Residual.WellTyped env x) :
  AttrStateConsistent (attrStateAt env preq pes x a) ((x.getAttr a ty).evaluate req es).toOption
:= by
  rcases attrStateAt_sound_of (a := a) hwf href hwt (residualState_sound hwf href x hwt) with
    h | ⟨v, hev, _, h⟩
  · simp [h]
  · simpa only [Residual.evaluate, hev, Except.bind_ok] using h

/-- If TPE knows whether `x` has attribute `a`, then `has` agrees. -/
theorem hasAttr_of_state_known
  (hwt : Residual.WellTyped env x)
  (hne : attrStateAt env preq pes x a ≠ .unknown) :
  ∃ v, x.evaluate req es = .ok v ∧
    Spec.hasAttr v a es = .ok (.prim (.bool (attrStateAt env preq pes x a).exists?))
:= by
  rcases attrStateAt_sound_of (a := a) hwf href hwt (residualState_sound hwf href x hwt) with
    h | ⟨v, hev, hok, h⟩
  · simp_all
  refine ⟨v, hev, ?_⟩
  obtain ⟨y, hy⟩ := Except.isOk_iff_exists.mp hok
  rw [hy, hasAttr_eq_getAttr_isSome hy]
  generalize attrStateAt env preq pes x a = s at h hne ⊢
  generalize (Spec.getAttr v a es).toOption = o at h ⊢
  cases h <;> simp_all [AttrState.exists?]

end

/-! ### Reducing a residual to what TPE knows about its value -/

variable {s : AttrState} {ty : CedarType} {self : Residual}
  (hwf : InstanceOfWellFormedEnvironment req es env)
include hwf

/--
`stateToResidual` leaves `self` alone or replaces it by the value or error it is
known to evaluate to; folded partial records are identified by `as_values_eq`.
-/
private theorem stateToResidual_cases
  (hcons : AttrStateConsistent s (self.evaluate req es).toOption)
  (hwt : Residual.WellTyped env self) (hty : self.typeOf = ty) :
  stateToResidual s ty self = self ∨
  (stateToResidual s ty self = .error ty ∧ (self.evaluate req es).toOption = .none) ∨
  ∃ v, stateToResidual s ty self = .val v ty ∧ self.evaluate req es = .ok v
:= by
  cases s with
  | value v => simp [TPE.stateToResidual, to_option_some.mp hcons.value_inv]
  | absent => simp [TPE.stateToResidual, hcons.absent_inv]
  | present | unknown => simp [TPE.stateToResidual]
  | partialRecord pr =>
    simp only [TPE.stateToResidual]
    split
    case h_2 => simp
    case h_1 rty =>
    cases hf : PartialRecord.asValues? pr rty with
    | none => exact .inl rfl
    | some m' =>
      obtain ⟨m, hm, hrwf, hmwf, hc⟩ := hcons.partialRecord_inv
      have hev := to_option_some.mp hm
      simp [someOrSelf, as_values_eq hrwf hmwf (hty ▸ residual_well_typed_is_sound hwf hwt hev) hc hf, hev]

theorem stateToResidual_well_typed
  (hcons : AttrStateConsistent s (self.evaluate req es).toOption)
  (hwt : Residual.WellTyped env self) (hty : self.typeOf = ty) :
  Residual.WellTyped env (stateToResidual s ty self)
:= by
  rcases stateToResidual_cases hwf hcons hwt hty with h | ⟨h, _⟩ | ⟨v, h, hev⟩ <;> rw [h]
  · exact hwt
  · exact .error
  · exact .val (hty ▸ residual_well_typed_is_sound hwf hwt hev)

theorem stateToResidual_sound
  (hcons : AttrStateConsistent s (self.evaluate req es).toOption)
  (hwt : Residual.WellTyped env self) (hty : self.typeOf = ty) :
  ((stateToResidual s ty self).evaluate req es).toOption = (self.evaluate req es).toOption
:= by
  rcases stateToResidual_cases hwf hcons hwt hty with h | ⟨h, h'⟩ | ⟨v, h, hev⟩
  · rw [h]
  · rw [h, h']; simp only [Residual.evaluate, Except.toOption]
  · rw [h, hev]; simp only [Residual.evaluate, Except.toOption]

end Cedar.Thm
