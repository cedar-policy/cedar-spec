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

import Cedar.TPE.Input
import Cedar.Thm.TPE.State

/-!
Applying the schema to partial inputs (`PartialRecord.close` and friends) only adds information
that is true of every concrete input that is consistent with the partial input and valid for the
schema.
-/

namespace Cedar.Thm

open Cedar.Data
open Cedar.Spec
open Cedar.Validation
open Cedar.TPE

/--
Lookup in a map built the way `close` and `ofConcrete` build theirs: an entry per declared
attribute, followed by `L`. A declared attribute's entry wins because `Map.make` keeps the first
entry for each key.
-/
theorem find?_make_declared_append {β} {rty : RecordType} {g : Attr × QualifiedType → Attr × β}
  {L : List (Attr × β)} {a : Attr} (hg : ∀ p, (g p).fst = p.fst) :
  (Map.make (rty.toList.map g ++ L)).find? a =
    match rty.toList.find? (·.fst == a) with
    | .some p => .some (g p).snd
    | .none   => (L.find? (·.fst == a)).map Prod.snd
:= by
  rw [Map.make_find?_eq_list_find?, List.find?_append, List.find?_map]
  have : ((·.fst == a) ∘ g) = (·.fst == a) := by funext p; simp [hg]
  rw [this]
  cases rty.toList.find? (·.fst == a) <;> rfl

/-- What closing `r` against `rty` states about attribute `a`. -/
theorem close_attrs_find? {r : PartialRecord} {rty : RecordType} {a : Attr} :
  (r.close rty).attrs.find? a =
    match rty.find? a with
    | .some qty => .some (match r.attrs.find? a with
      | .some s => if s.isUnknown && qty.isRequired then .present else s.close qty.getType
      | .none   => if r.closed then .absent else AttrState.ofDeclared (.some qty))
    | .none     => r.attrs.find? a
:= by
  rw [PartialRecord.close]; dsimp only
  rw [find?_make_declared_append (by intro ⟨_, _⟩; rfl), Map.find?_eq_toList_find? rty,
    Map.find?_eq_toList_find? r.attrs]
  cases hr : rty.toList.find? (·.fst == a) with
  | none => rfl
  | some kv =>
    obtain rfl : kv.fst = a := by simpa using List.find?_some hr
    simp only [Option.map_some, ← Map.find?_eq_toList_find?]
    split <;> simp_all

/-- What `ofConcrete m rty` states about attribute `a`. -/
theorem ofConcrete_attrs_find? {m : Map Attr Value} {rty : RecordType} {a : Attr} :
  (PartialRecord.ofConcrete m rty).attrs.find? a =
    match rty.find? a with
    | .some qty => .some (match m.find? a with
      | .some v => AttrState.ofValue v qty.getType
      | .none   => .absent)
    | .none     => (m.find? a).map .value
:= by
  rw [PartialRecord.ofConcrete]; dsimp only
  rw [find?_make_declared_append (by intro ⟨_, _⟩; rfl), Map.find?_eq_toList_find? rty,
    Map.find?_eq_toList_find? m, List.find?_map]
  cases hr : rty.toList.find? (·.fst == a) with
  | none => simp [Function.comp_def]
  | some kv =>
    obtain rfl : kv.fst = a := by simpa using List.find?_some hr
    simp only [Option.map_some, ← Map.find?_eq_toList_find?]
    split <;> simp_all

mutual

/-- A concrete value, closed against a type, is consistent with itself. -/
theorem ofValue_consistent {v : Value} {ty : CedarType} (h : ∀ m, v = .record m → RecordsWF m) :
  AttrStateConsistent (AttrState.ofValue v ty) (.some v)
:= by
  unfold AttrState.ofValue
  split
  · rename_i m rty
    split
    · have h := h m rfl
      exact .partialRecord (by rw [PartialRecord.ofConcrete]; exact Map.make_wf _)
        h.wf (of_concrete_consistent h)
    · exact .value
  · exact .value
termination_by sizeOf v

/-- `ofConcrete m rty` claims nothing about `m` that isn't true. -/
theorem of_concrete_consistent {m : Map Attr Value} {rty : RecordType}
  (h : RecordsWF m) :
  PartialRecordConsistent (PartialRecord.ofConcrete m rty) m
:= by
  intro a
  simp only [PartialRecord.attr, ofConcrete_attrs_find?]
  cases rty.find? a <;> cases hf : m.find? a <;> simp
  case some.some v =>
    have := Map.sizeOf_lt_of_find? hf
    exact ofValue_consistent λ _ hv => h.find? (hv ▸ hf)
  case none.none => simp [PartialRecord.ofConcrete]
termination_by sizeOf m

end

theorem close_wf {r : PartialRecord} {rty : RecordType} : (r.close rty).attrs.WellFormed := by
  rw [PartialRecord.close]; exact Map.make_wf _

variable {env : TypeEnv}

mutual

/-- Closing `s` against the type of the value it describes keeps it consistent with that value. -/
theorem attr_state_close_consistent {s : AttrState} {o : Option Value} {ty : CedarType}
  (hc : AttrStateConsistent s o) (hty : ∀ v, o = .some v → InstanceOfType env v ty)
  (hwf : ∀ m, o = .some (.record m) → RecordsWF m) :
  AttrStateConsistent (s.close ty) o
:= by
  cases s with
  | partialRecord r =>
    cases ty with
    | record rty =>
      obtain ⟨m, rfl, _, hmwf, hcons⟩ := hc.partialRecord_inv
      rw [AttrState.close]
      exact .partialRecord close_wf hmwf
        (partial_record_close_consistent hcons (hty _ rfl) (hwf m rfl))
    | _ => rw [AttrState.close] <;> first | exact hc | simp
  | value v =>
    obtain rfl := hc.value_inv
    rw [AttrState.close]
    exact ofValue_consistent λ m hv => hwf m (hv ▸ rfl)
  | _ => rw [AttrState.close] <;> first | exact hc | simp
termination_by sizeOf s

/--
Closing only adds what `rty` implies about the attributes `r` does not list, which is true of any
record of type `rty`.
-/
theorem partial_record_close_consistent {r : PartialRecord} {m : Map Attr Value} {rty : RecordType}
  (hc : PartialRecordConsistent r m) (hinst : InstanceOfType env (.record m) (.record rty))
  (hvs : RecordsWF m) :
  PartialRecordConsistent (r.close rty) m
:= by
  intro a
  have hca := hc a
  simp only [PartialRecord.attr] at hca ⊢
  rw [close_attrs_find?]
  cases hd : rty.find? a <;> cases hf : r.attrs.find? a <;> simp only [hf] at hca
  case none.none =>
    simp [PartialRecord.close, absent_attribute_is_absent hinst hd]
  case none.some s => simpa [hf] using hca
  case some.none qty =>
    simp only [Option.getD_some]
    cases hcl : r.closed
    · simpa [hd] using of_declared_consistent (a := a) hinst
    · simpa [hcl] using hca
  case some.some qty s =>
    have := Data.Map.sizeOf_lt_of_find? hf
    simp only [Option.getD_some]
    split
    · -- a required attribute of a record that exists is present
      rename_i hreq
      cases qty with
      | optional => simp [Qualified.isRequired] at hreq
      | required aty =>
        obtain ⟨v, hv⟩ := required_attribute_is_present hinst hd
        simp [hv]
    exact attr_state_close_consistent hca (λ v hv => instance_of_attribute_type hinst hd rfl hv)
      (λ _ hv => hvs.find? hv)
termination_by sizeOf r
decreasing_by
  rcases r with ⟨⟨_⟩, _⟩
  simp only [PartialRecord.mk.sizeOf_spec, Data.Map.mk.sizeOf_spec] at *
  omega

end

/-- Closing the records in tag values keeps the tags consistent with tags of that type. -/
theorem partial_record_close_values_consistent {r : PartialRecord} {m : Map Tag Value} {ty : CedarType}
  (hc : PartialRecordConsistent r m) (hty : ∀ v ∈ m.values, InstanceOfType env v ty)
  (hvs : ∀ m', .record m' ∈ m.values → RecordsWF m') :
  PartialRecordConsistent { r with attrs := r.attrs.mapOnValues (AttrState.close · ty) } m
:= by
  intro a
  have hca := hc a
  simp only [PartialRecord.attr, Map.find?_mapOnValues] at hca ⊢
  cases hf : r.attrs.find? a <;> simp only [hf, Option.map_none, Option.map_some,
    Option.getD_none, Option.getD_some] at hca ⊢
  · exact hca
  · exact attr_state_close_consistent hca
      (λ v hv => hty v (Map.find?_some_implies_in_values hv))
      (λ m' hv => hvs m' (Map.find?_some_implies_in_values hv))

theorem find?_close {pes : PartialEntities} {ets : EntitySchema} {uid : EntityUID} :
  (pes.close ets).find? uid
    = (pes.find? uid).map λ d => match ets.find? uid.ty with
      | .some entry => d.close entry
      | .none       => d
:= by
  rw [PartialEntities.close]
  exact find?_map_values_with_key (m := pes) (f := (λ uid d => match ets.find? uid.ty with | .some entry => d.close entry | .none => d))

/-- The tags of an entity in a valid store have the declared tag type. -/
theorem well_typed_entity_tags {req : Request} {es : Entities} {uid : EntityUID} {d : EntityData}
  {entry : EntitySchemaEntry} {tty : CedarType}
  (hwf : InstanceOfWellFormedEnvironment req es env)
  (hd : es.find? uid = some d) (hentry : env.ets.find? uid.ty = some entry)
  (htags : entry.tags? = some tty) :
  ∀ v ∈ d.tags.values, InstanceOfType env v tty
:= by
  rcases hwf.2.2.1 uid d hd with ⟨entry', hentry', _, _, _, ht⟩ | ⟨_, _, _, hact, _⟩
  · rw [hentry] at hentry'
    cases hentry'
    simpa [InstanceOfEntityTags, htags] using ht
  · exact (wf_env_disjoint_ets_acts hwf.1 hentry hact).elim

/--
Applying the schema to partial inputs that a valid concrete request and store refine yields
partial inputs that they still refine.
-/
theorem close_refines {req : Request} {es : Entities} {preq : PartialRequest} {pes : PartialEntities}
  (hwf : InstanceOfWellFormedEnvironment req es env)
  (hrwf : ConcreteRecordsWF req es pes)
  (href : RequestAndEntitiesRefine req es preq pes) :
  RequestAndEntitiesRefine req es (preq.close env) (pes.close env.ets)
:= by
  obtain ⟨⟨hp, ha, hr, hctx, hpty, hrty⟩, hes⟩ := href
  refine ⟨⟨hp, ha, hr, ?_, hpty, hrty⟩, ?_⟩
  · simp only [PartialRequest.close]
    obtain ⟨m, hm, _, hmwf, hcons⟩ := hctx.partialRecord_inv
    simp only [Option.some.injEq, Value.record.injEq] at hm
    subst hm
    exact .partialRecord close_wf
      hmwf (partial_record_close_consistent hcons hwf.2.1.2.2.2 hrwf.1)
  · intro uid d hfind
    rw [find?_close] at hfind
    obtain ⟨d₀, hd₀, rfl⟩ := Option.map_eq_some_iff.mp hfind
    obtain ⟨e, he, hattrs, hanc, htags⟩ := hes uid d₀ hd₀
    refine ⟨e, he, ?_⟩
    have hewf := hrwf.2 uid e he (by simp [hd₀])
    cases hentry : env.ets.find? uid.ty with
    | none => exact ⟨hattrs, hanc, htags⟩
    | some entry =>
      simp only [PartialEntityData.close]
      refine ⟨?_, hanc, ?_⟩
      · exact partial_record_close_consistent hattrs
          (well_typed_entity_attributes hwf he (by simp [EntitySchema.attrs?, hentry]))
          hewf.1
      · cases htty : entry.tags? with
        | none => exact htags
        | some tty =>
          exact partial_record_close_values_consistent htags
            (well_typed_entity_tags hwf he hentry htty) hewf.2

end Cedar.Thm
