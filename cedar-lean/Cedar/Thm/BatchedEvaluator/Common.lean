import Cedar.TPE.Input
import Cedar.TPE.BatchedEvaluator
import Cedar.Spec
import Cedar.Thm.TPE.Input

/-!
Shared definitions and lemmas for batched evaluator theorems.
-/

namespace Cedar.Thm

open Cedar.TPE
open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-- A well behaved entity loader refines the backing entity store on every requested slice.
(Loading every requested entity would only matter for convergence, which is not proven.) -/
abbrev EntityLoader.WellBehaved (ets : EntitySchema) (store: Entities) (loader: EntityLoader) : Prop :=
  ∀ s, EntitiesRefine store (SlicedEntities.asPartial ets (loader s))

/-- `Schema.environment?` carries the schema's entity and action types through unchanged. -/
theorem environment?_schema {schema : Schema} {pty rty : EntityType} {act : EntityUID}
  {env : TypeEnv} (h : schema.environment? pty rty act = .some env) :
  env.ets = schema.ets ∧ env.acts = schema.acts
:= by
  simp only [Schema.environment?] at h
  cases h_find : schema.acts.find? act <;>
    simp only [h_find, Option.bind_none_fun, Option.bind_some_fun, reduceCtorEq] at h
  split at h <;> simp only [reduceCtorEq, Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl⟩

theorem actionEntities_refines {env : TypeEnv} {es : Entities}
  (hwf : env.WellFormed) (hinst : InstanceOfSchema es env) :
  EntitiesRefine es (actionEntities env.acts)
:= by
  intro uid ped hfind
  rw [actionEntities] at hfind
  have hmem := Data.Map.mem_make_mem_list (Data.Map.find?_mem_toList hfind)
  simp only [List.mem_map, Prod.mk.injEq] at hmem
  obtain ⟨p, hp, huid, hped⟩ := hmem
  subst huid
  subst hped
  have hact : env.acts.find? p.fst = .some p.snd :=
    (Data.Map.in_list_iff_find?_some hwf.2.1.1).mp hp
  obtain ⟨data, hdata⟩ := hinst.2 p.fst p.snd hact
  rcases hinst.1 p.fst data hdata with hentity | haction
  · exfalso
    obtain ⟨entry, hentry, _⟩ := hentity
    refine hwf.2.1.2.2.1 p.fst ?_ ?_
    · show (env.acts.find? p.fst).isSome = true
      simp only [hact, Option.isSome_some]
    · show (env.ets.find? p.fst.ty).isSome = true
      simp only [hentry, Option.isSome_some]
  · obtain ⟨hattrs, htags, entry, hentry, hanc⟩ := haction
    have hentry' : entry = p.snd := by
      rw [hact] at hentry
      simpa only [Option.some.injEq] using hentry.symm
    subst hentry'
    exact ⟨data, hdata, .some _ rfl λ _ => .unknown, .some _ rfl hanc.symm, .some _ rfl λ _ => .unknown⟩

variable {m : Data.Map Attr Value} {rty : RecordType}

/-- `ofConcrete` states what is in `m`, and `absent` for what is declared but not in `m`. -/
theorem ofConcrete_find? {a : Attr} :
  (PartialRecord.ofConcrete m rty).find? a
    = match m.find? a with
      | .some v => .some (.value v)
      | .none   => if (rty.find? a).isSome then .some .absent else .none
:= by
  rw [PartialRecord.ofConcrete, Map.make_find?_eq_list_find?, List.find?_append,
    List.find?_map, List.find?_filterMap, Map.find?_eq_toList_find? rty]
  cases hm : m.find? a with
  | some v =>
    rw [Map.find?_eq_toList_find?] at hm
    obtain ⟨kv, hkv, rfl⟩ := Option.map_eq_some_iff.mp hm
    simp [hkv, (by simpa using List.find?_some hkv : kv.fst = a), Function.comp_def]
  | none =>
    have hl : m.toList.find? (·.fst == a) = none := by
      simpa [Map.find?_eq_toList_find?] using hm
    have hp : (λ x : Attr × QualifiedType => Option.any (·.fst == a)
        (if (m.find? x.fst).isSome then none else some (x.fst, AttrState.absent))) = (·.fst == a) := by
      funext x; split <;> by_cases hx : x.fst = a <;> simp_all
    cases hr : rty.toList.find? (·.fst == a) with
    | none => simp [hl, hp, hr, Function.comp_def]
    | some kv => simp [hl, hp, hr, hm, Function.comp_def, (by simpa using List.find?_some hr : kv.fst = a)]

/-- `ofConcrete m rty` claims nothing about `m` that isn't true. -/
theorem of_concrete_consistent :
  PartialRecordConsistent (PartialRecord.ofConcrete m rty) m
:= by
  intro a
  simp only [PartialRecord.attr, ofConcrete_find?]
  cases m.find? a with
  | none => simp only; split <;> simp
  | some v => simp

/-- `ofConcreteTags m` claims nothing about `m` that isn't true. -/
theorem of_concrete_tags_consistent {m : Data.Map Tag Value} :
  PartialRecordConsistent (PartialRecord.ofConcreteTags m) m
:= by
  intro a
  simp only [PartialRecord.attr, PartialRecord.ofConcreteTags, Map.find?_mapOnValues]
  cases m.find? a <;> constructor

/-- What `partialRecordIsValid` guarantees about one attribute that `r` states. -/
private theorem partialRecordIsValid_find? {schema : Schema} {r : PartialRecord}
  {k : Attr} {s : AttrState}
  (h : partialRecordIsValid schema r rty = true) (hs : r.find? k = .some s) :
  ∃ qty, rty.find? k = .some qty ∧ (s = .absent → qty.isRequired = false) ∧
    (∀ v, s = .value v → instanceOfType v qty.getType schema = true)
:= by
  rw [partialRecordIsValid] at h
  have hall := attach₂_all_find? h hs
  split at hall <;> simp only [Bool.false_eq_true] at hall
  rename_i qty hd
  grind [attrStateIsValidAt]

/-- If `ofConcrete m rty` is valid, `m` is an instance of `rty`: the `absent` entries
recover the "required attributes present" check. -/
theorem instanceOfType_of_ofConcrete_valid {schema : Schema}
  (hmwf : m.WellFormed)
  (h : partialRecordIsValid schema (PartialRecord.ofConcrete m rty) rty = true) :
  instanceOfType (.record m) (.record rty) schema = true
:= by
  have hval : ∀ k v, (k, v) ∈ m.toList → ∃ qty, rty.find? k = .some qty ∧
      instanceOfType v qty.getType schema = true := by
    intro k v hmem
    have hw := (Data.Map.in_list_iff_find?_some hmwf).mp hmem
    obtain ⟨qty, hd, _, hv⟩ := partialRecordIsValid_find? h (by rw [ofConcrete_find?, hw])
    exact ⟨qty, hd, hv v rfl⟩
  simp only [instanceOfType, Bool.and_eq_true, List.all_eq_true]
  refine ⟨⟨λ (k, v) hmem => ?_, λ ⟨(k, v), _⟩ hmem => ?_⟩, λ (k, _) _ => ?_⟩
  · obtain ⟨_, hd, _⟩ := hval k v hmem
    simp [Map.contains, hd]
  · obtain ⟨_, hd, hv⟩ := hval k v (List.mem_attach₂_iff.mp hmem)
    simpa [hd] using hv
  · simp only [requiredAttributePresent]
    split
    · rename_i qty hd
      cases hm : m.find? k
      · have := partialRecordIsValid_find? h (by rw [ofConcrete_find?, hm, hd]; rfl)
        grind
      · simp [Map.contains, hm]
    · rfl

theorem as_partial_request_refines {req : Request} {ctxTy : RecordType}
  (hwf : req.context.WellFormed) :
  RequestRefines req (req.asPartialRequest ctxTy) := by
  simp only [Request.asPartialRequest, RequestRefines, PartialEntityUID.asEntityUID, Option.map_some]
  constructor
  · apply PartialIsValid.some <;> rfl
  constructor
  · trivial
  constructor
  · apply PartialIsValid.some <;> rfl
  constructor
  · exact .some _ rfl (.partialRecord (Map.make_wf _) hwf of_concrete_consistent)
  constructor <;> trivial

theorem any_refines_empty_entities :
  EntitiesRefine es Data.Map.empty := by
  simp only [EntitiesRefine, Data.Map.empty, Data.Map.find?, Map.toList]
  intro a e₂ h₁
  contradiction

theorem entities_refine_append (es : Entities) (m1 m2 : PartialEntities) :
  EntitiesRefine es m1 → EntitiesRefine es m2 → EntitiesRefine es (m2 ++ m1) := by
  intro h1 h2
  unfold EntitiesRefine
  intro a e₂ h_find
  rw [Map.find?_append] at h_find
  cases h_case : m2.find? a with
  | some e₂' =>
    have h_eq : e₂ = e₂' := by
      rw [h_case] at h_find
      simp only [Option.some_or, Option.some.injEq] at h_find
      rw [h_find]
    rw [h_eq]
    exact h2 a e₂' h_case
  | none =>
    have h_find1 : m1.find? a = some e₂ := by
      rw [h_case] at h_find
      simp only [Option.none_or] at h_find
      rw [h_find]
    exact h1 a e₂ h_find1

theorem find?_as_partial {ets : EntitySchema} {es : Entities} {uid : EntityUID} :
  (Entities.asPartial ets es).find? uid
    = (es.find? uid).map (EntityData.asPartial · (attrsOrEmpty ets uid.ty))
:= by
  rw [Map.find?_eq_toList_find?, Map.find?_eq_toList_find? es]
  simp only [Entities.asPartial, Map.toList_mk_id, List.find?_map]
  cases hf : es.toList.find? (·.fst == uid) with
  | none => simp [hf, Function.comp_def]
  | some kv => simp [hf, (by simpa using List.find?_some hf : kv.fst = uid), Function.comp_def]

theorem direct_request_and_entities_refine (ets : EntitySchema) (req : Request) (es : Entities)
  (ctxTy : RecordType) (hwf : req.context.WellFormed) :
  RequestAndEntitiesRefine req es (req.asPartialRequest ctxTy) (Entities.asPartial ets es) := by
  constructor
  · exact as_partial_request_refines hwf
  · unfold EntitiesRefine
    intro uid data₂ h_find
    rw [find?_as_partial] at h_find
    obtain ⟨data₁, h_find₁, h_eq⟩ := Option.map_eq_some_iff.mp h_find
    exists data₁
    exact ⟨h_find₁,
           by simp [← h_eq, EntityData.asPartial, of_concrete_consistent],
           by rw [← h_eq]; apply PartialIsValid.some <;> rfl,
           by simp [← h_eq, EntityData.asPartial, of_concrete_tags_consistent]⟩

end Cedar.Thm
