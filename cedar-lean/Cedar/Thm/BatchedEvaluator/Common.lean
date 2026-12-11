import Cedar.TPE.Input
import Cedar.TPE.BatchedEvaluator
import Cedar.Spec
import Cedar.Thm.TPE.Input
import Cedar.Thm.TPE.Close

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
    exact ⟨data, hdata, λ _ => by simp [PartialRecord.attr, hattrs],
      .some _ rfl hanc.symm, λ _ => by simp [PartialRecord.attr, htags]⟩

/-- Holds because actions have no attributes or tags. -/
theorem action_entities_records_wf {env : TypeEnv} {req : Request} {es : Entities}
  (hwf : env.WellFormed) (hinst : InstanceOfSchema es env)
  (hctx : RecordsWF req.context) :
  ConcreteRecordsWF req es (actionEntities env.acts)
:= by
  refine ⟨hctx, λ uid d hd hsome => ?_⟩
  obtain ⟨ped, hfind⟩ := Option.isSome_iff_exists.mp hsome
  rw [actionEntities] at hfind
  have hmem := Data.Map.mem_make_mem_list (Data.Map.find?_mem_toList hfind)
  simp only [List.mem_map, Prod.mk.injEq] at hmem
  obtain ⟨p, hp, rfl, _⟩ := hmem
  have hact : env.acts.find? p.fst = .some p.snd :=
    (Data.Map.in_list_iff_find?_some hwf.2.1.1).mp hp
  rcases hinst.1 p.fst d hd with ⟨entry, hentry, _⟩ | ⟨hattrs, htags, _⟩
  · exact (wf_env_disjoint_ets_acts hwf hentry hact).elim
  · rw [hattrs, htags]
    refine ⟨.mk Map.wf_empty (λ _ _ h => by simp at h), λ _ hv => ?_⟩
    simp [Map.values, Map.empty, Map.toList] at hv

variable {m : Data.Map Attr Value} {rty : RecordType}

/-- What `partialRecordIsValid` guarantees about one attribute that `r` states. -/
private theorem partialRecordIsValid_find? {schema : Schema} {r : PartialRecord}
  {k : Attr} {s : AttrState}
  (h : partialRecordIsValid schema r rty = true) (hs : r.attrs.find? k = .some s) :
  ∃ qty, rty.find? k = .some qty ∧ (s = .absent → qty.isRequired = false) ∧
    (s ≠ .absent → attrStateIsValidAt schema s qty.getType = true)
:= by
  rw [partialRecordIsValid, Bool.and_eq_true] at h
  have hall := attach₂_all_find? h.2 hs
  split at hall <;> simp only [Bool.false_eq_true] at hall
  rename_i qty hd
  refine ⟨qty, hd, ?_, ?_⟩ <;> intro hs' <;> cases s <;> simp_all

theorem ofValue_ne_absent {v : Value} {ty : CedarType} : AttrState.ofValue v ty ≠ .absent := by
  unfold AttrState.ofValue
  split
  · split <;> simp
  · simp

mutual

/-- If a concrete value closed against `ty` is valid at `ty`, the value is an instance of `ty`. -/
theorem instanceOfType_of_ofValue_valid {schema : Schema} {v : Value} {ty : CedarType}
  (hrwf : ∀ m, v = .record m → RecordsWF m)
  (h : attrStateIsValidAt schema (AttrState.ofValue v ty) ty = true) :
  instanceOfType v ty schema = true
:= by
  unfold AttrState.ofValue at h
  split at h
  · split at h
    · simp only [attrStateIsValidAt] at h
      exact instanceOfType_of_ofConcrete_valid (hrwf _ rfl) h
    · simpa [attrStateIsValidAt] using h
  · simpa [attrStateIsValidAt] using h
termination_by sizeOf v

/-- If `ofConcrete m rty` is valid, `m` is an instance of `rty`: the `absent` entries
recover the "required attributes present" check, at every depth. -/
theorem instanceOfType_of_ofConcrete_valid {schema : Schema} {m : Map Attr Value} {rty : RecordType}
  (hrwf : RecordsWF m)
  (h : partialRecordIsValid schema (PartialRecord.ofConcrete m rty) rty = true) :
  instanceOfType (.record m) (.record rty) schema = true
:= by
  have hmwf := hrwf.wf
  have hval : ∀ k v, (k, v) ∈ m.toList → ∃ qty, rty.find? k = .some qty ∧
      instanceOfType v qty.getType schema = true := by
    intro k v hmem
    have hw := (Data.Map.in_list_iff_find?_some hmwf).mp hmem
    cases hd : rty.find? k with
    | none =>
      obtain ⟨_, hd', _⟩ := partialRecordIsValid_find? h (s := .value v)
        (by rw [ofConcrete_attrs_find?, hd, hw]; rfl)
      simp [hd] at hd'
    | some qty =>
      obtain ⟨_, hd', _, hv⟩ := partialRecordIsValid_find? h (s := AttrState.ofValue v qty.getType)
        (by rw [ofConcrete_attrs_find?, hd, hw])
      rw [hd] at hd'
      cases hd'
      have := Map.sizeOf_lt_of_find? hw
      exact ⟨qty, rfl, instanceOfType_of_ofValue_valid (λ _ hv => hrwf.find? (hv ▸ hw))
        (hv ofValue_ne_absent)⟩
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
      · have := partialRecordIsValid_find? h (s := .absent) (by rw [ofConcrete_attrs_find?, hd, hm])
        grind
      · simp [Map.contains, hm]
    · rfl
termination_by sizeOf m

end

theorem as_partial_request_refines {req : Request} {ctxTy : RecordType}
  (hwf : RecordsWF req.context) :
  RequestRefines req (req.asPartialRequest ctxTy) := by
  simp only [Request.asPartialRequest, RequestRefines, PartialEntityUID.asEntityUID, Option.map_some]
  constructor
  · apply PartialIsValid.some <;> rfl
  constructor
  · trivial
  constructor
  · apply PartialIsValid.some <;> rfl
  constructor
  · exact .partialRecord (by rw [PartialRecord.ofConcrete]; exact Map.make_wf _)
      hwf.wf (of_concrete_consistent hwf)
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

theorem find?_as_partial {es : Entities} {uid : EntityUID} :
  (Entities.asPartial es).find? uid = (es.find? uid).map (EntityData.asPartial · Map.empty .none)
:= by
  rw [Entities.asPartial]
  exact find?_map_values_with_key (m := es) (f := λ _ data => EntityData.asPartial data Map.empty .none)

/-- Without declared types, `asPartial` lists exactly the concrete attributes and tags. -/
theorem as_partial_empty_consistent {d : EntityData} :
  PartialRecordConsistent (d.asPartial Map.empty .none).attrs d.attrs ∧
  PartialRecordConsistent (d.asPartial Map.empty .none).tags d.tags
:= by
  constructor <;> intro a
  · simp only [EntityData.asPartial, PartialRecord.attr, ofConcrete_attrs_find?, Map.find?_empty]
    cases d.attrs.find? a <;> simp [PartialRecord.ofConcrete]
  · simp only [EntityData.asPartial, PartialRecord.attr, PartialRecord.ofConcreteTags,
      Map.find?_mapOnValues]
    cases d.tags.find? a <;> simp

theorem direct_request_and_entities_refine (req : Request) (es : Entities)
  (ctxTy : RecordType) (hwf : RecordsWF req.context) :
  RequestAndEntitiesRefine req es (req.asPartialRequest ctxTy) (Entities.asPartial es) := by
  constructor
  · exact as_partial_request_refines hwf
  · unfold EntitiesRefine
    intro uid data₂ h_find
    rw [find?_as_partial] at h_find
    obtain ⟨data₁, h_find₁, rfl⟩ := Option.map_eq_some_iff.mp h_find
    exact ⟨data₁, h_find₁, as_partial_empty_consistent.1, .some _ rfl rfl,
      as_partial_empty_consistent.2⟩

end Cedar.Thm
