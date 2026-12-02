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

public import Cedar.Thm.Validation.Relational.Request
public import Cedar.Validation.Relational.Entities
import Batteries.Data.List.Lemmas
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Entities
import all Cedar.Spec.Value
import all Cedar.Validation.EnvironmentValidator
import all Cedar.Validation.RequestEntityValidator
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # `ValidEntities` characterizes `validateEntities` -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-! ## Helpers -/

private theorem beq_empty_iff {α β : Type} [DecidableEq α] [DecidableEq β] {m : Map α β} :
    (m == Map.empty) = true ↔ m = .mk [] := by
  simp [Map.empty]

/-! ## Standard and enumerated entities -/

theorem ancestorsAllowed_iff {ets : EntitySchema} {acts : ActionSchema} {ancTys : Set EntityType}
    (hndE : (ets.toList.map Prod.fst).Nodup) (hndA : (acts.toList.map Prod.fst).Nodup) :
    ∀ {ancs : List EntityUID}, AncestorsAllowed ets acts ancTys ancs ↔
      ancs.all (fun a => ancTys.contains a.ty && instanceOfEntityType a a.ty ⟨ets, acts⟩) = true
  | [] => ⟨fun _ => by simp, fun _ => .nil _ _ _⟩
  | ⟨ety, eid⟩ :: ancs => by
    rw [List.all_cons, Bool.and_eq_true, ← ancestorsAllowed_iff hndE hndA, Bool.and_eq_true,
      instanceOfEntityType_iff hndE hndA, ← setContains_iff_contains]
    exact ⟨fun (.cons _ _ _ _ _ _ hs hv hrest) => ⟨⟨hs, rfl, hv⟩, hrest⟩,
      fun ⟨⟨hs, _, hv⟩, hrest⟩ => .cons _ _ _ _ _ _ hs hv hrest⟩

theorem tagValuesInstance_iff {ets : EntitySchema} {acts : ActionSchema} {ty : CedarType}
    (hndE : (ets.toList.map Prod.fst).Nodup) (hndA : (acts.toList.map Prod.fst).Nodup)
    (hty : TyWf ty) :
    ∀ {tags : List (Tag × Value)}, TagValuesInstance ets acts tags ty ↔
      (Map.mk tags).values.all (instanceOfType · ty ⟨ets, acts⟩) = true
  | [] => ⟨fun _ => by simp [Map.values], fun _ => .nil _ _ _⟩
  | (k, v) :: tags => by
    have ih := tagValuesInstance_iff hndE hndA hty (tags := tags)
    simp only [Map.values, Map.toList, List.map_cons, List.all_cons, Bool.and_eq_true] at ih ⊢
    rw [← ih, ← instanceOfType_iff hndE hndA v hty]
    exact ⟨fun (.cons _ _ _ _ _ _ hv hrest) => ⟨hv, hrest⟩,
      fun ⟨hv, hrest⟩ => .cons _ _ _ _ _ _ hv hrest⟩

theorem tagsInstance_iff {env : TypeEnv} {data : EntityData} {ancTys : Set EntityType}
    {attrTys : RecordType} {tagTy : Option CedarType}
    (hndE : (env.ets.toList.map Prod.fst).Nodup) (hndA : (env.acts.toList.map Prod.fst).Nodup)
    (hty : ∀ ty, tagTy = some ty → TyWf ty) :
    TagsInstance env.ets env.acts data.tags tagTy ↔
      instanceOfSchema.instanceOfEntityTags env data (.standard ⟨ancTys, attrTys, tagTy⟩) = true := by
  obtain ⟨attrs, ancs, ⟨tags⟩⟩ := data
  simp only [instanceOfSchema.instanceOfEntityTags, EntitySchemaEntry.tags?, TypeEnv.schema]
  cases tagTy with
  | some ty =>
    rw [← tagValuesInstance_iff hndE hndA (hty ty rfl)]
    exact ⟨fun (.some _ _ _ _ h) => h, .some _ _ _ _⟩
  | none =>
    rw [beq_empty_iff]
    exact ⟨fun (.none _ _) => rfl, fun h => h ▸ .none _ _⟩

/-- A standard entity's schema entry is found under the entity's type. -/
theorem standard_attrs?_tags? {ets : EntitySchema} {ety : EntityType} {ancTys attrTys tagTy}
    (hndE : (ets.toList.map Prod.fst).Nodup)
    (hmc : MapContains ety (EntitySchemaEntry.standard ⟨ancTys, attrTys, tagTy⟩) ets) :
    ets.attrs? ety = some attrTys ∧ ets.tags? ety = some tagTy := by
  have hf := mapContains_find?_nodup hmc hndE
  simp [EntitySchema.attrs?, EntitySchema.tags?, hf, EntitySchemaEntry.attrs,
    EntitySchemaEntry.tags?]

theorem record_instance_empty_iff {ets : EntitySchema} {acts : ActionSchema}
    {attrs : Map Attr Value} :
    instanceOfType (.record attrs) (.record Map.empty) ⟨ets, acts⟩ = true ↔ attrs = .mk [] := by
  obtain ⟨avs⟩ := attrs
  rw [Map.empty, instanceOfType_record_iff (rty := []) (by simp)]
  constructor
  · rintro ⟨h, -⟩
    cases avs with
    | nil => rfl
    | cons p _ =>
      obtain ⟨_, hmc, _⟩ := h p (List.mem_cons_self ..)
      cases hmc
  · rintro ⟨⟩
    simp

private theorem set_all_empty_iff {α : Type} {f : α → Bool} {s : Set α}
    (hf : ∀ a, f a = false) : s.all f = true ↔ s = .mk [] := by
  obtain ⟨l⟩ := s
  cases l with
  | nil => simp [Set.all, Set.elts]
  | cons a _ => simp [Set.all, Set.elts, hf a]

/-- `InstanceOfEntitySchemaEntry` agrees with `instanceOfEntitySchemaEntry` for the entry found
    under the entity's type. -/
theorem instanceOfEntitySchemaEntry_iff {env : TypeEnv} {uid : EntityUID} {data : EntityData}
    {entry : EntitySchemaEntry} (hwf : EnvAssumptions env)
    (hmc : MapContains uid.ty entry env.ets) :
    InstanceOfEntitySchemaEntry env.ets env.acts uid data entry ↔
      instanceOfSchema.instanceOfEntitySchemaEntry env uid data entry = .ok () := by
  have hndE := hwf.ets_keys_nodup
  have hndA := hwf.acts_keys_nodup
  simp only [instanceOfSchema.instanceOfEntitySchemaEntry, ite_error_eq_ok_iff, and_true]
  cases entry with
  | standard sentry =>
    obtain ⟨ancTys, attrTys, tagTy⟩ := sentry
    obtain ⟨hattrs, htags⟩ := standard_attrs?_tags? hndE hmc
    have hwfa : TyWf (.record attrTys) := hwf.attrs_tyWf hattrs
    have hwft : ∀ ty, tagTy = some ty → TyWf ty := fun _ h => hwf.tags_tyWf (h ▸ htags)
    rw [← tagsInstance_iff hndE hndA hwft]
    obtain ⟨ets, acts, reqty⟩ := env
    obtain ⟨attrs, ancs, tags⟩ := data
    simp only [EntitySchemaEntry.isValidEntityEID, EntitySchemaEntry.attrs,
      EntitySchemaEntry.ancestors, true_and, Set.all, TypeEnv.schema] at *
    rw [← instanceOfType_iff hndE hndA _ hwfa, ← ancestorsAllowed_iff hndE hndA]
    exact ⟨fun (.standard _ _ _ _ _ _ _ _ _ ha hanc ht) => ⟨ha, hanc, ht⟩,
      fun ⟨ha, hanc, ht⟩ => .standard _ _ _ _ _ _ _ _ _ ha hanc ht⟩
  | enum eids =>
    obtain ⟨ets, acts, reqty⟩ := env
    obtain ⟨attrs, ancs, tags⟩ := data
    obtain ⟨ety, eid⟩ := uid
    simp only [instanceOfSchema.instanceOfEntityTags, TypeEnv.schema,
      EntitySchemaEntry.isValidEntityEID, EntitySchemaEntry.attrs,
      EntitySchemaEntry.ancestors, EntitySchemaEntry.tags?, record_instance_empty_iff,
      beq_empty_iff, Set.empty]
    rw [set_all_empty_iff (fun a => by simp [Set.contains, Set.elts]), ← setContains_iff_contains]
    refine ⟨fun (.enum _ _ _ _ _ hs) => ⟨hs, rfl, rfl, rfl⟩, ?_⟩
    rintro ⟨hs, rfl, rfl, rfl⟩
    exact .enum _ _ _ _ _ hs

/-! ## Action entities -/

/-- `InstanceOfActionSchemaEntry` agrees with `instanceOfActionSchemaEntry`. -/
theorem instanceOfActionSchemaEntry_iff {env : TypeEnv} {uid : EntityUID} {data : EntityData}
    (hndA : (env.acts.toList.map Prod.fst).Nodup) :
    InstanceOfActionSchemaEntry env.acts uid data ↔
      instanceOfSchema.instanceOfActionSchemaEntry env uid data = .ok () := by
  obtain ⟨attrs, ancs, tags⟩ := data
  simp only [instanceOfSchema.instanceOfActionSchemaEntry, ite_error_eq_ok_iff]
  simp only [beq_empty_iff]
  constructor
  · intro (.mk _ _ entry hmc)
    simp [mapContains_find?_nodup hmc hndA]
  · rintro ⟨rfl, rfl, h⟩
    split at h
    · next entry hf =>
      obtain rfl : ancs = entry.ancestors := beq_iff_eq.mp (ite_error_eq_ok_iff.mp h).1
      exact .mk _ _ _ (find?_mapContains hf)
    · nomatch h

/-- `InstanceOfSchemaEntry` agrees with `instanceOfSchemaEntry`. -/
theorem instanceOfSchemaEntry_iff {env : TypeEnv} {uid : EntityUID} {data : EntityData}
    (hwf : EnvAssumptions env) :
    InstanceOfSchemaEntry env.ets env.acts uid data ↔
      instanceOfSchema.instanceOfSchemaEntry env uid data = .ok () := by
  have hndE := hwf.ets_keys_nodup
  cases hf : env.ets.find? uid.ty with
  | some entry =>
    simp only [instanceOfSchema.instanceOfSchemaEntry, hf,
      ← instanceOfEntitySchemaEntry_iff hwf (find?_mapContains hf)]
    refine ⟨fun h => ?_, .entity _ _ _ _ _ (find?_mapContains hf)⟩
    cases h with
    | entity _ hmc h =>
      cases (mapContains_find?_nodup hmc hndE).symm.trans hf
      exact h
    | action hn _ => cases (mapNotContainsKey_find? hn).symm.trans hf
  | none =>
    simp only [instanceOfSchema.instanceOfSchemaEntry, hf,
      ← instanceOfActionSchemaEntry_iff hwf.acts_keys_nodup]
    refine ⟨fun h => ?_, .action _ _ _ _ (mapNotContainsKey_of_find?_none hf)⟩
    cases h with
    | entity _ hmc _ => cases (mapContains_find?_nodup hmc hndE).symm.trans hf
    | action _ h => exact h

/-! ## Entity stores -/

theorem entityEntriesInstance_iff {ets : EntitySchema} {acts : ActionSchema} :
    ∀ {es : List (EntityUID × EntityData)}, EntityEntriesInstance ets acts es ↔
      ∀ p ∈ es, InstanceOfSchemaEntry ets acts p.1 p.2 :=
  list_rel_iff_forall (.nil _ _) fun (_, _) _ =>
    ⟨fun (.cons _ _ _ _ _ h hrest) => ⟨h, hrest⟩, fun ⟨h, hrest⟩ => .cons _ _ _ _ _ h hrest⟩

theorem actionsExist_iff {entities : Entities} :
    ∀ {acs : List (EntityUID × ActionSchemaEntry)}, ActionsExist entities acs ↔
      ∀ p ∈ acs, entities.contains p.1 = true :=
  list_rel_iff_forall (.nil _) fun (_, _) _ => by
    rw [map_contains_iff_mapContains]
    exact ⟨fun (.cons _ _ _ _ _ hmc hrest) => ⟨⟨_, hmc⟩, hrest⟩,
      fun ⟨⟨_, hmc⟩, hrest⟩ => .cons _ _ _ _ _ hmc hrest⟩

/-- `InstanceOfSchema` agrees with `instanceOfSchema` on an environment satisfying
    `EnvAssumptions`. -/
theorem instanceOfSchema_iff {env : TypeEnv} {entities : Entities} (hwf : EnvAssumptions env) :
    InstanceOfSchema env.ets env.acts entities ↔ instanceOfSchema entities env = .ok () := by
  obtain ⟨es⟩ := entities
  simp only [instanceOfSchema, bind_unit_ok_iff, forM_ok_iff]
  have hents : EntityEntriesInstance env.ets env.acts es ↔
      ∀ p ∈ (Map.mk es).toList, instanceOfSchema.instanceOfSchemaEntry env p.1 p.2 = .ok () := by
    rw [entityEntriesInstance_iff]
    exact forall₂_congr fun p _ => instanceOfSchemaEntry_iff hwf
  have hacts : ActionsExist (.mk es) env.acts.toList ↔
      ∀ p ∈ env.acts.toList, instanceOfSchema.actionExists (.mk es) p.1 = .ok () := by
    rw [actionsExist_iff]
    exact forall₂_congr fun p _ => by simp [instanceOfSchema.actionExists]
  rw [← hents, ← hacts]
  exact ⟨fun (.mk _ _ _ he ha) => ⟨he, ha⟩, fun ⟨he, ha⟩ => .mk _ _ _ he ha⟩

/-! ## Entity validation -/

theorem noRequestTypes_iff :
    ∀ {acs : List (EntityUID × ActionSchemaEntry)}, NoRequestTypes acs ↔
      ∀ p ∈ acs, p.2.appliesToPrincipal.toList = [] ∨ p.2.appliesToResource.toList = []
  | [] => ⟨fun _ => by simp, fun _ => .nil⟩
  | (uid, ⟨⟨ptys⟩, ⟨rtys⟩, ancs, ctx⟩) :: acs => by
    rw [List.forall_mem_cons, ← noRequestTypes_iff]
    simp only [Set.toList, Set.elts]
    refine ⟨fun
      | .noPrincipals _ _ _ _ _ h => ⟨.inl rfl, h⟩
      | .noResources _ _ _ _ _ h => ⟨.inr rfl, h⟩, ?_⟩
    rintro ⟨rfl | rfl, h⟩
    · exact .noPrincipals _ _ _ _ _ h
    · exact .noResources _ _ _ _ _ h

/-- `NoRequestTypes` says the schema has no environments. -/
theorem noRequestTypes_iff_environments_nil {schema : Schema} :
    NoRequestTypes schema.acts.toList ↔ schema.environments = [] := by
  rw [noRequestTypes_iff, List.eq_nil_iff_forall_not_mem]
  simp only [mem_environments_iff, not_exists, not_and]
  constructor
  · intro h env act entry p r hmem hp hr _
    rcases h _ hmem with h | h
    · exact List.not_mem_nil (h ▸ hp)
    · exact List.not_mem_nil (h ▸ hr)
  · intro h p hp
    by_contra hne
    simp only [not_or] at hne
    obtain ⟨p', hp'⟩ := List.exists_mem_of_ne_nil _ hne.1
    obtain ⟨r', hr'⟩ := List.exists_mem_of_ne_nil _ hne.2
    exact h _ p.1 p.2 p' r' hp hp' hr' rfl

/-- **Entity validation.** On a schema whose environments satisfy `EnvAssumptions`,
    `validateEntities` accepts an entity store exactly when `ValidEntities` holds for it. -/
theorem validateEntities_iff {schema : Schema} {entities : Entities}
    (hwf : ∀ env ∈ schema.environments, EnvAssumptions env) :
    validateEntities schema entities = .ok () ↔ ValidEntities schema entities := by
  have hval : ValidEntities schema entities ↔
      NoRequestTypes schema.acts.toList ∨ InstanceOfSchema schema.ets schema.acts entities := by
    obtain ⟨ets, acts⟩ := schema
    exact ⟨fun | .noEnvironments _ _ _ h => .inl h | .instance _ _ _ h => .inr h,
      (·.elim (.noEnvironments _ _ _) (.instance _ _ _))⟩
  rw [hval, noRequestTypes_iff_environments_nil, validateEntities, forM_ok_iff]
  cases henvs : schema.environments with
  | nil => simp
  | cons env₀ envs =>
    have hmem : ∀ env ∈ schema.environments,
        (instanceOfSchema entities env = .ok () ↔
          InstanceOfSchema schema.ets schema.acts entities) := by
      intro env henv
      obtain ⟨hets, hacts⟩ := mem_environments henv
      rw [← instanceOfSchema_iff (hwf env henv), hets, hacts]
    rw [henvs] at hmem
    simp only [reduceCtorEq, false_or, entitiesMatchEnvironment]
    exact ⟨fun h => (hmem env₀ List.mem_cons_self).mp (h env₀ List.mem_cons_self),
      fun h env henv => (hmem env henv).mpr h⟩

/-- `validateEntities_iff` on a schema that passes Cedar's schema well-formedness check. -/
theorem validateEntities_iff_of_validateWellFormed {schema : Schema} {entities : Entities}
    (hwf : schema.validateWellFormed = .ok ()) :
    validateEntities schema entities = .ok () ↔ ValidEntities schema entities :=
  validateEntities_iff (envAssumptions_of_validateWellFormed hwf)

end Cedar.Validation.Relational
