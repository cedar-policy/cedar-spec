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

public import Cedar.Thm.Validation.Relational.TypingCompleteness
public import Cedar.Thm.Validation.Typechecker.WF
import Batteries.Data.List.Lemmas
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Entities
import all Cedar.Spec.Value
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # Cedar's well-formed type environments satisfy `EnvAssumptions`

`TypeEnv.WellFormed` gives every property in `EnvAssumptions`. -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

theorem map_wf_keys_nodup {α β} [LT α] [DecidableLT α] [StrictLT α] {m : Map α β}
    (h : m.WellFormed) : (m.toList.map Prod.fst).Nodup :=
  sortedBy_map_nodup (Map.wf_iff_sorted.mp h)

theorem entityType_wf_validEntityType {env : TypeEnv} {ety : EntityType}
    (h : EntityType.WellFormed env ety) : ValidEntityType ety env.ets env.acts := by
  rcases h with hc | ⟨uid, hc, rfl⟩
  · obtain ⟨_, hm⟩ := contains_mapContains hc
    exact .inSchema _ _ _ _ hm
  · obtain ⟨_, hm⟩ := contains_mapContains (m := env.acts) hc
    obtain ⟨_, he⟩ := mapContainsPairKey_of_mapContains hm
    exact .isAction _ _ _ _ _ he

mutual
theorem cedarType_wf_tyWf {env : TypeEnv} {ty : CedarType} :
    CedarType.WellFormed env ty → TyWf ty
  | .bool_wf => .bool _
  | .int_wf => .int
  | .string_wf => .string
  | .entity_wf _ => .entity _
  | .set_wf h => .set _ (cedarType_wf_tyWf h)
  | .record_wf h₁ h₂ => .record _ (map_wf_keys_nodup h₁) (tyWfFields_iff.mpr fun q hq => by
      obtain ⟨⟨a, q'⟩, hmem, rfl⟩ := List.mem_map.mp hq
      exact qualifiedType_wf_tyWfQ (h₂ a q' (Map.mem_toList_find? h₁ hmem)))
  | .ext_wf => .ext _
theorem qualifiedType_wf_tyWfQ {env : TypeEnv} {qty : QualifiedType} :
    QualifiedType.WellFormed env qty → TyWfQ qty
  | .optional_wf h => .optional _ (cedarType_wf_tyWf h)
  | .required_wf h => .required _ (cedarType_wf_tyWf h)
end

mutual
theorem cedarType_wf_typeValid {env : TypeEnv} {ty : CedarType} :
    CedarType.WellFormed env ty → TypeValid env ty
  | .bool_wf => .bool _
  | .int_wf => .int
  | .string_wf => .string
  | .entity_wf h => .entity _ (entityType_wf_validEntityType h)
  | .set_wf h => .set _ (cedarType_wf_typeValid h)
  | .record_wf (rty := ⟨rts⟩) h₁ h₂ => .record rts (typeValidFields_iff.mpr fun p hp =>
      qualifiedType_wf_typeValid (h₂ p.1 p.2 (Map.mem_toList_find? h₁ hp)))
  | .ext_wf => .ext _
theorem qualifiedType_wf_typeValid {env : TypeEnv} {qty : QualifiedType} :
    QualifiedType.WellFormed env qty → TypeValid env qty.getType
  | .optional_wf h => cedarType_wf_typeValid h
  | .required_wf h => cedarType_wf_typeValid h
end

/-- The empty record type satisfies both record invariants. -/
private theorem empty_record_tyWf : TyWf (.record (Map.empty : RecordType)) :=
  .record _ (by simp [Map.empty, Map.toList]) .nil

private theorem empty_record_typeValid {env : TypeEnv} :
    TypeValid env (.record (Map.empty : RecordType)) :=
  .record [] .nil

/-- In a well-formed environment, the attribute record type of an entity type is well formed,
    or empty (an enumerated entity type has no attributes). -/
private theorem attrs?_wf {env : TypeEnv} (hwf : TypeEnv.WellFormed env) {ety : EntityType}
    {rty : RecordType} (h : env.ets.attrs? ety = some rty) :
    (CedarType.record rty).WellFormed env ∨ rty = Map.empty := by
  simp only [EntitySchema.attrs?, Option.map_eq_some_iff] at h
  obtain ⟨entry, hf, rfl⟩ := h
  have hentry := hwf.1.2 ety entry hf
  cases entry with
  | standard se => exact .inl hentry.2.2.1
  | enum es => exact .inr rfl

/-- In a well-formed environment, the tag type of an entity type is well formed. -/
private theorem tags?_wf {env : TypeEnv} (hwf : TypeEnv.WellFormed env) {ety : EntityType}
    {ty : CedarType} (h : env.ets.tags? ety = some (some ty)) : CedarType.WellFormed env ty := by
  simp only [EntitySchema.tags?, Option.map_eq_some_iff] at h
  obtain ⟨entry, hf, ht⟩ := h
  have hentry := hwf.1.2 ety entry hf
  cases entry with
  | standard se => exact (hentry.2.2.2.2 ty ht).1
  | enum es => nomatch ht

/-- The request type of a well-formed environment, read through its action's schema entry. -/
private theorem reqty_wf {env : TypeEnv} (hwf : TypeEnv.WellFormed env) :
    EntityType.WellFormed env env.reqty.principal ∧
      EntityType.WellFormed env env.reqty.resource ∧
      ValidEntityType env.reqty.action.ty env.ets env.acts ∧
      (CedarType.record env.reqty.context).WellFormed env := by
  obtain ⟨entry, hf, hp, hr, hc⟩ := hwf.2.2
  have hentry := hwf.2.1.2.1 _ entry hf
  obtain ⟨_, he⟩ := mapContainsPairKey_of_mapContains (find?_mapContains hf)
  exact ⟨hentry.2.2.2.1 _ (Set.contains_prop_bool_equiv.mpr hp),
    hentry.2.2.2.2.1 _ (Set.contains_prop_bool_equiv.mpr hr), .isAction _ _ _ _ _ he,
    hc ▸ hentry.2.2.2.2.2.2.1⟩

/-- Cedar's well-formed type environments satisfy `EnvAssumptions`. -/
theorem TypeEnv.WellFormed.envAssumptions {env : TypeEnv} (hwf : TypeEnv.WellFormed env) :
    EnvAssumptions env := .ofLookups
  (ets_keys_nodup := map_wf_keys_nodup hwf.1.1)
  (acts_keys_nodup := map_wf_keys_nodup hwf.2.1.1)
  (attrs_tyWf := fun h => (attrs?_wf hwf h).elim cedarType_wf_tyWf (· ▸ empty_record_tyWf))
  (tags_tyWf := fun h => cedarType_wf_tyWf (tags?_wf hwf h))
  (context_tyWf := cedarType_wf_tyWf (reqty_wf hwf).2.2.2)
  (attrs_typeValid := fun h =>
      (attrs?_wf hwf h).elim cedarType_wf_typeValid (· ▸ empty_record_typeValid))
  (tags_typeValid := fun h => cedarType_wf_typeValid (tags?_wf hwf h))
  (reqty_valid :=
      have ⟨hp, hr, ha, hc⟩ := reqty_wf hwf
      ⟨entityType_wf_validEntityType hp, entityType_wf_validEntityType hr, ha,
        cedarType_wf_typeValid hc⟩)

end Cedar.Validation.Relational
