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

public import Cedar.Validation.Relational.Typing

@[expose] public section

/-!
This file defines `EnvAssumptions`, the conditions on a type environment under which `HasType`
agrees with `typeOf`. They are weaker than `TypeEnv.WellFormed`: map keys must be distinct, but
need not be sorted. See `TypeEnv.WellFormed.envAssumptions`.
-/

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

mutual
/-- A `CedarType` whose every record subtype has distinct (duplicate-free) keys. -/
inductive TyWf : CedarType → Prop where
  | bool : ∀ b, TyWf (.bool b)
  | int : TyWf .int
  | string : TyWf .string
  | entity : ∀ e, TyWf (.entity e)
  | ext : ∀ x, TyWf (.ext x)
  | set : ∀ t, TyWf t → TyWf (.set t)
  | record : ∀ (m : Map Attr QualifiedType), (m.toList.map Prod.fst).Nodup →
      TyWfFields m.toList → TyWf (.record m)

/-- The qualified-type case of `TyWf`. -/
inductive TyWfQ : QualifiedType → Prop where
  | required : ∀ t, TyWf t → TyWfQ (.required t)
  | optional : ∀ t, TyWf t → TyWfQ (.optional t)

/-- Every field's type is well-formed. -/
inductive TyWfFields : List (Attr × QualifiedType) → Prop where
  | nil : TyWfFields []
  | cons : ∀ a q fs, TyWfQ q → TyWfFields fs → TyWfFields ((a, q) :: fs)
end

theorem tyWfFields_iff {fs : List (Attr × QualifiedType)} :
    TyWfFields fs ↔ ∀ q ∈ fs.map Prod.snd, TyWfQ q := by
  constructor
  · intro h
    induction fs with
    | nil => simp
    | cons f fs ih =>
      cases h with
      | cons _ _ _ hq hfs =>
        simp only [List.map_cons, List.mem_cons, forall_eq_or_imp]; exact ⟨hq, ih hfs⟩
  · intro h
    induction fs with
    | nil => exact .nil
    | cons f fs ih => exact .cons f.1 f.2 fs (h f.2 (by simp)) (ih fun y hy => h y (by simp_all))

mutual
/-- Every entity type in the type is declared (the declaredness part of `CedarType.WellFormed`). -/
inductive TypeValid (env : TypeEnv) : CedarType → Prop where
  | bool : ∀ b, TypeValid env (.bool b)
  | int : TypeValid env .int
  | string : TypeValid env .string
  | ext : ∀ x, TypeValid env (.ext x)
  | entity : ∀ ety, ValidEntityType ety env.ets env.acts → TypeValid env (.entity ety)
  | set : ∀ ty, TypeValid env ty → TypeValid env (.set ty)
  | record : ∀ rts, TypeValidFields env rts → TypeValid env (.record (Map.mk rts))

/-- Every field's type is valid. -/
inductive TypeValidFields (env : TypeEnv) : List (Attr × QualifiedType) → Prop where
  | nil : TypeValidFields env []
  | required : ∀ a t rts, TypeValid env t → TypeValidFields env rts →
      TypeValidFields env ((a, .required t) :: rts)
  | optional : ∀ a t rts, TypeValid env t → TypeValidFields env rts →
      TypeValidFields env ((a, .optional t) :: rts)
end

theorem typeValidFields_iff {env : TypeEnv} {rts : List (Attr × QualifiedType)} :
    TypeValidFields env rts ↔ ∀ p ∈ rts, TypeValid env p.2.getType := by
  constructor
  · intro h
    induction rts with
    | nil => simp
    | cons p rts ih =>
      cases h with
      | required _ _ _ ht hr =>
        simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨ht, ih hr⟩
      | optional _ _ _ ht hr =>
        simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨ht, ih hr⟩
  · intro h
    induction rts with
    | nil => exact .nil
    | cons p rts ih =>
      have ht := h p (by simp)
      have hr := ih fun y hy => h y (by simp [hy])
      obtain ⟨a, q⟩ := p
      cases q with
      | required t => exact .required a t rts ht hr
      | optional t => exact .optional a t rts ht hr

/-- A tag type, when there is one, is well-formed and valid. -/
inductive TagsWf (env : TypeEnv) : Option CedarType → Prop where
  | none : TagsWf env none
  | some : ∀ ty, TyWf ty → TypeValid env ty → TagsWf env (some ty)

/-- Every entity type's attributes and tags are well-formed and valid. -/
inductive EntitySchemaWf (env : TypeEnv) : List (EntityType × EntitySchemaEntry) → Prop where
  | nil : EntitySchemaWf env []
  | cons : ∀ ety e es, TyWf (.record e.attrs) → TypeValid env (.record e.attrs) →
      TagsWf env e.tags? → EntitySchemaWf env es → EntitySchemaWf env ((ety, e) :: es)

/-- The properties of a type environment on which `HasType` and `typeOf` agree. -/
structure EnvAssumptions (env : TypeEnv) : Prop where
  ets_keys_nodup : (env.ets.toList.map Prod.fst).Nodup
  acts_keys_nodup : (env.acts.toList.map Prod.fst).Nodup
  ets_wf : EntitySchemaWf env env.ets.toList
  context_tyWf : TyWf (.record env.reqty.context)
  reqty_valid :
    ValidEntityType env.reqty.principal env.ets env.acts ∧
    ValidEntityType env.reqty.resource env.ets env.acts ∧
    ValidEntityType env.reqty.action.ty env.ets env.acts ∧
    TypeValid env (.record env.reqty.context)

end Cedar.Validation.Relational
