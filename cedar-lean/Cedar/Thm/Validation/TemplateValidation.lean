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

public import Cedar.Validation
public import Cedar.Thm.Validation.Validator
public import Cedar.Thm.Validation.RequestEntityValidation
public import Cedar.Thm.Validation.EnvironmentValidation
import all Cedar.Data.Map -- unfolds `Map.findOrErr`
import all Cedar.Spec.Policy -- unfolds `Scope.toExpr`, `Var.inEntityUID`, ...
import all Cedar.Spec.Template -- unfolds `Template.link?`, `ScopeTemplate.link?`, ...
import all Cedar.Validation.Subtyping -- unfolds `lub?`
import all Cedar.Validation.Typechecker -- unfolds `typeOf`, `typeOfAnd`, ...
import all Cedar.Validation.TypedExpr -- unfolds `TypedExpr.typeOf`
import all Cedar.Validation.Types -- unfolds `TypeEnv.descendentOf`
import all Cedar.Validation.EnvironmentValidator -- unfolds `Schema.validateWellFormed`
import all Cedar.Validation.Validator -- unfolds `typeOfTemplate`, `typecheckPolicy`, `substituteAction`, ...

/-!
Template validation is sound and complete.

A template is valid if and only if each of its links is valid or impossible
(well-typed, but always false), and at least one is valid.
-/

@[expose] public section

namespace Cedar.Thm

open Cedar.Data
open Cedar.Spec
open Cedar.Validation

/-- `uid` is a declared action, or a valid entity of a declared entity type. -/
def validEntityUID (schema : Schema) (uid : EntityUID) : Bool :=
  schema.ets.isValidEntityUID uid || schema.acts.contains uid

theorem validEntityUID_of_wellFormed {env : TypeEnv} {uid : EntityUID}
  (h : EntityUID.WellFormed env uid) :
  validEntityUID env.schema uid := by
  simpa [validEntityUID, TypeEnv.schema, EntityUID.WellFormed] using h

----- Linking is instantiation -----

def _root_.Cedar.Spec.EntityUIDOrSlot.inst (u : EntityUID) : EntityUIDOrSlot → EntityUID
  | .entityUID e => e
  | .slot _      => u

/-- Replace the slot, if any, in a scope template by `u`. -/
def _root_.Cedar.Spec.ScopeTemplate.inst (u : EntityUID) : ScopeTemplate → Scope
  | .any          => .any
  | .eq x         => .eq (x.inst u)
  | .mem x        => .mem (x.inst u)
  | .is ety       => .is ety
  | .isMem ety x  => .isMem ety (x.inst u)

/-- The slot of a scope template, if any. -/
def _root_.Cedar.Spec.ScopeTemplate.slot? : ScopeTemplate → Option SlotID
  | .eq (.slot sid) | .mem (.slot sid) | .isMem _ (.slot sid) => some sid
  | _ => none

def _root_.Cedar.Spec.PrincipalScopeTemplate.scope : PrincipalScopeTemplate → ScopeTemplate
  | .principalScope s => s

def _root_.Cedar.Spec.ResourceScopeTemplate.scope : ResourceScopeTemplate → ScopeTemplate
  | .resourceScope s => s

/-- The policy `t` becomes with principal slot `u` and resource slot `v`. -/
def _root_.Cedar.Spec.Template.inst (t : Template) (id : PolicyID) (u v : EntityUID) : Policy where
  id             := id
  effect         := t.effect
  principalScope := .principalScope (t.principalScope.scope.inst u)
  actionScope    := t.actionScope
  resourceScope  := .resourceScope (t.resourceScope.scope.inst v)
  condition      := t.condition

private theorem scopeTemplate_link {slotEnv : SlotEnv} {s : ScopeTemplate} {s' : Scope}
  (h : s.link? slotEnv = .ok s') :
  ∃ u, s' = s.inst u ∧ ∀ sid, s.slot? = some sid → slotEnv.find? sid = some u := by
  cases s <;> (try cases ‹EntityUIDOrSlot›) <;>
    simp only [ScopeTemplate.link?, EntityUIDOrSlot.link?, Map.findOrErr] at h <;>
    (try split at h) <;>
    cases h
  all_goals first
    | exact ⟨⟨⟨"", []⟩, ""⟩, rfl, nofun⟩
    | exact ⟨_, rfl, λ _ h => by cases h; assumption⟩

/-- A successful link is an instantiation whose slot entities come from `slotEnv`. -/
theorem template_link {t : Template} {id : PolicyID} {slotEnv : SlotEnv} {p : Policy}
  (h : t.link? id slotEnv = .ok p) :
  ∃ u v, p = t.inst id u v ∧
    (∀ sid, t.principalScope.scope.slot? = some sid → slotEnv.find? sid = some u) ∧
    (∀ sid, t.resourceScope.scope.slot? = some sid → slotEnv.find? sid = some v) := by
  obtain ⟨effect, ⟨ps⟩, acts, ⟨rs⟩, cond⟩ := t
  cases hp : ps.link? slotEnv <;> cases hr : rs.link? slotEnv <;>
    simp [Template.link?, PrincipalScopeTemplate.link?, ResourceScopeTemplate.link?, hp, hr] at h
  obtain ⟨u, rfl, hu⟩ := scopeTemplate_link hp
  obtain ⟨v, rfl, hv⟩ := scopeTemplate_link hr
  exact ⟨u, v, h ▸ rfl, hu, hv⟩

----- Comparing typings -----

/-- A typing result, forgetting the typed expression. -/
def typing (r : ResultType) : Except TypeError (CedarType × Capabilities) :=
  r.map (λ p => (p.1.typeOf, p.2))

/-- `r₁` types as `false`, or as `r₂` does. -/
def FalseOrSame (r₁ r₂ : ResultType) : Prop :=
  (∃ tx c, r₁ = .ok (tx, c) ∧ tx.typeOf = .bool .ff) ∨ typing r₁ = typing r₂

theorem falseOrSame_of_typing_eq {r₁ r₂ r₃ : ResultType}
  (h₁ : typing r₁ = typing r₂) (h₂ : FalseOrSame r₂ r₃) :
  FalseOrSame r₁ r₃ := by
  rcases h₂ with ⟨tx, c, rfl, hff⟩ | h₂
  · rcases r₁ with _ | ⟨_, _⟩ <;> simp_all [FalseOrSame, typing, Except.map]
  · exact .inr (h₁.trans h₂)

/--
`x₁ && y₁` types as `false` or as `x₂ && y₂` does, if `x₁` does so for `x₂`
with no capabilities, and `y₁` does so for `y₂`.
-/
theorem and_falseOrSame {x₁ x₂ : ResultType} {y₁ y₂ : TypedExpr × Capabilities → ResultType}
  (hy : ∀ p₁ p₂, p₁.2 = ∅ → p₂.2 = ∅ → FalseOrSame (y₁ p₁) (y₂ p₂))
  (hx : FalseOrSame x₁ x₂)
  (hc : ∀ p, x₁ = .ok p → p.2 = ∅) :
  FalseOrSame (x₁.bind (λ p => typeOfAnd p (y₁ p))) (x₂.bind (λ p => typeOfAnd p (y₂ p))) := by
  rcases hx with ⟨tx, c, rfl, ht⟩ | hx
  · exact .inl ⟨tx, ∅, by simp only [Except.bind, typeOfAnd, ht]; rfl, ht⟩
  rcases x₁ with _ | ⟨tx₁, c₁⟩ <;> rcases x₂ with _ | ⟨tx₂, c₂⟩ <;>
    simp only [typing, Except.map, Except.error.injEq, Except.ok.injEq, Prod.mk.injEq,
      reduceCtorEq] at hx
  · exact .inr (by simp [typing, Except.bind, Except.map, hx])
  obtain ⟨ht, rfl⟩ := hx
  have hc := hc _ rfl
  simp only [Except.bind, typeOfAnd, ← ht]
  split <;> try (right; simp [typing, ok, err, Except.map, ht]; done)
  rcases hy (tx₁, c₁) (tx₂, c₁) hc hc with ⟨_, _, h, hff⟩ | hr
  · exact .inl ⟨_, _, by simp only [h, bind, Except.bind, hff]; rfl, rfl⟩
  generalize y₁ _ = r₁ at hr ⊢
  generalize y₂ _ = r₂ at hr ⊢
  rcases r₁ with _ | ⟨_, _⟩ <;> rcases r₂ with _ | ⟨_, _⟩ <;>
    simp only [typing, Except.map, Except.error.injEq, Except.ok.injEq, Prod.mk.injEq,
      reduceCtorEq] at hr <;>
    simp only [bind, Except.bind, hr] <;>
    exact .inr (by (try split) <;> simp [typing, ok, err, Except.map, TypedExpr.typeOf])

----- Scopes -----

theorem nil_union {α} [BEq α] (l : List α) : ([] : List α) ∪ l = l := rfl

/-- A valid entity literal types as its entity type, with no capabilities. -/
theorem typeOf_lit {env : TypeEnv} {uid : EntityUID} {c : Capabilities}
  (hv : validEntityUID env.schema uid) :
  typeOf (.lit (.entityUID uid)) c env = .ok (.lit (.entityUID uid) (.entity uid.ty), ∅) := by
  simp only [validEntityUID, TypeEnv.schema] at hv
  simp [typeOf, typeOfLit, ok, hv]

/-- `typeOf` on `&&`, unfolded. -/
theorem typeOf_and (x y : Expr) (c : Capabilities) (env : TypeEnv) :
  typeOf (.and x y) c env =
    (typeOf x c env).bind (λ p => typeOfAnd p (typeOf y (c ∪ p.2) env)) := by
  rw [typeOf]
  cases typeOf x c env <;> rfl

/-- Typing a scope yields no capabilities. -/
theorem typeOf_scope_caps_empty {s : Scope} {v : Var} {a : EntityUID} {c : Capabilities}
  {env : TypeEnv} {p : TypedExpr × Capabilities}
  (h : typeOf (substituteAction a (s.toExpr v)) c env = .ok p) :
  p.2 = ∅ := by
  cases s <;>
    simp only [Scope.toExpr, Var.eqEntityUID, Var.inEntityUID, Var.isEntityType,
      substituteAction, mapOnVars] at h
  · simp [typeOf, typeOfLit, ok] at h
    simp [← h]
  · exact (type_of_eq_inversion h).1
  · exact (type_of_mem_inversion h).1
  · exact (type_of_is_inversion h).1
  · have ⟨_, _, _, h₁, _, h⟩ := type_of_and_inversion h
    split at h
    · exact h.2
    have ⟨_, _, _, _, _, h₂, _, h⟩ := h
    split at h <;>
      simp [h.2, (type_of_is_inversion h₁).1, (type_of_mem_inversion h₂).1, nil_union]

/-- Typing an action scope yields no capabilities. -/
theorem typeOf_actionScope_caps_empty {s : ActionScope} {a : EntityUID} {c : Capabilities}
  {env : TypeEnv} {p : TypedExpr × Capabilities}
  (h : typeOf (substituteAction a s.toExpr) c env = .ok p) :
  p.2 = ∅ := by
  cases s
  · exact typeOf_scope_caps_empty h
  · have h := by simpa [ActionScope.toExpr, substituteAction, mapOnVars] using h
    exact (type_of_mem_inversion h).1

/-- `substituteAction` leaves a principal or resource scope unchanged. -/
theorem substituteAction_scope (a : EntityUID) (s : Scope) (v : Var) (hv : v ≠ .action) :
  substituteAction a (s.toExpr v) = s.toExpr v := by
  cases s <;> cases v <;>
    simp_all [Scope.toExpr, Var.eqEntityUID, Var.inEntityUID, Var.isEntityType,
      substituteAction, mapOnVars]

/-- A scope linked to `u` types exactly as its template scope with its slot of type `u.ty`. -/
theorem inst_scope_typing {env : TypeEnv} {s : ScopeTemplate} {v : Var} {ety : EntityType}
  {a u : EntityUID}
  (hvar : (v = .principal ∧ ety = env.reqty.principal) ∨ (v = .resource ∧ ety = env.reqty.resource))
  (hv : ∀ sid, s.slot? = some sid → validEntityUID env.schema u) :
  typing (typeOf (substituteAction a ((s.inst u).toExpr v)) ∅ env) =
    typing (typeOfTemplateScope v ety u.ty env s) := by
  rcases hvar with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rw [substituteAction_scope _ _ _ (by simp)] <;>
    cases s <;> (try (rename_i x; cases x)) <;>
    try rfl
  all_goals
    simp only [ScopeTemplate.inst, EntityUIDOrSlot.inst, typeOfTemplateScope,
      typeOfTemplateScope.slot, typeOfTemplateScope.inType, Scope.toExpr, Var.eqEntityUID,
      Var.inEntityUID, Var.isEntityType, typeOf, typeOf_lit (hv _ rfl), typeOfVar,
      typeOfBinaryApp, typeOfEq, typeOfUnaryApp, typeOfInₑ, actionUID?, entityUID?, ok, bind,
      Except.bind, Function.comp_apply, TypedExpr.typeOf, lub?]
    (repeat' split) <;>
      simp_all [typeOfAnd, typing, Except.map, ok, bind, Except.bind, TypedExpr.typeOf, nil_union]

/--
A scope template with its slot of any type types as `false`, or as with its
variable's own type.
-/
theorem templateScope_falseOrSame_own {env : TypeEnv} {s : ScopeTemplate} {v : Var}
  {ety T : EntityType} :
  FalseOrSame (typeOfTemplateScope v ety T env s) (typeOfTemplateScope v ety ety env s) := by
  cases s <;> (try (rename_i x; cases x)) <;>
    simp only [typeOfTemplateScope, typeOfTemplateScope.slot, typeOfTemplateScope.inType,
      FalseOrSame] <;>
    (repeat' split) <;>
    simp_all [typing, TypedExpr.typeOf, TypeEnv.descendentOf]

/-- Template scopes yield no capabilities. -/
theorem typeOfTemplateScope_caps_empty {env : TypeEnv} {s : ScopeTemplate} {v : Var}
  {ety T : EntityType} {p : TypedExpr × Capabilities}
  (hv : v ≠ .action) (h : typeOfTemplateScope v ety T env s = .ok p) :
  p.2 = ∅ := by
  cases s <;> (try (rename_i x; cases x)) <;>
    simp only [typeOfTemplateScope, typeOfTemplateScope.slot, Except.ok.injEq] at h <;>
    first
    | (subst h; rfl)
    | exact typeOf_scope_caps_empty (a := ⟨⟨"", []⟩, ""⟩) (by rwa [substituteAction_scope _ _ _ hv])

----- Instantiations -----

/--
A link of `t` types as `false`, or as `t` does with its slots of their
variables' own types; and `t` with slots of types `u.ty` and `v.ty` types as
`false`, or as the link does.
-/
theorem inst_falseOrSame {t : Template} {id : PolicyID} {env : TypeEnv} {u v : EntityUID}
  (hu : ∀ sid, t.principalScope.scope.slot? = some sid → validEntityUID env.schema u)
  (hv : ∀ sid, t.resourceScope.scope.slot? = some sid → validEntityUID env.schema v) :
  FalseOrSame (typeOf (substituteAction env.reqty.action (t.inst id u v).toExpr) ∅ env)
    (typeOfTemplate t env env.reqty.principal env.reqty.resource) ∧
  FalseOrSame (typeOfTemplate t env u.ty v.ty)
    (typeOf (substituteAction env.reqty.action (t.inst id u v).toExpr) ∅ env) := by
  simp only [Policy.toExpr, substituteAction, mapOnVars, typeOfTemplate, typeOf_and]
  constructor <;> repeat refine and_falseOrSame (λ _ _ _ _ => ?_) ?_ (λ _ h => ?_)
  all_goals
    simp only [*, List.empty_eq, nil_union]
    first
    | exact .inr rfl
    | exact typeOf_scope_caps_empty h
    | exact typeOf_actionScope_caps_empty h
    | exact typeOfTemplateScope_caps_empty (by simp) h
    | exact falseOrSame_of_typing_eq (inst_scope_typing (by simp) ‹_›) templateScope_falseOrSame_own
    | exact .inr (inst_scope_typing (by simp) ‹_›).symm

----- Checking a typing -----

/-- What `typecheckPolicy` and `typecheckTemplate` do with a typing result. -/
def check (id : PolicyID) : ResultType → Except ValidationError TypedExpr
  | .ok (tx, _) =>
    if tx.typeOf ⊑ .bool .anyBool
    then .ok tx
    else .error (.typeError id (.unexpectedType tx.typeOf))
  | .error e => .error (.typeError id e)

theorem typecheckPolicy_eq (p : Policy) (env : TypeEnv) :
  typecheckPolicy p env =
    check p.id (typeOf (substituteAction env.reqty.action p.toExpr) ∅ env) := by
  simp only [typecheckPolicy, check]
  rfl

theorem typecheckTemplate_eq (t : Template) (id : PolicyID) (env : TypeEnv) :
  typecheckTemplate t id env =
    check id (typeOfTemplate t env env.reqty.principal env.reqty.resource) := by
  simp only [typecheckTemplate, check]
  rfl

/--
If `r₁` types as `false` or as `r₂` does, then `r₁` checks if `r₂` does, and
`r₂` checks with the same type if `r₁` does as other than `false`.
-/
theorem check_of_falseOrSame {r₁ r₂ : ResultType} {id₁ id₂ : PolicyID} (h : FalseOrSame r₁ r₂) :
  (∀ {tx}, check id₂ r₂ = .ok tx → ∃ tx₁, check id₁ r₁ = .ok tx₁) ∧
  ∀ {tx}, check id₁ r₁ = .ok tx → (tx.typeOf == .bool .ff) = false →
    ∃ tx₂, check id₂ r₂ = .ok tx₂ ∧ tx₂.typeOf = tx.typeOf := by
  rcases h with ⟨tx, c, rfl, hff⟩ | h
  · simp [check, hff, subty, lub?, lubBool]
  rcases r₁ with _ | ⟨tx₁, c₁⟩ <;> rcases r₂ with _ | ⟨tx₂, c₂⟩ <;>
    simp_all [check, typing, Except.map]
  split <;> simp_all

----- Entity literals -----

/-- A linked scope's entity literals check as its template scope's, given a valid slot entity. -/
theorem inst_scope_checkEntities {schema : Schema} {s : ScopeTemplate} {v : Var} {u : EntityUID}
  (hu : ∀ sid, s.slot? = some sid → validEntityUID schema u) :
  checkEntities schema ((s.inst u).toExpr v) = s.checkEntities schema v := by
  cases s <;> (try (rename_i x; cases x)) <;> try rfl
  all_goals
    simp_all [ScopeTemplate.slot?, ScopeTemplate.inst, EntityUIDOrSlot.inst,
      ScopeTemplate.checkEntities, Scope.toExpr, Var.eqEntityUID, Var.inEntityUID,
      Var.isEntityType, checkEntities, validEntityUID]
  split <;> simp [bind, Except.bind]

/-- A link's entity literals check exactly as its template's, given valid slot entities. -/
theorem inst_checkEntities {schema : Schema} {t : Template} {id : PolicyID} {u v : EntityUID}
  (hu : ∀ sid, t.principalScope.scope.slot? = some sid → validEntityUID schema u)
  (hv : ∀ sid, t.resourceScope.scope.slot? = some sid → validEntityUID schema v) :
  checkEntities schema (t.inst id u v).toExpr = t.checkEntities schema := by
  obtain ⟨eff, ⟨ps⟩, acts, ⟨rs⟩, cond⟩ := t
  simp only [PrincipalScopeTemplate.scope, ResourceScopeTemplate.scope] at hu hv
  simp only [Template.inst, Policy.toExpr, PrincipalScope.toExpr, ResourceScope.toExpr,
    PrincipalScopeTemplate.scope, ResourceScopeTemplate.scope, checkEntities,
    Template.checkEntities, inst_scope_checkEntities hu, inst_scope_checkEntities hv]

/-- An entity check followed by `k` succeeds exactly when both do. -/
theorem mapError_bind_ok {e : Except TypeError Unit} {id : PolicyID} {k : ValidationResult} :
  ((e.mapError (.typeError id)).bind λ _ => k) = .ok () ↔ e = .ok () ∧ k = .ok () := by
  cases e <;> simp [Except.mapError, Except.bind]

----- Checking every environment -----

/--
Checking every environment succeeds, as `typecheckPolicyWithEnvironments` and
`validateTemplate` do, exactly when each check succeeds and some is not `false`.
-/
theorem checkEnvironments_ok {f : TypeEnv → Except ValidationError TypedExpr}
  {envs : List TypeEnv} {id : PolicyID} :
  (do let tys ← envs.mapM f; if allFalse tys then .error (.impossiblePolicy id) else .ok ()) =
    (.ok () : ValidationResult) ↔
  (∀ env ∈ envs, ∃ tx, f env = .ok tx) ∧
    ∃ env ∈ envs, ∃ tx, f env = .ok tx ∧ (tx.typeOf == .bool .ff) = false := by
  cases hm : envs.mapM f <;> simp [bind, Except.bind, allFalse]
  · have ⟨_, _, _⟩ := List.mapM_error_implies_exists_error hm
    grind
  · grind [List.mapM_ok_implies_all_ok, List.mapM_ok_implies_all_from_ok]

----- Environments and slots -----

/-- An environment of `schema` has `schema`'s entity and action schemas. -/
theorem env_schema {schema : Schema} {env : TypeEnv} (henv : env ∈ schema.environments) :
  env.schema = schema := by
  obtain ⟨h₁, h₂, _⟩ := mem_environments henv
  rw [TypeEnv.schema, h₁, h₂]

/-- An entity valid in `schema` is valid in each of its environments. -/
theorem valid_in_env {schema : Schema} {env : TypeEnv} {u : EntityUID}
  (henv : env ∈ schema.environments) (h : validEntityUID schema u) :
  validEntityUID env.schema u :=
  env_schema henv ▸ h

/-- Every slot entity is a valid entity of the schema. -/
def SlotsValid (schema : Schema) (slotEnv : SlotEnv) : Prop :=
  ∀ sid u, slotEnv.find? sid = some u → validEntityUID schema u

/--
`t`'s principal and resource slots, if it has both, are distinct, as
`?principal` and `?resource` are.
-/
def _root_.Cedar.Spec.Template.SlotsDistinct (t : Template) : Prop :=
  ∀ s₁ s₂, t.principalScope.scope.slot? = some s₁ → t.resourceScope.scope.slot? = some s₂ → s₁ ≠ s₂

/-- The slot environment binding `t`'s principal slot to `u` and its resource slot to `v`. -/
def _root_.Cedar.Spec.Template.slotEnv (t : Template) (u v : EntityUID) : SlotEnv :=
  Map.mk ((t.principalScope.scope.slot?.map (·, u)).toList ++
    (t.resourceScope.scope.slot?.map (·, v)).toList)

private theorem scopeTemplate_link_of_bound {slotEnv : SlotEnv} {s : ScopeTemplate}
  {u : EntityUID} (h : ∀ sid, s.slot? = some sid → slotEnv.find? sid = some u) :
  s.link? slotEnv = .ok (s.inst u) := by
  cases s <;> (try cases ‹EntityUIDOrSlot›) <;>
    simp_all [ScopeTemplate.slot?, ScopeTemplate.link?, EntityUIDOrSlot.link?, Map.findOrErr,
      ScopeTemplate.inst, EntityUIDOrSlot.inst, bind, Except.bind]

/-- With distinct slots, `t.slotEnv u v` links `t` to `t.inst id u v`. -/
theorem template_link_slotEnv {t : Template} {id : PolicyID} {u v : EntityUID}
  (hd : t.SlotsDistinct) :
  t.link? id (t.slotEnv u v) = .ok (t.inst id u v) := by
  obtain ⟨effect, ⟨ps⟩, acts, ⟨rs⟩, cond⟩ := t
  rw [Template.link?, PrincipalScopeTemplate.link?, ResourceScopeTemplate.link?,
    scopeTemplate_link_of_bound (u := u), scopeTemplate_link_of_bound (u := v)]
  · rfl
  all_goals
    intro sid h
    cases h' : ps.slot? <;>
      simp_all [Template.slotEnv, Map.find?, Map.toList, Template.SlotsDistinct,
        PrincipalScopeTemplate.scope, ResourceScopeTemplate.scope]

/-- Entities of `env`'s principal and resource types, and the slot environment binding them. -/
theorem own_type_entities {t : Template} {schema : Schema} {env : TypeEnv}
  (hwf : schema.validateWellFormed = .ok ()) (henv : env ∈ schema.environments) :
  ∃ u w, InstanceOfEntityType u env.reqty.principal env ∧
    InstanceOfEntityType w env.reqty.resource env ∧
    SlotsValid schema (t.slotEnv u w) := by
  have hwfe := env_validate_well_formed_is_sound (List.forM_ok_implies_all_ok _ _ hwf env henv)
  have ⟨hwp, _, hwr, _⟩ := wf_env_implies_wf_request hwfe
  obtain ⟨u, hu⟩ := entity_type_is_inhabited hwfe hwp
  obtain ⟨w, hw⟩ := entity_type_is_inhabited hwfe hwr
  refine ⟨u, w, hu, hw, λ sid x hx => ?_⟩
  simp only [Template.slotEnv, Map.find?, Map.toList] at hx
  split at hx <;> cases hx
  have hm := List.mem_of_find?_eq_some ‹_›
  simp at hm
  rcases hm with ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩ <;> rw [← env_schema henv]
  exacts [validEntityUID_of_wellFormed hu.2, validEntityUID_of_wellFormed hw.2]

/--
In each environment, `t` has a valid own-type link, and `t` types as `false`
or as that link does.
-/
theorem own_type_link {t : Template} {id : PolicyID} {schema : Schema} {env : TypeEnv}
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct)
  (henv : env ∈ schema.environments) :
  ∃ u w, SlotsValid schema (t.slotEnv u w) ∧ t.link? id (t.slotEnv u w) = .ok (t.inst id u w) ∧
    FalseOrSame (typeOfTemplate t env env.reqty.principal env.reqty.resource)
      (typeOf (substituteAction env.reqty.action (t.inst id u w).toExpr) ∅ env) := by
  obtain ⟨u, w, ⟨hu, hvu⟩, ⟨hw, hvw⟩, hs⟩ := own_type_entities (t := t) hwf henv
  refine hu ▸ hw ▸ ⟨u, w, hs, template_link_slotEnv hd, ?_⟩
  exact (inst_falseOrSame (λ _ _ => validEntityUID_of_wellFormed hvu)
    (λ _ _ => validEntityUID_of_wellFormed hvw)).2

----- Validating a policy -----

theorem validate_singleton (p : Policy) (schema : Schema) :
  validate [p] schema = typecheckPolicyWithEnvironments typecheckPolicy p schema := by
  simp [validate]

/--
A policy validates iff its entity literals check and it checks in every
environment, not all as `false`.
-/
theorem validate_singleton_ok_iff {p : Policy} {schema : Schema} :
  validate [p] schema = .ok () ↔
    checkEntities schema p.toExpr = .ok () ∧
    (∀ env ∈ schema.environments, ∃ tx, typecheckPolicy p env = .ok tx) ∧
    ∃ env ∈ schema.environments, ∃ tx,
      typecheckPolicy p env = .ok tx ∧ (tx.typeOf == .bool .ff) = false := by
  rw [validate_singleton, ← checkEnvironments_ok]
  exact mapError_bind_ok

/--
A template validates iff its entity literals check and it checks in every
environment, not all as `false`.
-/
theorem validateTemplate_ok_iff {t : Template} {id : PolicyID} {schema : Schema} :
  validateTemplate t id schema = .ok () ↔
    t.checkEntities schema = .ok () ∧
    (∀ env ∈ schema.environments, ∃ tx, typecheckTemplate t id env = .ok tx) ∧
    ∃ env ∈ schema.environments, ∃ tx,
      typecheckTemplate t id env = .ok tx ∧ (tx.typeOf == .bool .ff) = false := by
  rw [← checkEnvironments_ok]
  exact mapError_bind_ok

/--
A policy validates, or is rejected only as impossible, exactly when its entity
literals check and it checks in every environment.
-/
theorem validate_or_impossible {p : Policy} {schema : Schema} :
  (validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy p.id)) ↔
    checkEntities schema p.toExpr = .ok () ∧
    ∀ env ∈ schema.environments, ∃ tx, typecheckPolicy p env = .ok tx := by
  simp only [validate_singleton, typecheckPolicyWithEnvironments, Except.mapError]
  cases checkEntities schema p.toExpr <;>
    cases hm : schema.environments.mapM (typecheckPolicy p) <;>
    simp [bind, Except.bind]
  · have := List.mapM_error_implies_exists_error hm
    grind [typecheckPolicy]
  · have := List.mapM_ok_implies_all_ok hm
    grind

----- Main theorems -----

/--
Every link of a validated template with valid slot entities validates, or is
rejected only as impossible: its entity literals check, and it typechecks in
every environment.
-/
theorem template_validation_is_sound (t : Template) (id : PolicyID) (slotEnv : SlotEnv) (p : Policy)
  (schema : Schema)
  (hv : validateTemplate t id schema = .ok ())
  (hlink : t.link? id slotEnv = .ok p)
  (hslots : SlotsValid schema slotEnv) :
  validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy id) := by
  obtain ⟨u, v, rfl, hu, hv'⟩ := template_link hlink
  have hu := λ sid h => hslots sid u (hu sid h)
  have hv' := λ sid h => hslots sid v (hv' sid h)
  have ⟨hce, hall, _⟩ := validateTemplate_ok_iff.mp hv
  refine validate_or_impossible.mpr ⟨(inst_checkEntities hu hv').trans hce, λ env henv => ?_⟩
  simp only [typecheckPolicy_eq, typecheckTemplate_eq] at hall ⊢
  have hle := (inst_falseOrSame (id := id) (by rwa [env_schema henv]) (by rwa [env_schema henv])).1
  exact (check_of_falseOrSame hle).1 (hall env henv).choose_spec

/--
A validated template has a link that validates: its own-type link in an
environment where the template is not `false`. This assumes a well-formed
schema, and distinct principal and resource slots, as `?principal` and
`?resource` are.
-/
theorem validated_template_has_valid_link (t : Template) (id : PolicyID) (schema : Schema)
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct)
  (hv : validateTemplate t id schema = .ok ()) :
  ∃ slotEnv p, SlotsValid schema slotEnv ∧ t.link? id slotEnv = .ok p ∧
    validate [p] schema = .ok () := by
  obtain ⟨env, henv, tx, htx, hff⟩ := (validateTemplate_ok_iff.mp hv).2.2
  obtain ⟨u, w, hs, hl, hty⟩ := own_type_link (id := id) hwf hd henv
  have ⟨hce, hall⟩ :=
    validate_or_impossible.mp (template_validation_is_sound t id _ _ schema hv hl hs)
  obtain ⟨_, hc, h⟩ :=
    (check_of_falseOrSame (id₂ := id) hty).2 ((typecheckTemplate_eq ..).symm.trans htx) hff
  refine ⟨_, _, hs, hl, validate_singleton_ok_iff.mpr ⟨hce, hall, env, henv, _, ?_, h ▸ hff⟩⟩
  exact (typecheckPolicy_eq ..).trans hc

/--
Completeness of template validation: if each link of `t` with valid slot
entities is valid or impossible, and at least one is valid, then `t` is valid.
This assumes a well-formed schema, and distinct principal and resource slots,
as `?principal` and `?resource` are.
-/
theorem template_validation_is_complete (t : Template) (id : PolicyID) (schema : Schema)
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct)
  (hall : ∀ slotEnv p, SlotsValid schema slotEnv → t.link? id slotEnv = .ok p →
    validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy id))
  (hvalid : ∃ slotEnv p, SlotsValid schema slotEnv ∧ t.link? id slotEnv = .ok p ∧
    validate [p] schema = .ok ()) :
  validateTemplate t id schema = .ok () := by
  obtain ⟨_, _, hs₀, hl₀, hp₀⟩ := hvalid
  obtain ⟨u₀, w₀, rfl, hu₀, hw₀⟩ := template_link hl₀
  have hu₀ := λ sid h => hs₀ sid u₀ (hu₀ sid h)
  have hw₀ := λ sid h => hs₀ sid w₀ (hw₀ sid h)
  obtain ⟨hce, -, env, henv, tx, hp, hff⟩ := validate_singleton_ok_iff.mp hp₀
  refine validateTemplate_ok_iff.mpr ⟨(inst_checkEntities (id := id) hu₀ hw₀).symm.trans hce,
    λ env henv => ?_, env, henv, ?_⟩
  · -- The own-type link typechecks, and the template types exactly as it does.
    obtain ⟨u, w, hs, hl, hty⟩ := own_type_link (id := id) hwf hd henv
    have ⟨_, hp⟩ := (validate_or_impossible.mp (hall _ _ hs hl)).2 env henv
    rw [typecheckTemplate_eq]
    exact (check_of_falseOrSame hty).1 ((typecheckPolicy_eq ..).symm.trans hp)
  · -- The valid link is not `false` somewhere, so neither is the template there.
    have hle := (inst_falseOrSame (id := id) (by rwa [env_schema henv])
      (by rwa [env_schema henv])).1
    obtain ⟨tx₂, hc, hty⟩ :=
      (check_of_falseOrSame (id₂ := id) hle).2 ((typecheckPolicy_eq ..).symm.trans hp) hff
    exact ⟨tx₂, (typecheckTemplate_eq ..).trans hc, hty ▸ hff⟩

/--
A template is valid if and only if each of its links with valid slot entities
is valid or impossible (well-typed, but always false), and at least one is
valid. This assumes a well-formed schema, and distinct principal and resource
slots, as `?principal` and `?resource` are.
-/
theorem template_validation_iff (t : Template) (id : PolicyID) (schema : Schema)
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct) :
  validateTemplate t id schema = .ok () ↔
    (∀ slotEnv p, SlotsValid schema slotEnv → t.link? id slotEnv = .ok p →
      validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy id)) ∧
    ∃ slotEnv p, SlotsValid schema slotEnv ∧ t.link? id slotEnv = .ok p ∧
      validate [p] schema = .ok () :=
  ⟨λ hv => ⟨λ slotEnv p hs hl => template_validation_is_sound t id slotEnv p schema hv hl hs,
      validated_template_has_valid_link t id schema hwf hd hv⟩,
    λ ⟨hall, hvalid⟩ => template_validation_is_complete t id schema hwf hd hall hvalid⟩

end Cedar.Thm
