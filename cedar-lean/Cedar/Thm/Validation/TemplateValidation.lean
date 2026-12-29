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

The theorems relate a template to all of its candidate links (every way of
filling its slots with entities valid according to the schema).

* `template_validation_iff`: a template is valid if and only if each of its
  candidate links is valid or impossible, and at least one is valid.
* `template_impossible_iff`: a template is impossible if and only if each of
  its candidate links is impossible.
* `template_error_iff`: a template is invalid (but not impossible) if and only if
  some candidate link is invalid (but not impossible).
-/

@[expose] public section

namespace Cedar.Thm

open Cedar.Data
open Cedar.Spec
open Cedar.Validation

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
  (hv : env.schema.isValidEntityUID uid) :
  typeOf (.lit (.entityUID uid)) c env = .ok (.lit (.entityUID uid) (.entity uid.ty), ∅) := by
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
  (hv : ∀ sid, s.slot? = some sid → env.schema.isValidEntityUID u) :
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
  (hu : ∀ sid, t.principalScope.scope.slot? = some sid → env.schema.isValidEntityUID u)
  (hv : ∀ sid, t.resourceScope.scope.slot? = some sid → env.schema.isValidEntityUID v) :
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
If `r₁` types as `false` or as `r₂` does, then `r₁` checks, as `false` or with
the same type, if `r₂` does; `r₂` fails to check as `r₁` does; and `r₂` checks
with the same type if `r₁` does as other than `false`.
-/
theorem check_of_falseOrSame {r₁ r₂ : ResultType} {id : PolicyID} (h : FalseOrSame r₁ r₂) :
  (∀ {tx}, check id r₂ = .ok tx →
    ∃ tx₁, check id r₁ = .ok tx₁ ∧ (tx₁.typeOf = .bool .ff ∨ tx₁.typeOf = tx.typeOf)) ∧
  (∀ {e}, check id r₁ = .error e → check id r₂ = .error e) ∧
  ∀ {tx}, check id r₁ = .ok tx → (tx.typeOf == .bool .ff) = false →
    ∃ tx₂, check id r₂ = .ok tx₂ ∧ tx₂.typeOf = tx.typeOf := by
  rcases h with ⟨tx, c, rfl, hff⟩ | h
  · simp [check, hff, subty, lub?, lubBool]
  rcases r₁ with _ | ⟨tx₁, c₁⟩ <;> rcases r₂ with _ | ⟨tx₂, c₂⟩ <;>
    simp_all [check, typing, Except.map]
  split <;> simp_all

/-- Checking a typing never reports an impossible policy. -/
theorem check_ne_impossible (id id' : PolicyID) (r : ResultType) :
  check id r ≠ .error (.impossiblePolicy id') := by
  rcases r with _ | ⟨tx, c⟩ <;> simp only [check, ne_eq, reduceCtorEq, Except.error.injEq,
    not_false_eq_true]
  split <;> simp

----- Entity literals -----

/-- A linked scope's entity literals check as its template scope's, given a valid slot entity. -/
theorem inst_scope_checkEntities {schema : Schema} {s : ScopeTemplate} {v : Var} {u : EntityUID}
  (hu : ∀ sid, s.slot? = some sid → schema.isValidEntityUID u) :
  checkEntities schema ((s.inst u).toExpr v) = s.checkEntities schema v := by
  cases s <;> (try (rename_i x; cases x)) <;> try rfl
  all_goals
    simp_all [ScopeTemplate.slot?, ScopeTemplate.inst, EntityUIDOrSlot.inst,
      ScopeTemplate.checkEntities, Scope.toExpr, Var.eqEntityUID, Var.inEntityUID,
      Var.isEntityType, checkEntities]
  split <;> rfl

/-- A link's entity literals check exactly as its template's, given valid slot entities. -/
theorem inst_checkEntities {schema : Schema} {t : Template} {id : PolicyID} {u v : EntityUID}
  (hu : ∀ sid, t.principalScope.scope.slot? = some sid → schema.isValidEntityUID u)
  (hv : ∀ sid, t.resourceScope.scope.slot? = some sid → schema.isValidEntityUID v) :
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

/-- An entity check followed by `k` is impossible exactly when the check succeeds and `k` is. -/
theorem mapError_bind_impossible {e : Except TypeError Unit} {id id' : PolicyID}
  {k : ValidationResult} :
  ((e.mapError (.typeError id)).bind λ _ => k) = .error (.impossiblePolicy id') ↔
    e = .ok () ∧ k = .error (.impossiblePolicy id') := by
  cases e <;> simp [Except.mapError, Except.bind]

/-- An entity check followed by `k` fails exactly when the check does, or `k` does. -/
theorem mapError_bind_error {e : Except TypeError Unit} {id : PolicyID} {k : ValidationResult}
  {err : ValidationError} :
  ((e.mapError (.typeError id)).bind λ _ => k) = .error err ↔
    (∃ te, e = .error te ∧ err = .typeError id te) ∨ (e = .ok () ∧ k = .error err) := by
  cases e <;> simp [Except.mapError, Except.bind, eq_comm]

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

/--
Checking every environment, with checks that are never reported as impossible,
reports an impossible policy exactly when each check succeeds as `false`.
-/
theorem checkEnvironments_impossible {f : TypeEnv → Except ValidationError TypedExpr}
  {envs : List TypeEnv} {id : PolicyID} (hf : ∀ env, f env ≠ .error (.impossiblePolicy id)) :
  (do let tys ← envs.mapM f; if allFalse tys then .error (.impossiblePolicy id) else .ok ()) =
    (.error (.impossiblePolicy id) : ValidationResult) ↔
  ∀ env ∈ envs, ∃ tx, f env = .ok tx ∧ tx.typeOf = .bool .ff := by
  cases hm : envs.mapM f <;> simp only [bind, Except.bind]
  · have ⟨_, _, _⟩ := List.mapM_error_implies_exists_error hm
    grind
  · have := List.mapM_ok_implies_all_ok hm
    have := List.mapM_ok_implies_all_from_ok hm
    split <;> simp_all [allFalse] <;> grind

/-- Checking every environment fails other than as impossible only when some check fails. -/
theorem checkEnvironments_error {f : TypeEnv → Except ValidationError TypedExpr}
  {envs : List TypeEnv} {id : PolicyID} {e : ValidationError}
  (h : (do let tys ← envs.mapM f; if allFalse tys then .error (.impossiblePolicy id) else .ok ()) =
    (.error e : ValidationResult))
  (he : e ≠ .impossiblePolicy id) :
  envs.mapM f = .error e := by
  cases hm : envs.mapM f <;> simp only [hm, bind, Except.bind, Except.error.injEq] at h
  · rw [h]
  · split at h <;> simp_all

/--
If `f` fails on `xs`, it does so first at some `x` with error `e`; any `g`
that succeeds wherever `f` does, and fails at `x` with `e`, then fails on `xs`
with `e` too.
-/
theorem mapM_error_first {α β γ} {f : α → Except γ β} {xs : List α} {e : γ}
  (h : xs.mapM f = .error e) :
  ∃ x ∈ xs, f x = .error e ∧ ∀ g : α → Except γ β,
    (∀ x' ∈ xs, (∃ y, f x' = .ok y) → ∃ y, g x' = .ok y) → g x = .error e →
    xs.mapM g = .error e := by
  induction xs with
  | nil => cases h
  | cons a rest ih =>
    cases hfa : f a with
    | error e' =>
      simp only [List.mapM_cons, hfa, bind, Except.bind, Except.error.injEq] at h
      subst h
      refine ⟨a, List.mem_cons_self, hfa, λ g _ hg => ?_⟩
      simp [List.mapM_cons, hg, bind, Except.bind]
    | ok b =>
      cases hm : rest.mapM f <;> simp [List.mapM_cons, hfa, hm, bind, Except.bind, pure,
        Except.pure] at h
      subst h
      obtain ⟨x, hx, hfx, hg⟩ := ih hm
      refine ⟨x, List.mem_cons_of_mem _ hx, hfx, λ g hok hgx => ?_⟩
      obtain ⟨y, hy⟩ := hok a List.mem_cons_self ⟨b, hfa⟩
      have := hg g (λ x' hx' => hok x' (List.mem_cons_of_mem _ hx')) hgx
      simp [List.mapM_cons, hy, this, bind, Except.bind]

----- Environments and slots -----

/-- An environment of `schema` has `schema`'s entity and action schemas. -/
theorem env_schema {schema : Schema} {env : TypeEnv} (henv : env ∈ schema.environments) :
  env.schema = schema := by
  obtain ⟨h₁, h₂, _⟩ := mem_environments henv
  rw [TypeEnv.schema, h₁, h₂]

/-- Every slot entity is a valid entity of the schema. -/
def SlotsValid (schema : Schema) (slotEnv : SlotEnv) : Prop :=
  ∀ sid u, slotEnv.find? sid = some u → schema.isValidEntityUID u

/--
A link with valid slot entities keeps the template's id and entity literal
check, and in each environment types as `false` or as the template does.
-/
theorem valid_link {t : Template} {id : PolicyID} {slotEnv : SlotEnv} {p : Policy}
  {schema : Schema} (hlink : t.link? id slotEnv = .ok p) (hslots : SlotsValid schema slotEnv) :
  p.id = id ∧ checkEntities schema p.toExpr = t.checkEntities schema ∧
    ∀ env ∈ schema.environments,
      FalseOrSame (typeOf (substituteAction env.reqty.action p.toExpr) ∅ env)
        (typeOfTemplate t env env.reqty.principal env.reqty.resource) := by
  obtain ⟨u, v, rfl, hu, hv⟩ := template_link hlink
  have hu := λ sid h => hslots sid u (hu sid h)
  have hv := λ sid h => hslots sid v (hv sid h)
  exact ⟨rfl, inst_checkEntities hu hv,
    λ env henv => (inst_falseOrSame (by rwa [env_schema henv]) (by rwa [env_schema henv])).1⟩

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
  exacts [hu.2, hw.2]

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
  exact (inst_falseOrSame (λ _ _ => hvu) (λ _ _ => hvw)).2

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
Every candidate link of a valid template is valid, or is impossible.
-/
theorem template_validation_is_sound (t : Template) (id : PolicyID) (slotEnv : SlotEnv) (p : Policy)
  (schema : Schema)
  (hv : validateTemplate t id schema = .ok ())
  (hlink : t.link? id slotEnv = .ok p)
  (hslots : SlotsValid schema slotEnv) :
  validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy id) := by
  obtain ⟨rfl, hce', hle⟩ := valid_link hlink hslots
  have ⟨hce, hall, _⟩ := validateTemplate_ok_iff.mp hv
  refine validate_or_impossible.mpr ⟨hce'.trans hce, λ env henv => ?_⟩
  simp only [typecheckPolicy_eq, typecheckTemplate_eq] at hall ⊢
  have ⟨_, hc, _⟩ := (check_of_falseOrSame (hle env henv)).1 (hall env henv).choose_spec
  exact ⟨_, hc⟩

/--
A valid template has at least one candidate link that is valid.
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
    (check_of_falseOrSame hty).2.2 ((typecheckTemplate_eq ..).symm.trans htx) hff
  refine ⟨_, _, hs, hl, validate_singleton_ok_iff.mpr ⟨hce, hall, env, henv, _, ?_, h ▸ hff⟩⟩
  exact (typecheckPolicy_eq ..).trans hc

/--
If template validation reports the template impossible, every candidate link of
it, with valid slot entities, is impossible.
-/
theorem template_impossible_links_impossible (t : Template) (id : PolicyID) (slotEnv : SlotEnv)
  (p : Policy) (schema : Schema)
  (hv : validateTemplate t id schema = .error (.impossiblePolicy id))
  (hlink : t.link? id slotEnv = .ok p)
  (hslots : SlotsValid schema slotEnv) :
  validate [p] schema = .error (.impossiblePolicy id) := by
  obtain ⟨rfl, hce', hle⟩ := valid_link hlink hslots
  have ⟨hce, hall⟩ := mapError_bind_impossible.mp hv
  rw [checkEnvironments_impossible (typecheckTemplate_eq t p.id · ▸ check_ne_impossible _ _ _)]
    at hall
  rw [validate_singleton]
  refine mapError_bind_impossible.mpr ⟨hce'.trans hce, (checkEnvironments_impossible
    (typecheckPolicy_eq p · ▸ check_ne_impossible _ _ _)).mpr λ env henv => ?_⟩
  obtain ⟨tx, htx, hff⟩ := hall env henv
  rw [typecheckTemplate_eq] at htx
  rw [typecheckPolicy_eq]
  have ⟨_, hc, hty⟩ := (check_of_falseOrSame (hle env henv)).1 htx
  exact ⟨_, hc, hty.elim id (·.trans hff)⟩

/--
If template validation fails other than as impossible, some candidate link of the
template, with valid slot entities, fails validation with the same error.
-/
theorem template_error_has_failing_link (t : Template) (id : PolicyID) (schema : Schema)
  (e : ValidationError)
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct)
  (hne : schema.environments ≠ [])
  (hv : validateTemplate t id schema = .error e) (he : e ≠ .impossiblePolicy id) :
  ∃ slotEnv p, SlotsValid schema slotEnv ∧ t.link? id slotEnv = .ok p ∧
    validate [p] schema = .error e := by
  rcases mapError_bind_error.mp hv with ⟨te, hce, rfl⟩ | ⟨hce, hk⟩
  · -- Every link's entity literals fail to check as the template's do.
    obtain ⟨env, henv⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨u, w, hs, hl, -⟩ := own_type_link (id := id) hwf hd henv
    obtain ⟨-, hce', -⟩ := valid_link hl hs
    exact ⟨_, _, hs, hl,
      (validate_singleton ..).trans (mapError_bind_error.mpr (.inl ⟨te, hce'.trans hce, rfl⟩))⟩
  -- The own-type link of the first environment where the template fails, fails there too.
  obtain ⟨env, henv, htx, hfirst⟩ := mapM_error_first (checkEnvironments_error hk he)
  obtain ⟨u, w, hs, hl, hty⟩ := own_type_link (id := id) hwf hd henv
  obtain ⟨-, hce', hle⟩ := valid_link hl hs
  have hok : ∀ env' ∈ schema.environments, (∃ tx, typecheckTemplate t id env' = .ok tx) →
      ∃ tx, typecheckPolicy (t.inst id u w) env' = .ok tx := by
    rintro env' henv' ⟨_, htx'⟩
    rw [typecheckTemplate_eq] at htx'
    rw [typecheckPolicy_eq]
    have ⟨_, hc, _⟩ := (check_of_falseOrSame (hle env' henv')).1 htx'
    exact ⟨_, hc⟩
  have herr : typecheckPolicy (t.inst id u w) env = .error e := by
    rw [typecheckTemplate_eq] at htx
    exact (typecheckPolicy_eq ..).trans ((check_of_falseOrSame hty).2.1 htx)
  refine ⟨_, _, hs, hl, (validate_singleton ..).trans
    (mapError_bind_error.mpr (.inr ⟨hce'.trans hce, ?_⟩))⟩
  simp [hfirst _ hok herr, bind, Except.bind]

/--
Completeness of template validation: if each candidate link of `t`, with valid
slot entities, is valid or impossible, and at least one is valid, then `t` is
valid.
-/
theorem template_validation_is_complete (t : Template) (id : PolicyID) (schema : Schema)
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct)
  (hall : ∀ slotEnv p, SlotsValid schema slotEnv → t.link? id slotEnv = .ok p →
    validate [p] schema = .ok () ∨ validate [p] schema = .error (.impossiblePolicy id))
  (hvalid : ∃ slotEnv p, SlotsValid schema slotEnv ∧ t.link? id slotEnv = .ok p ∧
    validate [p] schema = .ok ()) :
  validateTemplate t id schema = .ok () := by
  obtain ⟨slotEnv₀, p₀, hs₀, hl₀, hp₀⟩ := hvalid
  cases hv : validateTemplate t id schema with
  | ok _ => rfl
  | error e =>
    by_cases he : e = .impossiblePolicy id
    · -- Then the valid link would be impossible.
      subst he
      have := template_impossible_links_impossible t id slotEnv₀ p₀ schema hv hl₀ hs₀
      simp [this] at hp₀
    · -- Then some link would fail with `e`.
      have hne : schema.environments ≠ [] := by
        obtain ⟨-, -, env, henv, -⟩ := validate_singleton_ok_iff.mp hp₀
        exact List.ne_nil_of_mem henv
      obtain ⟨slotEnv, p, hs, hl, hp⟩ :=
        template_error_has_failing_link t id schema e hwf hd hne hv he
      rcases hall slotEnv p hs hl with h | h <;> rw [h] at hp <;> simp_all

----- Biconditionals composed from the above theorems -----

/--
A template is valid if and only if each of its candidate links, with valid slot
entities, is valid or impossible (well-typed, but always false), and at least
one is valid.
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

/--
A template is invalid (and not impossible) if and only if some candidate link is
invalid (and not impossible).
-/
theorem template_error_iff (t : Template) (id : PolicyID) (schema : Schema)
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct)
  (hne : schema.environments ≠ []) :
  (∃ e, validateTemplate t id schema = .error e ∧ e ≠ .impossiblePolicy id) ↔
    ∃ slotEnv p e, SlotsValid schema slotEnv ∧ t.link? id slotEnv = .ok p ∧
      validate [p] schema = .error e ∧ e ≠ .impossiblePolicy id := by
  constructor
  · rintro ⟨e, hv, he⟩
    obtain ⟨slotEnv, p, hs, hl, hp⟩ :=
      template_error_has_failing_link t id schema e hwf hd hne hv he
    exact ⟨slotEnv, p, e, hs, hl, hp, he⟩
  · rintro ⟨slotEnv, p, e, hs, hl, hp, he⟩
    cases hv : validateTemplate t id schema with
    | ok _ =>
      rcases template_validation_is_sound t id slotEnv p schema hv hl hs with h | h <;>
        simp_all
    | error e' =>
      refine ⟨e', rfl, λ he' => he ?_⟩
      subst he'
      have := template_impossible_links_impossible t id slotEnv p schema hv hl hs
      simp_all

/--
A template is impossible if and only if every candidate link of it, with valid
slot entities, is impossible.
-/
theorem template_impossible_iff (t : Template) (id : PolicyID) (schema : Schema)
  (hwf : schema.validateWellFormed = .ok ()) (hd : t.SlotsDistinct)
  (hne : schema.environments ≠ []) :
  validateTemplate t id schema = .error (.impossiblePolicy id) ↔
    ∀ slotEnv p, SlotsValid schema slotEnv → t.link? id slotEnv = .ok p →
      validate [p] schema = .error (.impossiblePolicy id) := by
  refine ⟨λ hv slotEnv p hs hl =>
    template_impossible_links_impossible t id slotEnv p schema hv hl hs, λ hall => ?_⟩
  cases hv : validateTemplate t id schema with
  | ok _ =>
    obtain ⟨slotEnv, p, hs, hl, hp⟩ := validated_template_has_valid_link t id schema hwf hd hv
    simp [hall slotEnv p hs hl] at hp
  | error e =>
    by_cases he : e = .impossiblePolicy id
    · rw [he]
    obtain ⟨slotEnv, p, hs, hl, hp⟩ :=
      template_error_has_failing_link t id schema e hwf hd hne hv he
    rw [hall slotEnv p hs hl, Except.error.injEq] at hp
    exact absurd hp.symm he
end Cedar.Thm
