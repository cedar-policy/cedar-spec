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

public import Cedar.Validation.Typechecker
import Cedar.Validation.Levels
public import Lean.Data.Json.FromToJson.Basic

/-! This file defines the Cedar validator. -/

namespace Cedar.Validation

open Cedar.Spec
open Cedar.Data

----- Definitions -----

/--
For a given action, compute the cross-product of the applicable principal and
resource types.
-/
def ActionSchemaEntry.requestTypes (action : EntityUID) (entry : ActionSchemaEntry) : List RequestType :=
  entry.appliesToPrincipal.toList.product entry.appliesToResource.toList |>.map
    (λ (principal, resource) => {
      principal,
      action,
      resource,
      context := entry.context
    })

/-- Return every schema-defined environment. -/
public def Schema.environments (schema : Schema) : List TypeEnv :=
  let requestTypes : List RequestType :=
    schema.acts.toList.flatMap (λ (action, entry) => entry.requestTypes action)
  requestTypes.map ({
    ets := schema.ets,
    acts := schema.acts,
    reqty := ·
  })

/--
  Return all the schema-defined environments for a particular `action`, or
  `none` if this action is not declared in the schema.

  Note that `some ∅` means something different than `none` -- `some ∅` means
  that the `action` was declared in the schema, but there are no valid
  environments for it
-/
public def Schema.environmentsForAction? (schema : Schema) (action : EntityUID) : Option (List TypeEnv) := do
  let ase ← schema.acts.find? action
  let p_r_pairs := List.productTR ase.appliesToPrincipal.elts ase.appliesToResource.elts
  some $ p_r_pairs.map λ (principal, resource) => {
    ets := schema.ets,
    acts := schema.acts,
    reqty := {
      principal,
      action,
      resource,
      context := ase.context,
    }
  }

/--
  Return the environment for the particular (p,a,r) tuple, or `none` if this
  is not a valid tuple in this schema
-/
public def Schema.environment? (schema : Schema) (principal resource : EntityType) (action : EntityUID) : Option TypeEnv := do
  let ase ← schema.acts.find? action
  match ase.appliesToPrincipal.contains principal, ase.appliesToResource.contains resource with
  | true, true => some {
    ets := schema.ets,
    acts := schema.acts,
    reqty := {
      principal,
      action,
      resource,
      context := ase.context,
    }
  }
  | _, _ => none -- principal and/or resource type are invalid for that action

public inductive ValidationError where
  | typeError (pid : PolicyID) (error : TypeError)
  | levelError (pid : PolicyID)
  | impossiblePolicy (pid : PolicyID)
deriving Repr, BEq

public instance : ToString ValidationError where
  toString
  | .typeError pid error => s!"typeError for {pid}: {repr error}"
  | .levelError pid => s!"levelError for {pid}"
  | .impossiblePolicy pid => s!"impossiblePolicy: {pid}"

public abbrev ValidationResult := Except ValidationError Unit

/-!
Check that all referenced entity types, actions, and enum entities are declared
in the schema.  The Lean model of typechecking _also_ does this check, but Rust
does it only as a separate pass.  This means the Rust validator will report
undefined entity types that the Lean typechecker ignores due to short-circuiting.
We include this validation pass so that the validators behave exactly the same,
but we don't need to prove anything about it for soundness.
-/
public def checkEntities (schema : Schema) : Expr → Except TypeError Unit
  | .lit (.entityUID uid) =>
    if schema.isValidEntityUID uid
    then .ok ()
    else .error (.unknownEntity uid.ty)
  | .unaryApp (.is ety) x₁ =>
    if schema.ets.contains ety || schema.acts.actionType? ety
    then checkEntities schema x₁
    else .error (.unknownEntity ety)
  | .lit _ | .var _ => .ok ()
  | .ite x₁ x₂ x₃ => do
    checkEntities schema x₁
    checkEntities schema x₂
    checkEntities schema x₃
  | .binaryApp _ x₁ x₂
  | .and x₁ x₂
  | .or x₁ x₂ => do
    checkEntities schema x₁
    checkEntities schema x₂
  | .getAttr x₁ _
  | .hasAttr x₁ _
  | .extHasAttr x₁ _ _
  | .unaryApp _ x₁ =>
    checkEntities schema x₁
  | .call _ xs
  | .set xs =>
    xs.attach.forM (λ x =>
      have _ := List.sizeOf_lt_of_mem x.property
      checkEntities schema x.val)
  | .record axs =>
    axs.attach₂.forM (checkEntities schema ·.val.snd)

public def mapOnVars (f : Var → Expr) : Expr → Expr
  | .lit l => .lit l
  | .var var => f var
  | .ite x₁ x₂ x₃ =>
    let x₁ := mapOnVars f x₁
    let x₂ := mapOnVars f x₂
    let x₃ := mapOnVars f x₃
    .ite x₁ x₂ x₃
  | .and x₁ x₂ =>
    let x₁ := mapOnVars f x₁
    let x₂ := mapOnVars f x₂
    .and x₁ x₂
  | .or x₁ x₂ =>
    let x₁ := mapOnVars f x₁
    let x₂ := mapOnVars f x₂
    .or x₁ x₂
  | .unaryApp op₁ x₁ =>
    let x₁ := mapOnVars f x₁
    .unaryApp op₁ x₁
  | .binaryApp op₂ x₁ x₂ =>
    let x₁ := mapOnVars f x₁
    let x₂ := mapOnVars f x₂
    .binaryApp op₂ x₁ x₂
  | .hasAttr x₁ a =>
    let x₁ := mapOnVars f x₁
    .hasAttr x₁ a
  | .extHasAttr x₁ a as =>
    let x₁ := mapOnVars f x₁
    .extHasAttr x₁ a as
  | .getAttr x₁ a =>
    let x₁ := mapOnVars f x₁
    .getAttr x₁ a
  | .set xs =>
    let xs := xs.map₁ (λ ⟨x, _⟩ => mapOnVars f x)
    .set xs
  | .record axs =>
    let axs := axs.map₂ (λ ⟨(a, x), _⟩ => (a, mapOnVars f x))
    .record axs
  | .call xfn xs =>
    let xs := xs.map₁ (λ ⟨x, _⟩ => mapOnVars f x)
    .call xfn xs

/- Substitute `action` variable for a literal EUID to improve typechecking precision. -/
public def substituteAction (uid : EntityUID) (expr : Expr) : Expr :=
  let f (var : Var) : Expr :=
    match var with
    | .action => .lit (.entityUID uid)
    | _ => .var var
  mapOnVars f expr

/-- Check that a policy is Boolean-typed. -/
public def typecheckPolicy (policy : Policy) (env : TypeEnv) : Except ValidationError TypedExpr :=
  let expr := substituteAction env.reqty.action policy.toExpr
  match typeOf expr ∅ env with
  | .ok (tx, _) =>
    if tx.typeOf ⊑ .bool .anyBool
    then .ok tx
    else .error (.typeError policy.id (.unexpectedType tx.typeOf))
  | .error e => .error (.typeError policy.id e)

public def typecheckPolicyWithLevel (policy : Policy) (level : Nat) (env : TypeEnv) : Except ValidationError TypedExpr := do
  let tx ← typecheckPolicy policy env
  if tx.checkLevel env level then
    .ok tx
  else
    .error (.levelError policy.id)

public def allFalse (txs : List TypedExpr) : Bool :=
  txs.all (TypedExpr.typeOf · == .bool .ff)

/-- Check a policy under multiple environments. -/
public def typecheckPolicyWithEnvironments (tc : Policy → TypeEnv → Except ValidationError TypedExpr) (policy : Policy) (schema : Schema) : ValidationResult := do
  (checkEntities schema policy.toExpr).mapError (.typeError policy.id)
  let policyTypes ← schema.environments.mapM (tc policy)
  if allFalse policyTypes then .error (.impossiblePolicy policy.id) else .ok ()

/--
Type a principal or resource scope template for variable `v`, of type `ety`,
where any slot is an entity of type `T`. The slots typed expression is a
placeholder that carries only its type since typed expressions cannot represent slots.
-/
public def typeOfTemplateScope (v : Var) (ety T : EntityType) (env : TypeEnv) : ScopeTemplate → ResultType
  | .any                       => typeOf (Scope.any.toExpr v) ∅ env
  | .eq (.entityUID e)         => typeOf ((Scope.eq e).toExpr v) ∅ env
  | .mem (.entityUID e)        => typeOf ((Scope.mem e).toExpr v) ∅ env
  | .is ety'                   => typeOf ((Scope.is ety').toExpr v) ∅ env
  | .isMem ety' (.entityUID e) => typeOf ((Scope.isMem ety' e).toExpr v) ∅ env
  | .eq (.slot _)              => slot (if ety = T then .anyBool else .ff)
  | .mem (.slot _)             => slot inType
  | .isMem ety' (.slot _)      => slot (if ety' = ety then inType else .ff)
where
  slot (b : BoolType) : ResultType := .ok (.lit (.bool true) (.bool b), ∅)
  inType : BoolType := if env.descendentOf ety T then .anyBool else .ff

/--
Type a template `t` in `env` with the slot type bindings `pT` and `rT` for `?principal` and `?resource` respectively.
-/
public def typeOfTemplate (t : Template) (env : TypeEnv) (pT rT : EntityType) : ResultType := do
  let a := env.reqty.action
  let p ← typeOfTemplateScope .principal env.reqty.principal pT env
    (match t.principalScope with | .principalScope s => s)
  typeOfAnd p (do
    let q ← typeOf (substituteAction a t.actionScope.toExpr) ∅ env
    typeOfAnd q (do
      let r ← typeOfTemplateScope .resource env.reqty.resource rT env
        (match t.resourceScope with | .resourceScope s => s)
      typeOfAnd r (typeOf (substituteAction a t.condition.toExpr) ∅ env)))

/--
Check that template `t` is Boolean-typed in `env`, for all candidate links.
-/
public def typecheckTemplate (t : Template) (id : PolicyID) (env : TypeEnv) : Except ValidationError TypedExpr :=
  -- Checking with `?principal : typeof(principal)` and `?resource : typeof(resource)` is representative of all links
  match typeOfTemplate t env env.reqty.principal env.reqty.resource with
  | .ok (tx, _) =>
    if tx.typeOf ⊑ .bool .anyBool
    then .ok tx
    else .error (.typeError id (.unexpectedType tx.typeOf))
  | .error e => .error (.typeError id e)

public def _root_.Cedar.Spec.ScopeTemplate.checkEntities (schema : Schema) (v : Var) : ScopeTemplate → Except TypeError Unit
  | .any                       => .ok ()
  | .eq (.entityUID e)         => Validation.checkEntities schema ((Scope.eq e).toExpr v)
  | .mem (.entityUID e)        => Validation.checkEntities schema ((Scope.mem e).toExpr v)
  | .is ety                    => Validation.checkEntities schema ((Scope.is ety).toExpr v)
  | .isMem ety (.entityUID e)  => Validation.checkEntities schema ((Scope.isMem ety e).toExpr v)
  | .eq (.slot _) | .mem (.slot _) => .ok ()
  | .isMem ety (.slot _)       => Validation.checkEntities schema ((Scope.is ety).toExpr v)

public def _root_.Cedar.Spec.Template.checkEntities (schema : Schema) (t : Template) : Except TypeError Unit := do
  (match t.principalScope with | .principalScope s => s).checkEntities schema .principal
  Validation.checkEntities schema t.actionScope.toExpr
  (match t.resourceScope with | .resourceScope s => s).checkEntities schema .resource
  Validation.checkEntities schema t.condition.toExpr

/--
Validate an unlinked template to check that all candidate links are boolean-typed
under all environments, and there is at least one candidate link which is not
guaranteed to be false under all environments. The candidate links are every way
of filling the template's slots with entities valid according to `schema`.
-/
public def validateTemplate (t : Template) (id : PolicyID) (schema : Schema) : ValidationResult := do
  (t.checkEntities schema).mapError (.typeError id)
  let templateTypes ← schema.environments.mapM (typecheckTemplate t id)
  if allFalse templateTypes then .error (.impossiblePolicy id) else .ok ()

/--
Analyze a set of policies to check that all are boolean-typed, and that
none are guaranteed to be false under all possible environments.
-/
public def validate (policies : Policies) (schema : Schema) : ValidationResult := do
  policies.forM (typecheckPolicyWithEnvironments typecheckPolicy · schema)

/--
Analyze a set of policies to check that all are boolean-typed, and that
none are guaranteed to be false under all possible environments.
-/
public def validateWithLevel (policies : Policies) (schema : Schema) (level : Nat) : ValidationResult :=
  policies.forM (typecheckPolicyWithEnvironments (typecheckPolicyWithLevel · level) · schema)

----- Derivations -----

deriving instance Repr for ValidationError

/-
Lossy serialization of errors to Json. This serialization provides some extra
information to DRT without having to derive `Lean.ToJson` for `Expr` and `CedarType`.
-/
public def validationErrorToJson : ValidationError → Lean.Json
  | .typeError _ (.lubErr _ _) => "lubErr"
  | .typeError _ (.unexpectedType _) => "unexpectedType"
  | .typeError _ (.attrNotFound _ _) => "attrNotFound"
  | .typeError _ (.tagNotFound _ _) => "tagNotFound"
  | .typeError _ (.unknownEntity _) => "unknownEntity"
  | .typeError _ (.extensionErr _) => "extensionErr"
  | .typeError _ .emptySetErr => "emptySetErr"
  | .typeError _ (.incompatibleSetTypes _) => "incompatibleSetTypes"
  | .levelError _ => "levelError"
  | .impossiblePolicy _ => "impossiblePolicy"

public instance : Lean.ToJson ValidationError where
  toJson := validationErrorToJson

-- Used to serialize `ValidationResult`
deriving instance Lean.ToJson for Except
public instance : Lean.ToJson Unit where
  toJson := λ _ => Lean.Json.null

end Cedar.Validation
