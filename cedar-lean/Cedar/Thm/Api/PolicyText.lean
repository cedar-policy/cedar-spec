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

public import Cedar.Api
public meta import Cedar.Api.PolicySet
public import Cedar.Thm.Api.Membership
public import Cedar.Thm.Authorization.Evaluator
import all Cedar.Api.Authorizer
import all Cedar.Spec.Authorizer
import all Cedar.Spec.Policy
import all Cedar.Spec.Value

/-!
# Transitivity of `in` in policies and in the API authorizer

`Cedar.Thm.Api.Membership` proves that `x in y` and `y in z` imply `x in z` for the evaluation of
expressions on a store of the API. This file lifts the property to policies and to
`Cedar.Api.isAuthorized`, and instantiates it on policies read from text with
`Cedar.Api.PolicySet.fromStr?`.

A *when-policy* is a policy with the given id and effect, whose three scopes are unconstrained and
that has one `when` condition. Its condition is satisfied exactly when the body of the condition
evaluates to `true` (`satisfied_whenPolicy_iff`).

The theorems on text fix the text of two policy sets and quantify over every store and request. The
reader of the policy text is `Cedar.Frontend.parsePolicies?`, and the equalities between the text and
the policy that it reads (`fromStr?_chain_permit` and the following theorems) are checked by
evaluating the parser with `native_decide`, as `Cedar.Frontend.Parsers.PolicyVerified` does for the
validity of its automaton. They depend on the axiom `Lean.ofReduceBool` for that reason. The
theorems on policies and on the API authorizer do not.
-/

namespace Cedar.Thm

open Cedar.Api
open Cedar.Data
open Cedar.Spec (evaluate satisfied hasError Policy Effect Expr)

/-- A policy with the given id and effect, whose scopes are unconstrained and that has one `when`
condition with the given body. -/
@[expose]
public def whenPolicy (id : Spec.PolicyID) (effect : Effect) (body : Expr) : Policy :=
  { id := id, effect := effect,
    principalScope := .principalScope .any,
    actionScope := .actionScope .any,
    resourceScope := .resourceScope .any,
    condition := [{ kind := .when, body := body }] }

/-- **A when-policy is satisfied exactly when its body is.** For every id `i`, effect `ef`, body `e`,
store `es` and request `req`, the expression of `whenPolicy i ef e` evaluates to `true` on `req` and
`es` exactly when `e` does. -/
public theorem evaluate_whenPolicy_iff
  (i : Spec.PolicyID) (ef : Effect) (e : Expr) (req : Spec.Request) (es : Spec.Entities) :
  evaluate (whenPolicy i ef e).toExpr req es = .ok true ↔ evaluate e req es = .ok true
:= by
  constructor
  · intro h
    have h1 : evaluate (Expr.and (.lit (.bool true)) (.and (.lit (.bool true)) e)) req es = .ok true
      := and_true_implies_right_true h
    have h2 : evaluate (Expr.and (.lit (.bool true)) e) req es = .ok true
      := and_true_implies_right_true h1
    exact and_true_implies_right_true h2
  · intro h
    simp only [whenPolicy, Spec.Policy.toExpr, Spec.PrincipalScope.toExpr, Spec.ActionScope.toExpr,
      Spec.ResourceScope.toExpr, Spec.Scope.toExpr, Spec.Condition.toExpr, Spec.Conditions.toExpr,
      List.reverse_cons, List.reverse_nil, List.nil_append, List.foldl_nil, evaluate, h,
      Spec.Result.as, Coe.coe, Spec.Value.asBool, bind, Except.bind]
    rfl

/-- **Satisfaction of a when-policy.** For every id `i`, effect `ef`, body `e`, store `es` and
request `req`, `satisfied (whenPolicy i ef e) req es` is `true` exactly when `e` evaluates to
`true` on `req` and `es`. -/
public theorem satisfied_whenPolicy_iff
  (i : Spec.PolicyID) (ef : Effect) (e : Expr) (req : Spec.Request) (es : Spec.Entities) :
  satisfied (whenPolicy i ef e) req es = true ↔ evaluate e req es = .ok true
:= by
  simp only [satisfied, decide_eq_true_eq]
  exact evaluate_whenPolicy_iff i ef e req es

/-- **A policy that is satisfied has no error.** For every policy `p`, store `es` and request `req`,
if `p` is satisfied then `hasError p req es` is `false`. -/
public theorem hasError_false_of_satisfied (p : Policy) (req : Spec.Request) (es : Spec.Entities) :
  satisfied p req es = true →
  hasError p req es = false
:= by
  intro h
  simp only [satisfied, decide_eq_true_eq] at h
  simp only [hasError, h]

/-- **A one-policy authorization with a determining policy has a satisfied policy.** For every
policy `p`, store `es` and request `req`, if the response of the Cedar authorizer on the list `[p]`
has at least one determining policy, then `p` is satisfied. -/
public theorem satisfied_of_determining_singleton
  (p : Policy) (req : Spec.Request) (es : Spec.Entities) :
  (Spec.isAuthorized req es [p]).determiningPolicies.isEmpty = false →
  satisfied p req es = true
:= by
  intro h
  by_contra hs
  have hs' : satisfied p req es = false := by simpa only [Bool.not_eq_true] using hs
  simp only [Spec.isAuthorized, Spec.satisfiedPolicies, Spec.satisfiedWithEffect, List.filterMap_cons,
    List.filterMap_nil, hs', Bool.and_false, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · exact absurd ((Set.isEmpty_make_eq_false _).mp h) (fun hh => hh rfl)
  · exact absurd ((Set.isEmpty_make_eq_false _).mp h) (fun hh => hh rfl)

/-- **Two satisfied policies with the same id and effect give the same response.** For every
policies `p` and `q` with the same id and the same effect, every store `es` and every request `req`,
if `p` and `q` are both satisfied, then the response of the Cedar authorizer on `[p]` is the response
of the Cedar authorizer on `[q]`. -/
public theorem isAuthorized_singleton_eq (p q : Policy) (req : Spec.Request) (es : Spec.Entities) :
  p.id = q.id →
  p.effect = q.effect →
  satisfied p req es = true →
  satisfied q req es = true →
  Spec.isAuthorized req es [p] = Spec.isAuthorized req es [q]
:= by
  intro hid hef hp hq
  have hep := hasError_false_of_satisfied p req es hp
  have heq := hasError_false_of_satisfied q req es hq
  simp only [Spec.isAuthorized, Spec.satisfiedPolicies, Spec.errorPolicies, Spec.satisfiedWithEffect,
    Spec.errored, List.filterMap_cons, List.filterMap_nil, hp, hq, hep, heq, hid, hef,
    Bool.and_true, Bool.false_eq_true, ↓reduceIte]

/-- **Transitivity of `in` for a policy.** For every `Entities` store `es`, request `req`, id `i`,
effect `ef` and expressions `x`, `y` and `z`, if the authorizer on the one policy `when { x in y &&
y in z }` has a determining policy, then the response of the authorizer on the one policy `when {
x in z }` with the same id and effect is the same response. More precisely, `ps₁` and `ps₂` are
policy sets whose policies are those two policies, and `Cedar.Api.isAuthorized req ps₂ es` is
`Cedar.Api.isAuthorized req ps₁ es` whenever the latter has a determining policy. -/
public theorem isAuthorized_mem_trans
  (es : Entities) (req : Spec.Request) (i : Spec.PolicyID) (ef : Effect) (x y z : Expr)
  (ps₁ ps₂ : PolicySet) :
  ps₁.toSpec = [whenPolicy i ef (.and (.binaryApp .mem x y) (.binaryApp .mem y z))] →
  ps₂.toSpec = [whenPolicy i ef (.binaryApp .mem x z)] →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂ hd
  have hs := satisfied_of_determining_singleton _ req es.toSpec
    (by simpa only [Api.isAuthorized, h₁] using hd)
  have hs₂ : satisfied (whenPolicy i ef (.binaryApp .mem x z)) req es.toSpec = true := by
    rw [satisfied_whenPolicy_iff] at hs ⊢
    exact entities_evaluate_and_mem_trans es req x y z hs
  simp only [Api.isAuthorized, h₁, h₂]
  exact (isAuthorized_singleton_eq (whenPolicy i ef (.and (.binaryApp .mem x y) (.binaryApp .mem y z)))
    (whenPolicy i ef (.binaryApp .mem x z)) req es.toSpec rfl rfl hs hs₂).symm

/-- **Transitivity of `in` for a policy with a chain of three.** For every `Entities` store `es`,
request `req`, id `i`, effect `ef` and expressions `x`, `y`, `z` and `w`, if the authorizer on the
one policy `when { x in y && y in z && z in w }` has a determining policy, then the response of the
authorizer on the one policy `when { x in w }` with the same id and effect is the same response. -/
public theorem isAuthorized_mem_trans₃
  (es : Entities) (req : Spec.Request) (i : Spec.PolicyID) (ef : Effect) (x y z w : Expr)
  (ps₁ ps₂ : PolicySet) :
  ps₁.toSpec = [whenPolicy i ef
    (.and (.and (.binaryApp .mem x y) (.binaryApp .mem y z)) (.binaryApp .mem z w))] →
  ps₂.toSpec = [whenPolicy i ef (.binaryApp .mem x w)] →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂ hd
  have hs := satisfied_of_determining_singleton _ req es.toSpec
    (by simpa only [Api.isAuthorized, h₁] using hd)
  have hs₂ : satisfied (whenPolicy i ef (.binaryApp .mem x w)) req es.toSpec = true := by
    rw [satisfied_whenPolicy_iff] at hs ⊢
    exact entities_evaluate_mem_trans es req x z w
      (entities_evaluate_and_mem_trans es req x y z (and_true_implies_left_true hs))
      (and_true_implies_right_true hs)
  simp only [Api.isAuthorized, h₁, h₂]
  exact (isAuthorized_singleton_eq
    (whenPolicy i ef (.and (.and (.binaryApp .mem x y) (.binaryApp .mem y z)) (.binaryApp .mem z w)))
    (whenPolicy i ef (.binaryApp .mem x w)) req es.toSpec rfl rfl hs hs₂).symm

/-! ### Policies read from text -/

/-- The expression of the entity uid `Ty::"id"`, for a type name without a namespace. -/
def uidExpr (ty id : String) : Expr := .lit (.entityUID ⟨⟨ty, []⟩, id⟩)

/-- **Transitivity of `in` in policy text.** For every `Entities` store `es` and request `req`, if
`ps₁` is the policy set read from the text
`permit(principal, action, resource) when { principal in User::"b" && User::"b" in resource };`
and `ps₂` is the one read from
`permit(principal, action, resource) when { principal in resource };`, and `ps₁` has a determining
policy on `req` and `es` (that is, the first policy is satisfied), then the response of
`Cedar.Api.isAuthorized` on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_text_mem_trans_permit
  (es : Entities) (req : Spec.Request) (ps₁ ps₂ : PolicySet) :
  PolicySet.fromStr? "permit(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in resource };" = some ps₁ →
  PolicySet.fromStr? "permit(principal, action, resource) when { principal in resource };" = some ps₂ →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂
  have e₁ : (PolicySet.fromStr? "permit(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in resource };").map (·.toSpec) = some [whenPolicy "policy0" .permit (.and (.binaryApp .mem (.var .principal) (uidExpr "User" "b")) (.binaryApp .mem (uidExpr "User" "b") (.var .resource)))] := by native_decide
  have e₂ : (PolicySet.fromStr? "permit(principal, action, resource) when { principal in resource };").map (·.toSpec) = some [whenPolicy "policy0" .permit (.binaryApp .mem (.var .principal) (.var .resource))] := by native_decide
  simp only [h₁, Option.map_some, Option.some.injEq] at e₁
  simp only [h₂, Option.map_some, Option.some.injEq] at e₂
  exact isAuthorized_mem_trans es req "policy0" .permit (.var .principal) (uidExpr "User" "b") (.var .resource) ps₁ ps₂ e₁ e₂

/-- **Transitivity of `in` in policy text, for `forbid`.** For every `Entities` store `es` and request `req`, if `ps₁` is the policy set read from the text `forbid(principal, action, resource) when { principal in User::"b" && User::"b" in resource };` and `ps₂` is the one read from `forbid(principal, action, resource) when { principal in resource };`, and `ps₁` has a determining policy on `req` and `es`, then the response of `Cedar.Api.isAuthorized` on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_text_mem_trans_forbid
  (es : Entities) (req : Spec.Request) (ps₁ ps₂ : PolicySet) :
  PolicySet.fromStr? "forbid(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in resource };" = some ps₁ →
  PolicySet.fromStr? "forbid(principal, action, resource) when { principal in resource };" = some ps₂ →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂
  have e₁ : (PolicySet.fromStr? "forbid(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in resource };").map (·.toSpec) =
      some [whenPolicy "policy0" .forbid (.and (.binaryApp .mem (.var .principal) (uidExpr "User" "b")) (.binaryApp .mem (uidExpr "User" "b") (.var .resource)))] := by native_decide
  have e₂ : (PolicySet.fromStr? "forbid(principal, action, resource) when { principal in resource };").map (·.toSpec) =
      some [whenPolicy "policy0" .forbid (.binaryApp .mem (.var .principal) (.var .resource))] := by native_decide
  simp only [h₁, Option.map_some, Option.some.injEq] at e₁
  simp only [h₂, Option.map_some, Option.some.injEq] at e₂
  exact isAuthorized_mem_trans es req "policy0" .forbid (.var .principal) (uidExpr "User" "b") (.var .resource) ps₁ ps₂ e₁ e₂

/-- **Transitivity of `in` in policy text, with a set on the right.** For every `Entities` store `es` and request `req`, if `ps₁` is the policy set read from the text `permit(principal, action, resource) when { principal in User::"b" && User::"b" in [Group::"c", Group::"d"] };` and `ps₂` is the one read from `permit(principal, action, resource) when { principal in [Group::"c", Group::"d"] };`, and `ps₁` has a determining policy on `req` and `es`, then the response of `Cedar.Api.isAuthorized` on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_text_mem_trans_set
  (es : Entities) (req : Spec.Request) (ps₁ ps₂ : PolicySet) :
  PolicySet.fromStr? "permit(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in [Group::\"c\", Group::\"d\"] };" = some ps₁ →
  PolicySet.fromStr? "permit(principal, action, resource) when { principal in [Group::\"c\", Group::\"d\"] };" = some ps₂ →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂
  have e₁ : (PolicySet.fromStr? "permit(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in [Group::\"c\", Group::\"d\"] };").map (·.toSpec) =
      some [whenPolicy "policy0" .permit (.and (.binaryApp .mem (.var .principal) (uidExpr "User" "b")) (.binaryApp .mem (uidExpr "User" "b") (.set [uidExpr "Group" "c", uidExpr "Group" "d"])))] := by native_decide
  have e₂ : (PolicySet.fromStr? "permit(principal, action, resource) when { principal in [Group::\"c\", Group::\"d\"] };").map (·.toSpec) =
      some [whenPolicy "policy0" .permit (.binaryApp .mem (.var .principal) (.set [uidExpr "Group" "c", uidExpr "Group" "d"]))] := by native_decide
  simp only [h₁, Option.map_some, Option.some.injEq] at e₁
  simp only [h₂, Option.map_some, Option.some.injEq] at e₂
  exact isAuthorized_mem_trans es req "policy0" .permit (.var .principal) (uidExpr "User" "b") (.set [uidExpr "Group" "c", uidExpr "Group" "d"]) ps₁ ps₂ e₁ e₂

/-- **Transitivity of `in` in policy text, through a chain of three.** For every `Entities` store `es` and request `req`, if `ps₁` is the policy set read from the text `permit(principal, action, resource) when { principal in User::"b" && User::"b" in User::"c" && User::"c" in resource };` and `ps₂` is the one read from `permit(principal, action, resource) when { principal in resource };`, and `ps₁` has a determining policy on `req` and `es`, then the response of `Cedar.Api.isAuthorized` on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_text_mem_trans₃
  (es : Entities) (req : Spec.Request) (ps₁ ps₂ : PolicySet) :
  PolicySet.fromStr? "permit(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in User::\"c\" && User::\"c\" in resource };" = some ps₁ →
  PolicySet.fromStr? "permit(principal, action, resource) when { principal in resource };" = some ps₂ →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂
  have e₁ : (PolicySet.fromStr? "permit(principal, action, resource) when { principal in User::\"b\" && User::\"b\" in User::\"c\" && User::\"c\" in resource };").map (·.toSpec) =
      some [whenPolicy "policy0" .permit (.and (.and (.binaryApp .mem (.var .principal) (uidExpr "User" "b")) (.binaryApp .mem (uidExpr "User" "b") (uidExpr "User" "c"))) (.binaryApp .mem (uidExpr "User" "c") (.var .resource)))] := by native_decide
  have e₂ : (PolicySet.fromStr? "permit(principal, action, resource) when { principal in resource };").map (·.toSpec) =
      some [whenPolicy "policy0" .permit (.binaryApp .mem (.var .principal) (.var .resource))] := by native_decide
  simp only [h₁, Option.map_some, Option.some.injEq] at e₁
  simp only [h₂, Option.map_some, Option.some.injEq] at e₂
  exact isAuthorized_mem_trans₃ es req "policy0" .permit (.var .principal) (uidExpr "User" "b") (uidExpr "User" "c") (.var .resource) ps₁ ps₂ e₁ e₂

end Cedar.Thm
