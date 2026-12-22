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
public import Cedar.Thm.Api.PolicyText
public meta import Cedar.Api.PolicySet
import all Cedar.Api.Authorizer
import all Cedar.Spec.Authorizer
import all Cedar.Spec.Policy
import all Cedar.Spec.Value

/-!
# Group membership in the scope of a policy

A policy `permit(principal in Group::"b", action, resource);` is satisfied by a request whose principal
is in `Group::"b"`. If `Group::"b"` is in `Group::"c"` in the entity store, then every request that
satisfies this policy satisfies `permit(principal in Group::"c", action, resource);` too, because
`in` is transitive on the stores of the API (`Cedar.Thm.entities_inₑ_trans`). This file proves
that statement for policies, for `Cedar.Api.isAuthorized`, and for policies read from text.
-/

namespace Cedar.Thm

open Cedar.Api
open Cedar.Data
open Cedar.Spec (inₑ evaluate satisfied Policy Effect Expr)

/-- A policy with the given id and effect, whose principal scope is `principal in u`, and whose
action scope, resource scope and conditions are unconstrained. -/
@[expose]
public def principalInPolicy (id : Spec.PolicyID) (effect : Effect) (u : Spec.EntityUID) : Policy :=
  { id := id, effect := effect,
    principalScope := .principalScope (.mem u),
    actionScope := .actionScope .any,
    resourceScope := .resourceScope .any,
    condition := [] }

/-- A policy with the given id and effect, whose resource scope is `resource in u`, and whose
principal scope, action scope and conditions are unconstrained. -/
@[expose]
public def resourceInPolicy (id : Spec.PolicyID) (effect : Effect) (u : Spec.EntityUID) : Policy :=
  { id := id, effect := effect,
    principalScope := .principalScope .any,
    actionScope := .actionScope .any,
    resourceScope := .resourceScope (.mem u),
    condition := [] }

/-- **Satisfaction of a policy with a principal scope `in`.** For every id `i`, effect `ef`, entity
uid `u`, store `es` and request `req`, `principalInPolicy i ef u` is satisfied exactly when the
principal of `req` is in `u`, in the sense of `inₑ`, in `es`. -/
public theorem satisfied_principalInPolicy_iff
  (i : Spec.PolicyID) (ef : Effect) (u : Spec.EntityUID) (req : Spec.Request) (es : Spec.Entities) :
  satisfied (principalInPolicy i ef u) req es = true ↔
  evaluate (.binaryApp .mem (.var .principal) (.lit (.entityUID u))) req es = .ok true
:= by
  simp only [satisfied, decide_eq_true_eq]
  constructor
  · intro h
    exact and_true_implies_left_true h
  · intro h
    simp only [principalInPolicy, Spec.Policy.toExpr, Spec.PrincipalScope.toExpr,
      Spec.ActionScope.toExpr, Spec.ResourceScope.toExpr, Spec.Scope.toExpr, Spec.Var.inEntityUID,
      Spec.Condition.toExpr, Spec.Conditions.toExpr, List.reverse_nil, evaluate, Spec.Result.as,
      Coe.coe, Spec.Value.asBool, bind, Except.bind] at h ⊢
    simp only [h]
    rfl

/-- **Satisfaction of a policy with a resource scope `in`.** For every id `i`, effect `ef`, entity
uid `u`, store `es` and request `req`, `resourceInPolicy i ef u` is satisfied exactly when the
resource of `req` is in `u`, in the sense of `inₑ`, in `es`. -/
public theorem satisfied_resourceInPolicy_iff
  (i : Spec.PolicyID) (ef : Effect) (u : Spec.EntityUID) (req : Spec.Request) (es : Spec.Entities) :
  satisfied (resourceInPolicy i ef u) req es = true ↔
  evaluate (.binaryApp .mem (.var .resource) (.lit (.entityUID u))) req es = .ok true
:= by
  simp only [satisfied, decide_eq_true_eq]
  constructor
  · intro h
    exact and_true_implies_left_true (and_true_implies_right_true
      (and_true_implies_right_true h))
  · intro h
    simp only [resourceInPolicy, Spec.Policy.toExpr, Spec.PrincipalScope.toExpr,
      Spec.ActionScope.toExpr, Spec.ResourceScope.toExpr, Spec.Scope.toExpr, Spec.Var.inEntityUID,
      Spec.Conditions.toExpr, List.reverse_nil, evaluate, Spec.Result.as,
      Coe.coe, Spec.Value.asBool, bind, Except.bind] at h ⊢
    simp only [h]
    rfl

/-- The evaluation of `b in c` for the entity uids `b` and `c` as literals is `true` when `inₑ b c es`
is `true`. -/
theorem evaluate_mem_lit (es : Spec.Entities) (req : Spec.Request) (b c : Spec.EntityUID) :
  inₑ b c es = true →
  evaluate (.binaryApp .mem (.lit (.entityUID b)) (.lit (.entityUID c))) req es = .ok true
:= by
  intro h
  simp only [evaluate, bind, Except.bind, Spec.apply₂, h]

/-- **Transitivity of `in` through the store, for a principal scope.** For every store `es`, request
`req`, id `i`, effect `ef` and entity uids `b` and `c`, if `principal` of `req` is in `b` (the
policy `principalInPolicy i ef b` is satisfied) and `b` is in `c` in `es`, then the policy
`principalInPolicy i ef c` is satisfied. -/
public theorem satisfied_principalInPolicy_trans
  (es : Entities) (req : Spec.Request) (i : Spec.PolicyID) (ef : Effect) (b c : Spec.EntityUID) :
  inₑ b c es.toSpec = true →
  satisfied (principalInPolicy i ef b) req es.toSpec = true →
  satisfied (principalInPolicy i ef c) req es.toSpec = true
:= by
  intro hbc hs
  rw [satisfied_principalInPolicy_iff] at hs ⊢
  exact entities_evaluate_mem_trans es req (.var .principal) (.lit (.entityUID b)) (.lit (.entityUID c)) hs
    (evaluate_mem_lit es.toSpec req b c hbc)

/-- **Transitivity of `in` through the store, for the authorizer, with a principal scope.** For every
store `es`, request `req`, id `i`, effect `ef`, entity uids `b` and `c`, and policy sets `ps₁` and
`ps₂` whose only policies are `principalInPolicy i ef b` and `principalInPolicy i ef c`, if `b` is in `c` in
`es` and the response of `Cedar.Api.isAuthorized` on `ps₁` has a determining policy, then the response
on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_principalIn_trans
  (es : Entities) (req : Spec.Request) (i : Spec.PolicyID) (ef : Effect) (b c : Spec.EntityUID)
  (ps₁ ps₂ : PolicySet) :
  ps₁.toSpec = [principalInPolicy i ef b] →
  ps₂.toSpec = [principalInPolicy i ef c] →
  inₑ b c es.toSpec = true →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂ hbc hd
  have hs := satisfied_of_determining_singleton _ req es.toSpec
    (by simpa only [Api.isAuthorized, h₁] using hd)
  have hs₂ := satisfied_principalInPolicy_trans es req i ef b c hbc hs
  simp only [Api.isAuthorized, h₁, h₂]
  exact (isAuthorized_singleton_eq (principalInPolicy i ef b) (principalInPolicy i ef c) req es.toSpec
    rfl rfl hs hs₂).symm

/-- **Transitivity of `in` through the store, in policy text, with a principal scope.** For every store
`es` and request `req`, if `ps₁` is the policy set read from the text
`permit(principal in Group::"b", action, resource);` and `ps₂` is the one read from the text with `Group::"c"` in place of `Group::"b"`, `Group::"b"` is in
`Group::"c"` in `es`, and the response of `Cedar.Api.isAuthorized` on `ps₁` has a determining policy,
then the response on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_text_principalIn_trans
  (es : Entities) (req : Spec.Request) (ps₁ ps₂ : PolicySet) :
  PolicySet.fromStr? "permit(principal in Group::\"b\", action, resource);" = some ps₁ →
  PolicySet.fromStr? "permit(principal in Group::\"c\", action, resource);" = some ps₂ →
  inₑ ⟨⟨"Group", []⟩, "b"⟩ ⟨⟨"Group", []⟩, "c"⟩ es.toSpec = true →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂
  have e₁ : (PolicySet.fromStr? "permit(principal in Group::\"b\", action, resource);").map (·.toSpec) =
      some [principalInPolicy "policy0" .permit ⟨⟨"Group", []⟩, "b"⟩] := by native_decide
  have e₂ : (PolicySet.fromStr? "permit(principal in Group::\"c\", action, resource);").map (·.toSpec) =
      some [principalInPolicy "policy0" .permit ⟨⟨"Group", []⟩, "c"⟩] := by native_decide
  simp only [h₁, Option.map_some, Option.some.injEq] at e₁
  simp only [h₂, Option.map_some, Option.some.injEq] at e₂
  exact isAuthorized_principalIn_trans es req "policy0" .permit _ _ ps₁ ps₂ e₁ e₂

/-- **Transitivity of `in` through the store, for a resource scope.** For every store `es`, request
`req`, id `i`, effect `ef` and entity uids `b` and `c`, if `resource` of `req` is in `b` (the
policy `resourceInPolicy i ef b` is satisfied) and `b` is in `c` in `es`, then the policy
`resourceInPolicy i ef c` is satisfied. -/
public theorem satisfied_resourceInPolicy_trans
  (es : Entities) (req : Spec.Request) (i : Spec.PolicyID) (ef : Effect) (b c : Spec.EntityUID) :
  inₑ b c es.toSpec = true →
  satisfied (resourceInPolicy i ef b) req es.toSpec = true →
  satisfied (resourceInPolicy i ef c) req es.toSpec = true
:= by
  intro hbc hs
  rw [satisfied_resourceInPolicy_iff] at hs ⊢
  exact entities_evaluate_mem_trans es req (.var .resource) (.lit (.entityUID b)) (.lit (.entityUID c)) hs
    (evaluate_mem_lit es.toSpec req b c hbc)

/-- **Transitivity of `in` through the store, for the authorizer, with a resource scope.** For every
store `es`, request `req`, id `i`, effect `ef`, entity uids `b` and `c`, and policy sets `ps₁` and
`ps₂` whose only policies are `resourceInPolicy i ef b` and `resourceInPolicy i ef c`, if `b` is in `c` in
`es` and the response of `Cedar.Api.isAuthorized` on `ps₁` has a determining policy, then the response
on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_resourceIn_trans
  (es : Entities) (req : Spec.Request) (i : Spec.PolicyID) (ef : Effect) (b c : Spec.EntityUID)
  (ps₁ ps₂ : PolicySet) :
  ps₁.toSpec = [resourceInPolicy i ef b] →
  ps₂.toSpec = [resourceInPolicy i ef c] →
  inₑ b c es.toSpec = true →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂ hbc hd
  have hs := satisfied_of_determining_singleton _ req es.toSpec
    (by simpa only [Api.isAuthorized, h₁] using hd)
  have hs₂ := satisfied_resourceInPolicy_trans es req i ef b c hbc hs
  simp only [Api.isAuthorized, h₁, h₂]
  exact (isAuthorized_singleton_eq (resourceInPolicy i ef b) (resourceInPolicy i ef c) req es.toSpec
    rfl rfl hs hs₂).symm

/-- **Transitivity of `in` through the store, in policy text, with a resource scope.** For every store
`es` and request `req`, if `ps₁` is the policy set read from the text
`permit(principal, action, resource in Group::"b");` and `ps₂` is the one read from the text with `Group::"c"` in place of `Group::"b"`, `Group::"b"` is in
`Group::"c"` in `es`, and the response of `Cedar.Api.isAuthorized` on `ps₁` has a determining policy,
then the response on `ps₂` is the response on `ps₁`. -/
public theorem isAuthorized_text_resourceIn_trans
  (es : Entities) (req : Spec.Request) (ps₁ ps₂ : PolicySet) :
  PolicySet.fromStr? "permit(principal, action, resource in Group::\"b\");" = some ps₁ →
  PolicySet.fromStr? "permit(principal, action, resource in Group::\"c\");" = some ps₂ →
  inₑ ⟨⟨"Group", []⟩, "b"⟩ ⟨⟨"Group", []⟩, "c"⟩ es.toSpec = true →
  (Api.isAuthorized req ps₁ es).determiningPolicies.isEmpty = false →
  Api.isAuthorized req ps₂ es = Api.isAuthorized req ps₁ es
:= by
  intro h₁ h₂
  have e₁ : (PolicySet.fromStr? "permit(principal, action, resource in Group::\"b\");").map (·.toSpec) =
      some [resourceInPolicy "policy0" .permit ⟨⟨"Group", []⟩, "b"⟩] := by native_decide
  have e₂ : (PolicySet.fromStr? "permit(principal, action, resource in Group::\"c\");").map (·.toSpec) =
      some [resourceInPolicy "policy0" .permit ⟨⟨"Group", []⟩, "c"⟩] := by native_decide
  simp only [h₁, Option.map_some, Option.some.injEq] at e₁
  simp only [h₂, Option.map_some, Option.some.injEq] at e₂
  exact isAuthorized_resourceIn_trans es req "policy0" .permit _ _ ps₁ ps₂ e₁ e₂

end Cedar.Thm
