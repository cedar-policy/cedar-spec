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

import Cedar.TPE.Authorizer
import Cedar.SymCC.Symbolizer
import Cedar.SymCC.Compiler
import Cedar.SymCC.Authorizer
import Cedar.Validation.TypedExpr

namespace Cedar.SymCC

open Cedar.Data Cedar.Spec Cedar.Validation Cedar.TPE Factory

def compileSetWithType (ts : List Term) (ty : TermType) : Result Term :=
  match ts with
  | [] => .ok (⊙setOf [] ty)
  | _ :: _ => compileSet ts

def compileTyped (tx : TypedExpr) (εnv : SymEnv) : Result Term := do
  match tx with
  | .lit p _ => compilePrim p εnv.entities
  | .var v _ => compileVar v εnv.request
  | .ite x₁ x₂ x₃ _ =>
    compileIf (← compileTyped x₁ εnv) (compileTyped x₂ εnv) (compileTyped x₃ εnv)
  | .and x₁ x₂ _ =>
    compileAnd (← compileTyped x₁ εnv) (compileTyped x₂ εnv)
  | .or x₁ x₂ _ =>
    compileOr (← compileTyped x₁ εnv) (compileTyped x₂ εnv)
  | .unaryApp op₁ x₁ _ =>
    let t₁ ← compileTyped x₁ εnv
    ifSome t₁ (← compileApp₁ op₁ (option.get t₁))
  | .binaryApp op₂ x₁ x₂ _ =>
    let t₁ ← compileTyped x₁ εnv
    let t₂ ← compileTyped x₂ εnv
    ifSome t₁ (ifSome t₂ (← compileApp₂ op₂ (option.get t₁) (option.get t₂) εnv.entities))
  | .hasAttr x a _ =>
    let t ← compileTyped x εnv
    ifSome t (← compileHasAttr (option.get t) a εnv.entities)
  | .extHasAttr x a as _ =>
    let t ← compileTyped x εnv
    compileExtHasAttr t (a :: as) εnv.entities
  | .getAttr x a _ =>
    let t ← compileTyped x εnv
    ifSome t (← compileGetAttr (option.get t) a εnv.entities)
  | .set xs ty =>
    let ts ← xs.mapM₁ (λ ⟨x₁, _⟩ => compileTyped x₁ εnv)
    match ty with
    | .set elemTy => compileSetWithType ts (TermType.ofType elemTy)
    | _ => .error .typeError
  | .record axs _ =>
    let ats ← axs.mapM₂ (λ ⟨(a₁, x₁), _⟩ => do .ok (a₁, ← compileTyped x₁ εnv))
    compileRecord ats
  | .call xfn xs _ =>
    let ts ← xs.mapM₁ (λ ⟨x₁, _⟩ => compileTyped x₁ εnv)
    compileCall xfn ts
termination_by tx
decreasing_by
  all_goals (simp_wf ; try omega)
  all_goals
    rename_i h
    try simp at h
    try replace h := List.sizeOf_lt_of_mem h
    omega

def compileValue (v : Value) (ty : CedarType) : Result Term :=
  match v.symbolize? ty with
  | .some t => .ok (⊙ t)
  | .none => .error .typeError

def compileResidual (r : Residual) (εnv : SymEnv) : Result Term := do
  match r with
  | .val v ty => compileValue v ty
  | .error ty => .ok (.none (TermType.ofType ty))
  | .var v _ => compileVar v εnv.request
  | .ite r₁ r₂ r₃ _ =>
    compileIf (← compileResidual r₁ εnv) (compileResidual r₂ εnv) (compileResidual r₃ εnv)
  | .and r₁ r₂ _ =>
    compileAnd (← compileResidual r₁ εnv) (compileResidual r₂ εnv)
  | .or r₁ r₂ _ =>
    compileOr (← compileResidual r₁ εnv) (compileResidual r₂ εnv)
  | .unaryApp op₁ r₁ _ =>
    let t₁ ← compileResidual r₁ εnv
    ifSome t₁ (← compileApp₁ op₁ (option.get t₁))
  | .binaryApp op₂ r₁ r₂ _ =>
    let t₁ ← compileResidual r₁ εnv
    let t₂ ← compileResidual r₂ εnv
    ifSome t₁ (ifSome t₂ (← compileApp₂ op₂ (option.get t₁) (option.get t₂) εnv.entities))
  | .hasAttr r₁ a _ =>
    let t ← compileResidual r₁ εnv
    ifSome t (← compileHasAttr (option.get t) a εnv.entities)
  | .extHasAttr r₁ a as _ =>
    let t ← compileResidual r₁ εnv
    compileExtHasAttr t (a :: as) εnv.entities
  | .getAttr r₁ a _ =>
    let t ← compileResidual r₁ εnv
    ifSome t (← compileGetAttr (option.get t) a εnv.entities)
  | .set rs ty =>
    let ts ← rs.mapM₁ (λ ⟨r₁, _⟩ => compileResidual r₁ εnv)
    match ty with
    | .set elemTy => compileSetWithType ts (TermType.ofType elemTy)
    | _ => .error .typeError
  | .record ars _ =>
    let ats ← ars.mapM₂ (λ ⟨(a₁, r₁), _⟩ => do .ok (a₁, ← compileResidual r₁ εnv))
    compileRecord ats
  | .call xfn rs _ =>
    let ts ← rs.mapM₁ (λ ⟨r₁, _⟩ => compileResidual r₁ εnv)
    compileCall xfn ts
termination_by r
decreasing_by
  all_goals (simp_wf ; try omega)
  all_goals
    rename_i h
    try simp at h
    try replace h := List.sizeOf_lt_of_mem h
    omega

def _root_.Cedar.Spec.Residual.toTypedExpr? : Residual → Option TypedExpr
  | .val (.prim p) ty => .some (.lit p ty)
  | .val _ _ => .none
  | .error _ => .none
  | .var v ty => .some (.var v ty)
  | .ite a b c ty => do return .ite (← a.toTypedExpr?) (← b.toTypedExpr?) (← c.toTypedExpr?) ty
  | .and a b ty => do return .and (← a.toTypedExpr?) (← b.toTypedExpr?) ty
  | .or a b ty => do return .or (← a.toTypedExpr?) (← b.toTypedExpr?) ty
  | .unaryApp op r ty => do return .unaryApp op (← r.toTypedExpr?) ty
  | .binaryApp op a b ty => do return .binaryApp op (← a.toTypedExpr?) (← b.toTypedExpr?) ty
  | .getAttr r a ty => do return .getAttr (← r.toTypedExpr?) a ty
  | .hasAttr r a ty => do return .hasAttr (← r.toTypedExpr?) a ty
  | .extHasAttr r a as ty => do return .extHasAttr (← r.toTypedExpr?) a as ty
  | .set rs ty => do
    return .set (← rs.attach.mapM (λ ⟨r, _⟩ => r.toTypedExpr?)) ty
  | .record ars ty => do
    return .record (← ars.attach.mapM (λ ⟨(a, r), _⟩ => do return (a, ← r.toTypedExpr?))) ty
  | .call xfn rs ty => do
    return .call xfn (← rs.attach.mapM (λ ⟨r, _⟩ => r.toTypedExpr?)) ty
termination_by r => r
decreasing_by
  all_goals (simp_wf ; try omega)
  all_goals
    rename_i h
    have h := List.sizeOf_lt_of_mem h
    try simp at h
    omega

def compileResidualWithEffect (effect : Effect) (rp : ResidualPolicy) (εnv : SymEnv) :
    Result (Option Term) :=
  if rp.effect == effect
  then compileResidual rp.residual εnv
  else .ok .none

def satisfiedResidualPolicies (effect : Effect) (rps : List ResidualPolicy) (εnv : SymEnv) :
    Result Term := do
  let ts ← rps.filterMapM (compileResidualWithEffect effect · εnv)
  anyTrue (eq · (someOf true)) ts

def isAuthorizedResiduals (rps : List ResidualPolicy) (εnv : SymEnv) : Result Term := do
  let forbids ← satisfiedResidualPolicies .forbid rps εnv
  let permits ← satisfiedResidualPolicies .permit rps εnv
  and permits (not forbids)

end Cedar.SymCC
