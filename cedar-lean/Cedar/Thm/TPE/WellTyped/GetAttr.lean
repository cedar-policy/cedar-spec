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

import Cedar.TPE
import Cedar.Thm.TPE.Input
import Cedar.Thm.TPE.PreservesTypeOf
import Cedar.Thm.WellTyped.Residual.Definition
import Cedar.Thm.Data.List
import Cedar.Thm.Data.Map

import Cedar.Thm.TPE.WellTyped.Basic
import Cedar.Thm.TPE.State

namespace Cedar.Thm

open Cedar.Thm
open Cedar.Data
open Cedar.Spec
open Cedar.Validation
open Cedar.TPE

/-- The residual `getAttr` produces when it cannot decide the attribute is
well typed, since partial evaluation preserves the operand's type. -/
theorem get_attr_residual_well_typed
  {env : TypeEnv} {expr : Residual} {attr : Attr} {ty : CedarType}
  {preq : PartialRequest} {pes : PartialEntities} :
  Residual.WellTyped env (TPE.evaluate env expr preq pes) →
  Residual.WellTyped env (Residual.getAttr expr attr ty) →
  Residual.WellTyped env (Residual.getAttr (TPE.evaluate env expr preq pes) attr ty)
:= by
  intros h_expr_wt h_wt
  cases h_wt with
  | getAttr_entity h₁ h₂ h₃ h₄ =>
    exact .getAttr_entity h_expr_wt (by rw [partial_eval_preserves_typeof _ h₁, h₂]) h₃ h₄
  | getAttr_record h₁ h₂ h₃ =>
    exact .getAttr_record h_expr_wt (by rw [partial_eval_preserves_typeof _ h₁, h₂]) h₃

theorem partial_eval_well_typed_getAttr {env : TypeEnv} {expr : Residual} {attr : Attr} {ty : CedarType} {req : Request} {preq : PartialRequest} {es : Entities} {pes : PartialEntities} :
  Residual.WellTyped env (TPE.evaluate env expr preq pes) →
  PEWellTyped env (Residual.getAttr expr attr ty) (TPE.evaluate env (Residual.getAttr expr attr ty) preq pes) req preq es pes
:= by
  intros h_expr_wt h_wf h_ref h_wt
  simp only [TPE.evaluate, TPE.getAttr]
  split
  case h_1 =>
    apply Residual.WellTyped.error
  case h_2 r₁ h₁ =>
    exact stateToResidual_well_typed h_wf (attrStateAt_sound h_wf h_ref h_expr_wt)
      (get_attr_residual_well_typed h_expr_wt h_wt) rfl
