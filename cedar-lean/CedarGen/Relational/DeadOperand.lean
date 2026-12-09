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

import CedarGen.Relational.InstanceTotal
import Specimen.Basalt
import Specimen.Correctness.CompleteOf
import Specimen.Correctness.Workers

/-! # Dead operands

The derived producer and checker of `DeadOperand`, which the expression generators call for the
operands `typeOf` skips. -/

namespace Cedar.Validation.Relational.DeadOperandGen

open Cedar.Spec Cedar.Data Cedar.Validation Scoring Schedules

/-- Raises `EntitiesDeclared`'s literal rules: a literal dead operand is drawn through it and kept
only if it is a literal. -/
def favorLiterals (baseWeight : Nat) (ctorName : Lean.Name) (_outputIndices : List Nat)
    (_deriveSort : DeriveSort) (_scoreBadness : Nat) (_isRec : Bool) (_size : Nat)
    (_numBase _numRec : Nat) (_numRecCalls : Nat) : Nat :=
  match ctorName with
  | .str (.str _ "EntitiesDeclared") "litBool" | .str (.str _ "EntitiesDeclared") "litInt"
  | .str (.str _ "EntitiesDeclared") "litString" | .str (.str _ "EntitiesDeclared") "litEntity" =>
    baseWeight * 8 + 1
  | _ => baseWeight

set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true
set_option specimen.autoDeriveDeps true
set_option specimen.emitBasalt true
set_option specimen.multiOutput true
set_option maxHeartbeats 4000000

set_option specimen.emitSound true in
set_option specimen.emitComplete true in
set_option specimen.completeAllSorts true in
set_option specimen.plainBinds true in
set_option specimen.weightModifier "Cedar.Validation.Relational.DeadOperandGen.favorLiterals" in
derive_mutual
  generator (fun env => ∃ x, DeadOperand .declared .parsed env x),
  checker (fun env x => DeadOperand .declared .parsed env x)

end Cedar.Validation.Relational.DeadOperandGen

namespace Cedar.Validation.Relational.DeadOperandGen

open Cedar.Spec Cedar.Validation

/-- The derived check is sound, as the floor proofs of its callers read it (`@[specimen_check]`). -/
@[specimen_check] theorem deadOperand_of_decOpt {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv}
    {x : Expr} {s : Nat} :
    DecOpt.decOpt (P := DeadOperand decl syn env x) s = .ok true → DeadOperand decl syn env x :=
  (worker% check DeadOperand [] checkSound) _ _ _ _ _ _ _

end Cedar.Validation.Relational.DeadOperandGen
