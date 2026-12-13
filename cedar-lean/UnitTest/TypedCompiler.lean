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

import Cedar.SymCC.TypedCompiler
import UnitTest.Run

namespace UnitTest.TypedCompiler

open Cedar.Data Cedar.Spec Cedar.SymCC Cedar.Validation

private def emptySet (ty : CedarType) : TypedExpr := .set [] (.set ty)

private def int (i : Int64) : TypedExpr := .lit (.int i) .int

private def set (ts : List Term) (ty : TermType) : Term := .set (Set.make ts) ty

private def checkCompile (name : String) (x : TypedExpr)
  (expected : Cedar.SymCC.Result Term) : TestCase IO :=
  test name ⟨λ _ => checkEq (compileTyped x default) expected⟩

def tests : List (TestSuite IO) := [
  suite "SymCC.TypedCompiler" [
    checkCompile "empty integer set" (emptySet .int)
      (.ok (.some (set [] (.bitvec 64)))),
    checkCompile "empty string set" (emptySet .string)
      (.ok (.some (set [] .string))),
    checkCompile "empty extension set" (emptySet (.ext .decimal))
      (.ok (.some (set [] (.ext .decimal)))),
    checkCompile "nested empty set"
      (.set [emptySet .int] (.set (.set .int)))
      (.ok (.some (set [set [] (.bitvec 64)] (.set (.bitvec 64))))),
    checkCompile "empty set in a record"
      (.record [("items", emptySet .int)]
        (.record (Map.make [("items", .required (.set .int))])))
      (.ok (.some (.record (Map.make [("items", set [] (.bitvec 64))])))),
    checkCompile "empty conditional branch"
      (.ite (.lit (.bool false) (.bool .anyBool))
        (.set [int 1] (.set .int)) (emptySet .int) (.set .int))
      (.ok (.some (set [] (.bitvec 64)))),
    checkCompile "isEmpty of an empty set"
      (.unaryApp .isEmpty (emptySet .int) (.bool .anyBool))
      (.ok (.some (.bool true))),
    checkCompile "contains in an empty set"
      (.binaryApp .contains (emptySet .int) (int 1) (.bool .anyBool))
      (.ok (.some (.bool false))),
    checkCompile "containsAll with two empty sets"
      (.binaryApp .containsAll (emptySet .int) (emptySet .int) (.bool .anyBool))
      (.ok (.some (.bool true))),
    checkCompile "nonempty set still compiles"
      (.set [int 1] (.set .int))
      (.ok (.some (set [(.prim (.bitvec (1 : Int64).toBitVec))] (.bitvec 64)))),
    checkCompile "mixed element types remain rejected"
      (.set [int 1, .lit (.bool true) (.bool .anyBool)] (.set .int))
      (.error .typeError),
    checkCompile "incompatible nested sets remain rejected"
      (.set [emptySet .int, emptySet .string] (.set (.set .int)))
      (.error .typeError),
    checkCompile "an empty set needs a set annotation" (.set [] .int)
      (.error .typeError),
    checkCompile "element overflow becomes a set evaluation error"
      (.set [.unaryApp .neg (int (Int64.ofInt (-9223372036854775808))) .int] (.set .int))
      (.ok (.none (.set (.bitvec 64)))),
    test "untyped compiler still rejects empty sets"
      ⟨λ _ => checkEq (compile (.set []) default) (.error .unsupportedError)⟩
  ]
]

end UnitTest.TypedCompiler
