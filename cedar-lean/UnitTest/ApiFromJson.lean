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

import Cedar.Api
import Cedar.Spec
import UnitTest.Run

/-! Unit tests for the Rust-named readers of `Cedar.Api` (`fromJsonStr?`, `fromStr?`). -/

namespace UnitTest.ApiFromJson

open Cedar.Data
open Cedar.Spec
open Cedar.Frontend.Json

private def kind : Except JsonError α → String
  | .ok _ => "ok"
  | .error e => e.category

private def testKind (name : String) (r : Except JsonError α) (expected : String) : TestCase IO :=
  test s!"{name}: {expected}" ⟨λ _ => checkEq (kind r) expected⟩

private def alice : EntityUID := { ty := { id := "User", path := [] }, eid := "alice" }
private def group (g : String) : EntityUID := { ty := { id := "Group", path := [] }, eid := g }

private def uidJson (u : String) (id : String) : String := s!"\{\"type\":\"{u}\",\"id\":\"{id}\"}"

private def entityJson (ty id : String) (parents : List (String × String)) : String :=
  "{\"uid\":" ++ uidJson ty id ++ ",\"attrs\":{},\"parents\":["
    ++ ",".intercalate (parents.map λ (t, i) => uidJson t i) ++ "]}"

/-- The ancestors of `uid` in the entities read from `json`, if the read succeeds. -/
private def ancestorsOf (json : String) (uid : EntityUID) : Option (List EntityUID) :=
  match Cedar.Api.Entities.fromJsonStr? json with
  | .ok es => (es.toSpec.find? uid).map (·.ancestors.toList)
  | .error _ => none

def testsForReaders :=
  suite "Cedar.Api readers"
  [
    testKind "EntityUid, implicit form" (Cedar.Api.EntityUid.fromJsonStr? (uidJson "User" "alice")) "ok",
    testKind "EntityUid, explicit form"
      (Cedar.Api.EntityUid.fromJsonStr? ("{\"__entity\":" ++ uidJson "User" "alice" ++ "}")) "ok",
    testKind "EntityUid, not an object" (Cedar.Api.EntityUid.fromJsonStr? "1") "shape",
    testKind "EntityUid, invalid type name" (Cedar.Api.EntityUid.fromJsonStr? (uidJson "if" "x")) "name",
    test "EntityUid, value" ⟨λ _ =>
      checkEq (Cedar.Api.EntityUid.fromJsonStr? (uidJson "User" "alice") |>.toOption) (some alice)⟩,
    testKind "Entity" (Cedar.Api.Entity.fromJsonStr? (entityJson "User" "alice" [("Group", "g")])) "ok",
    testKind "Entity, missing `parents`"
      (Cedar.Api.Entity.fromJsonStr? ("{\"uid\":" ++ uidJson "User" "alice" ++ ",\"attrs\":{}}")) "shape",
    test "Entity, parents are the ancestors" ⟨λ _ =>
      checkEq ((Cedar.Api.Entity.fromJsonStr? (entityJson "User" "alice" [("Group", "g")])).toOption.map
        (·.data.ancestors.toList)) (some [group "g"])⟩,
    testKind "Context" (Cedar.Api.Context.fromJsonStr? "{\"x\":1}") "ok",
    testKind "Context, not an object" (Cedar.Api.Context.fromJsonStr? "[]") "shape",
    testKind "Context, null" (Cedar.Api.Context.fromJsonStr? "{\"x\":null}") "unsupported",
    testKind "Request"
      (Cedar.Api.Request.fromJsonStr?
        ("{\"principal\":" ++ uidJson "User" "alice" ++ ",\"action\":" ++ uidJson "Action" "view"
          ++ ",\"resource\":" ++ uidJson "Photo" "p" ++ ",\"context\":{}}")) "ok",
    testKind "Request, missing `context`"
      (Cedar.Api.Request.fromJsonStr?
        ("{\"principal\":" ++ uidJson "User" "alice" ++ ",\"action\":" ++ uidJson "Action" "view"
          ++ ",\"resource\":" ++ uidJson "Photo" "p" ++ "}")) "shape",
    testKind "Entities" (Cedar.Api.Entities.fromJsonStr? "[]") "ok",
    test "Entities, the closure adds the ancestors of the parents" ⟨λ _ =>
      checkEq
        (ancestorsOf ("[" ++ entityJson "User" "alice" [("Group", "h")] ++ ","
          ++ entityJson "Group" "h" [("Group", "g")] ++ "]") alice)
        (some [group "g", group "h"])⟩,
    testKind "Entities, a cycle"
      (Cedar.Api.Entities.fromJsonStr? ("[" ++ entityJson "Group" "a" [("Group", "b")] ++ ","
          ++ entityJson "Group" "b" [("Group", "a")] ++ "]")) "shape",
    test "PolicySet.fromStr?, ids follow the order" ⟨λ _ =>
      checkEq
        ((Cedar.Api.PolicySet.fromStr? "permit(principal, action, resource); forbid(principal, action, resource);").map
          (·.toSpec.map (·.id)))
        (some ["policy0", "policy1"])⟩,
    test "PolicySet.fromStr?, a template is rejected" ⟨λ _ =>
      checkEq
        ((Cedar.Api.PolicySet.fromStr? "permit(principal == ?principal, action, resource);").isSome) false⟩
  ]

def tests := [testsForReaders]

end UnitTest.ApiFromJson
