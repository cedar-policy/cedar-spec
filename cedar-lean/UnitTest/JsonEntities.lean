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

import Cedar.Frontend.Json.Entities
import Cedar.Data
import UnitTest.Run

/-! Unit tests for the JSON entity parser in `Cedar/Frontend/Json/Entities.lean`. -/

namespace UnitTest.JsonEntities

open Cedar.Data
open Cedar.Spec
open Cedar.Frontend.Json

private def kind : ParseResult Entities → String
  | .ok _ => "ok"
  | .error (.json _) => "json"
  | .error (.shape _) => "shape"
  | .error (.name _) => "name"
  | .error (.unsupported _) => "unsupported"
  | .error (.extension _) => "extension"
  | .error (.duplicateEntity _) => "duplicate"

private def testKind (name : String) (input : String) (expected : String) : TestCase IO :=
  test s!"{name}: {expected}" ⟨λ _ => checkEq (kind (parseEntities input)) expected⟩

private def acct : EntityUID := { ty := { id := "Account", path := [] }, eid := "a" }
private def user : EntityUID := { ty := { id := "User", path := ["N"] }, eid := "u" }

/-- Looks up the attribute `attr` of `uid` in the parsed entities. -/
private def attrOf (input : String) (uid : EntityUID) (attr : String) : Option Value :=
  match parseEntities input with
  | .ok es => (es.find? uid).bind (·.attrs.find? attr)
  | .error _ => none

private def testAttr (name : String) (input : String) (uid : EntityUID) (attr : String)
    (expected : Option Value) : TestCase IO :=
  test name ⟨λ _ => checkEq (attrOf input uid attr) expected⟩

/-- One entity `Account::"a"` with the given `attrs` object. -/
private def withAttrs (attrs : String) : String :=
  "[{\"uid\":{\"type\":\"Account\",\"id\":\"a\"},\"attrs\":" ++ attrs ++ ",\"parents\":[]}]"

private def testAttrKind (name attrs expected : String) : TestCase IO :=
  testKind name (withAttrs attrs) expected

def testsForAccept :=
  suite "parseEntities accepts"
  [
    testKind "empty array" "[]" "ok",
    testKind "action with an action parent"
      "[{\"uid\":{\"type\":\"N::Action\",\"id\":\"a\"},\"attrs\":{},\"parents\":[{\"type\":\"M::Action\",\"id\":\"b\"}]}]"
      "ok",
    testKind "implicit uid" (withAttrs "{}") "ok",
    testKind "explicit __entity uid"
      "[{\"uid\":{\"__entity\":{\"type\":\"A\",\"id\":\"x\"}},\"attrs\":{},\"parents\":[]}]" "ok",
    testKind "namespaced type, parents, tags"
      "[{\"uid\":{\"type\":\"N::User\",\"id\":\"u\"},\"attrs\":{},\"parents\":[{\"type\":\"N::G\",\"id\":\"g\"}],\"tags\":{\"t\":1}}]"
      "ok",
    testKind "extra keys on entity and uid are ignored"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\",\"extra\":0},\"attrs\":{},\"parents\":[],\"extra\":null}]" "ok",
    -- Rust (`Entities::from_entities`) accepts two entities with the same uid when they are equal
    testKind "identical duplicate entity"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]"
      "ok",
    testKind "duplicate entity with the same attributes in another order, and the same parents in another order with a repetition"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{\"a\":1,\"b\":[1,2]},\"parents\":[{\"type\":\"A\",\"id\":\"p\"},{\"type\":\"A\",\"id\":\"q\"}]},{\"uid\":{\"__entity\":{\"type\":\"A\",\"id\":\"x\"}},\"attrs\":{\"b\":[2,1,1],\"a\":1},\"parents\":[{\"type\":\"A\",\"id\":\"q\"},{\"type\":\"A\",\"id\":\"p\"},{\"type\":\"A\",\"id\":\"q\"}]}]"
      "ok",
    testKind "duplicate entity with equal extension values written differently"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{\"d\":{\"__extn\":{\"fn\":\"decimal\",\"arg\":\"1.0\"}}},\"parents\":[]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{\"d\":{\"__extn\":{\"fn\":\"decimal\",\"arg\":\"1.00\"}}},\"parents\":[]}]"
      "ok",
    testKind "action entity" "[{\"uid\":{\"type\":\"Action\",\"id\":\"Transfer\"},\"attrs\":{},\"parents\":[]}]" "ok",
    testAttr "long" (withAttrs "{\"amount\": 101}") acct "amount" (some (.prim (.int 101))),
    testAttr "negative long" (withAttrs "{\"amount\": -5}") acct "amount" (some (.prim (.int (-5)))),
    testAttr "string stays a string" (withAttrs "{\"amount\": \"101\"}") acct "amount"
      (some (.prim (.string "101"))),
    testAttr "bool" (withAttrs "{\"b\": true}") acct "b" (some (.prim (.bool true))),
    testAttr "set is deduplicated"
      (withAttrs "{\"s\": [1, 1]}") acct "s" (some (.set (Set.make [.prim (.int 1)]))),
    testAttr "record"
      (withAttrs "{\"r\": {\"k\": 1}}") acct "r"
      (some (.record (Map.make [("k", .prim (.int 1))]))),
    testAttr "__entity escape"
      (withAttrs "{\"e\": {\"__entity\": {\"type\": \"N::User\", \"id\": \"u\"}}}") acct "e"
      (some (.prim (.entityUID user))),
    testAttr "__entity escape ignores extra keys"
      (withAttrs "{\"e\": {\"__entity\": {\"type\": \"N::User\", \"id\": \"u\", \"extra\": 1}}}") acct "e"
      (some (.prim (.entityUID user))),
    testAttrKind "decimal escape" "{\"d\": {\"__extn\": {\"fn\": \"decimal\", \"arg\": \"1.5\"}}}" "ok",
    testAttr "ip escape evaluates"
      (withAttrs "{\"i\": {\"__extn\": {\"fn\": \"isLoopback\", \"args\": [{\"__extn\": {\"fn\": \"ip\", \"arg\": \"127.0.0.1\"}}]}}}")
      acct "i" (some (.prim (.bool true))),
    -- A single-key object that is not a well-formed escape is a plain record.
    testAttr "__entity with a single field is a record"
      (withAttrs "{\"e\": {\"__entity\": {\"type\": \"A\"}}}") acct "e"
      (some (.record (Map.make [("__entity", .record (Map.make [("type", .prim (.string "A"))]))]))),
    testAttr "__extn without fn is a record"
      (withAttrs "{\"e\": {\"__extn\": {\"a\": 1, \"b\": 2}}}") acct "e"
      (some (.record (Map.make [("__extn", .record (Map.make [("a", .prim (.int 1)), ("b", .prim (.int 2))]))]))),
    testAttr "records with more than one key are never escapes"
      (withAttrs "{\"e\": {\"__expr\": \"x\", \"k\": 1}}") acct "e"
      (some (.record (Map.make [("__expr", .prim (.string "x")), ("k", .prim (.int 1))])))
  ]

def testsForReject :=
  suite "parseEntities rejects"
  [
    testKind "not JSON" "[" "json",
    testKind "action with a non-action parent"
      "[{\"uid\":{\"type\":\"N::Action\",\"id\":\"a\"},\"attrs\":{},\"parents\":[{\"type\":\"N::Group\",\"id\":\"g\"}]}]"
      "shape",
    testKind "trailing comma" "[{},]" "json",
    testKind "duplicate attribute key" (withAttrs "{\"a\": 1, \"a\": 2}") "json",
    testKind "not an array" "{}" "shape",
    testKind "entity not an object" "[1]" "shape",
    testKind "missing uid" "[{\"attrs\":{},\"parents\":[]}]" "shape",
    testKind "missing attrs" "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"parents\":[]}]" "shape",
    testKind "missing parents" "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{}}]" "shape",
    testKind "attrs not an object" "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":[],\"parents\":[]}]" "shape",
    testKind "parents not an array" "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":{}}]" "shape",
    testKind "tags null" "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[],\"tags\":null}]" "shape",
    testKind "uid is a string" "[{\"uid\":\"A::\\\"x\\\"\",\"attrs\":{},\"parents\":[]}]" "shape",
    testKind "uid id is a number" "[{\"uid\":{\"type\":\"A\",\"id\":1},\"attrs\":{},\"parents\":[]}]" "shape",
    testKind "uid with __expr" "[{\"uid\":{\"__expr\":\"x\"},\"attrs\":{},\"parents\":[]}]" "unsupported",
    testKind "uid type is not a name" "[{\"uid\":{\"type\":\"A B\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]" "name",
    testKind "uid type is empty" "[{\"uid\":{\"type\":\"\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]" "name",
    testKind "uid type has a reserved word" "[{\"uid\":{\"type\":\"if::A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]" "name",
    testKind "uid type has a trailing ::" "[{\"uid\":{\"type\":\"A::\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]" "name",
    testKind "duplicate entity with different attributes"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{\"a\":1},\"parents\":[]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{\"a\":2},\"parents\":[]}]"
      "duplicate",
    testKind "duplicate entity with different parents"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[{\"type\":\"A\",\"id\":\"p\"}]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]"
      "duplicate",
    testKind "duplicate entity with different tags"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[],\"tags\":{\"t\":1}},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]"
      "duplicate",
    testKind "third entry differs from the first"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]},{\"uid\":{\"type\":\"B\",\"id\":\"y\"},\"attrs\":{},\"parents\":[]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{\"a\":1},\"parents\":[]}]"
      "duplicate",
    -- Rust (`Entities::from_json_str`) skips the unknown keys of an entity without checking numbers
    -- and `\u` escapes; Lean rejects them, as the JSON interface of Rust does
    testKind "number out of range in an unknown key of an entity"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[],\"extra\":1e999}]" "json",
    testKind "lone surrogate in an unknown key of an entity"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[],\"extra\":\"\\ud800\"}]" "json",
    testKind "duplicate entity whose second copy has a parent"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[{\"type\":\"A\",\"id\":\"y\"}]}]"
      "duplicate",
    testKind "identical duplicate entity is accepted"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[]}]"
      "ok",
    testKind "duplicate entity with parents listed in another order is accepted"
      "[{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[{\"type\":\"A\",\"id\":\"y\"},{\"type\":\"A\",\"id\":\"z\"}]},{\"uid\":{\"type\":\"A\",\"id\":\"x\"},\"attrs\":{},\"parents\":[{\"type\":\"A\",\"id\":\"z\"},{\"type\":\"A\",\"id\":\"y\"}]}]"
      "ok",
    testAttrKind "null" "{\"a\": null}" "unsupported",
    testAttrKind "nested null" "{\"a\": [null]}" "unsupported",
    testAttrKind "__expr escape" "{\"a\": {\"__expr\": \"1 + 1\"}}" "unsupported",
    -- The case from the bug report: partial values are not representable in the specification.
    testAttrKind "unknown" "{\"amount\": {\"__extn\": {\"fn\": \"unknown\", \"arg\": \"remote_amount\"}}}" "extension",
    testAttrKind "nested unknown" "{\"a\": [{\"__extn\": {\"fn\": \"unknown\", \"arg\": \"x\"}}]}" "extension",
    testAttrKind "unknown with args" "{\"a\": {\"__extn\": {\"fn\": \"unknown\", \"args\": [\"x\"]}}}" "extension",
    testAttrKind "float" "{\"a\": 1.5}" "shape",
    testAttrKind "float with zero fraction" "{\"a\": 1.0}" "shape",
    testAttrKind "above i64" "{\"a\": 9223372036854775808}" "shape",
    testAttrKind "below i64" "{\"a\": -9223372036854775809}" "shape",
    testAttrKind "__entity with invalid type" "{\"a\": {\"__entity\": {\"type\": \"1\", \"id\": \"x\"}}}" "name",
    testAttrKind "unknown extension function" "{\"a\": {\"__extn\": {\"fn\": \"nope\", \"arg\": \"x\"}}}" "extension",
    testAttrKind "bad decimal" "{\"a\": {\"__extn\": {\"fn\": \"decimal\", \"arg\": \"x\"}}}" "extension",
    testAttrKind "wrong arity" "{\"a\": {\"__extn\": {\"fn\": \"decimal\", \"args\": []}}}" "extension",
    testAttrKind "qualified function name" "{\"a\": {\"__extn\": {\"fn\": \"A::decimal\", \"arg\": \"1.0\"}}}" "name"
  ]

def tests := [testsForAccept, testsForReject]

-- Uncomment for interactive debugging
-- #eval TestSuite.runAll tests

end UnitTest.JsonEntities
