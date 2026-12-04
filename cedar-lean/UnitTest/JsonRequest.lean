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

import Cedar.Frontend.Json.Request
import UnitTest.Run

/-! Unit tests for the JSON request parser in `Cedar/Frontend/Json/Request.lean`. -/

namespace UnitTest.JsonRequest

open Cedar.Data
open Cedar.Spec
open Cedar.Frontend.Json

private def kind : ParseResult Request → String
  | .ok _ => "ok"
  | .error e => e.category

private def testKind (name : String) (input : String) (expected : String) : TestCase IO :=
  test s!"{name}: {expected}" ⟨λ _ => checkEq (kind (parseRequest input)) expected⟩

private def uid (ty id : String) (path : List String := []) : EntityUID :=
  { ty := { id := ty, path := path }, eid := id }

private def testParsed (name : String) (input : String) (expected : Option Request) : TestCase IO :=
  test name ⟨λ _ => checkEq ((parseRequest input).toOption) expected⟩

/-- The request of `withCtx` and `withPrincipal`, as parsed, with the given context and principal. -/
private def requestWith (context : Map Attr Value)
    (principal : EntityUID := uid "User" "alice") : Option Request :=
  some { principal := principal,
         action := uid "Action" "view",
         resource := uid "Photo" "pic" ["N"],
         context := context }

private def str (s : String) : Value := .prim (.string s)
private def int (i : Int64) : Value := .prim (.int i)
private def bool (b : Bool) : Value := .prim (.bool b)
private def entity (ty id : String) : Value := .prim (.entityUID (uid ty id))
private def record (kvs : List (String × Value)) : Value := .record (Map.make kvs)

/-- The value of an extension call. The test fails if the call fails. -/
private def extValue (f : ExtFun) (args : List Value) : Value :=
  match Cedar.Spec.call f args with
  | .ok v => v
  | .error _ => str "extension call failed"

private def P := r#"{"type":"User","id":"alice"}"#
private def A := r#"{"__entity":{"type":"Action","id":"view"}}"#
private def R := r#"{"type":"N::Photo","id":"pic"}"#

/-- A JSON object with the given members, which are `"key":value` fragments. -/
private def obj (members : List String) : String := "{" ++ ",".intercalate members ++ "}"

private def principalField (p : String := P) : String := r#""principal":"# ++ p
private def actionField (a : String := A) : String := r#""action":"# ++ a
private def resourceField (r : String := R) : String := r#""resource":"# ++ r
private def contextField (ctx : String := "{}") : String := r#""context":"# ++ ctx

/-- A request with the given context. -/
private def withCtx (ctx : String) : String :=
  obj [principalField, actionField, resourceField, contextField ctx]

/-- A request with the given principal. -/
private def withPrincipal (p : String) : String :=
  obj [principalField p, actionField, resourceField, contextField]

def testsForAccept :=
  suite "parseRequest accepts"
  [
    testParsed "empty context"
      (withCtx "{}")
      (requestWith Map.empty),
    testParsed "context attributes"
      (withCtx r#"{"n": 1, "s": "x", "b": false, "l": [1, 1]}"#)
      (requestWith (Map.make [
        ("n", int 1),
        ("s", str "x"),
        ("b", bool false),
        ("l", .set (Set.make [int 1]))])),
    testParsed "entity in context"
      (withCtx r#"{"e": {"__entity": {"type": "A", "id": "y"}}}"#)
      (requestWith (Map.make [("e", entity "A" "y")])),
    testParsed "key order does not matter"
      (obj [contextField, resourceField, actionField, principalField])
      (requestWith Map.empty),
    testParsed "decimal in context"
      (withCtx r#"{"d": {"__extn": {"fn": "decimal", "arg": "1.5"}}}"#)
      (requestWith (Map.make [("d", extValue .decimal [str "1.5"])])),
    testParsed "extension call evaluates"
      (withCtx r#"{"i": {"__extn": {"fn": "isLoopback", "args": [{"__extn": {"fn": "ip", "arg": "127.0.0.1"}}]}}}"#)
      (requestWith (Map.make [("i", bool true)])),
    testParsed "null in an ignored key of an __entity payload"
      (withCtx r#"{"e": {"__entity": {"type": "A", "id": "x", "extra": null}}}"#)
      (requestWith (Map.make [("e", entity "A" "x")])),
    testParsed "null in an ignored key of an __extn payload"
      (withCtx r#"{"e": {"__extn": {"fn": "decimal", "arg": "1.5", "extra": null}}}"#)
      (requestWith (Map.make [("e", extValue .decimal [str "1.5"])])),
    testParsed "non-array `args` when `arg` is used"
      (withCtx r#"{"e": {"__extn": {"fn": "decimal", "arg": "1.5", "args": 3}}}"#)
      (requestWith (Map.make [("e", extValue .decimal [str "1.5"])])),
    -- A uid is not read as a `RawCedarValueJson`: its extra keys can be any JSON.
    testParsed "uid with a float in an extra key"
      (withPrincipal r#"{"type":"User","id":"a","extra":1.5}"#)
      (requestWith Map.empty (uid "User" "a")),
    testParsed "uid with a large integer in an extra key"
      (withPrincipal r#"{"__entity":{"type":"User","id":"a","extra":9223372036854775808}}"#)
      (requestWith Map.empty (uid "User" "a")),
    testParsed "uid with extra keys"
      (withPrincipal r#"{"type":"User","id":"a","extra":1}"#)
      (requestWith Map.empty (uid "User" "a")),
    testParsed "uid with __entity and extra keys"
      (withPrincipal r#"{"__entity":{"type":"User","id":"a","extra":1}}"#)
      (requestWith Map.empty (uid "User" "a")),
    -- A surrogate pair is one character, and an escaped backslash does not start an escape.
    testParsed "surrogate pair escape"
      (withCtx r#"{"a": "\ud83d\ude00"}"#)
      (requestWith (Map.make [("a", str "😀")])),
    testParsed "escaped backslash before u"
      (withCtx r#"{"a": "\\ud800"}"#)
      (requestWith (Map.make [("a", str "\\ud800")])),
    testParsed "uid with a namespaced type"
      (withPrincipal r#"{"type":"N::M::User","id":"a"}"#)
      (requestWith Map.empty (uid "User" "a" ["N", "M"])),
    testParsed "__entity wins over type/id"
      (withPrincipal r#"{"__entity":{"type":"A","id":"x"},"type":"if","id":"y"}"#)
      (requestWith Map.empty (uid "A" "x")),
    testParsed "malformed __entity falls back to type/id"
      (withPrincipal r#"{"__entity":{"type":"A"},"type":"B","id":"y"}"#)
      (requestWith Map.empty (uid "B" "y")),
    testParsed "non-string __expr next to a uid"
      (withPrincipal r#"{"__expr":1,"type":"B","id":"y"}"#)
      (requestWith Map.empty (uid "B" "y")),
    -- A single-key object that is not a well-formed escape is a plain record.
    testParsed "malformed escape in context is a record"
      (withCtx r#"{"e": {"__entity": {"type": "A"}}}"#)
      (requestWith (Map.make [("e", record [("__entity", record [("type", str "A")])])])),
    testParsed "__entity as a context attribute name"
      (withCtx r#"{"__entity": 1}"#)
      (requestWith (Map.make [("__entity", int 1)])),
    -- Without the special case for partial values, an object that is not an escape is a record,
    -- whatever its `__extn` looks like.
    testParsed "object with __extn unknown and an extra key"
      (withCtx r#"{"__extn": {"fn": "unknown", "arg": "x"}, "k": 1}"#)
      (requestWith (Map.make [
        ("__extn", record [("fn", str "unknown"), ("arg", str "x")]),
        ("k", int 1)])),
    testParsed "unknown payload with extra keys on both objects"
      (withCtx r#"{"__extn": {"fn": "unknown", "arg": "x", "k": 1}, "j": 2}"#)
      (requestWith (Map.make [
        ("__extn", record [("fn", str "unknown"), ("arg", str "x"), ("k", int 1)]),
        ("j", int 2)])),
    testParsed "unknown payload with an extra key below the top of the context"
      (withCtx r#"{"a": {"__extn": {"fn": "unknown", "arg": "x"}, "k": 1}}"#)
      (requestWith (Map.make [
        ("a", record [
          ("__extn", record [("fn", str "unknown"), ("arg", str "x")]),
          ("k", int 1)])])),
    testParsed "context attribute named unknown"
      (withCtx r#"{"unknown": 1}"#)
      (requestWith (Map.make [("unknown", int 1)])),
    -- Floats are ignored in the extra keys of a uid, and numbers that are not floats are left alone.
    testKind "exponent in an extra key of a uid"
      (withPrincipal r#"{"type":"User","id":"a","extra":1e2}"#)
      "ok",
    testKind "negative zero in an extra key of a uid"
      (withPrincipal r#"{"type":"User","id":"a","extra":-0}"#)
      "ok",
    testKind "f64::MAX in an extra key of a uid"
      (withPrincipal r#"{"type":"User","id":"a","extra":1.7976931348623157e308}"#)
      "ok",
    testKind "tiny float in an extra key of a uid"
      (withPrincipal r#"{"type":"User","id":"a","extra":1e-400}"#)
      "ok",
    testKind "huge integer in an extra key of a uid"
      (withPrincipal r#"{"type":"User","id":"a","extra":12345678901234567890123456789012345678901234567890}"#)
      "ok",
    testParsed "i64 bounds are integers"
      (withCtx r#"{"a": 9223372036854775807, "b": -9223372036854775808, "c": -1}"#)
      (requestWith (Map.make [("a", int 9223372036854775807), ("b", int (-9223372036854775808)), ("c", int (-1))])),
    testParsed "a string that looks like a number is left alone"
      (withCtx r#"{"a": "1e2 -0 1.0"}"#)
      (requestWith (Map.make [("a", str "1e2 -0 1.0")]))
  ]

def testsForReject :=
  suite "parseRequest rejects"
  [
    testKind "not JSON"
      "{"
      "json",
    testKind "duplicate key in context"
      (withCtx r#"{"a": 1, "a": 2}"#)
      "json",
    testKind "duplicate top-level key"
      (obj [principalField, principalField, actionField, resourceField, contextField])
      "json",
    testKind "not an object"
      "[]"
      "shape",
    testKind "missing principal"
      (obj [actionField, resourceField, contextField])
      "shape",
    testKind "missing action"
      (obj [principalField, resourceField, contextField])
      "shape",
    testKind "missing resource"
      (obj [principalField, actionField, contextField])
      "shape",
    testKind "missing context"
      (obj [principalField, actionField, resourceField])
      "shape",
    testKind "unknown field"
      (obj [principalField, actionField, resourceField, contextField, r#""extra":1"#])
      "shape",
    testKind "principal is a string"
      (withPrincipal r#""User::\"alice\"""#)
      "shape",
    testKind "principal without id"
      (withPrincipal r#"{"type":"User"}"#)
      "shape",
    testKind "principal id is a number"
      (withPrincipal r#"{"type":"User","id":1}"#)
      "shape",
    testKind "principal type is not a name"
      (withPrincipal r#"{"type":"A B","id":"x"}"#)
      "name",
    testKind "principal type is a reserved word"
      (withPrincipal r#"{"type":"if","id":"x"}"#)
      "name",
    testKind "principal with __expr"
      (withPrincipal r#"{"__expr":"x"}"#)
      "unsupported",
    testKind "principal with __expr and type/id"
      (withPrincipal r#"{"__expr":"x","type":"B","id":"y"}"#)
      "unsupported",
    testKind "context is an array"
      (withCtx "[]")
      "shape",
    testKind "context is a string"
      (withCtx r#""x""#)
      "shape",
    testKind "context is null"
      (withCtx "null")
      "unsupported",
    testKind "context is an entity escape"
      (withCtx r#"{"__entity": {"type": "A", "id": "y"}}"#)
      "shape",
    testKind "context is an extension value"
      (withCtx r#"{"__extn": {"fn": "decimal", "arg": "1.5"}}"#)
      "shape",
    testKind "null attribute"
      (withCtx r#"{"a": null}"#)
      "unsupported",
    testKind "__expr attribute value"
      (withCtx r#"{"a": {"__expr": "x"}}"#)
      "unsupported",
    -- Partial values are not modeled. `unknown` is not in the extension table, so it fails like any
    -- other unknown function.
    testKind "unknown"
      (withCtx r#"{"a": {"__extn": {"fn": "unknown", "arg": "x"}}}"#)
      "extension",
    testKind "nested unknown"
      (withCtx r#"{"a": [{"__extn": {"fn": "unknown", "arg": "x"}}]}"#)
      "extension",
    -- Extra keys in the payload do not stop it from being an escape, which calls `unknown`.
    testKind "unknown payload with an extra key"
      (withCtx r#"{"__extn": {"fn": "unknown", "arg": "x", "k": 1}}"#)
      "extension",
    testKind "unknown as the context"
      (withCtx r#"{"__extn": {"fn": "unknown", "arg": "x"}}"#)
      "extension",
    testKind "float"
      (withCtx r#"{"a": 1.5}"#)
      "shape",
    -- Rust rejects a number that is not an i64 anywhere in a value, even where the escape rules ignore it.
    testKind "float in an ignored key of an __entity payload"
      (withCtx r#"{"e": {"__entity": {"type": "A", "id": "x", "extra": 1.5}}}"#)
      "shape",
    testKind "large integer in an ignored key of an __entity payload"
      (withCtx r#"{"e": {"__entity": {"type": "A", "id": "x", "extra": 9223372036854775808}}}"#)
      "shape",
    testKind "float in an array in an ignored key"
      (withCtx r#"{"e": {"__entity": {"type": "A", "id": "x", "extra": [1.5]}}}"#)
      "shape",
    testKind "float in an ignored key of an __extn payload"
      (withCtx r#"{"e": {"__extn": {"fn": "decimal", "arg": "1.5", "extra": 1.5}}}"#)
      "shape",
    testKind "float in `args` when `arg` is used"
      (withCtx r#"{"e": {"__extn": {"fn": "decimal", "arg": "1.5", "args": 1.5}}}"#)
      "shape",
    testKind "float next to a malformed escape"
      (withCtx r#"{"e": {"__expr": "x", "k": 1.5}}"#)
      "shape",
    -- Rust rejects an unpaired surrogate escape anywhere in the text. `Lean.Json` does not.
    testKind "lone high surrogate escape"
      (withCtx r#"{"a": "\ud800"}"#)
      "json",
    testKind "lone low surrogate escape"
      (withCtx r#"{"a": "\udc00"}"#)
      "json",
    testKind "two high surrogate escapes"
      (withCtx r#"{"a": "\ud800\ud800"}"#)
      "json",
    testKind "high surrogate escape and a character"
      (withCtx r#"{"a": "\ud83dx"}"#)
      "json",
    testKind "high surrogate escape and a non-surrogate escape"
      (withCtx r#"{"a": "\ud83d\u0041"}"#)
      "json",
    testKind "lone surrogate escape in an ignored key"
      (withPrincipal r#"{"type":"User","id":"a","extra":"\udc00"}"#)
      "json",
    testKind "lone surrogate escape in a key"
      (withCtx r#"{"\ud800": 1}"#)
      "json",
    testKind "above i64"
      (withCtx r#"{"a": 9223372036854775808}"#)
      "shape",
    testKind "unknown extension function"
      (withCtx r#"{"a": {"__extn": {"fn": "nope", "arg": "x"}}}"#)
      "extension",
    testKind "bad decimal"
      (withCtx r#"{"a": {"__extn": {"fn": "decimal", "arg": "x"}}}"#)
      "extension",
    testKind "qualified function name"
      (withCtx r#"{"a": {"__extn": {"fn": "A::decimal", "arg": "1.0"}}}"#)
      "name"
  ]

def tests := [testsForAccept, testsForReject]

-- Uncomment for interactive debugging
-- #eval TestSuite.runAll tests

end UnitTest.JsonRequest
