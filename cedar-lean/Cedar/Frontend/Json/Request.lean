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

public import Cedar.Spec.Request
public import Cedar.Frontend.Json.Value

/-!
# JSON deserialization of requests

Parses a request from a JSON object

```
{ "principal": <EntityUid>, "action": <EntityUid>, "resource": <EntityUid>, "context": <record> }
```

where each `EntityUid` is `{"type": ..., "id": ...}` or `{"__entity": {"type": ..., "id": ...}}`,
as in the request files of `cedar-testing`'s integration tests (`JsonRequest`), and `context` is
a JSON object read like an entity attribute value. The accepted documents are described by
`request.schema.json` in this directory.

Rust has no single function that reads this document. The Rust counterpart is the composition of
`EntityUid::from_json` (three times) and `Context::from_json_value(_, None)`, which `Request::new`
then combines. The top-level object is read as in `JsonRequest`: all four keys are required and other
keys are rejected. The same escapes, extension evaluation and rejections of `null` and `__expr` apply as for
entity attributes, and there is no special form for partial values; see `Cedar.Frontend.Json.Value`.

Not modeled: parsing against a Cedar schema, and request validation.
-/

namespace Cedar.Frontend.Json

open Cedar.Data
open Cedar.Spec
open Lean (Json)

/-- Decodes the `context` of a request. It must read as a record: a context that is an
entity escape, an extension value, or any non-object is rejected, as in Rust's
`Context::from_expr`. -/
public def decodeContext (j : Json) : ParseResult (Map Attr Value) := do
  match ← decodeValue j with
  | .record m => .ok m
  | _ => .error (.shape "`context` must be a JSON object")

/-- Parses a JSON string containing a context. -/
public def parseContext (s : String) : ParseResult (Map Attr Value) := do
  let s ← prepareText s
  match Json.parse s with
  | .ok j => decodeContext j
  | .error e => .error (.json e)

/-- Removes the field `k` from the object and returns its value and the rest of the object. -/
def takeField (k : String) (m : Std.TreeMap.Raw String Json compare) :
    ParseResult (Json × Std.TreeMap.Raw String Json compare) :=
  match m.get? k with
  | some v => .ok (v, m.erase k)
  | none => .error (.shape s!"missing field `{k}`")

/-- Decodes a request from its JSON object. The four fields are taken out of the object one by
one. What remains is a field that is not allowed. -/
public def requestOfJson (j : Json) : ParseResult Request :=
  match j with
  | .obj kvs => do
    let (principal, rest) ← takeField "principal" kvs
    let (action, rest) ← takeField "action" rest
    let (resource, rest) ← takeField "resource" rest
    let (context, rest) ← takeField "context" rest
    if let some (k, _) := rest.toList.head? then
      throw (.shape s!"unknown field `{k}`")
    .ok { principal := ← decodeUid principal,
          action := ← decodeUid action,
          resource := ← decodeUid resource,
          context := ← decodeContext context }
  | _ => .error (.shape "a request must be a JSON object")

/-- Parses a JSON string containing a request. -/
public def parseRequest (s : String) : ParseResult Request := do
  let s ← prepareText s
  match Json.parse s with
  | .ok j => requestOfJson j
  | .error e => .error (.json e)

end Cedar.Frontend.Json
