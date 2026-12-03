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

public import Cedar.Spec
public import Cedar.Frontend.StringParsing
public import Lean.Data.Json.Parser

/-!
# JSON deserialization of entities

This file parses the JSON entity format of Cedar into `Cedar.Spec.Entities`.
The accepted documents are described by `entities.schema.json` in this directory,
which was inferred from the Rust implementation (`cedar-policy-core`, module
`entities::json`, types `EntityJson`, `EntityUidJson`, `CedarValueJson`, `TypeAndId`,
`FnAndArgs`) for the case where no Cedar schema is available.

The parser has three layers:
1. `Lean.Json.parse` for JSON syntax. It rejects duplicate keys in an object, as
   Rust does (`MapPreventDuplicates`).
2. Decoding of the JSON shape, including the `__entity` and `__extn` escapes. The
   escape detection follows `From<RawCedarValueJson> for CedarValueJson`, including the
   cases where a malformed escape is read as an ordinary record. Rust's `Entity::validate`
   rejects records with a reserved key, but `Entities::from_json_str` does not call it,
   so neither does this parser.
3. Evaluation of extension calls. Rust builds a `RestrictedExpr` and evaluates it when
   constructing the entity. Here an `__extn` escape is evaluated directly with
   `ExtFun.call`.

Inputs that Rust accepts only as partial values are rejected: `null`, the removed
`__expr` escape, and the `unknown` extension function. In the Lean specification
`Value` has no unknowns, so there is no value that they could be parsed to.

Not modeled:
- Parsing against a Cedar schema (implicit `__entity`/`__extn` escapes,
  action entities added from the schema).
- Transitive closure of parents. `ancestors` is exactly the set of `parents`.
- Integers written with an exponent (`1e2`) or a fractional part (`1.0`).
  `Lean.Json` does not preserve the original text. Numbers with a fractional part
  are rejected; `1e2` is accepted as `100`, whereas `serde_json` reads it as a float and
  Rust rejects it.
-/

namespace Cedar.Frontend.Json

open Cedar.Data
open Cedar.Spec
open Lean (Json)

public inductive EntitiesJsonError where
  /-- The input is not syntactically valid JSON (including duplicate object keys). -/
  | json (msg : String)
  /-- The JSON is valid but does not match `entities.schema.json`. -/
  | shape (msg : String)
  /-- An entity type or extension function name is not a valid Cedar name. -/
  | name (s : String)
  /-- The input uses a form that has no `Value` counterpart: `null`, `__expr`, `unknown`. -/
  | unsupported (msg : String)
  /-- An extension function call failed (unknown function, wrong arguments, bad string). -/
  | extension (msg : String)
  /-- Two entities have the same uid. -/
  | duplicateEntity (uid : EntityUID)

public abbrev ParseResult (α) := Except EntitiesJsonError α

/-- A stable name for the kind of error, used by differential testing. -/
public def EntitiesJsonError.category : EntitiesJsonError → String
  | .json _ => "json"
  | .shape _ => "shape"
  | .name _ => "name"
  | .unsupported _ => "unsupported"
  | .extension _ => "extension"
  | .duplicateEntity _ => "duplicate"

public def EntitiesJsonError.message : EntitiesJsonError → String
  | .json m | .shape m | .unsupported m | .extension m => m
  | .name s => s!"invalid name `{s}`"
  | .duplicateEntity uid => s!"duplicate entity {uid}"

----- Names -----

/-- Words that Rust rejects as components of a `Name`: the reserved keywords and `__cedar`.
Compare `Cedar.Frontend.Cst.Ident.toUnrestrictedString?`. -/
def reservedNameWords : List String :=
  ["true", "false", "in", "has", "like", "is", "if", "then", "else", "__cedar"]

/-- `[_a-zA-Z][_a-zA-Z0-9]*`, excluding `reservedNameWords`. -/
public def parseIdent? (s : String) : Option Id :=
  match s.toList with
  | [] => none
  | c :: cs =>
    if (c.isAlpha || c == '_') && cs.all (λ c => c.isAlphanum || c == '_')
       && !reservedNameWords.contains s
    then some s else none

/-- Parses `Id (:: Id)*` with no whitespace or comments, as Rust's `Name::from_normalized_str`. -/
public def parseName? (s : String) : Option Name := do
  let ids ← (s.splitOn "::").mapM parseIdent?
  match ids.reverse with
  | [] => none
  | id :: rest => some { id := id, path := rest.reverse }

----- JSON helpers -----

def field? (kvs : List (String × Json)) (k : String) : Option Json :=
  (kvs.find? (·.1 == k)).map (·.2)

/-- `{"type": String, "id": String}`. Extra keys are ignored, as in Rust (`TypeAndId`). -/
def typeAndId? (j : Json) : Option (String × String) :=
  match j with
  | .obj kvs =>
    match field? kvs.toList "type", field? kvs.toList "id" with
    | some (.str ty), some (.str id) => some (ty, id)
    | _, _ => none
  | _ => none

def mkUid (ty id : String) : ParseResult EntityUID :=
  match parseName? ty with
  | some n => .ok { ty := n, eid := id }
  | none => .error (.name ty)

/-- Evaluates `fn(args)`. Rust looks the function up by name in the extension table. -/
def callExtFn (f : String) (args : List Value) : ParseResult Value :=
  match parseName? f with
  | some { id := "unknown", path := [] } =>
    .error (.unsupported "the extension function `unknown` (partial values)")
  | some { id := id, path := [] } =>
    match id.toCedarExtFunction? <|> id.toCedarExtMethod? with
    | some xf =>
      match Cedar.Spec.call xf args with
      | .ok v => .ok v
      | .error _ => .error (.extension s!"call to `{f}` failed")
    | none => .error (.extension s!"unknown extension function `{f}`")
  | _ => .error (.name f)

----- Values -----

mutual

/-- Decodes a `CedarValueJson` and evaluates it to a `Value`. -/
partial def decodeValue (j : Json) : ParseResult Value :=
  match j with
  | .null => .error (.unsupported "null")
  | .bool b => .ok (.prim (.bool b))
  | .num n =>
    if n.exponent == 0 then
      match Int64.ofInt? n.mantissa with
      | some i => .ok (.prim (.int i))
      | none => .error (.shape s!"integer {n.mantissa} does not fit in 64 bits")
    else .error (.shape "number is not an integer")
  | .str s => .ok (.prim (.string s))
  | .arr a => do
    let vs ← a.toList.mapM decodeValue
    .ok (.set (Set.make vs))
  | .obj kvs => decodeObject kvs.toList

/-- A JSON object is an escape when it has exactly one key with one of the reserved names and a
well-formed payload; otherwise it is a record. -/
partial def decodeObject (kvs : List (String × Json)) : ParseResult Value :=
  match kvs with
  | [("__expr", .str _)] => .error (.unsupported "__expr escape")
  | [("__entity", payload@(.obj inner))] =>
    match typeAndId? payload with
    | some (ty, id) =>
      if inner.size ≥ 2 then do
        let uid ← mkUid ty id
        .ok (.prim (.entityUID uid))
      else decodeRecord kvs
    | none => decodeRecord kvs
  | [("__extn", .obj inner)] =>
    let ie := inner.toList
    if inner.size ≥ 2 then
      match field? ie "fn", field? ie "arg", field? ie "args" with
      | some (.str f), some arg, _ => do
        let v ← decodeValue arg
        callExtFn f [v]
      | some (.str f), none, some (.arr args) => do
        let vs ← args.toList.mapM decodeValue
        callExtFn f vs
      | _, _, _ => decodeRecord kvs
    else decodeRecord kvs
  | _ => decodeRecord kvs

partial def decodeRecord (kvs : List (String × Json)) : ParseResult Value := do
  let entries ← kvs.mapM λ (k, v) => do .ok (k, ← decodeValue v)
  .ok (.record (Map.make entries))

end

----- Entities -----

/-- `EntityUidJson`: `{"type", "id"}` or `{"__entity": {"type", "id"}}`. `{"__expr": String}` is
rejected. Extra keys are ignored. -/
def decodeUid (j : Json) : ParseResult EntityUID :=
  match j with
  | .obj kvs =>
    match field? kvs.toList "__expr" with
    | some (.str _) => .error (.unsupported "__expr escape")
    | _ =>
      match (field? kvs.toList "__entity").bind typeAndId? with
      | some (ty, id) => mkUid ty id
      | none =>
        match typeAndId? j with
        | some (ty, id) => mkUid ty id
        | none => .error (.shape "expected an entity uid: {\"type\": ..., \"id\": ...}")
  | _ => .error (.shape "expected an entity uid: {\"type\": ..., \"id\": ...}")

def decodeAttrs (what : String) (j : Json) : ParseResult (Map String Value) :=
  match j with
  | .obj kvs => do
    let entries ← kvs.toList.mapM λ (k, v) => do .ok (k, ← decodeValue v)
    .ok (Map.make entries)
  | _ => .error (.shape s!"`{what}` must be an object")

/-- `EntityJson`: `uid`, `attrs`, `parents` are required; `tags` defaults to `{}`.
Other keys are ignored, as in Rust. -/
def decodeEntity (j : Json) : ParseResult (EntityUID × EntityData) :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    let uid ← match field? kvl "uid" with
      | some u => decodeUid u
      | none => .error (.shape "entity is missing `uid`")
    let attrs ← match field? kvl "attrs" with
      | some a => decodeAttrs "attrs" a
      | none => .error (.shape "entity is missing `attrs`")
    let parents ← match field? kvl "parents" with
      | some (.arr ps) => ps.toList.mapM decodeUid
      | some _ => .error (.shape "`parents` must be an array")
      | none => .error (.shape "entity is missing `parents`")
    let tags ← match field? kvl "tags" with
      | some t => decodeAttrs "tags" t
      | none => .ok Map.empty
    .ok (uid, { attrs := attrs, ancestors := Set.make parents, tags := tags })
  | _ => .error (.shape "entity must be an object")

/-- Decodes a JSON array of entities. -/
public def entitiesOfJson (j : Json) : ParseResult Entities :=
  match j with
  | .arr es => do
    let entries ← es.toList.mapM decodeEntity
    let m := Map.make entries
    if m.toList.length == entries.length then .ok m
    else
      -- report one uid that occurs twice
      match entries.find? (λ (u, _) => (entries.filter (·.1 == u)).length > 1) with
      | some (u, _) => .error (.duplicateEntity u)
      | none => .error (.shape "duplicate entity uid")
  | _ => .error (.shape "entities must be a JSON array")

/-- Parses a JSON string containing an array of entities. -/
public def parseEntities (s : String) : ParseResult Entities :=
  match Json.parse s with
  | .ok j => entitiesOfJson j
  | .error e => .error (.json e)

end Cedar.Frontend.Json
