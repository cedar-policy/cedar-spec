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
# JSON values, entity uids and names, as read from Cedar's JSON formats

This file holds the parts of Cedar's JSON deserialization that entities, requests
and contexts share. It follows the Rust implementation in `cedar-policy-core`,
module `entities::json` (`CedarValueJson`, `EntityUidJson`, `TypeAndId`, `FnAndArgs`),
for the case where no Cedar schema is available.

The parser has three layers:
1. `prepareText` and `Lean.Json.parse` for JSON syntax. `prepareText` makes up for what `Lean.Json`
   does not check, as `serde_json` does (lone surrogates, numbers that are floats or out of range).
   `Lean.Json.parse` rejects duplicate keys in an object, as Rust does when it reads an object
   through `MapPreventDuplicates` or `JsonValueWithNoDuplicateKeys` (see the differences below).
2. Decoding of the JSON shape, including the `__entity` and `__extn` escapes. The
   escape detection follows `From<RawCedarValueJson> for CedarValueJson`, including the
   cases where a malformed escape is read as an ordinary record. Rust's `Entity::validate`
   rejects records with a reserved key, but the parsing entry points do not call it,
   so neither does this parser.
3. Evaluation of extension calls. Rust builds a `RestrictedExpr` and evaluates it. Here an
   `__extn` escape is evaluated directly with `Cedar.Spec.call`.

Partial values are not part of the language modeled here. The Rust extension table contains an
`unknown` function, and `ValueParser` reads some JSON as an unknown before the escape rules. Neither
is modeled. `unknown` is read like any function that is not in the extension table (an `extension`
error), and the JSON that Rust reads as an unknown is read as it would be if that special case did
not exist: `{"__extn": {"fn": "unknown", "arg": "x"}, "k": 1}` is a record. In the Lean specification
`Value` has no unknowns, so there is no value that Rust's partial values could be parsed to. The
differential test ignores these differences. `null` and the removed `__expr` escape are rejected, as in Rust.

Differences from Rust, found by comparing both implementations on the same inputs:
- Duplicate keys. Lean rejects an object with a repeated key wherever the object is. Rust rejects
  it when it reads the object through `JsonValueWithNoDuplicateKeys` (the JSON interface, the
  attributes and tags of an entity), and keeps the last value when it first reads the text into a
  `serde_json::Value` (`EntityUid::from_json`, `Context::from_json_str`, the uids and the context
  of a request).
- Structs given as JSON arrays. Rust derives `Deserialize` with `serde`, which also reads a struct
  from an array of its fields in order: `["User", "alice"]` is read as `{"type": "User", "id":
  "alice"}`. The same holds for the payload of `__entity` in an entity uid, for an entity (`[uid,
  attrs, parents]`) and for a request. Lean accepts only objects.
- Nesting depth. `serde_json` rejects text nested deeper than 128 levels (the error is "recursion
  limit exceeded"), unless it is built with the feature `unbounded_depth`, as the differential
  testing crate is. `Lean.Json.parse` has no limit, and Lean stops with a stack overflow
  for nesting of a million levels (it accepts 100000 levels).
- Unknown keys of an entity object. See `Cedar.Frontend.Json.Entities`.

Not modeled:
- Parsing against a Cedar schema (implicit `__entity`/`__extn` escapes).
-/

namespace Cedar.Frontend.Json

open Cedar.Data
open Cedar.Spec
open Lean (Json)

public inductive JsonError where
  /-- The input is not syntactically valid JSON (including duplicate object keys). -/
  | json (msg : String)
  /-- The JSON is valid but does not have the expected shape. -/
  | shape (msg : String)
  /-- An entity type or extension function name is not a valid Cedar name. -/
  | name (s : String)
  /-- The input uses a form that is not supported: `null` and the removed `__expr` escape. -/
  | unsupported (msg : String)
  /-- An extension function call failed (unknown function, wrong arguments, bad string). -/
  | extension (msg : String)
  /-- Two entities in a document have the same uid. -/
  | duplicateEntity (uid : EntityUID)

public abbrev ParseResult (α) := Except JsonError α

/-- A stable name for the kind of error, used by differential testing. -/
public def JsonError.category : JsonError → String
  | .json _ => "json"
  | .shape _ => "shape"
  | .name _ => "name"
  | .unsupported _ => "unsupported"
  | .extension _ => "extension"
  | .duplicateEntity _ => "duplicate"

public def JsonError.message : JsonError → String
  | .json m | .shape m | .unsupported m | .extension m => m
  | .name s => s!"invalid name `{s}`"
  | .duplicateEntity uid => s!"duplicate entity {uid}"

----- Raw text -----

def hexDigit? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

/-- The value of a `\uXXXX` escape whose four digits are the given characters. -/
def hex4? (a b c d : Char) : Option Nat := do
  let a ← hexDigit? a
  let b ← hexDigit? b
  let c ← hexDigit? c
  let d ← hexDigit? d
  some (((a * 16 + b) * 16 + c) * 16 + d)

/-- The largest finite `f64`. `serde_json` fails with "number out of range" on a number whose
conversion to `f64` overflows. Its conversion is not correctly rounded, so near this bound
the check below is an approximation: it rejects `1.7976931348623158e308`, as `serde_json` does. -/
def f64Max : Nat := 2 ^ 1024 - 2 ^ 971

/-- A number token that matches the JSON grammar, as `mantissa * 10 ^ exponent`. `isFloat` is
set for the tokens that `serde_json` reads as an `f64` (they have a fraction or an exponent) and for
`-0`, which it also reads as `f64` (a comment in its source says so on purpose). -/
structure NumberToken where
  mantissa : Nat
  exponent : Int
  isFloat : Bool

def digitsToNat (ds : List Char) : Nat :=
  ds.foldl (λ n c => n * 10 + (c.toNat - '0'.toNat)) 0

/-- `-? (0 | [1-9][0-9]*) (. [0-9]+)? ([eE] [+-]? [0-9]+)?`, and nothing else. -/
def parseNumberToken? (cs : List Char) : Option NumberToken :=
  let (neg, cs) := match cs with
    | '-' :: r => (true, r)
    | _ => (false, cs)
  let (int, cs) := cs.span Char.isDigit
  if int.isEmpty || (int.length > 1 && int.head? == some '0') then none else
  let frac? : Option (List Char × List Char) := match cs with
    | '.' :: r =>
      let (f, r) := r.span Char.isDigit
      if f.isEmpty then none else some (f, r)
    | _ => some ([], cs)
  match frac? with
  | none => none
  | some (frac, cs) =>
    let exp? : Option (Option Int × List Char) := match cs with
      | e :: r =>
        if e == 'e' || e == 'E' then
          let (sign, r) : Int × List Char := match r with
            | '+' :: r' => (1, r')
            | '-' :: r' => (-1, r')
            | _ => (1, r)
          let (d, r) := r.span Char.isDigit
          if d.isEmpty then none else some (some (sign * (digitsToNat d : Int)), r)
        else none
      | [] => some (none, [])
    match exp? with
    | some (exp, []) =>
      let mantissa := digitsToNat (int ++ frac)
      some { mantissa := mantissa,
             exponent := exp.getD 0 - frac.length,
             isFloat := !frac.isEmpty || exp.isSome || (neg && mantissa == 0) }
    | _ => none

/-- Whether `mantissa * 10 ^ exponent` is above `f64Max`. -/
def NumberToken.overflows (t : NumberToken) : Bool :=
  if t.mantissa == 0 then false else
  -- the value is in `[10 ^ (d - 1), 10 ^ d)`
  let d : Int := (toString t.mantissa).length + t.exponent
  if d ≤ 308 then false
  else if d ≥ 310 then true
  else if t.exponent ≥ 0 then t.mantissa * 10 ^ t.exponent.toNat > f64Max
  else t.mantissa > f64Max * 10 ^ (-t.exponent).toNat

def isNumberChar (c : Char) : Bool :=
  c.isDigit || c == '.' || c == 'e' || c == 'E' || c == '+' || c == '-'

def surrogateError : JsonError :=
  .json "surrogate escape is not half of a pair"

mutual

/-- Scans the text outside of string literals. `acc` is the output so far, reversed. -/
partial def scanOutside (acc : List Char) : List Char → ParseResult (List Char)
  | '"' :: rest => scanString ('"' :: acc) rest
  | c :: rest =>
    if c == '-' || c.isDigit then
      let (tok, rest') := (c :: rest).span isNumberChar
      match parseNumberToken? tok with
      | some t =>
        if t.overflows then .error (.json "number out of range")
        else if t.isFloat then scanOutside ("0.5".toList.reverse ++ acc) rest'
        else scanOutside (tok.reverse ++ acc) rest'
      | none => scanOutside (tok.reverse ++ acc) rest'
    else scanOutside (c :: acc) rest
  | [] => .ok acc.reverse

/-- Scans the inside of a string literal, where a surrogate `\u` escape must be half of a pair. -/
partial def scanString (acc : List Char) : List Char → ParseResult (List Char)
  | '"' :: rest => scanOutside ('"' :: acc) rest
  | '\\' :: 'u' :: a :: b :: c :: d :: rest =>
    let acc' := d :: c :: b :: a :: 'u' :: '\\' :: acc
    match hex4? a b c d with
    | some n =>
      if 0xD800 ≤ n && n ≤ 0xDBFF then
        match rest with
        | '\\' :: 'u' :: a' :: b' :: c' :: d' :: rest' =>
          match hex4? a' b' c' d' with
          | some m =>
            if 0xDC00 ≤ m && m ≤ 0xDFFF then
              scanString (d' :: c' :: b' :: a' :: 'u' :: '\\' :: acc') rest'
            else .error surrogateError
          | none => .error surrogateError
        | _ => .error surrogateError
      else if 0xDC00 ≤ n && n ≤ 0xDFFF then .error surrogateError
      else scanString acc' rest
    | none => scanString acc' rest
  | '\\' :: c :: rest => scanString (c :: '\\' :: acc) rest
  | c :: rest => scanString (c :: acc) rest
  | [] => .ok acc.reverse

end

/-- Prepares the text for `Lean.Json.parse`, because `Lean.Json` does not keep what `serde_json`
checks on the text.
- A `\u` escape of a surrogate that is not half of a pair is rejected, wherever it is
  (`serde_json`: "lone leading surrogate in hex escape"). `Lean.Json.parse` accepts it, and the string
  it produces does not show that.
- A number that overflows `f64` is rejected, wherever it is (`serde_json`: "number out of range").
- A number token that `serde_json` reads as `f64` (`1e2`, `1.0`, `-0`) is replaced by `0.5`.
  `Lean.Json` reads `1e2` as the integer `100` and `-0` as `0`, and would accept them where
  Rust rejects them. `0.5` is not an integer in `Lean.Json`, and which float it was does not
  matter: a float is rejected in a value and ignored in the extra keys of a uid. -/
public def prepareText (text : String) : ParseResult String :=
  match scanOutside [] text.toList with
  | .ok cs => .ok (String.ofList cs)
  | .error e => .error e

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

public def field? (kvs : List (String × Json)) (k : String) : Option Json :=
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
public def callExtFn (f : String) (args : List Value) : ParseResult Value :=
  match parseName? f with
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

/-- Decodes the value, assuming that `checkRaw` succeeded on it. -/
partial def decodeValueAux (j : Json) : ParseResult Value :=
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
    let vs ← a.toList.mapM decodeValueAux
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
        let v ← decodeValueAux arg
        callExtFn f [v]
      | some (.str f), none, some (.arr args) => do
        let vs ← args.toList.mapM decodeValueAux
        callExtFn f vs
      | _, _, _ => decodeRecord kvs
    else decodeRecord kvs
  | _ => decodeRecord kvs

partial def decodeRecord (kvs : List (String × Json)) : ParseResult Value := do
  let entries ← kvs.mapM λ (k, v) => do .ok (k, ← decodeValueAux v)
  .ok (.record (Map.make entries))

end

/-- Rust deserializes a value as `RawCedarValueJson` before it looks for escapes. That type has
no variant for a number that is not an `i64`, so a float or a large integer makes the whole value
fail to parse, wherever it is in the value. This includes keys that the escape rules ignore, such
as the extra keys of an `__entity` payload. `null` is accepted at this stage. Uids are not read
this way: their extra keys can be any JSON. -/
partial def checkRaw (j : Json) : ParseResult Unit :=
  match j with
  | .num n =>
    if n.exponent == 0 && (Int64.ofInt? n.mantissa).isSome then .ok ()
    else .error (.shape "number is not an integer in the range of a 64-bit integer")
  | .arr a => a.toList.forM checkRaw
  | .obj kvs => kvs.toList.forM (λ (_, v) => checkRaw v)
  | _ => .ok ()

/-- Decodes a `CedarValueJson` and evaluates it to a `Value`. -/
public def decodeValue (j : Json) : ParseResult Value := do
  checkRaw j
  decodeValueAux j

----- Entity uids -----

/-- `EntityUidJson`: `{"type", "id"}` or `{"__entity": {"type", "id"}}`. `{"__expr": String}` is
rejected, even when `type` and `id` are present, because Rust matches that variant first. Extra
keys are ignored. -/
public def decodeUid (j : Json) : ParseResult EntityUID :=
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

/-- Parses a JSON string containing an entity uid, as `decodeUid` reads it. -/
public def parseUid (s : String) : ParseResult EntityUID := do
  let s ← prepareText s
  match Json.parse s with
  | .ok j => decodeUid j
  | .error e => .error (.json e)

end Cedar.Frontend.Json
