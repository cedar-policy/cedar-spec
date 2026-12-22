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
public import Cedar.Frontend.Json.Value

/-!
# JSON deserialization of entities

This file parses the JSON entity format of Cedar into `Cedar.Spec.Entities`, for the case
where no Cedar schema is available. The accepted documents are described by
`entities.schema.json` in this directory. They follow the Rust implementation in
`cedar-policy-core`, module `entities::json` (`EntityJson`). Attribute and tag values, entity
uids, escapes and extension calls are read as described in `Cedar.Frontend.Json.Value`, which
this file shares with the parser of requests.

The top-level document is an array of objects with the keys `uid`, `attrs` and `parents`
(required) and `tags` (default `{}`). Other keys are ignored, as in Rust. Two entities with
the same uid are rejected (the `duplicate` error category) unless their attributes, parents and
tags are equal, as in `Entities::from_entities` of Rust (`Entity::deep_eq`). An action entity, whose type has the
basename `Action`, must have only action parents; Rust checks this even without a schema.

`entitiesOfJson` and `parseEntities` take `ancestors` to be exactly the set of `parents`. Rust's
`Entities::from_json_value` also computes the transitive closure of the parent relation and
rejects a cyclic one. `Cedar.Api.Entities.fromEntities?` does the same, and
`parseClosedEntities` is the composition of the two.

Difference from Rust: a key of an entity object other than `uid`, `attrs`, `parents` and `tags` is
ignored by both, but `Entities::from_json_str` skips its value without reading it (`serde`'s
`IgnoredAny`), so Rust accepts a number outside the range of an `f64` (`1e999`) or a `\u` escape of
a lone surrogate there, and Lean rejects them (`prepareText`). The JSON interface of Rust
(`is_authorized_json_str`) reads the entities through `JsonValueWithNoDuplicateKeys`, which checks
the whole value, so it rejects them as Lean does.

Not modeled:
- Parsing against a Cedar schema (implicit `__entity`/`__extn` escapes,
  action entities added from the schema).
-/

namespace Cedar.Frontend.Json

open Cedar.Data
open Cedar.Spec
open Lean (Json)

----- Entities -----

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
    -- an action entity (whose type has the basename `Action`) can only have action parents
    if uid.ty.id == "Action" then
      if let some p := parents.find? (·.ty.id != "Action") then
        throw (.shape s!"action {uid} has a non-action parent {p}")
    let tags ← match field? kvl "tags" with
      | some t => decodeAttrs "tags" t
      | none => .ok Map.empty
    .ok (uid, { attrs := attrs, ancestors := Set.make parents, tags := tags })
  | _ => .error (.shape "entity must be an object")

/-- Parses a JSON string containing one entity. -/
public def parseEntity (s : String) : ParseResult (EntityUID × EntityData) := do
  let s ← prepareText s
  match Json.parse s with
  | .ok j => decodeEntity j
  | .error e => .error (.json e)

/-- Decodes a JSON array of entities. Two entries with the same uid are accepted when their
attributes, parents and tags are equal, in which case the store has one entity for the uid. They are
rejected (`duplicateEntity`) when any of the three differ. The parents are compared as sets, so
neither their order nor their repetitions matter. -/
public def entitiesOfJson (j : Json) : ParseResult Entities :=
  match j with
  | .arr es => do
    let entries ← es.toList.mapM decodeEntity
    -- an entry conflicts when the first entry with the same uid has different data
    match entries.find? (λ (u, d) =>
        match entries.find? (·.1 == u) with
        | some (_, d₀) => d != d₀
        | none => false) with
    | some (u, _) => .error (.duplicateEntity u)
    | none => .ok (Map.make entries)
  | _ => .error (.shape "entities must be a JSON array")

/-- Parses a JSON string containing an array of entities. -/
public def parseEntities (s : String) : ParseResult Entities := do
  let s ← prepareText s
  match Json.parse s with
  | .ok j => entitiesOfJson j
  | .error e => .error (.json e)

end Cedar.Frontend.Json
