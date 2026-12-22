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
public import Cedar.Frontend.Json.Entities

/-!
# Entity uids and entities of the API

`Cedar.Api.EntityUid` corresponds to `cedar_policy::EntityUid`, and `Cedar.Api.Entity` to
`cedar_policy::Entity`: a uid with its attributes, its parents and its tags. A set of entities with
the invariants of Rust's `Entities` is `Cedar.Api.Entities`.

The functions `fromJsonStr?` read the JSON text of the value with the frontend loaders, without a
schema. Rust has `EntityUid::from_json` and `Entity::from_json_str`, and the functions here take the
text where Rust takes a `serde_json::Value`. Rust reads the parents of an entity as given, so the
`ancestors` of an `Entity` are its parents, and the closure is computed by `Entities.fromEntities?`.
-/

namespace Cedar.Api

/-- An entity uid, `Type::"id"`. -/
public abbrev EntityUid := Spec.EntityUID

/-- An entity: its uid, attributes, parents (as `ancestors`) and tags. -/
public structure Entity where
  uid : EntityUid
  data : Spec.EntityData

/-- Corresponds to `EntityUid::from_json`. Reads a JSON string containing `{"type", "id"}` or
`{"__entity": {"type", "id"}}` with `Cedar.Frontend.Json.parseUid`. -/
public def EntityUid.fromJsonStr? (json : String) : Except Frontend.Json.JsonError EntityUid :=
  Frontend.Json.parseUid json

/-- Corresponds to `Entity::from_json_str` without a schema. Reads a JSON string containing an
object with the keys `uid`, `attrs`, `parents` and optionally `tags`, with
`Cedar.Frontend.Json.parseEntity`. -/
public def Entity.fromJsonStr? (json : String) : Except Frontend.Json.JsonError Entity := do
  let (uid, data) ← Frontend.Json.parseEntity json
  .ok { uid, data }

end Cedar.Api
