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

An `EntityUid` is an entity uid, `Type::"id"`. An `Entity` is an entity before it is added to a
store: its uid, attributes, parents and tags. The `ancestors` of an `Entity` are its parents. A store
whose ancestors are closed is built by `Entities.fromEntities?`. The functions `fromJsonStr?` read the
JSON text of a value, without a schema, with the frontend parsers.
-/

namespace Cedar.Api

/-- An entity uid, `Type::"id"`. -/
public abbrev EntityUid := Spec.EntityUID

/-- An entity: its uid, attributes, parents (as `ancestors`) and tags. -/
public structure Entity where
  uid : EntityUid
  data : Spec.EntityData

/-- Reads a JSON string containing `{"type", "id"}` or
`{"__entity": {"type", "id"}}` with `Cedar.Frontend.Json.parseUid`. -/
public def EntityUid.fromJsonStr? (json : String) : Except Frontend.Json.JsonError EntityUid :=
  Frontend.Json.parseUid json

/-- Reads a JSON string containing an object, without a schema, with the keys `uid`, `attrs`, `parents` and optionally `tags`, with
`Cedar.Frontend.Json.parseEntity`. -/
public def Entity.fromJsonStr? (json : String) : Except Frontend.Json.JsonError Entity := do
  let (uid, data) ← Frontend.Json.parseEntity json
  .ok { uid, data }

end Cedar.Api
