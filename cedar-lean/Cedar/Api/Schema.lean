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

public import Cedar.Frontend.SchemaText
public import Cedar.Validation.PartialSchema

/-!
# Schemas of the API

`Schema.fromCedarStr?` reads a schema in the Cedar schema format into a `Cedar.Validation.Schema`.
-/

namespace Cedar.Api

open Cedar.Frontend

/-- Reads the text of a schema in the Cedar schema format into a partial schema with
`Cedar.Frontend.SchemaText.parseSchema`, and returns it as a `Cedar.Validation.Schema`. The errors
of `parseSchema` are returned unchanged. A partial schema that has an entity type or an action
declared `external` is not a `Schema`, and gives an `external` error. -/
public def Schema.fromCedarStr? (src : String) :
    Except SchemaText.SchemaError Validation.Schema := do
  match (← SchemaText.parseSchema src).asSchema? with
  | some s => .ok s
  | none => .error (.external "the schema has an entity type or an action declared `external`")

end Cedar.Api
