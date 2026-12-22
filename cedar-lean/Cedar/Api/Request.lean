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
public import Cedar.Api.Entity
public import Cedar.Frontend.Json.Request

/-!
# Requests and contexts of the API

`Cedar.Api.Request` corresponds to `cedar_policy::Request` and `Cedar.Api.Context` to
`cedar_policy::Context`. Without a schema, `Request::new` does not validate, and a request is a
principal, an action, a resource and a context.

`Context.fromJsonStr?` corresponds to `Context::from_json_str` without a schema. Rust has no function
that reads a whole request from JSON. `Request.fromJsonStr?` reads the document of `cedar-testing`'s
`JsonRequest` (see `Cedar/Frontend/Json/Request.lean`).
-/

namespace Cedar.Api

open Cedar.Data

/-- The attributes of the context of a request. -/
public abbrev Context := Map Spec.Attr Spec.Value

/-- A request: a principal, an action, a resource and a context. -/
public abbrev Request := Spec.Request

/-- Reads a JSON string containing an object, with `Cedar.Frontend.Json.parseContext`. -/
public def Context.fromJsonStr? (json : String) : Except Frontend.Json.JsonError Context :=
  Frontend.Json.parseContext json

/-- Reads a JSON string containing `{"principal", "action", "resource", "context"}`, with
`Cedar.Frontend.Json.parseRequest`. -/
public def Request.fromJsonStr? (json : String) : Except Frontend.Json.JsonError Request :=
  Frontend.Json.parseRequest json

end Cedar.Api
