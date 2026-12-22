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

/- The concepts of the Rust API (`cedar_policy`): the types of the inputs of the authorizer, with
   the invariants that Rust enforces by construction, and the authorizer. The loaders of the
   frontend (`Cedar.Frontend`) return these types. -/

public import Cedar.Api.Entity
public import Cedar.Api.Request
public import Cedar.Api.Entities
public import Cedar.Api.PolicySet
public import Cedar.Api.Authorizer
public import Cedar.Api.Ffi
