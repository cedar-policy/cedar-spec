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
public import Cedar.Frontend.TransitiveClosure
public import Cedar.Frontend.EntityText
public import Cedar.Frontend.Json.Entities

/-!
# Entity stores of the API

We define an `Entities` as an entity store (`Cedar.Spec.Entities`) that is transitively closed and
acyclic, in the sense of `Cedar.Frontend.TransitiveClosure`. The structure records the two
properties as the results of their `Bool` checks, which agree with the `Prop` definitions
(`Cedar.Thm.isTransitive_sound` and `Cedar.Thm.isAcyclic_sound`).
-/

namespace Cedar.Api

open Cedar.Frontend

/-- An entity store that is transitively closed and acyclic. -/
public structure Entities where
  toSpec : Spec.Entities
  transitive : isTransitive toSpec = true
  acyclic : isAcyclic toSpec = true

/-- Computes the transitive closure of the parents of the entities of `es` with
`Cedar.Frontend.computeTC`, and returns it as an `Entities`. The ancestors of an entity in the result
are the entities reachable from it through parents (`Cedar.Thm.fromEntities?_ancestors`). Returns
`none` exactly when some entity is reachable from itself (`Cedar.Thm.fromEntities?_isSome_iff`). The
check that the result is transitively closed always succeeds, and gives the proof that the structure
records. -/
public def Entities.fromEntities? (es : Spec.Entities) : Option Entities :=
  let c := computeTC es
  if hc : isTransitive c = true then
    if ha : isAcyclic c = true then some ⟨c, hc, ha⟩ else none
  else none

/-- Reads the JSON text of an array of entities, without a schema, with
`Cedar.Frontend.Json.parseEntities`, and computes the closure with `Entities.fromEntities?`. A cycle
in the parents is a `shape` error. -/
public def Entities.fromJsonStr? (json : String) :
    Except Frontend.Json.JsonError Entities := do
  match Entities.fromEntities? (← Frontend.Json.parseEntities json) with
  | some es => .ok es
  | none => .error (.shape "the parents of the entities have a cycle")

/-- Reads the text of entities in the format of `Cedar.Frontend.EntityText`, without a schema, with
`Cedar.Frontend.EntityText.parseEntities`, and computes the closure with `Entities.fromEntities?`.
A cycle in the parents is a `cycle` error. -/
public def Entities.fromCedarStr? (src : String) :
    Except Frontend.EntityText.TextError Entities := do
  match Entities.fromEntities? (← Frontend.EntityText.parseEntities src) with
  | some es => .ok es
  | none => .error .cycle

end Cedar.Api
