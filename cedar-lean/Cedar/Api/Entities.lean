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
public import Cedar.Frontend.Json.Entities

/-!
# Entities of the API

`Cedar.Api.Entities` corresponds to `cedar_policy::Entities`. Rust never evaluates policies on an
arbitrary entity store. `Entities::from_entities` and `Entities::from_json_value` compute the
transitive closure of the parent relation and reject a cyclic one, so every `Entities` is closed
and acyclic by construction. `Cedar.Spec.isAuthorized` is defined on every `Cedar.Spec.Entities`,
and it reads the `ancestors` set of an entity as it is stored. For a store that is not closed it
returns an answer that no Rust call can produce.

This file defines what it means for a store to be closed and acyclic, the type `Entities` of the
stores that are both, and `Entities.fromEntities?`, which computes the closure of a store.

A property is stated twice. The `Prop` (`TransitivelyClosed`, `Acyclic`) is the definition.
The `Bool` function (`isTransitivelyClosed`, `isAcyclic`) is what the computation checks, and
`Cedar.Thm.isTransitivelyClosed_sound` and `Cedar.Thm.isAcyclic_sound` show that it implies the `Prop`.
-/

namespace Cedar.Api

open Cedar.Data

/-- The ancestors of every ancestor of an entity are ancestors of the entity. An ancestor that is
not an entity of the store has no ancestors of its own. -/
public def TransitivelyClosed (es : Spec.Entities) : Prop :=
  ∀ e d a d', es.find? e = some d → a ∈ d.ancestors → es.find? a = some d' →
    ∀ x, x ∈ d'.ancestors → x ∈ d.ancestors

/-- No entity is its own ancestor. -/
public def Acyclic (es : Spec.Entities) : Prop :=
  ∀ e d, es.find? e = some d → e ∉ d.ancestors

public def isTransitivelyClosed (es : Spec.Entities) : Bool :=
  es.toList.all λ (_, d) =>
    d.ancestors.all λ a =>
      match es.find? a with
      | some d' => d'.ancestors.subset d.ancestors
      | none => true

public def isAcyclic (es : Spec.Entities) : Bool :=
  es.toList.all λ (e, d) => !d.ancestors.contains e

/-- An entity store that is transitively closed and acyclic. -/
public structure Entities where
  toSpec : Spec.Entities
  closed : isTransitivelyClosed toSpec = true
  acyclic : isAcyclic toSpec = true

/-- Adds to the ancestors of each entity the ancestors of its ancestors. -/
def closeStep (es : Spec.Entities) : Spec.Entities :=
  es.mapOnValues λ d =>
    { d with ancestors := d.ancestors.foldl (λ acc a => acc.union (es.ancestorsOrEmpty a)) d.ancestors }

/-- Applies `closeStep` `n` times. -/
def closeSteps (es : Spec.Entities) : Nat → Spec.Entities
  | 0 => es
  | n + 1 => closeSteps (closeStep es) n

/-- Corresponds to `Entities::from_entities`. Computes the transitive closure of the parent
relation: the ancestors of an entity are its parents, and the ancestors of those parents that are in
`es`. Returns `none` if some entity is its own ancestor, as Rust does
(`EntitiesError::TransitiveClosureError`). A parent that is not an entity of `es` is kept as an
ancestor and has no ancestors of its own. A path through `es` has at most `es.size` edges, so
`es.size` rounds of `closeStep` reach every ancestor. The result is checked, so it is closed even if
that bound were wrong. What is tested (differentially against Rust) and not proved is that the
function does not return `none` for an acyclic store, and that the ancestors it adds are exactly the
ones reachable through the parents. -/
public def Entities.fromEntities? (es : Spec.Entities) : Option Entities :=
  let c := closeSteps es es.size
  if hc : isTransitivelyClosed c = true then
    if ha : isAcyclic c = true then some ⟨c, hc, ha⟩ else none
  else none

/-- Corresponds to `Entities::from_json_str` without a schema. Reads the JSON text of an array of
entities with `Cedar.Frontend.Json.parseEntities`, and computes the closure with
`Entities.fromEntities?`. -/
public def Entities.fromJsonStr? (json : String) :
    Except Frontend.Json.JsonError Entities := do
  match Entities.fromEntities? (← Frontend.Json.parseEntities json) with
  | some es => .ok es
  | none => .error (.shape "the parents of the entities have a cycle")

end Cedar.Api
