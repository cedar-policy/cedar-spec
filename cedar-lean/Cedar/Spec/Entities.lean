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

public import Cedar.Spec.Value

/-!
This file defines Cedar entities.
-/

namespace Cedar.Spec

open Cedar.Data

----- Definitions -----

public abbrev Tag := String

public structure EntityData where
  attrs : Map Attr Value
  ancestors : Set EntityUID
  tags : Map Tag Value

public abbrev Entities := Map EntityUID EntityData

/-- A store is *acyclic* when no entity is in its own `ancestors`. -/
@[expose]
public def Entities.Acyclic (es : Entities) : Prop :=
  ∀ uid d, es.find? uid = .some d → uid ∉ d.ancestors

/-- A store is *transitive* when the `ancestors` of every ancestor of an entity that is in the store
are ancestors of the entity. The evaluator reads `ancestors` as stored (`Cedar.Spec.inₑ`), so `e in g`
holds for every `g` reachable from `e` through `ancestors` only in a transitive store. -/
@[expose]
public def Entities.Transitive (es : Entities) : Prop :=
  ∀ uid₁ d₁ uid₂ d₂,
    es.find? uid₁ = .some d₁ →
    es.find? uid₂ = .some d₂ →
    uid₂ ∈ d₁.ancestors →
    d₂.ancestors ⊆ d₁.ancestors

@[expose]
public def Entities.ancestors (es : Entities) (uid : EntityUID) : Result (Set EntityUID) := do
  let d ← es.findOrErr uid .entityDoesNotExist
  .ok d.ancestors

@[expose]
public def Entities.ancestorsOrEmpty (es : Entities) (uid : EntityUID) : Set EntityUID :=
  match es.find? uid with
  | some d => d.ancestors
  | none   => Set.empty

@[expose]
public def Entities.attrs (es : Entities) (uid : EntityUID) : Result (Map Attr Value) := do
  let d ← es.findOrErr uid .entityDoesNotExist
  .ok d.attrs

@[expose]
public def Entities.attrsOrEmpty (es : Entities) (uid : EntityUID) : Map Attr Value :=
  match es.find? uid with
  | some d => d.attrs
  | none   => Map.empty

@[expose]
public def Entities.tags (es : Entities) (uid : EntityUID) : Result (Map Tag Value) := do
  let d ← es.findOrErr uid .entityDoesNotExist
  .ok d.tags

@[expose]
public def Entities.tagsOrEmpty (es : Entities) (uid : EntityUID) : Map Tag Value :=
  match es.find? uid with
  | some d => d.tags
  | none   => Map.empty

----- Derivations -----

deriving instance Repr, DecidableEq, Inhabited for EntityData

end Cedar.Spec
