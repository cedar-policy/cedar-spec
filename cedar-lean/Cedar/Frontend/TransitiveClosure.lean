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
public import Cedar.Validation.Linker

/-!
# Transitive closure of entity stores

`Cedar.Spec.isAuthorized` reads the `ancestors` of an entity in an entity store as they are stored:
`e in g` evaluates to `true` when `g` is `e` or `g` is in the `ancestors` of `e`. For this to mean
that `g` is reached from `e` by following parents, the store must be transitively closed. The
frontend reads the parents of each entity, computes the transitive closure with `computeTC`, and
rejects a store in which some entity is its own ancestor.

We define the parent relation of a store (`ParentEdge`), the `Bool` checks `isTransitive` and
`isAcyclic` of the properties `Cedar.Spec.Entities.Transitive` and `Cedar.Spec.Entities.Acyclic`, and
`computeTC`, which closes a store with
`Cedar.Validation.closeAncestors`, the closure used for the ancestors of entity types in schemas.

`Cedar/Thm/Frontend/TransitiveClosure.lean` proves that the checks agree with the properties, that
`computeTC es` gives each entity as ancestors exactly the entities reachable from it through
`ParentEdge es`, that the result is always transitive, and that it is acyclic exactly when
the parent relation of `es` has no cycle.
-/

namespace Cedar.Frontend

open Cedar.Data

/-- `v` is a parent of `u` in `es`: `u` is an entity of `es`, and `v` is in its `ancestors`. -/
public def ParentEdge (es : Spec.Entities) (u v : Spec.EntityUID) : Prop :=
  ∃ d, es.find? u = some d ∧ v ∈ d.ancestors

/-- Checks that `es` is transitive (`Cedar.Spec.Entities.Transitive`). -/
public def isTransitive (es : Spec.Entities) : Bool :=
  es.toList.all λ (_, d) =>
    d.ancestors.all λ a =>
      match es.find? a with
      | some d' => d'.ancestors.subset d.ancestors
      | none => true

/-- Checks that `es` is acyclic (`Cedar.Spec.Entities.Acyclic`). -/
public def isAcyclic (es : Spec.Entities) : Bool :=
  es.toList.all λ (e, d) => !d.ancestors.contains e

/-- The closed ancestors of every entity of `es`, computed by `Cedar.Validation.closeAncestors`
from the `ancestors` of the entities, taken as their parents. -/
def closedAncestors (es : Spec.Entities) : Map Spec.EntityUID (Set Spec.EntityUID) :=
  Validation.closeAncestors (es.mapOnValues (·.ancestors))

/-- Replaces the `ancestors` of every entity of `es` by the entities
that are reachable from it through `ParentEdge es`. A parent that is not an entity of `es` is kept as
an ancestor and has no parents of its own. The attributes and tags are unchanged. -/
public def computeTC (es : Spec.Entities) : Spec.Entities :=
  -- bound outside the lambda so that the closure is computed once, not once per entity
  let closed := closedAncestors es
  Map.make (es.toList.map λ kv =>
    (kv.fst, { kv.snd with ancestors := (closed.find? kv.fst).getD ∅ }))

end Cedar.Frontend
