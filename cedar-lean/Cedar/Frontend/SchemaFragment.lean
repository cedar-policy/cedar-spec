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

/-!
# Schema fragments

This file defines the schema fragment, the form into which a schema in the Cedar format is
translated before the names are resolved. It models `json_schema::Fragment<RawName>` of the Rust
implementation of Cedar, which is also what the JSON schema format is read into. A fragment lists
namespaces. A namespace has common types, entity types and actions, each with the annotations that
were written on it. A name in a fragment is a `RawName`, a name as written: it is not yet known
whether it refers to an entity type, a common type or a primitive or extension type, and in which
namespace.

Every list keeps the order of the declarations in the text, so that a reader of the JSON format and a
reader of the Cedar format can produce the same fragment for the same schema.

Not modeled:
- The source locations of the Rust fragment.
- The attributes of an action: the Cedar format cannot write them.

The Cedar format produces only the variants `entityOrCommon`, `set` and `record` of a type, and
`commonTypeRef` for the context of an action. The other variants are written explicitly in the JSON
format.
-/

@[expose] public section

namespace Cedar.Frontend.SchemaFragment

open Cedar.Spec

/-- A name as written in the schema. Unlike an entity type, it may have a segment `__cedar`. -/
abbrev RawName := Name

/-- The annotations of an item: the key of each annotation and its value, if it has one. A key
occurs at most once. -/
abbrev Annotations := List (String × Option String)

/-- The type of an attribute of a record. -/
structure TypeOfAttribute (α : Type) where
  ty : α
  required : Bool
  annotations : Annotations
  deriving Repr, Inhabited, BEq

/-- The attributes of a record, with the key of each. `additionalAttributes` tells whether a value
of the record type may have attributes that are not listed. The Cedar format writes only closed
records. -/
structure RecordType (α : Type) where
  attributes : List (String × TypeOfAttribute α)
  additionalAttributes : Bool
  deriving Repr, Inhabited, BEq

mutual

/-- A type of the schema. -/
inductive SType where
  /-- A type given by a variant. -/
  | type (ty : TypeVariant)
  /-- A reference to a common type, written `context: Name` in an `appliesTo` clause. -/
  | commonTypeRef (name : RawName)
  deriving Repr, Inhabited, BEq

/-- The variants of a type. -/
inductive TypeVariant where
  | string
  | long
  | boolean
  | set (element : SType)
  | record (r : RecordType SType)
  | entity (name : RawName)
  | extension (name : String)
  /-- A name that is either an entity type or a common type; resolution decides which. -/
  | entityOrCommon (name : RawName)
  deriving Repr, Inhabited, BEq

end

/-- The shape of an entity type, or the context of an action. Its type is a record or a reference
to a common type that is a record. -/
structure AttributesOrContext where
  ty : SType
  deriving Repr, Inhabited, BEq

/-- The record type without attributes. -/
def AttributesOrContext.empty : AttributesOrContext :=
  ⟨.type (.record ⟨[], false⟩)⟩

/-- The two kinds of entity types. -/
inductive EntityTypeKind where
  /-- An entity type with the entity types that it is a member of, the type of its attributes and
  the type of its tags, if it has tags. -/
  | standard (memberOfTypes : List RawName) (shape : AttributesOrContext) (tags : Option SType)
  /-- An entity type whose entities are exactly the given identifiers. -/
  | enum (choices : List String)
  deriving Repr, Inhabited, BEq

/-- An entity type. `external` tells that the declaration is written `external`. -/
structure EntityType where
  kind : EntityTypeKind
  external : Bool
  annotations : Annotations
  deriving Repr, Inhabited, BEq

/-- An action as written in the `in` clause of an action: the entity type of the parent, or `none`
for the entity type `Action`, and its identifier. -/
structure ActionEntityUID where
  ty : Option RawName
  id : String
  deriving Repr, Inhabited, BEq

/-- The principal types, the resource types and the context of an action. -/
structure ApplySpec where
  resourceTypes : List RawName
  principalTypes : List RawName
  context : AttributesOrContext
  deriving Repr, Inhabited, BEq

/-- An action. `appliesTo` is `none` for an `external` action, and `memberOf` is `none` when the
declaration has no `in` clause. -/
structure ActionType where
  appliesTo : Option ApplySpec
  memberOf : Option (List ActionEntityUID)
  external : Bool
  annotations : Annotations
  deriving Repr, Inhabited, BEq

/-- A common type with its annotations. -/
structure CommonType where
  ty : SType
  annotations : Annotations
  deriving Repr, Inhabited, BEq

/-- The declarations of a namespace, each with its name as written in the declaration. -/
structure NamespaceDefinition where
  commonTypes : List (String × CommonType)
  entityTypes : List (String × EntityType)
  actions : List (String × ActionType)
  annotations : Annotations
  deriving Repr, Inhabited, BEq

/-- A list of namespaces. The name of the namespace is `none` for the declarations that are written
outside of a namespace block. -/
abbrev Fragment := List (Option RawName × NamespaceDefinition)

end Cedar.Frontend.SchemaFragment
