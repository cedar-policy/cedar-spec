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

/-!
# Concrete syntax tree of the Cedar schema format

The Cedar schema format is a list of declarations of entity types, actions and common types,
optionally grouped in namespace blocks:

```
@doc("the photo application")
namespace PhotoApp {
  type Context = { ip: String, "x-id"?: Long };
  entity User in [Group] = { name: String } tags Set<String>;
  entity Group;
  action view, edit in [Action::"all"] appliesTo { principal: User, resource: Photo, context: Context };
}
external entity Photo;
```

The grammar is in `Cedar/Frontend/Parsers/schema.lig`, and its semantic actions build the types of
this file. Lexical items are kept as written: an identifier is its text, and a string literal is the
text between the quotes with its escape sequences, so the translation to the schema fragment
decides which identifiers are reserved and which escape sequences are valid. A keyword that is used
as an identifier is its own text.
-/

@[expose] public section

namespace Cedar.Frontend.SchemaCst

/-- The words that the lexer of the format reads as keywords and not as identifiers. Each of them
can still be used as a path segment, a name, an annotation key or an identifier of a declaration. -/
def keywords : List String :=
  ["namespace", "external", "entity", "in", "type", "Set", "appliesTo", "principal", "action",
   "resource", "context", "attributes", "tags", "Long", "String", "Bool", "enum"]

/-- An annotation `@key` or `@key("value")`. The value is a string literal that is not unescaped. -/
structure Annotation where
  key : String
  value : Option String
  deriving Repr, Inhabited, DecidableEq

/-- A syntax tree `data` preceded by the annotations written before it. -/
structure Annotated (α : Type) where
  data : α
  annotations : List Annotation
  deriving Repr, Inhabited, DecidableEq

/-- A path `Seg1::...::SegN` of identifiers. It has at least one segment. -/
abbrev Path := List String

/-- A name that is an identifier, or a string literal that is not unescaped. -/
inductive Name where
  | ident (s : String)
  | str (s : String)
  deriving Repr, Inhabited, DecidableEq

/-- A name of an action in the `in` clause of an action declaration: a name, or a path followed by
a string literal `Seg1::...::SegN::"id"`. The string literal is not unescaped. -/
inductive QualName where
  | unqualified (name : Name)
  | qualified (path : Path) (id : String)
  deriving Repr, Inhabited, DecidableEq

/-- The kind of an entry of an `appliesTo` clause that lists entity types. -/
inductive PR where
  | principal
  | resource
  deriving Repr, Inhabited, DecidableEq

mutual

/-- A type: a path to a primitive, extension, entity or common type, `Set<T>`, or a record. -/
inductive SType where
  | ident (p : Path)
  | set (t : SType)
  | record (attrs : List (Annotated AttrDecl))
  deriving Repr, Inhabited

/-- An attribute `name: type` of a record, or `name?: type` when it is optional. -/
inductive AttrDecl where
  | mk (name : Name) (required : Bool) (ty : SType)
  deriving Repr, Inhabited

end

/-- An entry of an `appliesTo` clause. -/
inductive AppDecl where
  /-- `principal: Types` or `resource: Types`. `types` is empty for `principal: []`. -/
  | pr (kind : PR) (types : List Path)
  /-- `context: Path`. -/
  | contextPath (p : Path)
  /-- `context: { attrs }`. -/
  | contextRecord (attrs : List (Annotated AttrDecl))
  deriving Repr, Inhabited

/-- An entity declaration. -/
inductive EntityDecl where
  /-- `entity A, B in Types = { attrs } tags T;`, where each part after the names is optional. -/
  | standard (names : List String) (memberOf : List Path) (attrs : List (Annotated AttrDecl))
      (tags : Option SType)
  /-- `entity A, B enum ["x", "y"];`. The choices are string literals that are not unescaped. -/
  | enum (names : List String) (choices : List String)
  /-- `external entity A, B in Types;`. -/
  | external (names : List String) (memberOf : List Path)
  deriving Repr, Inhabited

/-- An action declaration. -/
inductive ActionDecl where
  /-- `action a, b in Parents appliesTo { entries } attributes {};`, where each part after the names
  is optional. `parents` and `appliesTo` are `none` when their clause is absent. -/
  | defined (names : List Name) (parents : Option (List QualName)) (appliesTo : Option (List AppDecl))
  /-- `external action a, b in Parents;`. -/
  | external (names : List Name) (parents : Option (List QualName))
  deriving Repr, Inhabited

/-- A declaration of an entity type, an action or a common type `type T = Type;`. -/
inductive Declaration where
  | entity (d : EntityDecl)
  | action (d : ActionDecl)
  | type (name : String) (ty : SType)
  deriving Repr, Inhabited

/-- A namespace block `namespace Path { decls }` when `name` is `some`. When `name` is `none`, the
namespace is a single declaration written outside of any block. -/
structure Namespace where
  name : Option Path
  decls : List (Annotated Declaration)
  deriving Repr, Inhabited

/-- A schema in the Cedar format. -/
structure Schema where
  namespaces : List (Annotated Namespace)
  deriving Repr, Inhabited

end Cedar.Frontend.SchemaCst
