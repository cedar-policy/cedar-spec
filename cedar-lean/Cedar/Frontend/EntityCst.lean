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
# Concrete syntax tree of the Cedar text entity format

The text entity format (Cedar RFC 104) is a list of entity declarations, optionally grouped in
namespace blocks:

```
@doc("the owner")
namespace PhotoApp {
  instance User::"alice" in [UserGroup::"admins"] = { name: "Alice", age: 30 } tags { role: "admin" };
}
instance Other::"x";
```

The grammar is in `Cedar/Frontend/Parsers/entities.lig`, and its semantic actions build the types
of this file. Lexical items are kept as written: a string literal is the text between the quotes
with its escape sequences, and an integer literal is its sign and magnitude, so the translation in
`Cedar.Frontend.EntityText` decides which of them are valid.
-/

@[expose] public section

namespace Cedar.Frontend.EntityCst

/-- The words that the lexer of the format reads as keywords and not as identifiers. Each of them
can still be used as a path segment, a key, an annotation key or a function name. -/
def keywords : List String :=
  ["namespace", "instance", "in", "tags", "true", "false"]

/-- An annotation `@key` or `@key("value")`. The value is a string literal that is not unescaped. -/
structure Annotation where
  key : String
  value : Option String
  deriving Repr, Inhabited, DecidableEq

/-- A reference `Seg1::...::SegN::"id"` to an entity. `path` has the segments of the type, in order,
and `id` is a string literal that is not unescaped. -/
structure EntityRef where
  path : List String
  id : String
  deriving Repr, Inhabited, DecidableEq

/-- The key of a field of a record: an identifier, or a string literal that is not unescaped. -/
inductive Key where
  | ident (s : String)
  | str (s : String)
  deriving Repr, Inhabited, DecidableEq

mutual

/-- A value of an attribute or a tag. -/
inductive Value where
  /-- An integer literal, with a minus sign when `negative` is true. -/
  | int (negative : Bool) (magnitude : Nat)
  /-- A string literal that is not unescaped. -/
  | str (s : String)
  | bool (b : Bool)
  | ref (r : EntityRef)
  | set (vs : List Value)
  | record (fs : List Field)
  /-- A call `fn(args)` of an extension function. -/
  | call (fn : String) (args : List Value)
  deriving Repr, Inhabited

/-- A field `key: value` of a record. -/
inductive Field where
  | mk (key : Key) (value : Value)
  deriving Repr, Inhabited

end

/-- An entity declaration `instance Ref [in Parents] [[=] { attrs }] [tags { tags }];`. -/
structure Decl where
  annotations : List Annotation
  ref : EntityRef
  parents : List EntityRef
  attrs : List Field
  tags : List Field
  deriving Repr, Inhabited

/-- A top-level item: a namespace block, or an entity declaration outside of any namespace. -/
inductive Toplevel where
  | block (annotations : List Annotation) (path : List String) (decls : List Decl)
  | bare (decl : Decl)
  deriving Repr, Inhabited

/-- A document of the text entity format. -/
structure Document where
  items : List Toplevel
  deriving Repr, Inhabited

end Cedar.Frontend.EntityCst
