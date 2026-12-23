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
public import Cedar.Frontend.EntityCst
public import Cedar.Frontend.Json.Value
public import Cedar.Frontend.Parsers.EntitiesParser
public import Cedar.Frontend.StringParsing

/-!
# Entities from text

This file reads the text entity format (Cedar RFC 104) into `Cedar.Spec.Entities`, for the case where
no Cedar schema is available. The text is read by the verified parser `EntitiesParser.parseStr`
(grammar in `Cedar/Frontend/Parsers/entities.lig`, concrete syntax tree in
`Cedar.Frontend.EntityCst`), and the tree is translated by `parseEntities`.

A document is a sequence of entity declarations, each optionally annotated, and of namespace blocks
that contain declarations:

```
namespace PhotoApp {
  instance User::"alice" in [UserGroup::"admins"] = { name: "Alice", age: 30 } tags { role: "admin" };
  instance UserGroup::"admins";
}
```

**Lexical structure.** The white space is exactly space, tab, line feed, carriage return and form
feed. Any other character outside of a string literal and a comment, including a non-ASCII white
space, is an error. A comment starts with `//` and ends before the next line feed or carriage return.
The keywords are `namespace`, `instance`, `in`, `tags`, `true` and `false`. They can still be used as
a segment of a path, as the key of a record, as an annotation key and as a function name. A string
literal is read with the escapes of Cedar strings (`Cedar.Frontend.Cst.unescape?`), and the text of
the literal that is not an escape sequence is kept. An integer literal is read as a signed 64-bit
integer; a literal that does not fit is an error.

**Entity types.** A declaration `instance T::"id"` in a block `namespace N` declares the entity type
`N::T` when `T` is a single identifier, and the entity type `T` otherwise. The entity type of a
declaration outside of a block is the path as written. A path is a valid entity type when it is a
`Cedar.Frontend.Json.parseName?` name: no segment is `true`, `false`, `in`, `has`, `like`, `is`, `if`,
`then`, `else` or `__cedar`.

A reference `T::"id"` that is a parent or a value resolves a single-identifier `T` in the block
`namespace N` to `N::T` when `N::T` is declared in the document, otherwise to `T` when `T` is declared
in the document, otherwise to `N::T`. A reference with a longer path is not changed. The declared
types are those of all the declarations of the document, wherever they are.

**Values.** A call `f(args)` of an extension function is evaluated when the entities are read, with
`Cedar.Spec.call` as in the JSON format (`Cedar.Frontend.Json.callExtFn`): a function that is unknown
or called with arguments of the wrong number or type is an error. Annotations are checked (an
annotation key can be given only once for one declaration or block, and the string of an annotation
must be a valid string literal) and then dropped.

**Entities.** The `ancestors` of an entity are exactly its `parents`, and the transitive closure is
computed by `Cedar.Api.Entities.fromEntities?`, as for the JSON format. Two declarations of the same
entity are accepted when their attributes, parents and tags are equal, and are an error otherwise.
An action entity (the basename of its type is `Action`, in any namespace) must have only action
parents; a parent of another type is an error (`actionParent`). Actions form their own hierarchy, as in
the JSON format.

Not modeled:
- Parsing against a Cedar schema.
- The error messages and locations of Rust.
- The unknown values of partial evaluation (the function `unknown`): it is read as any other function
  that is not an extension function, and is an error.
-/

namespace Cedar.Frontend.EntityText

open Cedar.Data
open Cedar.Spec
open Cedar.Frontend.EntityCst

/-- The reasons for which a text is not read as entities. -/
public inductive TextError where
  /-- The text has no tokenization or no parse tree. -/
  | syntax
  /-- A string literal has an invalid escape sequence. -/
  | escape
  /-- An integer literal does not fit in 64 bits. -/
  | integer
  /-- An annotation key is given twice for one declaration or block. -/
  | annotation
  /-- An entity type is not a valid name. -/
  | name (s : String)
  /-- A record has two fields with the same key. -/
  | duplicateKey (key : String)
  /-- An extension function call failed (unknown function, invalid arguments). -/
  | extension (msg : String)
  /-- Two declarations of the same entity differ. -/
  | duplicateEntity (uid : EntityUID)
  /-- The parents of the entities have a cycle. -/
  | cycle
  /-- An action entity has a parent that is not an action. -/
  | actionParent (uid parent : EntityUID)

/-- A stable name for the kind of error, used by tests and differential testing. -/
public def TextError.category : TextError → String
  | .syntax => "syntax"
  | .escape => "escape"
  | .integer => "integer"
  | .annotation => "annotation"
  | .name _ => "name"
  | .duplicateKey _ => "duplicateKey"
  | .extension _ => "extension"
  | .duplicateEntity _ => "duplicate"
  | .cycle => "cycle"
  | .actionParent _ _ => "actionParent"

public abbrev Result (α) := Except TextError α

----- Entity types and references -----

/-- The name made of the segments of `path`, if every segment is a valid identifier. -/
def mkType? (path : List String) : Option Name :=
  Json.parseName? (String.intercalate "::" path)

/-- The entity type of a declaration of type `path` in the namespace `ns`. -/
def declType? (ns path : List String) : Option Name :=
  match path with
  | [single] => mkType? (ns ++ [single])
  | _ => mkType? path

/-- The entity type of a reference of type `path` in the namespace `ns`, when `declared` are the
entity types declared in the document. -/
def refType? (declared : List Name) (ns path : List String) : Option Name :=
  match path with
  | [single] => do
    let qualified ← mkType? (ns ++ [single])
    let bare ← mkType? [single]
    if declared.contains qualified then some qualified
    else if declared.contains bare then some bare
    else some qualified
  | _ => mkType? path

/-- The entity type declared by `d` in the namespace `ns`, or `none` if it is not a valid name. -/
def declaredType? (ns : List String) (d : Decl) : Option Name :=
  declType? ns d.ref.path

/-- The entity types of the declarations of `doc` that are valid names. -/
def declaredTypes (doc : Document) : List Name :=
  doc.items.flatMap fun
    | .block _ ns ds => ds.filterMap (declaredType? ns)
    | .bare d => (declaredType? [] d).toList

----- Values -----

/-- Reads `r` as a result, with the error `name s` if `r` is `none`. -/
def liftName (r : Option α) (s : String) : Result α :=
  match r with
  | some a => .ok a
  | none => .error (.name s)

/-- Reads the escape sequences of the string literal contents `s`, or fails with `escape`. -/
def unescape (s : String) : Result String :=
  match Cst.unescape? s with
  | some s => .ok s
  | none => .error .escape

/-- The entity uid of the reference `r` in the namespace `ns`, when `declared` are the entity types declared in the document. -/
def refToUid (declared : List Name) (ns : List String) (r : EntityRef) : Result EntityUID := do
  let ty ← liftName (refType? declared ns r.path) (String.intercalate "::" r.path)
  .ok { ty := ty, eid := ← unescape r.id }

/-- The string of a record key: the identifier as written, or the unescaped string literal. -/
def keyString : Key → Result String
  | .ident s => .ok s
  | .str s => unescape s

/-- Returns the first element of `ks` that occurs more than once in `ks`. -/
def firstDuplicate? (ks : List String) : Option String :=
  ks.find? fun k => (ks.filter (· == k)).length > 1

/-- The record or the map of attributes with the given fields. Two fields with the same key are an
error. -/
def toMap (entries : List (String × Spec.Value)) : Result (Map String Spec.Value) :=
  match firstDuplicate? (entries.map (·.1)) with
  | some k => .error (.duplicateKey k)
  | none => .ok (Map.make entries)

/-- Evaluates the call of the extension function `fn` on `args`, or fails with `extension`. -/
def evalCall (fn : String) (args : List Spec.Value) : Result Spec.Value :=
  match Json.callExtFn fn args with
  | .ok v => .ok v
  | .error (.name s) => .error (.name s)
  | .error e => .error (.extension e.message)

mutual

/-- Evaluates the value `v` that is in the namespace `ns`, when `declared` are the entity types
declared in the document. -/
def evalValue (declared : List Name) (ns : List String) : EntityCst.Value → Result Spec.Value
  | .int neg n =>
    match Int64.ofInt? (if neg then -(n : Int) else (n : Int)) with
    | some i => .ok (.prim (.int i))
    | none => .error .integer
  | .str s => do .ok (.prim (.string (← unescape s)))
  | .bool b => .ok (.prim (.bool b))
  | .ref r => do .ok (.prim (.entityUID (← refToUid declared ns r)))
  | .set vs => do .ok (.set (Set.make (← evalValues declared ns vs)))
  | .record fs => do .ok (.record (← toMap (← evalFields declared ns fs)))
  | .call fn args => do evalCall fn (← evalValues declared ns args)

/-- Evaluates a list of values, as `evalValue`. -/
def evalValues (declared : List Name) (ns : List String) : List EntityCst.Value → Result (List Spec.Value)
  | [] => .ok []
  | v :: vs => do .ok ((← evalValue declared ns v) :: (← evalValues declared ns vs))

/-- Evaluates the values of the fields, and unescapes their keys. -/
def evalFields (declared : List Name) (ns : List String) :
    List Field → Result (List (String × Spec.Value))
  | [] => .ok []
  | .mk k v :: fs => do
    let key ← keyString k
    let value ← evalValue declared ns v
    .ok ((key, value) :: (← evalFields declared ns fs))

end

/-- Evaluates the attributes or tags of a declaration into a map. -/
def evalMap (declared : List Name) (ns : List String) (fs : List Field) :
    Result (Map String Spec.Value) := do
  toMap (← evalFields declared ns fs)

----- Declarations -----

/-- Checks the annotations: the strings are valid, and no key is repeated. -/
def checkAnnotations (as : List Annotation) : Result Unit := do
  as.forM fun a => match a.value with
    | some v => do let _ ← unescape v; .ok ()
    | none => .ok ()
  match firstDuplicate? (as.map (·.key)) with
  | some _ => .error .annotation
  | none => .ok ()

/-- Translates a declaration that is in the namespace `ns` into an entity. -/
def evalDecl (declared : List Name) (ns : List String) (d : Decl) :
    Result (EntityUID × EntityData) := do
  checkAnnotations d.annotations
  let ty ← liftName (declType? ns d.ref.path) (String.intercalate "::" d.ref.path)
  let uid : EntityUID := { ty := ty, eid := ← unescape d.ref.id }
  let parents ← d.parents.mapM (refToUid declared ns)
  if uid.ty.id == "Action" then
    if let some p := parents.find? (·.ty.id != "Action") then
      throw (.actionParent uid p)
  let attrs ← evalMap declared ns d.attrs
  let tags ← evalMap declared ns d.tags
  .ok (uid, { attrs := attrs, ancestors := Set.make parents, tags := tags })

/-- Translates a top-level item. -/
def evalToplevel (declared : List Name) : Toplevel → Result (List (EntityUID × EntityData))
  | .block as ns ds => do
    checkAnnotations as
    ds.mapM (evalDecl declared ns)
  | .bare d => do .ok [← evalDecl declared [] d]

/-- Translates a document into the list of its entities, in order. -/
public def toEntries (doc : Document) : Result (List (EntityUID × EntityData)) := do
  let declared := declaredTypes doc
  let groups ← doc.items.mapM (evalToplevel declared)
  .ok groups.flatten

/-- Builds the entity store of a list of entities. Two entries with the same uid are accepted when
their data are equal, and are an error (`duplicateEntity`) otherwise. -/
public def entriesToEntities (entries : List (EntityUID × EntityData)) : Result Entities :=
  match entries.find? (fun (u, d) =>
      match entries.find? (·.1 == u) with
      | some (_, d₀) => d != d₀
      | none => false) with
  | some (u, _) => .error (.duplicateEntity u)
  | none => .ok (Map.make entries)

/-- Parses the text of entities. With a text of `n` bytes, the parser may take `2 ^ k` steps, where
`k` is `log2 (n + 1) + 7`, and at least `20`. -/
public def parseDocument? (src : String) : Option Document :=
  _root_.EntitiesParser.parseStr src (max 20 (Nat.log2 (src.utf8ByteSize + 1) + 7))

/-- Reads the text of entities into an entity store whose `ancestors` are exactly the `parents`
of the declarations. -/
public def parseEntities (src : String) : Result Entities := do
  match parseDocument? src with
  | some doc => entriesToEntities (← toEntries doc)
  | none => .error .syntax

end Cedar.Frontend.EntityText
