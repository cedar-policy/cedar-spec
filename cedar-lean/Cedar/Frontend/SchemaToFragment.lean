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

public import Cedar.Frontend.SchemaCst
public import Cedar.Frontend.SchemaFragment
public import Cedar.Frontend.SchemaError
public import Cedar.Frontend.StringParsing

/-!
# Translation of the syntax tree of a schema to a schema fragment

This file translates the syntax tree built by the parser of the Cedar schema format
(`Cedar.Frontend.SchemaCst`) into a schema fragment (`Cedar.Frontend.SchemaFragment`). It follows
`to_json_schema.rs` of the Rust implementation of Cedar. It has two parts.

**Checks of the grammar actions.** In the Rust implementation, some semantic actions of the grammar
fail, and a failure rejects the text before any translation. A generated parser has no failing
actions, so `checkSchema` performs these checks on the tree, and `toFragment` runs it first. The
checks are: an identifier that is used as a path segment, as the name of an entity type or of a common
type, or as the name of an attribute or an action is not one of `true false if then else in is like
has`; a string literal has valid escape sequences (`Cedar.Frontend.Cst.unescape?`); and the
annotations of one item have distinct keys. A check that fails is a `grammarAction` error.

**Translation.** The declarations that are not in a namespace block are merged into one namespace,
which is placed last. `entity A, B` and `action a, b` give one definition for each name. The
translation reports a `fragment` error when:
- two namespace blocks have the same name;
- a namespace has two entity types, two actions or two common types with the same name (an entity
  type and a common type may have the same name);
- a namespace name, or the name of an entity type or a common type, has the segment `__cedar`;
- the name of a common type is `Bool`, `Boolean`, `Entity`, `Extension`, `Long`, `Record`, `Set` or
  `String`;
- an `appliesTo` clause has no `principal` entry or no `resource` entry, has an entry that is
  `principal: []` or `resource: []`, or has two entries of the same kind (`principal`, `resource` or
  `context`).

A record that has two attributes with the same name keeps the last of them, as the map of attributes
of the Rust fragment does.
-/

@[expose] public section

namespace Cedar.Frontend.SchemaToFragment

open Cedar.Frontend
open Cedar.Frontend.SchemaCst
open Cedar.Frontend.SchemaText (SchemaError Result)

----- Checks of the grammar actions -----

/-- The identifiers that are keywords of the expression language and cannot be used as an
identifier of the schema format. -/
def reservedIdents : List String :=
  ["true", "false", "if", "then", "else", "in", "is", "like", "has"]

/-- Reads the escape sequences of the string literal contents `s`. -/
def unescape (s : String) : Result String :=
  match Cst.unescape? s with
  | some s => .ok s
  | none => .error (.grammarAction s!"invalid escape sequence in the string \"{s}\"")

/-- Checks that `s` is not a reserved identifier. -/
def checkIdent (s : String) : Result Unit :=
  if reservedIdents.contains s then
    .error (.grammarAction s!"the identifier `{s}` is reserved")
  else .ok ()

/-- Checks that no segment of `p` is a reserved identifier. -/
def checkPath (p : Path) : Result Unit := p.forM checkIdent

/-- Returns the first element of `xs` that occurs more than once in `xs`. -/
def firstDuplicate? [BEq α] (xs : List α) : Option α :=
  xs.find? fun x => (xs.filter (· == x)).length > 1

/-- Checks that the string literals of the annotations are valid and that the keys are distinct. -/
def checkAnnotations (as : List Annotation) : Result Unit := do
  as.forM fun a => match a.value with
    | some v => do let _ ← unescape v; .ok ()
    | none => .ok ()
  match firstDuplicate? (as.map (·.key)) with
  | some k => .error (.grammarAction s!"the annotation `{k}` is given twice")
  | none => .ok ()

/-- Checks the identifier or the string literal of a name. -/
def checkName : Name → Result Unit
  | .ident s => checkIdent s
  | .str s => do let _ ← unescape s; .ok ()

/-- Checks the names of an action in the `in` clause. -/
def checkQualName : QualName → Result Unit
  | .unqualified n => checkName n
  | .qualified p id => do checkPath p; let _ ← unescape id; .ok ()

mutual

/-- Checks the paths, the names and the annotations of a type. -/
def checkType : SType → Result Unit
  | .ident p => checkPath p
  | .set t => checkType t
  | .record attrs => checkAttrs attrs

/-- Checks the attributes of a record. -/
def checkAttrs : List (Annotated AttrDecl) → Result Unit
  | [] => .ok ()
  | a :: as => do checkAttr a; checkAttrs as

/-- Checks an attribute of a record. -/
def checkAttr : Annotated AttrDecl → Result Unit
  | ⟨.mk name _ ty, annotations⟩ => do
    checkAnnotations annotations
    checkName name
    checkType ty

end

/-- Checks the entry of an `appliesTo` clause. -/
def checkAppDecl : AppDecl → Result Unit
  | .pr _ types => types.forM checkPath
  | .contextPath p => checkPath p
  | .contextRecord attrs => checkAttrs attrs

/-- Checks a declaration of an entity type. -/
def checkEntityDecl : EntityDecl → Result Unit
  | .standard names memberOf attrs tags => do
    names.forM checkIdent
    memberOf.forM checkPath
    checkAttrs attrs
    tags.forM checkType
  | .enum names choices => do
    names.forM checkIdent
    choices.forM fun c => do let _ ← unescape c; .ok ()
  | .external names memberOf => do
    names.forM checkIdent
    memberOf.forM checkPath

/-- Checks a declaration of an action. -/
def checkActionDecl : ActionDecl → Result Unit
  | .defined names parents appliesTo => do
    names.forM checkName
    parents.forM (·.forM checkQualName)
    appliesTo.forM (·.forM checkAppDecl)
  | .external names parents => do
    names.forM checkName
    parents.forM (·.forM checkQualName)

/-- Checks a declaration and its annotations. -/
def checkDeclaration (d : Annotated Declaration) : Result Unit := do
  checkAnnotations d.annotations
  match d.data with
  | .entity e => checkEntityDecl e
  | .action a => checkActionDecl a
  | .type name ty => do checkIdent name; checkType ty

/-- Checks a namespace block or a single declaration, and its annotations. -/
def checkNamespace (n : Annotated Namespace) : Result Unit := do
  checkAnnotations n.annotations
  n.data.name.forM checkPath
  n.data.decls.forM checkDeclaration

/-- Runs all the checks of the grammar actions on a syntax tree. -/
def checkSchema (s : Schema) : Result Unit := s.namespaces.forM checkNamespace

----- Translation -----

/-- Reads a name as the string that it denotes. -/
def nameString : Name → Result String
  | .ident s => .ok s
  | .str s => unescape s

/-- The name `Seg1::...::SegN` of a path. -/
def pathToName (p : Path) : SchemaFragment.RawName :=
  { id := p.getLast?.getD "", path := p.dropLast }

/-- Translates annotations, reading the string of each value. -/
def convAnnotations (as : List Annotation) : Result SchemaFragment.Annotations :=
  as.mapM fun a => match a.value with
    | none => .ok (a.key, none)
    | some v => do .ok (a.key, some (← unescape v))

/-- Keeps, for each key of `l`, only the last pair that has the key. -/
def lastWins (l : List (String × α)) : List (String × α) :=
  l.foldr (fun p acc => if acc.any (·.1 == p.1) then acc else p :: acc) []

mutual

/-- Translates a type. -/
def convType : SType → Result SchemaFragment.SType
  | .ident p => .ok (.type (.entityOrCommon (pathToName p)))
  | .set t => do .ok (.type (.set (← convType t)))
  | .record attrs => do .ok (.type (.record ⟨lastWins (← convAttrs attrs), false⟩))

/-- Translates the attributes of a record. -/
def convAttrs :
    List (Annotated AttrDecl) → Result (List (String × SchemaFragment.TypeOfAttribute SchemaFragment.SType))
  | [] => .ok []
  | a :: as => do
    let a ← convAttr a
    .ok (a :: (← convAttrs as))

/-- Translates an attribute of a record. -/
def convAttr :
    Annotated AttrDecl → Result (String × SchemaFragment.TypeOfAttribute SchemaFragment.SType)
  | ⟨.mk name required ty, annotations⟩ => do
    .ok (← nameString name, ⟨← convType ty, required, ← convAnnotations annotations⟩)

end

/-- Translates a list of attributes to the type of the shape of an entity type or of a context. -/
def convRecord (attrs : List (Annotated AttrDecl)) : Result SchemaFragment.AttributesOrContext := do
  .ok ⟨.type (.record ⟨lastWins (← convAttrs attrs), false⟩)⟩

/-- Translates the action of the `in` clause of an action declaration. -/
def convQualName : QualName → Result SchemaFragment.ActionEntityUID
  | .unqualified n => do .ok ⟨none, ← nameString n⟩
  | .qualified p id => do .ok ⟨some (pathToName p), ← unescape id⟩

/-- The entries of the `appliesTo` clause of an action that have been read. -/
structure AppEntries where
  principal : Option (List SchemaFragment.RawName) := none
  resource : Option (List SchemaFragment.RawName) := none
  context : Option SchemaFragment.AttributesOrContext := none

/-- Adds the entry `d` of the `appliesTo` clause of the action `action` to `acc`. -/
def addAppDecl (action : String) (acc : AppEntries) (d : AppDecl) : Result AppEntries :=
  match d with
  | .pr .principal types =>
    if acc.principal.isSome then
      .error (.fragment s!"the action `{action}` has more than one `principal` entry")
    else if types.isEmpty then
      .error (.fragment s!"the action `{action}` has an empty `principal` entry")
    else .ok { acc with principal := some (types.map pathToName) }
  | .pr .resource types =>
    if acc.resource.isSome then
      .error (.fragment s!"the action `{action}` has more than one `resource` entry")
    else if types.isEmpty then
      .error (.fragment s!"the action `{action}` has an empty `resource` entry")
    else .ok { acc with resource := some (types.map pathToName) }
  | .contextPath p =>
    if acc.context.isSome then
      .error (.fragment s!"the action `{action}` has more than one `context` entry")
    else .ok { acc with context := some ⟨.commonTypeRef (pathToName p)⟩ }
  | .contextRecord attrs =>
    if acc.context.isSome then
      .error (.fragment s!"the action `{action}` has more than one `context` entry")
    else do .ok { acc with context := some (← convRecord attrs) }

/-- Translates the entries of the `appliesTo` clause of the action `action`. -/
def convAppDecls (action : String) (ds : List AppDecl) : Result SchemaFragment.ApplySpec := do
  let acc ← ds.foldlM (addAppDecl action) {}
  match acc.principal, acc.resource with
  | some principals, some resources =>
    .ok ⟨resources, principals, acc.context.getD .empty⟩
  | none, _ => .error (.fragment s!"the action `{action}` has no `principal` entry")
  | _, none => .error (.fragment s!"the action `{action}` has no `resource` entry")

/-- Translates an action declaration to one action for each name. -/
def convActionDecl (a : Annotated ActionDecl) :
    Result (List (String × SchemaFragment.ActionType)) := do
  let annotations ← convAnnotations a.annotations
  let (names, parents, appliesTo, external) ← match a.data with
    | .defined names parents none =>
      .ok (names, parents,
        some (⟨[], [], .empty⟩ : SchemaFragment.ApplySpec), false)
    | .defined names parents (some ds) => do
      let first ← nameString (names.headD (.ident ""))
      .ok (names, parents, some (← convAppDecls first ds), false)
    | .external names parents => .ok (names, parents, none, true)
  let memberOf ← parents.mapM (·.mapM convQualName)
  names.mapM fun n => do
    .ok (← nameString n, ⟨appliesTo, memberOf, external, annotations⟩)

/-- Translates an entity declaration to one entity type for each name. -/
def convEntityDecl (e : Annotated EntityDecl) :
    Result (List (String × SchemaFragment.EntityType)) := do
  let annotations ← convAnnotations e.annotations
  let (names, kind, external) ← match e.data with
    | .standard names memberOf attrs tags => do
      .ok (names,
        SchemaFragment.EntityTypeKind.standard (memberOf.map pathToName) (← convRecord attrs)
          (← tags.mapM convType),
        false)
    | .enum names choices => do
      .ok (names, .enum (← choices.mapM unescape), false)
    | .external names memberOf =>
      .ok (names, .standard (memberOf.map pathToName) .empty none, true)
  .ok (names.map fun n => (n, ⟨kind, external, annotations⟩))

/-- The names that cannot be the name of a common type, because the JSON format uses them for the
primitive types. -/
def reservedCommonTypeNames : List String :=
  ["Bool", "Boolean", "Entity", "Extension", "Long", "Record", "Set", "String"]

/-- The segment of a name that no entity type or namespace can have. -/
def cedarNamespace : String := "__cedar"

/-- The names of the entity types that the declarations `ds` declare. -/
def entityNames (ds : List (Annotated Declaration)) : List String :=
  ds.flatMap fun d => match d.data with
    | .entity (.standard names ..) | .entity (.enum names _) | .entity (.external names _) => names
    | _ => []

/-- The names of the actions that the declarations `ds` declare. -/
def actionNames (ds : List (Annotated Declaration)) : Result (List String) := do
  let ns ← ds.mapM fun d => match d.data with
    | .action (.defined names ..) | .action (.external names _) => names.mapM nameString
    | _ => .ok []
  .ok ns.flatten

/-- The names of the common types that the declarations `ds` declare. -/
def commonTypeNames (ds : List (Annotated Declaration)) : List String :=
  ds.flatMap fun d => match d.data with
    | .type name _ => [name]
    | _ => []

/-- Checks the names that the declarations of a namespace declare: no entity type, action or common
type is declared twice, and no entity type or common type is named `__cedar`, and no common type has
a reserved name. -/
def checkDeclaredNames (ds : List (Annotated Declaration)) : Result Unit := do
  let ents := entityNames ds
  let acts ← actionNames ds
  let tys := commonTypeNames ds
  if let some n := firstDuplicate? ents then
    .error (.fragment s!"the entity type `{n}` is declared twice")
  if let some n := firstDuplicate? acts then
    .error (.fragment s!"the action `{n}` is declared twice")
  if let some n := firstDuplicate? tys then
    .error (.fragment s!"the common type `{n}` is declared twice")
  if (ents ++ tys).contains cedarNamespace then
    .error (.fragment s!"the name `{cedarNamespace}` is reserved")
  if let some n := tys.find? reservedCommonTypeNames.contains then
    .error (.fragment s!"`{n}` is not a valid name for a common type")

/-- Translates a namespace block, or the merged declarations outside of blocks. -/
def convNamespace (n : Annotated Namespace) :
    Result (Option SchemaFragment.RawName × SchemaFragment.NamespaceDefinition) := do
  if let some p := n.data.name then
    if p.contains cedarNamespace then
      .error (.fragment s!"the name `{cedarNamespace}` is reserved")
  checkDeclaredNames n.data.decls
  let annotations ← convAnnotations n.annotations
  let entities ← n.data.decls.mapM fun d => match d.data with
    | .entity e => convEntityDecl ⟨e, d.annotations⟩
    | _ => .ok []
  let actions ← n.data.decls.mapM fun d => match d.data with
    | .action a => convActionDecl ⟨a, d.annotations⟩
    | _ => .ok []
  let commonTypes ← n.data.decls.mapM fun d => match d.data with
    | .type name ty => do
      .ok [(name, (⟨← convType ty, ← convAnnotations d.annotations⟩ : SchemaFragment.CommonType))]
    | _ => .ok []
  .ok (n.data.name.map pathToName,
    ⟨commonTypes.flatten, entities.flatten, actions.flatten, annotations⟩)

/-- Translates a syntax tree to a schema fragment, after the checks of the grammar actions. The
declarations that are not in a namespace block are merged into one namespace, the last of the
fragment. -/
def toFragment (s : Schema) : Result SchemaFragment.Fragment := do
  checkSchema s
  let blocks := s.namespaces.filter (·.data.name.isSome)
  let loose := (s.namespaces.filter (·.data.name.isNone)).flatMap (·.data.decls)
  if let some p := firstDuplicate? (blocks.map (·.data.name)) then
    .error (.fragment s!"the namespace `{String.intercalate "::" (p.getD [])}` is declared twice")
  let merged : List (Annotated Namespace) :=
    if loose.isEmpty then [] else [⟨⟨none, loose⟩, []⟩]
  (blocks ++ merged).mapM convNamespace

end Cedar.Frontend.SchemaToFragment
