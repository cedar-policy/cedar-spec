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

public import Cedar.Frontend.SchemaError
public import Cedar.Frontend.SchemaFragment
public import Cedar.Validation.Linker

/-!
# Resolution of a schema fragment

This file turns a schema fragment (`Cedar.Frontend.SchemaFragment.Fragment`) into a partial schema
(`Cedar.Validation.PartialSchema`). It follows `ValidatorSchema::from_schema_fragments` of the Rust
implementation of Cedar, for a single fragment. A fragment refers to types by `RawName`, a name as
written. Resolution gives each reference the name of a declaration, inlines the common types, and
computes the ancestors of every entity type and action.

**Definitions.** A *definition* is the fully qualified name of an entity type, of a common type or of
an action that the fragment declares. The fully qualified name of a declaration in the namespace
`N1::...::Nk` with the identifier `x` is `N1::...::Nk::x`, and the namespace of the declarations
outside of a namespace block is empty. The definitions are those of the fragment, and in addition:
- the entity type `Action` of each namespace that has an action, which is the type of the action
  entities of the namespace (it is not an entity type of the resulting schema);
- the common types `__cedar::Bool`, `__cedar::Long`, `__cedar::String`, `__cedar::ipaddr`,
  `__cedar::decimal`, `__cedar::datetime` and `__cedar::duration`, which stand for the primitive
  types and the extension types;
- an alias in the empty namespace for each of these seven names (the common type `Long` is
  `__cedar::Long`), unless the fragment declares an entity type or a common type with that name in the
  empty namespace. In that case the declaration is the meaning of the name, and the builtin type is
  written `__cedar::Long`.

**Resolution of a reference.** A reference has a *kind*: an entity type (the parents of an entity type,
the principal and resource types of an action, and the types written `Entity`), a common type (the
context of an action written as a path), or either (all other type names). The *candidates* of the
reference `r` in the namespace `N` are `N::r` followed by `r`, if `r` has no namespace and `N` is not
empty, and `r` alone otherwise. The reference is resolved to the first candidate that is a definition
of the kind of the reference. If a name is both an entity type and a common type, a reference of
either kind resolves to it, and a type that is written as that name is the common type. A reference to
an action in the `in` clause of an action is resolved the same way, with the candidates built from
the entity type of the reference, or from `Action` if the reference gives no entity type, and over the
actions that the fragment declares. A reference that resolves to no name is an error.

**Checks.** The resolution reports a `schema` error when:
- an entity type is named `Action`, in any namespace;
- an unqualified entity type or common type has the same identifier as a qualified one that has no
  segment `__cedar` (RFC 70), or an unqualified action has the same identifier as a qualified one;
- an entity type, common type or action is defined twice;
- a reference resolves to no name, or an entity type has a parent, or an action has a principal or
  resource type, that is not a declared entity type (`Action` is not);
- the common types have a cycle of references;
- the shape of an entity type or the context of an action is not a record, or a record is open;
- the actions have a cycle of parents.

An entity type may be its own ancestor: the parents of entity types are allowed to form a cycle.

**Termination.** The common types are inlined in rounds. In each round, each common type whose
references are all inlined is inlined. The number of rounds is bounded by the number of common
types, because each round inlines at least one type unless there is a cycle.

The checks that `from_schema_fragments` makes at its end for undeclared entity types in attributes,
tags, contexts and common types cannot fail here, since every reference of such a type has been
resolved to a definition.
-/

@[expose] public section

namespace Cedar.Frontend.SchemaResolve

open Cedar.Data
open Cedar.Spec (Name EntityUID Attr)
open Cedar.Validation
open Cedar.Frontend.SchemaText (SchemaError Result)

/-- Returns the `schema` error with the message `msg`. -/
def fail (msg : String) : Result α := .error (.schema msg)

----- Names -----

/-- The segment of a name that only the builtin types have. -/
def cedarSegment : String := "__cedar"

/-- Returns the fully qualified name of the declaration with identifier `id` in the namespace `ns`,
where `none` is the empty namespace. -/
def qualify (ns : Option Name) (id : String) : Name :=
  match ns with
  | none => ⟨id, []⟩
  | some n => ⟨id, n.path ++ [n.id]⟩

/-- Tells whether `n` has no namespace. -/
def Name.isUnqualified (n : Name) : Bool := n.path.isEmpty

/-- Tells whether a segment of `n` is `__cedar`. -/
def Name.isReserved (n : Name) : Bool := n.id == cedarSegment || n.path.contains cedarSegment

/-- Returns the first element of `xs` that occurs more than once in `xs`. -/
def firstDuplicate? [BEq α] (xs : List α) : Option α :=
  xs.find? fun x => (xs.filter (· == x)).length > 1

----- Definitions -----

/-- The names that the fragment defines, fully qualified. -/
structure Defs where
  entities : List Name
  commons : List Name
  actions : List EntityUID

/-- A common type with its fully qualified name and the namespace in which it is written. -/
structure CommonDef where
  name : Name
  ns : Option Name
  ty : SchemaFragment.SType

/-- An entity type with its fully qualified name and the namespace in which it is written. -/
structure EntityDef where
  name : Name
  ns : Option Name
  ty : SchemaFragment.EntityType

/-- An action with its identifier, its fully qualified entity type and the namespace in which it is
written. -/
structure ActionDef where
  uid : EntityUID
  ns : Option Name
  ty : SchemaFragment.ActionType

/-- The primitive types and the extension types, which `__cedar` defines. -/
def builtinTypes : List (String × SchemaFragment.SType) :=
  [("Bool", .type .boolean), ("Long", .type .long), ("String", .type .string),
   ("ipaddr", .type (.extension "ipaddr")), ("decimal", .type (.extension "decimal")),
   ("datetime", .type (.extension "datetime")), ("duration", .type (.extension "duration"))]

/-- The common types `__cedar::Bool`, `__cedar::Long`, ... -/
def builtinCommons : List CommonDef :=
  builtinTypes.map fun (id, ty) =>
    ⟨qualify (some ⟨cedarSegment, []⟩) id, some ⟨cedarSegment, []⟩, ty⟩

/-- The common types of `ns` of the fragment, with their fully qualified names. -/
def commonDefs (ns : Option Name) (nd : SchemaFragment.NamespaceDefinition) : List CommonDef :=
  nd.commonTypes.map fun (id, c) => ⟨qualify ns id, ns, c.ty⟩

/-- The entity types of `ns` of the fragment, with their fully qualified names. -/
def entityDefs (ns : Option Name) (nd : SchemaFragment.NamespaceDefinition) : List EntityDef :=
  nd.entityTypes.map fun (id, e) => ⟨qualify ns id, ns, e⟩

/-- The actions of `ns` of the fragment, with their fully qualified entity types. -/
def actionDefs (ns : Option Name) (nd : SchemaFragment.NamespaceDefinition) : List ActionDef :=
  nd.actions.map fun (id, a) => ⟨⟨qualify ns "Action", id⟩, ns, a⟩

/-- Checks that no entity type is named `Action`. -/
def checkActionEntityType (frag : SchemaFragment.Fragment) : Result Unit :=
  if frag.any fun (_, nd) => nd.entityTypes.any (·.1 == "Action") then
    fail "the entity type `Action` is declared, but it is the type of the actions"
  else .ok ()

/-- Checks that a declaration does not shadow a declaration of the empty namespace (RFC 70).
`names` are the names of the entity types and the common types, and `actions` the actions. Reports
the first unqualified name of `names` that has the same identifier as a qualified name of `names`
without a segment `__cedar`, and otherwise the first unqualified action that has the same identifier
as a qualified action. -/
def checkShadowing (names : List Name) (actions : List EntityUID) : Result Unit :=
  let qualified := names.filter fun n => !Name.isUnqualified n && !Name.isReserved n
  let qualifiedActs := actions.filter fun a => !Name.isUnqualified a.ty
  match (names.filter Name.isUnqualified).find? fun u => qualified.any (·.id == u.id) with
  | some u => fail s!"the type `{u}` shadows a type of a namespace with the same name"
  | none =>
    match (actions.filter fun a => Name.isUnqualified a.ty).find?
        fun u => qualifiedActs.any (·.eid == u.eid) with
    | some u => fail s!"the action `{u}` shadows an action of a namespace with the same name"
    | none => .ok ()

/-- The aliases in the empty namespace of the builtin types that no declaration of the empty
namespace replaces. -/
def aliases (entities commons : List Name) : List CommonDef :=
  (builtinTypes.map (·.1)).filterMap fun id =>
    let n : Name := ⟨id, []⟩
    if entities.contains n || commons.contains n then none
    else some ⟨n, none, .type (.entityOrCommon ⟨id, [cedarSegment]⟩)⟩

----- Resolution of references -----

/-- The kinds of reference. -/
inductive RefKind where
  | common
  | entity
  | commonOrEntity

/-- The names that the unqualified or qualified `raw` may refer to in the namespace `ns`, in order
of priority. -/
def candidates (ns : Option Name) (raw : Name) : List Name :=
  match ns with
  | some _ => if raw.path.isEmpty then [qualify ns raw.id, raw] else [raw]
  | none => [raw]

/-- Tells whether `p` is a definition of the kind `kind`: a common type for `.common`, an entity type
for `.entity`, and either for `.commonOrEntity`. -/
def Defs.defines (d : Defs) (kind : RefKind) (p : Name) : Bool :=
  match kind with
  | .common => d.commons.contains p
  | .entity => d.entities.contains p
  | .commonOrEntity => d.commons.contains p || d.entities.contains p

/-- Resolves the reference `raw` of kind `kind` in the namespace `ns` to a definition, or returns
`none` if there is no such definition. -/
def resolveName (d : Defs) (ns : Option Name) (kind : RefKind) (raw : Name) : Option Name :=
  (candidates ns raw).find? (d.defines kind)

/-- Resolves the reference `a` of an `in` clause in the namespace `ns` to an action, or returns
`none` if the fragment does not declare it. -/
def resolveAction (d : Defs) (ns : Option Name) (a : SchemaFragment.ActionEntityUID) :
    Option EntityUID :=
  ((candidates ns (a.ty.getD ⟨"Action", []⟩)).map fun ty => (⟨ty, a.id⟩ : EntityUID)).find?
    d.actions.contains

----- Conversion of types -----

/-- Why the conversion of a type stops. `wait` means that the type refers to a common type that is
not inlined yet. -/
inductive Stop where
  | wait
  | fail (msg : String)

/-- The result of the conversion of a type. -/
abbrev Conv := Except Stop

/-- The definitions, the namespace of the type that is converted, and the common types that are
inlined so far. -/
structure Env where
  defs : Defs
  ns : Option Name
  done : List (Name × CedarType)

/-- Returns the extension type that the name `s` of the JSON format denotes, if there is one. -/
def extType? : String → Option ExtType
  | "ipaddr" => some .ipAddr
  | "decimal" => some .decimal
  | "datetime" => some .datetime
  | "duration" => some .duration
  | _ => none

/-- Returns the inlined type of the common type `n`, or waits for it. -/
def lookupDone (env : Env) (n : Name) : Conv CedarType :=
  match env.done.find? (·.1 == n) with
  | some (_, t) => .ok t
  | none => .error .wait

mutual

/-- Converts a type of the fragment to a `CedarType`, resolving every name and inlining the common
types. -/
def convType (env : Env) : SchemaFragment.SType → Conv CedarType
  | .commonTypeRef raw =>
    match resolveName env.defs env.ns .common raw with
    | some n => lookupDone env n
    | none => .error (.fail s!"the common type `{raw}` is not declared")
  | .type tv => convVariant env tv

/-- Converts a variant of a type. -/
def convVariant (env : Env) : SchemaFragment.TypeVariant → Conv CedarType
  | .string => .ok .string
  | .long => .ok .int
  | .boolean => .ok (.bool .anyBool)
  | .set e => do .ok (.set (← convType env e))
  | .record ⟨attrs, additional⟩ =>
    if additional then .error (.fail "a record type with additional attributes is not supported")
    else do .ok (.record (Map.make (← convAttrs env attrs)))
  | .entity raw =>
    match resolveName env.defs env.ns .entity raw with
    | some n => .ok (.entity n)
    | none => .error (.fail s!"the entity type `{raw}` is not declared")
  | .extension name =>
    match extType? name with
    | some x => .ok (.ext x)
    | none => .error (.fail s!"`{name}` is not an extension type")
  | .entityOrCommon raw =>
    match resolveName env.defs env.ns .commonOrEntity raw with
    | some n => if env.defs.commons.contains n then lookupDone env n else .ok (.entity n)
    | none => .error (.fail s!"the type `{raw}` is not declared")

/-- Converts the attributes of a record type. -/
def convAttrs (env : Env) :
    List (String × SchemaFragment.TypeOfAttribute SchemaFragment.SType) →
      Conv (List (Attr × Qualified CedarType))
  | [] => .ok []
  | (k, ⟨ty, required, _⟩) :: rest => do
    let t ← convType env ty
    let rest ← convAttrs env rest
    .ok ((k, if required then .required t else .optional t) :: rest)

end

/-- Turns the result of a conversion into a result of resolution. A conversion that waits cannot
happen after all common types are inlined. -/
def Conv.toResult : Conv α → Result α
  | .ok a => .ok a
  | .error .wait => fail "a common type is used before it is inlined"
  | .error (.fail msg) => fail msg

/-- Converts the common types in rounds, as described in the documentation of this file. `done` are
the common types inlined so far. -/
def inlineCommons (d : Defs) : Nat → List CommonDef → List (Name × CedarType) →
    Result (List (Name × CedarType))
  | _, [], done => .ok done
  | 0, c :: _, _ => fail s!"the common type `{c.name}` has a cyclic definition"
  | fuel + 1, pending, done => do
    let tried ← pending.mapM fun c =>
      match convType ⟨d, c.ns, done⟩ c.ty with
      | .ok t => (.ok (c, some t) : Result _)
      | .error .wait => .ok (c, none)
      | .error (.fail msg) => fail msg
    let ready := tried.filterMap fun (c, t) => t.map (c.name, ·)
    let waiting := tried.filterMap fun (c, t) => if t.isSome then none else some c
    if ready.isEmpty then
      match waiting with
      | c :: _ => fail s!"the common type `{c.name}` has a cyclic definition"
      | [] => .ok done
    else inlineCommons d fuel waiting (done ++ ready)

----- Entity types and actions -----

/-- Resolves the parents of an entity type, which must be entity types. -/
def resolveParents (d : Defs) (ns : Option Name) (ps : List Name) : Result (List Name) :=
  ps.mapM fun p =>
    match resolveName d ns .entity p with
    | some n => .ok n
    | none => fail s!"the entity type `{p}` is not declared"

/-- Converts an entity type to a partial entry without ancestors, and its resolved parents. -/
def convEntity (d : Defs) (done : List (Name × CedarType)) (e : EntityDef) :
    Result (PartialEntitySchemaEntry × List Name) :=
  match e.ty.kind with
  | .enum choices =>
    if e.ty.external then .ok (.external Set.empty, [])
    else .ok (.defined (.enum (Set.make choices)), [])
  | .standard parents shape tags => do
    let ps ← resolveParents d e.ns parents
    if e.ty.external then .ok (.external Set.empty, ps)
    else
      match (← (convType ⟨d, e.ns, done⟩ shape.ty).toResult) with
      | .record attrs =>
        let tags ← tags.mapM fun t => (convType ⟨d, e.ns, done⟩ t).toResult
        .ok (.defined (.standard ⟨Set.empty, attrs, tags⟩), ps)
      | _ => fail s!"the shape of the entity type `{e.name}` is not a record"

/-- Converts an action to a partial entry without ancestors, and its resolved parents. -/
def convAction (d : Defs) (done : List (Name × CedarType)) (a : ActionDef) :
    Result (PartialActionSchemaEntry × List EntityUID) := do
  let parents ← (a.ty.memberOf.getD []).mapM fun p =>
    match resolveAction d a.ns p with
    | some u => .ok u
    | none => fail s!"the parent `{p.id}` of the action `{a.uid}` is not declared"
  if a.ty.external then .ok (.external Set.empty, parents)
  else
    let spec := a.ty.appliesTo.getD ⟨[], [], .empty⟩
    let principals ← resolveParents d a.ns spec.principalTypes
    let resources ← resolveParents d a.ns spec.resourceTypes
    match (← (convType ⟨d, a.ns, done⟩ spec.context.ty).toResult) with
    | .record context =>
      .ok (.defined ⟨Set.make principals, Set.make resources, Set.empty, context⟩, parents)
    | _ => fail s!"the context of the action `{a.uid}` is not a record"

/-- The common types that `frag` declares, with their fully qualified names. -/
def userCommonDefs (frag : SchemaFragment.Fragment) : List CommonDef :=
  frag.flatMap fun (ns, nd) => commonDefs ns nd

/-- The entity types that `frag` declares, with their fully qualified names. -/
def userEntityDefs (frag : SchemaFragment.Fragment) : List EntityDef :=
  frag.flatMap fun (ns, nd) => entityDefs ns nd

/-- The actions that `frag` declares, with their fully qualified entity types. -/
def userActionDefs (frag : SchemaFragment.Fragment) : List ActionDef :=
  frag.flatMap fun (ns, nd) => actionDefs ns nd

/-- The fully qualified names of the common types and the entity types that `frag` declares. These
are the names that the check of RFC 70 compares. -/
def declaredTypeNames (frag : SchemaFragment.Fragment) : List Name :=
  ((userCommonDefs frag).map (·.name)) ++ ((userEntityDefs frag).map (·.name))

/-- The fully qualified actions that `frag` declares. -/
def declaredActions (frag : SchemaFragment.Fragment) : List EntityUID :=
  (userActionDefs frag).map (·.uid)

/-- The common types that `frag` defines: the ones that it declares, the common types of `__cedar`
and the aliases of the builtin types. -/
def allCommonDefs (frag : SchemaFragment.Fragment) : List CommonDef :=
  userCommonDefs frag ++ builtinCommons ++
    aliases ((userEntityDefs frag).map (·.name)) ((userCommonDefs frag).map (·.name))

/-- The definitions of `frag`, as described in the documentation of this file. -/
def fragmentDefs (frag : SchemaFragment.Fragment) : Defs :=
  ⟨((userEntityDefs frag).map (·.name)) ++ ((declaredActions frag).map (·.ty)).eraseDups,
    (allCommonDefs frag).map (·.name), declaredActions frag⟩

/-- Resolves a fragment to a partial schema, as described in the documentation of this file. -/
def resolve (frag : SchemaFragment.Fragment) : Result PartialSchema := do
  checkActionEntityType frag
  let userEntities := userEntityDefs frag
  let acts := userActionDefs frag
  checkShadowing (declaredTypeNames frag) (declaredActions frag)
  let commons := allCommonDefs frag
  let declared := userEntities.map (·.name)
  let d := fragmentDefs frag
  if let some n := firstDuplicate? (userEntities.map (·.name)) then
    fail s!"the entity type `{n}` is declared twice"
  if let some n := firstDuplicate? (commons.map (·.name)) then
    fail s!"the common type `{n}` is declared twice"
  if let some u := firstDuplicate? (acts.map (·.uid)) then
    fail s!"the action `{u}` is declared twice"
  let done ← inlineCommons d commons.length commons []
  let ents ← userEntities.mapM fun e => do
    let (entry, ps) ← convEntity d done e
    if let some p := ps.find? (!declared.contains ·) then
      fail s!"the entity type `{p}` is not declared"
    .ok (e.name, entry, ps)
  let ancestors := closeAncestors (Map.make (ents.map fun (n, _, ps) => (n, Set.make ps)))
  let ets := ents.map fun (n, entry, _) =>
    (n, entry.withAncestors ((ancestors.find? n).getD Set.empty))
  let actEntries ← acts.mapM fun a => do
    let (entry, ps) ← convAction d done a
    if let .defined e := entry then
      if let some p := (e.appliesToPrincipal.toList ++ e.appliesToResource.toList).find?
          (!declared.contains ·) then
        fail s!"the entity type `{p}` of the action `{a.uid}` is not declared"
    .ok (a.uid, entry, ps)
  let actAncestors := closeAncestors (Map.make (actEntries.map fun (u, _, ps) => (u, Set.make ps)))
  for (u, _, _) in actEntries do
    if ((actAncestors.find? u).getD Set.empty).contains u then
      fail s!"the action `{u}` is its own ancestor"
  let acts' := actEntries.map fun (u, entry, _) =>
    (u, entry.withAncestors ((actAncestors.find? u).getD Set.empty))
  .ok ⟨Map.make ets, Map.make acts'⟩

end Cedar.Frontend.SchemaResolve
