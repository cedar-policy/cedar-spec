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

import Cedar.Api
import Cedar.Frontend
import Cedar.Spec
import UnitTest.Run

/-!
Unit tests for reading the Cedar schema format: the parser (`Cedar/Frontend/Parsers/schema.lig`),
the translation of its syntax tree to a schema fragment (`Cedar/Frontend/SchemaToFragment.lean`), the
resolution of the fragment (`Cedar/Frontend/SchemaResolve.lean`) and `Cedar.Api.Schema.fromCedarStr?`.

The tests of the first two stages come from three sources:
- `kindCases`: texts with the kind of result that they must have. The cases come from
  `ParserTestCedarSchema.lean` of LeanParserGenerator and from the grammar-level and translation tests
  of the Rust implementation (`cedar_schema/test.rs`);
- `whiteSpaceCases`: the characters that the lexer skips and the ones that it rejects;
- `fragmentCases`: the fragment that some texts are read as.

The tests of the resolution come from four sources:
- `resolveKindCases`: the schemas that the tests of the Rust implementation read with
  `from_cedarschema_str` (`cedar_schema/test.rs`, and `schema.rs` for the Cedar format), with the
  kind of result that `Schema.fromCedarStr?` has. For each text, the Rust implementation accepts
  the text exactly when the kind is `ok`, or `external`: a text with a declaration that is written
  `external` is a partial schema in Rust and not a `Schema`. This was checked by running the command
  line tool of that implementation on every text;
- `matrixCases`: the combinations of the places and the scopes of a type name of the tests of
  `schema/test_579.rs`;
- `entryCases`: the entries of the `Schema` that some texts are read as;
- `partialCases`: the partial schema of a text with `external` declarations, and the file
  `SchemaText-test-data/example.cedarschema`, which is the file `cedar_schema/testfiles/example.cedarschema`
  of the Rust implementation.

The tests of the Rust implementation that are not ported are those that read a JSON schema, check
a warning, a source location or an error message, print a schema in the Cedar format, or build a
fragment as a value.
-/

namespace UnitTest.SchemaText

open Cedar.Spec
open Cedar.Frontend
open Cedar.Frontend.SchemaText
open Cedar.Frontend.SchemaFragment

private def kind : Except SchemaError α → String
  | .ok _ => "ok"
  | .error e => e.category

private def testKind (name src expected : String) : TestCase IO :=
  test s!"{name}: {expected}" ⟨λ _ => checkEq (kind (parseFragment src)) expected⟩

private def kindCases : List (String × String × String) := [
  -- Declarations
  ("entity", "entity User;", "ok"),
  ("entities with parents", "entity User, Group in [Team, Org];", "ok"),
  ("entity with attributes", "entity Photo { owner: User, tags?: Set<String>, size: Long };", "ok"),
  ("entity with = before the record", "entity Photo = { owner: User };", "ok"),
  ("entity with tags", "entity Doc { name: String } tags Set<String>;", "ok"),
  ("enum entity", "entity Color enum [\"red\", \"green\", \"blue\"];", "ok"),
  ("common type", "type Email = String;", "ok"),
  ("record common type", "type Point = { x: Long, y: Long };", "ok"),
  ("action with every entry",
    "action view appliesTo { principal: [User], resource: Photo, context: { ip: String } } attributes {};",
    "ok"),
  ("action with parents", "action view in [Admin::\"root\", readOnly];", "ok"),
  ("action with a qualified parent", "action a in Ns::Sub::\"theAction\";", "ok"),
  ("namespace block",
    "namespace App { entity User; action view appliesTo { principal: [User], resource: [Doc] }; }",
    "ok"),
  ("namespace with a path", "namespace A::B::C { entity User; }", "ok"),
  ("empty namespace", "namespace A {}", "ok"),
  ("empty text", "", "ok"),
  ("qualified path as a parent", "entity User in [App::Groups::Team];", "ok"),
  ("empty parent list", "entity A in [];", "ok"),
  ("entity with an empty record", "entity A = {};", "ok"),
  -- Syntax errors
  ("missing semicolon", "entity User", "syntax"),
  ("path that starts with ::", "entity ::User;", "syntax"),
  ("path that ends with ::", "entity A in [B::];", "syntax"),
  ("action with the entries but no appliesTo",
    "action Read { principal: [User], resource: [Resource], context: {} };", "syntax"),
  ("semicolon after a namespace block", "namespace A { entity B; };", "syntax"),
  ("empty appliesTo", "action a appliesTo {};", "syntax"),
  ("parent that is a path without a string", "action a in A::B;", "syntax"),
  ("empty list of action parents", "action a in [];", "syntax"),
  ("empty enum", "entity Color enum [];", "syntax"),
  ("entity without a name", "entity;", "syntax"),
  ("number outside of an identifier", "entity A { a: 1 };", "syntax"),
  ("block comment", "entity /* c */ A;", "syntax"),
  ("unterminated string", "action \"a;", "syntax"),
  ("unknown character", "entity A$;", "syntax"),
  ("namespace without a block", "namespace A;", "syntax"),
  ("type without a definition", "type T;", "syntax"),
  ("external type", "external type T = Long;", "syntax"),
  ("attributes with a value", "action a attributes { x: Long };", "syntax"),
  -- Trailing commas
  ("trailing comma in parents", "entity B, C; entity A in [B, C,];", "ok"),
  ("trailing comma in external parents", "entity B; external entity A in [B,];", "ok"),
  ("trailing comma in enum", "entity Color enum [\"Red\", \"Green\",];", "ok"),
  ("trailing comma in action parents", "action \"b\", \"c\"; action a in [\"b\", \"c\",];", "ok"),
  ("trailing comma in external action parents", "action b; external action a in [b,];", "ok"),
  ("trailing commas in appliesTo",
    "entity A, B; action a appliesTo { principal: [A, B,], resource: [B,], };", "ok"),
  ("trailing comma in attributes", "entity A { a: Long, b: String, };", "ok"),
  ("lone comma in parents", "entity A in [,];", "syntax"),
  ("doubled comma in parents", "entity B; entity A in [B,,];", "syntax"),
  ("lone comma in enum", "entity Color enum [,];", "syntax"),
  ("doubled comma in enum", "entity Color enum [\"Red\",,];", "syntax"),
  ("lone comma in action parents", "action a in [,];", "syntax"),
  ("trailing comma in entity names", "entity A, B, ;", "syntax"),
  -- External declarations
  ("external entity", "external entity A;", "ok"),
  ("external entity with parents", "external entity A in [B, C];", "ok"),
  ("external action", "external action a;", "ok"),
  ("external action with parents", "external action a in [b, \"c\"];", "ok"),
  ("entity named external", "entity external = {}; entity Foo in [external] = {};", "ok"),
  ("external entity with attributes", "external entity A = {};", "syntax"),
  ("external action with appliesTo", "external action a appliesTo { principal: A, resource: B };",
    "syntax"),
  -- Keywords as identifiers
  ("entity named namespace", "entity namespace = {}; entity Foo in [namespace] = {};", "ok"),
  ("entity named Set", "entity Set;", "ok"),
  ("entity named appliesTo", "entity appliesTo;", "ok"),
  ("entity named principal", "entity principal;", "ok"),
  ("entity named resource", "entity resource;", "ok"),
  ("entity named action", "entity action;", "ok"),
  ("entity named context", "entity context;", "ok"),
  ("entity named attributes", "entity attributes;", "ok"),
  ("entity named tags", "entity tags;", "ok"),
  ("entity named Bool", "entity Bool;", "ok"),
  ("entity named Long", "entity Long;", "ok"),
  ("entity named String", "entity String;", "ok"),
  ("entity named enum", "entity enum;", "ok"),
  ("entity named type", "entity type;", "ok"),
  ("entity named entity", "entity entity;", "ok"),
  ("keyword as an attribute name", "entity A { namespace: Long, tags: String, entity?: Bool };", "ok"),
  ("keyword as an action name", "action entity, type, appliesTo;", "ok"),
  ("keyword as a path segment", "entity A in [principal::action::resource];", "ok"),
  -- Reserved identifiers
  ("entity named in", "entity in = {};", "grammarAction"),
  ("parent named in", "entity Foo in [in] = {};", "grammarAction"),
  ("entity named if", "entity if = {};", "grammarAction"),
  ("entity named like", "entity like = {};", "grammarAction"),
  ("entity named true", "entity true = {};", "grammarAction"),
  ("entity named false", "entity false = {};", "grammarAction"),
  ("entity named has", "entity has = {};", "grammarAction"),
  ("entity named is", "entity is;", "grammarAction"),
  ("entity named then", "entity then;", "grammarAction"),
  ("entity named else", "entity else;", "grammarAction"),
  ("second entity name is reserved", "entity A, if;", "grammarAction"),
  ("common type named if", "type if = Long;", "grammarAction"),
  ("reserved segment of a namespace", "namespace A::true {}", "grammarAction"),
  ("reserved segment in a type", "entity A { a: Set<B::in::C> };", "grammarAction"),
  ("reserved attribute name", "entity A { in: Long };", "grammarAction"),
  ("reserved action name", "action then;", "grammarAction"),
  ("reserved name in action parents", "action a in [if];", "grammarAction"),
  ("reserved segment in a qualified parent", "action a in [if::\"b\"];", "grammarAction"),
  ("reserved word in a string is not reserved", "action \"if\" in [\"in\"];", "ok"),
  ("reserved word in an annotation key", "@if @in(\"x\") entity A;", "ok"),
  ("reserved word in the context path", "action a appliesTo { principal: A, resource: B, context: if };",
    "grammarAction"),
  ("__cedar as an identifier is not a keyword", "type T = __cedar::Long;", "ok"),
  -- String escapes
  ("invalid escape in an action name", "action \"a\\q\";", "grammarAction"),
  ("invalid escape in a parent", "action a in [Action::\"\\6\"];", "grammarAction"),
  ("invalid escape in an attribute name", "entity A { \"a\\q\": Long };", "grammarAction"),
  ("invalid escape in an enum", "entity A enum [\"\\q\"];", "grammarAction"),
  ("invalid escape in an annotation", "@doc(\"\\q\") entity A;", "grammarAction"),
  ("valid escapes", "action \"a\\n\\x41\\u{e9}\\\"\\\\\\0\";", "ok"),
  ("unicode escape that is too large", "action \"\\u{110000}\";", "grammarAction"),
  ("unterminated unicode escape", "action \"\\u{41\";", "grammarAction"),
  -- Annotations
  ("annotation without a value", "@doc entity A;", "ok"),
  ("annotation with a value", "@doc(\"x\") entity A;", "ok"),
  ("annotations with distinct keys", "@doc(\"x\") @other entity A;", "ok"),
  ("annotation on a namespace", "@doc(\"x\") namespace A { @a entity B; }", "ok"),
  ("annotation on an attribute", "entity A { @doc(\"x\") a: Long, @flag b?: String };", "ok"),
  ("annotation on a context attribute",
    "action a appliesTo { principal: A, resource: B, context: { @doc c: Long } };", "ok"),
  ("keywords as annotation keys",
    "@principal @action @resource @context @true @false @in @has @like @is @if @then @else @__cedar entity A;",
    "ok"),
  ("duplicate annotation", "@doc(\"x\") @doc entity A;", "grammarAction"),
  ("duplicate annotation with different values", "@doc(\"x\") @doc(\"y\") action a;", "grammarAction"),
  ("duplicate annotation on a namespace", "@a @a namespace N {}", "grammarAction"),
  ("duplicate annotation on an attribute", "entity A { @a @a x: Long };", "grammarAction"),
  ("same annotation on different items", "@a entity A; @a entity B;", "ok"),
  ("annotation without an item", "@doc", "syntax"),
  ("annotation with an empty parenthesis", "@doc() entity A;", "syntax"),
  ("annotation value that is not a string", "@doc(x) entity A;", "syntax"),
  -- Comments
  ("comment before a declaration", "// c\nentity A;", "ok"),
  ("comment after a declaration", "entity A; // c", "ok"),
  ("empty comment at the end", "entity A; //", "ok"),
  ("comment ended by a carriage return", "entity A; // c\rentity B;", "ok"),
  ("comment inside a declaration", "entity // c\n A;", "ok"),
  ("comment markers in a string", "action \"//\";", "ok"),
  -- Namespaces and merging
  ("declarations inside and outside of blocks", "entity A; namespace N { entity B; } entity C;", "ok"),
  ("the same name in two namespaces", "namespace A { entity E; } namespace B { entity E; }", "ok"),
  ("the same name inside and outside of a block", "entity E; namespace A { entity E; }", "ok"),
  ("two namespaces with the same name", "namespace A {} namespace A {}", "fragment"),
  ("two namespaces with the same name and declarations",
    "namespace A { entity E; } namespace A { entity F; }", "fragment"),
  ("namespaces with a common prefix", "namespace A {} namespace A::B {}", "ok"),
  ("namespace __cedar", "namespace __cedar {}", "fragment"),
  ("namespace with a __cedar segment", "namespace __cedar::Foo {}", "fragment"),
  ("namespace with a __cedar segment at the end", "namespace Foo::__cedar {}", "fragment"),
  -- Duplicate declarations
  ("duplicate entity", "entity A; entity A;", "fragment"),
  ("duplicate entity in one declaration", "entity A, A;", "fragment"),
  ("duplicate entity across namespaces of the empty name", "entity A; entity B; entity A;", "fragment"),
  ("duplicate entity in a namespace", "namespace N { entity A; entity A; }", "fragment"),
  ("duplicate entity, one external", "entity A; external entity A;", "fragment"),
  ("duplicate action", "action A; action A;", "fragment"),
  ("duplicate action in one declaration", "action a, a;", "fragment"),
  ("duplicate action with different spellings", "action a; action \"a\";", "fragment"),
  ("duplicate action with an appliesTo",
    "entity P, R; action A; action A appliesTo { principal: P, resource: R };", "fragment"),
  ("duplicate common type", "type T = Long; type T = String;", "fragment"),
  ("entity and common type with the same name", "entity A; type A = Long;", "ok"),
  ("entity and action with the same name", "entity A; action A;", "ok"),
  -- Reserved names of declarations
  ("entity named __cedar", "entity __cedar;", "fragment"),
  ("second entity named __cedar", "entity A, __cedar;", "fragment"),
  ("common type named __cedar", "type __cedar = Long;", "fragment"),
  ("action named __cedar", "action __cedar;", "ok"),
  ("attribute named __cedar", "entity A { __cedar: Long };", "ok"),
  ("parent with a __cedar segment", "entity A in [__cedar::B];", "ok"),
  ("common type named Bool", "type Bool = Long;", "fragment"),
  ("common type named Boolean", "type Boolean = Long;", "fragment"),
  ("common type named Entity", "type Entity = Long;", "fragment"),
  ("common type named Extension", "type Extension = Long;", "fragment"),
  ("common type named Long", "type Long = Long;", "fragment"),
  ("common type named Record", "type Record = Long;", "fragment"),
  ("common type named Set", "type Set = Long;", "fragment"),
  ("common type named String", "type String = Long;", "fragment"),
  ("common type named Entity in a namespace", "namespace NS { type Entity = Long; }", "fragment"),
  ("common type named Extension in a namespace", "namespace NS { type Extension = Long; }", "fragment"),
  ("entity type named Entity", "entity Entity;", "ok"),
  ("entity type named Record", "entity Record;", "ok"),
  ("entity type named Bool", "entity Bool;", "ok"),
  ("common type named Decimal", "type Decimal = Long;", "ok"),
  ("common type named like a reserved name", "type Boolean2 = Long; type record = Long;", "ok"),
  -- appliesTo clauses
  ("action without appliesTo", "action \"Foo\";", "ok"),
  ("action with only a context",
    "action \"Foo\" appliesTo { context: {} };", "fragment"),
  ("action with only a principal",
    "entity a; action \"Foo\" appliesTo { principal: a, context: {} };", "fragment"),
  ("action with only a resource",
    "entity a; action \"Foo\" appliesTo { resource: a, context: {} };", "fragment"),
  ("action with a single principal and resource",
    "entity a; action \"Foo\" appliesTo { principal: a, resource: a };", "ok"),
  ("action with principals and resources",
    "entity a, b; action Foo appliesTo { principal: [a, b], resource: [a, b] };", "ok"),
  ("action with the entries flipped",
    "entity a, b; action Foo appliesTo { resource: [a, b], principal: [a] };", "ok"),
  ("action with a context record",
    "entity a; action Foo appliesTo { principal: a, resource: a, context: { x: Long } };", "ok"),
  ("action with a context type", "type C = {}; entity a; action Foo appliesTo { principal: a, resource: a, context: C };", "ok"),
  ("empty principal", "entity a; entity b; action Foo appliesTo { principal: [], resource: [a, b] };",
    "fragment"),
  ("empty resource", "entity a; entity b; action Foo appliesTo { principal: [a, b], resource: [] };",
    "fragment"),
  ("duplicate principal",
    "entity a, b, c, d; action \"Foo\" appliesTo { principal: [a, b], principal : [c] };",
    "fragment"),
  ("duplicate resource",
    "entity a, b, c, d; action \"Foo\" appliesTo { resource: [a, b], resource: [c] };",
    "fragment"),
  ("duplicate context",
    "action Foo appliesTo { principal: a, resource: b, context: {}, context: {} };", "fragment"),
  ("duplicate context, a record and a path",
    "action Foo appliesTo { principal: a, resource: b, context: {}, context: C };", "fragment"),
  ("duplicate principal and no resource",
    "action Foo appliesTo { principal: a, principal: b };", "fragment"),
  ("appliesTo with a trailing comma",
    "action Foo appliesTo { principal: a, resource: b, };", "ok"),
  ("appliesTo with two commas", "action Foo appliesTo { principal: a,, resource: b };", "syntax"),
  ("appliesTo entry with an unknown key", "action Foo appliesTo { actor: a, resource: b };", "syntax"),
  ("appliesTo of several actions",
    "action Foo, Bar appliesTo { principal: a, resource: b };", "ok"),
  ("appliesTo of several actions, with an incomplete clause",
    "action Foo, Bar appliesTo { principal: a };", "fragment"),
  -- Grammar action errors are reported before translation errors
  ("reserved identifier and duplicate declaration", "entity A; entity A; entity if;", "grammarAction"),
  ("invalid escape and duplicate namespace", "namespace A {} namespace A { action \"\\q\"; }",
    "grammarAction"),
  ("duplicate annotation and incomplete appliesTo",
    "action a appliesTo { principal: A }; @x @x entity B;", "grammarAction"),
  -- Types
  ("set of records", "type T = Set<{ a: Set<Long> }>;", "ok"),
  ("nested records", "type T = { a: { b: { c: Bool } } };", "ok"),
  ("extension type name", "type T = ipaddr;", "ok"),
  ("qualified type name", "type T = A::B::C;", "ok"),
  ("primitive type names", "type T = { a: Long, b: String, c: Bool };", "ok"),
  ("attribute with a string name", "entity A { \"a b\": Long, \"in\"?: Long };", "ok"),
  ("empty set", "type T = Set<>;", "syntax"),
  ("record that is not closed", "type T = { a: Long;", "syntax"),
  ("set with two arguments", "type T = Set<Long, Long>;", "syntax"),
  ("attribute without a type", "entity A { a };", "syntax"),
  ("duplicate attribute", "entity A { a: Long, a: String };", "ok"),
  ("tags with a record", "entity A tags { a: Long };", "ok"),
  ("tags without a type", "entity A tags;", "syntax"),
  ("entity with an enum and attributes", "entity A enum [\"a\"] = {};", "syntax")
]

/-- Texts that contain one character that may be white space, with the kind of result that the text
must have. The Rust implementation skips every Unicode white space (`\s*`), and Cedar skips only
the ASCII white space. -/
private def whiteSpaceCases : List (String × String × String) :=
  let sep (name : String) (c : Char) (expected : String) :=
    (name, "entity" ++ String.singleton c ++ "A;", expected)
  [ sep "space" ' ' "ok",
    sep "tab" '\t' "ok",
    sep "line feed" '\n' "ok",
    sep "carriage return" '\r' "ok",
    sep "vertical tab U+000B" '\u000b' "ok",
    sep "form feed U+000C" '\u000c' "ok",
    sep "no white space" '\u0000' "syntax",
    sep "next line U+0085" '\u0085' "syntax",
    sep "no-break space U+00A0" '\u00a0' "syntax",
    sep "ogham space mark U+1680" '\u1680' "syntax",
    sep "em space U+2003" '\u2003' "syntax",
    sep "line separator U+2028" '\u2028' "syntax",
    sep "ideographic space U+3000" '\u3000' "syntax",
    sep "zero width space U+200B" '\u200b' "syntax",
    sep "byte order mark U+FEFF" '\ufeff' "syntax",
    ("white space around tokens", " \t\r\n\u000b\u000c entity \u000b A \u000c; \n", "ok"),
    ("unicode white space at the start", "\u00a0entity A;", "syntax"),
    ("unicode white space at the end", "entity A;\u2003", "syntax"),
    ("unicode white space in a string", "action \"a\u00a0b\u2003\";", "ok"),
    ("unicode white space in a comment", "entity A; // \u00a0\u2003\nentity B;", "ok"),
    ("unicode letter in an identifier", "entity é;", "syntax") ]

----- Fragments -----

private def fragment (src : String) : Option Fragment :=
  match parseFragment src with
  | .ok f => some f
  | .error _ => none

private def testFragment (name src : String) (expected : Fragment) : TestCase IO :=
  test name ⟨λ _ => checkBEq (fragment src) (some expected)⟩

private def raw (path : List String) (id : String) : RawName := { id := id, path := path }
private def ref (id : String) : SType := .type (.entityOrCommon (raw [] id))

private def entity (kind : EntityTypeKind) (external : Bool := false)
    (annotations : Annotations := []) : SchemaFragment.EntityType :=
  { kind := kind, external := external, annotations := annotations }

private def plain (memberOf : List RawName := []) : EntityTypeKind :=
  .standard memberOf .empty none

private def ns (commonTypes : List (String × CommonType) := [])
    (entityTypes : List (String × SchemaFragment.EntityType) := []) (actions : List (String × ActionType) := [])
    (annotations : Annotations := []) : NamespaceDefinition :=
  { commonTypes := commonTypes, entityTypes := entityTypes, actions := actions,
    annotations := annotations }

private def action (appliesTo : Option ApplySpec := some ⟨[], [], .empty⟩)
    (memberOf : Option (List ActionEntityUID) := none) (external : Bool := false)
    (annotations : Annotations := []) : ActionType :=
  { appliesTo := appliesTo, memberOf := memberOf, external := external, annotations := annotations }

private def attr (ty : SType) (required : Bool := true) (annotations : Annotations := []) :
    TypeOfAttribute SType :=
  { ty := ty, required := required, annotations := annotations }

private def record (attrs : List (String × TypeOfAttribute SType)) : SType :=
  .type (.record ⟨attrs, false⟩)

private def fragmentCases : List (TestCase IO) := [
  testFragment "an entity" "entity User;"
    [(none, ns [] [("User", entity (plain))])],
  testFragment "entities are split, with the parents of each"
    "entity A, B in [C, D::E];"
    [(none, ns [] [("A", entity (plain [raw [] "C", raw ["D"] "E"])),
                   ("B", entity (plain [raw [] "C", raw ["D"] "E"]))])],
  testFragment "an entity with attributes and tags"
    "entity A { x: Long, \"y z\"?: Set<B> } tags String;"
    [(none, ns [] [("A", entity (.standard []
      ⟨record [("x", attr (ref "Long")), ("y z", attr (.type (.set (ref "B"))) false)]⟩
      (some (ref "String"))))])],
  testFragment "an enum entity, with an escape in a choice"
    "entity A, B enum [\"a\", \"b\\x41\"];"
    [(none, ns [] [("A", entity (.enum ["a", "bA"])), ("B", entity (.enum ["a", "bA"]))])],
  testFragment "an external entity"
    "external entity A in [B];"
    [(none, ns [] [("A", entity (plain [raw [] "B"]) true)])],
  testFragment "a common type"
    "type T = { a: Long };"
    [(none, ns [("T", ⟨record [("a", attr (ref "Long"))], []⟩)])],
  testFragment "an action without appliesTo has empty entries"
    "action a;"
    [(none, ns [] [] [("a", action)])],
  testFragment "actions are split, with a string name and a parent of each kind"
    "action a, \"b c\" in [x, \"y\", N::Action::\"z\"] appliesTo { principal: P, resource: [R, S], context: { k: Bool } };"
    [(none, ns [] [] [
      ("a", action (some ⟨[raw [] "R", raw [] "S"], [raw [] "P"],
          ⟨record [("k", attr (ref "Bool"))]⟩⟩)
        (some [⟨none, "x"⟩, ⟨none, "y"⟩, ⟨some (raw ["N"] "Action"), "z"⟩])),
      ("b c", action (some ⟨[raw [] "R", raw [] "S"], [raw [] "P"],
          ⟨record [("k", attr (ref "Bool"))]⟩⟩)
        (some [⟨none, "x"⟩, ⟨none, "y"⟩, ⟨some (raw ["N"] "Action"), "z"⟩]))])],
  testFragment "an action whose context is a path"
    "action a appliesTo { context: C, resource: R, principal: P };"
    [(none, ns [] [] [("a", action (some ⟨[raw [] "R"], [raw [] "P"], ⟨.commonTypeRef (raw [] "C")⟩⟩))])],
  testFragment "an external action has no appliesTo"
    "external action a in [b];"
    [(none, ns [] [] [("a", action none (some [⟨none, "b"⟩]) true)])],
  testFragment "an action without parents and an action with an empty list of parents differ"
    "action a; action b in [\"c\"];"
    [(none, ns [] [] [("a", action), ("b", action (memberOf := some [⟨none, "c"⟩]))])],
  testFragment "namespaces keep their order and the declarations outside of blocks come last"
    "entity A; namespace N { entity B; } entity C; namespace M::O { type T = Long; }"
    [(some (raw [] "N"), ns [] [("B", entity plain)]),
     (some (raw ["M"] "O"), ns [("T", ⟨ref "Long", []⟩)]),
     (none, ns [] [("A", entity plain), ("C", entity plain)])],
  testFragment "a block without declarations" "namespace N {}"
    [(some (raw [] "N"), ns)],
  testFragment "annotations are unescaped and kept on each item"
    "@doc(\"a\\x62\") @flag namespace N { @e(\"1\") entity A { @a(\"2\") x: Long }; @t type T = Long; @c action a; }"
    [(some (raw [] "N"),
      ns [("T", ⟨ref "Long", [("t", none)]⟩)]
         [("A", entity (.standard [] ⟨record [("x", attr (ref "Long") true [("a", some "2")])]⟩ none)
                  false [("e", some "1")])]
         [("a", action (annotations := [("c", none)]))]
         [("doc", some "ab"), ("flag", none)])],
  testFragment "annotations of a declaration outside of a block stay on the declaration"
    "@a entity A; @b entity B;"
    [(none, ns [] [("A", entity plain false [("a", none)]), ("B", entity plain false [("b", none)])])],
  testFragment "an annotation key can be a keyword"
    "@principal @in(\"x\") entity A;"
    [(none, ns [] [("A", entity plain false [("principal", none), ("in", some "x")])])],
  testFragment "an attribute that is repeated keeps the last one"
    "entity A { a: Long, b: Bool, a?: String };"
    [(none, ns [] [("A", entity (.standard []
      ⟨record [("b", attr (ref "Bool")), ("a", attr (ref "String") false)]⟩ none))])],
  testFragment "a name keeps its segments, including __cedar"
    "type T = __cedar::Long; type U = A::B::C;"
    [(none, ns [("T", ⟨.type (.entityOrCommon (raw ["__cedar"] "Long")), []⟩),
                ("U", ⟨.type (.entityOrCommon (raw ["A", "B"] "C")), []⟩)])],
  testFragment "an entity and a common type may have the same name"
    "entity A; type A = Long;"
    [(none, ns [("A", ⟨ref "Long", []⟩)] [("A", entity plain)])],
  testFragment "a comment and white space do not change the fragment"
    "// c\n entity\u000bA\u000c; // d"
    [(none, ns [] [("A", entity plain)])]
]

def testsForKinds : TestSuite IO :=
  suite "Cedar.Frontend.SchemaText.parseFragment: kind of result"
    ((kindCases ++ whiteSpaceCases).map fun (name, src, expected) => testKind name src expected)

def testsForFragments : TestSuite IO :=
  suite "Cedar.Frontend.SchemaText.parseFragment: fragments" fragmentCases

private def manyEntities (n : Nat) : String :=
  String.join ((List.range n).map fun i => s!"entity E{i};\n")

private def nestedSets (n : Nat) : String :=
  "type T = " ++ String.join (List.replicate n "Set<") ++ "Long" ++ "".pushn '>' n ++ ";"

private def nestedRecords (n : Nat) : String :=
  "type T = " ++ String.join (List.replicate n "{ k: ") ++ "Long" ++ "".pushn '}' n ++ ";"

def testsForSize : TestSuite IO :=
  suite "Cedar.Frontend.SchemaText.parseFragment: large texts"
  [
    test "2000 declarations" ⟨λ _ => checkEq (kind (parseFragment (manyEntities 2000))) "ok"⟩,
    test "50000 declarations are parsed" ⟨λ _ =>
      checkEq (parseCst? (manyEntities 50000)).isSome true⟩,
    test "sets nested 1000 levels" ⟨λ _ => checkEq (kind (parseFragment (nestedSets 1000))) "ok"⟩,
    test "records nested 1000 levels" ⟨λ _ =>
      checkEq (kind (parseFragment (nestedRecords 1000))) "ok"⟩
  ]

/-- The wrappers of the declarations in which the name `MyType` is used, indexed by where `MyType` is
declared (see `matrixCases`). `#` marks the place of the declaration that uses `MyType`. -/
private def sceneTemplates : List (String × String) := [
  ("a1", r#"namespace NS1 {
            entity User, Resource;
            entity MyType;
            #
        }"#),
  ("a2", r#"namespace NS1 {
            entity User, Resource;
            type MyType = String;
            #
        }"#),
  ("b1", r#"entity MyType;
        namespace NS1 {
            entity User, Resource;
            #
        }"#),
  ("b2", r#"type MyType = String;
        namespace NS1 {
            entity User, Resource;
            #
        }"#),
  ("c", r#"namespace NS1 {
            entity User, Resource;
            #
        }"#),
  ("d1", r#"namespace NS2 {
            entity MyType;
        }
        namespace NS1 {
            entity User, Resource;
            #
        }"#),
  ("d2", r#"namespace NS2 {
            type MyType = String;
        }
        namespace NS1 {
            entity User, Resource;
            #
        }"#),
]

/-- The declarations that use the name `MyType`, or `ActionGroup`, in one of six places. -/
private def positions : List (String × String) := [
  ("A1", r#"action Read appliesTo { principal: [User], resource: [Resource], context: { foo: MyType }};"#),
  ("A2", r#"action Read appliesTo { principal: [User], resource: [Resource], context: { foo: NS1::MyType }};"#),
  ("A3", r#"action Read appliesTo { principal: [User], resource: [Resource], context: { foo: NS2::MyType }};"#),
  ("B1", r#"entity E { foo: MyType };"#),
  ("B2", r#"entity E { foo: NS1::MyType };"#),
  ("B3", r#"entity E { foo: NS2::MyType };"#),
  ("C1", r#"type E = { foo: MyType };"#),
  ("C2", r#"type E = { foo: NS1::MyType };"#),
  ("C3", r#"type E = { foo: NS2::MyType };"#),
  ("D1", r#"entity E in [MyType];"#),
  ("D2", r#"entity E in [NS1::MyType];"#),
  ("D3", r#"entity E in [NS2::MyType];"#),
  ("E1", r#"action Read appliesTo { principal: [MyType], resource: [Resource] };"#),
  ("E2", r#"action Read appliesTo { principal: [NS1::MyType], resource: [Resource] };"#),
  ("E3", r#"action Read appliesTo { principal: [NS2::MyType], resource: [Resource] };"#),
  ("F1a", r#"namespace NS1 {
        action ActionGroup;
        action Read in [ActionGroup];
    }"#),
  ("F1b", r#"action ActionGroup;
    namespace NS1 {
        action Read in [ActionGroup];
    }"#),
  ("F1c", r#"namespace NS1 {
        action Read in [ActionGroup];
    }"#),
  ("F2a", r#"namespace NS1 {
        action ActionGroup;
        action Read in [NS1::Action::"ActionGroup"];
    }"#),
  ("F2b", r#"action ActionGroup;
    namespace NS1 {
        action Read in [NS1::Action::"ActionGroup"];
    }"#),
  ("F2c", r#"namespace NS1 {
        action Read in [NS1::Action::"ActionGroup"];
    }"#),
  ("F3a", r#"namespace NS1 {
        action ActionGroup;
        action Read in [NS2::Action::"ActionGroup"];
    }"#),
  ("F3b", r#"action ActionGroup;
    namespace NS1 {
        action Read in [NS2::Action::"ActionGroup"];
    }"#),
  ("F3c", r#"namespace NS1 {
        action Read in [NS2::Action::"ActionGroup"];
    }"#),
  ("F3d", r#"namespace NS2 {
        action ActionGroup;
    }
    namespace NS1 {
        action Read in [NS2::Action::"ActionGroup"];
    }"#),
]

/-- Tells for each pair of a scene template and a position whether the schema is accepted. -/
private def matrixCases : List (String × String × String × Bool) := [
  ("A1a1", "a1", "A1", true),
  ("A1a2", "a2", "A1", true),
  ("A1b1", "b1", "A1", true),
  ("A1b2", "b2", "A1", true),
  ("A1c", "c", "A1", false),
  ("A2a1", "a1", "A2", true),
  ("A2a2", "a2", "A2", true),
  ("A2b1", "b1", "A2", false),
  ("A2b2", "b2", "A2", false),
  ("A2c", "c", "A2", false),
  ("A3a1", "a1", "A3", false),
  ("A3a2", "a2", "A3", false),
  ("A3b1", "b1", "A3", false),
  ("A3b2", "b2", "A3", false),
  ("A3c", "c", "A3", false),
  ("A3d1", "d1", "A3", true),
  ("A3d2", "d2", "A3", true),
  ("B1a1", "a1", "B1", true),
  ("B1a2", "a2", "B1", true),
  ("B1b1", "b1", "B1", true),
  ("B1b2", "b2", "B1", true),
  ("B1c", "c", "B1", false),
  ("B2a1", "a1", "B2", true),
  ("B2a2", "a2", "B2", true),
  ("B2b1", "b1", "B2", false),
  ("B2b2", "b2", "B2", false),
  ("B2c", "c", "B2", false),
  ("B3a1", "a1", "B3", false),
  ("B3a2", "a2", "B3", false),
  ("B3b1", "b1", "B3", false),
  ("B3b2", "b2", "B3", false),
  ("B3c", "c", "B3", false),
  ("B3d1", "d1", "B3", true),
  ("B3d2", "d2", "B3", true),
  ("C1a1", "a1", "C1", true),
  ("C1a2", "a2", "C1", true),
  ("C1b1", "b1", "C1", true),
  ("C1b2", "b2", "C1", true),
  ("C1c", "c", "C1", false),
  ("C2a1", "a1", "C2", true),
  ("C2a2", "a2", "C2", true),
  ("C2b1", "b1", "C2", false),
  ("C2b2", "b2", "C2", false),
  ("C2c", "c", "C2", false),
  ("C3a1", "a1", "C3", false),
  ("C3a2", "a2", "C3", false),
  ("C3b1", "b1", "C3", false),
  ("C3b2", "b2", "C3", false),
  ("C3c", "c", "C3", false),
  ("C3d1", "d1", "C3", true),
  ("C3d2", "d2", "C3", true),
  ("D1a1", "a1", "D1", true),
  ("D1a2", "a2", "D1", false),
  ("D1b1", "b1", "D1", true),
  ("D1b2", "b2", "D1", false),
  ("D1c", "c", "D1", false),
  ("D2a1", "a1", "D2", true),
  ("D2a2", "a2", "D2", false),
  ("D2b1", "b1", "D2", false),
  ("D2b2", "b2", "D2", false),
  ("D2c", "c", "D2", false),
  ("D3a1", "a1", "D3", false),
  ("D3a2", "a2", "D3", false),
  ("D3b1", "b1", "D3", false),
  ("D3b2", "b2", "D3", false),
  ("D3c", "c", "D3", false),
  ("D3d1", "d1", "D3", true),
  ("D3d2", "d2", "D3", false),
  ("E1a1", "a1", "E1", true),
  ("E1a2", "a2", "E1", false),
  ("E1b1", "b1", "E1", true),
  ("E1b2", "b2", "E1", false),
  ("E1c", "c", "E1", false),
  ("E2a1", "a1", "E2", true),
  ("E2a2", "a2", "E2", false),
  ("E2b1", "b1", "E2", false),
  ("E2b2", "b2", "E2", false),
  ("E2c", "c", "E2", false),
  ("E3a1", "a1", "E3", false),
  ("E3a2", "a2", "E3", false),
  ("E3b1", "b1", "E3", false),
  ("E3b2", "b2", "E3", false),
  ("E3c", "c", "E3", false),
  ("E3d1", "d1", "E3", true),
  ("E3d2", "d2", "E3", false),
  ("F1a", "", "F1a", true),
  ("F1b", "", "F1b", true),
  ("F1c", "", "F1c", false),
  ("F2a", "", "F2a", true),
  ("F2b", "", "F2b", false),
  ("F2c", "", "F2c", false),
  ("F3a", "", "F3a", false),
  ("F3b", "", "F3b", false),
  ("F3c", "", "F3c", false),
  ("F3d", "", "F3d", true),
]

----- Resolution -----

private def resolveKind (src : String) : String := kind (Cedar.Api.Schema.fromCedarStr? src)

private def testResolveKind (name src expected : String) : TestCase IO :=
  test s!"{name}: {expected}" ⟨λ _ => checkEq (resolveKind src) expected⟩

/-- The texts of the tests of the Rust implementation that read a schema in the Cedar format, with
the kind of the result of `Schema.fromCedarStr?`. -/
private def resolveKindCases : List (String × String × String) := [
  ("cedar_schema/test.rs no_applies_to", r#"action "Foo";"#,
    "ok"),
  ("cedar_schema/test.rs just_context", r#"action "Foo" appliesTo { context: {} };"#,
    "fragment"),
  ("cedar_schema/test.rs just_principal", r#"entity a;
        action "Foo" appliesTo { principal: a, context: {}  };"#,
    "fragment"),
  ("cedar_schema/test.rs just_resource", r#"entity a;
        action "Foo" appliesTo { resource: a, context: {}  };"#,
    "fragment"),
  ("cedar_schema/test.rs missing_applies_to_help", r#"namespace NS1 {
            entity User, Resource;
            action Read { principal: [User], resource: [Resource], context: { foo: String }};
        }"#,
    "syntax"),
  ("cedar_schema/test.rs namespace_trailing_semicolon_help", r#"namespace NS1 {
            entity User, Resource;
            action Read appliesTo { principal: [User], resource: [Resource], context: { foo: String }};
        };"#,
    "syntax"),
  ("cedar_schema/test.rs resource_only", r#"entity a;
            action "Foo" appliesTo {
                resource : [a]
            };"#,
    "fragment"),
  ("cedar_schema/test.rs resources_only", r#"entity a;
            entity b;
            action "Foo" appliesTo {
                resource : [a, b]
            };"#,
    "fragment"),
  ("cedar_schema/test.rs principal_only", r#"entity a;
            action "Foo" appliesTo {
                principal: [a]
            };"#,
    "fragment"),
  ("cedar_schema/test.rs principals_only", r#"entity a;
            entity b;
            action "Foo" appliesTo {
                principal: [a, b]
            };"#,
    "fragment"),
  ("cedar_schema/test.rs empty_principal", r#"entity a;
            entity b;
            action Foo appliesTo {
                principal: [],
                resource: [a, b]
            };"#,
    "fragment"),
  ("cedar_schema/test.rs empty_resource", r#"entity a;
            entity b;
            action Foo appliesTo {
                principal: [a, b],
                resource: []
            };"#,
    "fragment"),
  ("cedar_schema/test.rs both_targets", r#"entity a;
            entity b;
            entity c;
            entity d;
            action "Foo" appliesTo {
                principal: [a, b],
                resource: [c, d]
            };"#,
    "ok"),
  ("cedar_schema/test.rs both_targets_flipped", r#"entity a;
            entity b;
            entity c;
            entity d;
            action "Foo" appliesTo {
                resource: [c, d],
                principal: [a, b]
            };"#,
    "ok"),
  ("cedar_schema/test.rs duplicate_principal", r#"entity a;
            entity b;
            entity c;
            entity d;
            action "Foo" appliesTo {
                principal: [a, b],
                principal : [c]
            };"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_resource", r#"entity a;
            entity b;
            entity c;
            entity d;
            action "Foo" appliesTo {
                resource: [a, b],
                resource: [c]
            };"#,
    "fragment"),
  ("cedar_schema/test.rs context_is_common_type 1", r#"type empty = {};
        entity E;
        action "Foo" appliesTo {
            context: empty,
            principal: [E],
            resource: [E]
        };"#,
    "ok"),
  ("cedar_schema/test.rs context_is_common_type 2", r#"type flag = { value: __cedar::Bool };
    action "Foo" appliesTo {
        context: flag,
        principal: [E],
        resource: [E]
    };"#,
    "schema"),
  ("cedar_schema/test.rs context_is_common_type 3", r#"namespace Bar { type empty = {}; }
action "Foo" appliesTo {
    context: Bar::empty,
    principal: [E],
    resource: [E]
};"#,
    "schema"),
  ("cedar_schema/test.rs context_is_common_type 4", r#"namespace Bar { type flag = { value: Bool }; }
namespace Baz {action "Foo" appliesTo {
    context: Bar::flag,
    principal: [E],
    resource: [E]
};}"#,
    "schema"),
  ("cedar_schema/test.rs context_is_common_type 5", r#"type authcontext = {
            ip: ipaddr,
            is_authenticated: Bool,
            timestamp: Long
        };
        entity Ticket {
          who: String,
          operation: Long,
          request: authcontext
        };
        action view appliesTo { context: authcontext, principal: [E], resource: [E] };
        action upload appliesTo { context: authcontext, principal: [E], resource: [E]};"#,
    "schema"),
  ("cedar_schema/test.rs print_actions", r#"action "j";"#,
    "ok"),
  ("cedar_schema/test.rs fully_qualified_actions", r#"namespace NS1 {entity PrincipalEntity  = {  };
        entity SystemEntity1  = {  };
        entity SystemEntity2 in [SystemEntity1] = {  };
        action "Group1" ;
        }namespace NS2 {entity SystemEntity1 in [NS1::SystemEntity2] = {  };
        action "Group1" in [NS1::Action::"Group1"];
        action "Action1" in [Action::"Group1"]appliesTo {  principal: [NS1::PrincipalEntity],
          resource: [NS2::SystemEntity1],
          context: {  }
        };
        }"#,
    "ok"),
  ("cedar_schema/test.rs action_eid_invalid_escape", r#"namespace NS1 {entity PrincipalEntity  = {  };
        entity SystemEntity1  = {  };
        entity SystemEntity2 in [SystemEntity1] = {  };
        action "Group1" ;
        }namespace NS2 {entity SystemEntity1 in [NS1::SystemEntity2] = {  };
        action "Group1" in [NS1::Action::"Group1"];
        action "Action1" in [Action::"\6"]appliesTo {  principal: [NS1::PrincipalEntity],
          resource: [NS2::SystemEntity1],
          context: {  }
        };
        }"#,
    "grammarAction"),
  ("cedar_schema/test.rs test_github", r#"namespace GitHub {
            entity User in [UserGroup,Team];
            entity UserGroup in [UserGroup];
            entity Repository {
                readers: UserGroup,
                triagers: UserGroup,
                writers: UserGroup,
                maintainers: UserGroup,
                admins: UserGroup
            };
            entity Issue {
                repo: Repository,
                reporter: User
            };
            entity Org {
                members: UserGroup,
                owners: UserGroup,
                memberOfTypes: UserGroup
            };
        }"#,
    "schema"),
  ("cedar_schema/test.rs test_doc_cloud", r#"namespace DocCloud {
            entity User in [Group] {
                personalGroup: Group,
                blocked: Set<User>
            };
            entity Group in [DocumentShare] {
                owner: User
            };
            entity Document {
                owner: User,
                isPrivate: Bool,
                publicAccess: String,
                viewACL: DocumentShare,
                modifyACL: DocumentShare,
                manageACL: DocumentShare
            };
            entity DocumentShare;
            entity Public in [DocumentShare];
            entity Drive;
        }"#,
    "ok"),
  ("cedar_schema/test.rs simple_action", r#"entity A;
        entity B;
        action Foo appliesTo { principal : A, resource : B  };"#,
    "ok"),
  ("cedar_schema/test.rs tinytodo", r#"namespace TinyTodo {
        entity Application {};
        entity User in [Team, Application] {
            location : String,
            joblevel : Long
        };
        entity Team in [Team, Application];
        entity List in [Application] {
            owner : User,
            name : String,
            readers : Team,
            editors : Team,
            Tasks : Set<{ name : String, id : Long, state : String }>
        };

        action CreateList appliesTo {
            principal : User,
            resource : Application
        };

        action GetList appliesTo {
            principal : User,
            resource : Application
        };

        action UpdateList appliesTo {
            principal : User,
            resource : List
        };

        action DeleteList appliesTo {
            principal : User,
            resource : List
        };

        action GetLists appliesTo {
            principal : User,
            resource : Application
        };

        action CreateTask appliesTo {
            principal : User,
            resource : List
        };

        action UpdateTask appliesTo {
            principal : User,
            resource : List
        };

        action DeleteTask appliesTo {
            principal : User,
            resource : List
        };

        action EditShare appliesTo {
            principal : User,
            resource : List
        };
        }"#,
    "ok"),
  ("cedar_schema/test.rs simple_cross", r#"namespace AWS {
            type Tag = {
                key: String,
                value: String
            };
        }

        namespace Service {
            entity Resource {
                tag: AWS::Tag
            };
        }"#,
    "ok"),
  ("cedar_schema/test.rs use_reserved_namespace 1", r#"namespace __cedar {}"#,
    "fragment"),
  ("cedar_schema/test.rs use_reserved_namespace 2", r#"namespace __cedar::Foo {}"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_namespace", r#"namespace A {}
          namespace A {}"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_actions 1", r#"action A;
          action A appliesTo { context: {}};"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_actions 2", r#"action A;
          action "A";"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_actions 3", r#"namespace Foo {
          action A;
          action "A";
            };"#,
    "syntax"),
  ("cedar_schema/test.rs duplicate_actions 4", r#"namespace X { action A; }
          action A;"#,
    "schema"),
  ("cedar_schema/test.rs duplicate_actions 5", r#"external action A;
          action A;"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_actions 6", r#"external action A;
          external action A;"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_actions 7", r#"external action A, A;"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_actions 8", r#"external action "A";
          action A;"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_actions 9", r#"namespace X { external action A; }
          action A;"#,
    "schema"),
  ("cedar_schema/test.rs duplicate_entity_types 1", r#"entity A;
          entity A {};"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_entity_types 2", r#"entity A,A {};"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_entity_types 3", r#"namespace X { entity A; }
          entity A {};"#,
    "schema"),
  ("cedar_schema/test.rs duplicate_entity_types 4", r#"external entity A;
          entity A {};"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_entity_types 5", r#"external entity A;
          external entity A;"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_entity_types 6", r#"external entity A,A;"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_entity_types 7", r#"namespace X { external entity A; }
          entity A {};"#,
    "schema"),
  ("cedar_schema/test.rs duplicate_common_types 1", r#"type A = Bool;
          type A = Long;"#,
    "fragment"),
  ("cedar_schema/test.rs duplicate_common_types 2", r#"namespace X { type A = Bool; }
          type A = Long;"#,
    "schema"),
  ("cedar_schema/test.rs type_name_resolution_basic", r#"namespace Demo {
            entity Host {
              ip: ipaddr,
              bandwidth: decimal,
            };
            entity String {
              groups: Set<__cedar::String>,
            };
            type ipaddr = {
              repr: String,
              isV4: Bool,
            };
          }"#,
    "ok"),
  ("cedar_schema/test.rs type_name_cross_namespace", r#"namespace A {
                entity B in [X::Y, A::C];
                entity C;
            }
            namespace X {
                entity Y;
            }"#,
    "ok"),
  ("cedar_schema/test.rs type_name_resolution_empty_namespace", r#"type id = {
            group: String,
            name: String,
          };

          type email_address = {
            id: String,
            domain: String,
          };

          namespace Demo {
            entity User {
              name: id,
              email: email_address,
            };
            entity email_address {
              where: String,
            };
            // type id = String; // this would create another shadowing error, common shadowing common
          }"#,
    "schema"),
  ("cedar_schema/test.rs type_name_resolution_cross_namespace 1", r#"namespace A {
                entity B in [A::C] = {
                    foo?: X::Y,
                };
                entity C;
            }
            namespace X {
                type Y = Bool;
                entity Y;
            }"#,
    "ok"),
  ("cedar_schema/test.rs type_name_resolution_cross_namespace 2", r#"namespace A {
                entity B in [A::C] = {
                    foo?: X::Y,
                };
                entity C;
            }
            namespace X {
                type Y = X::Z;
                entity Z;
            }"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_namespace", r#"entity namespace = {};
        entity Foo in [namespace] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_in", r#"entity in = {};
        entity Foo in [in] = {};"#,
    "grammarAction"),
  ("cedar_schema/test.rs entity_named_set", r#"entity Set = {};
        entity Foo in [Set] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_applies_to", r#"entity appliesTo = {};
        entity Foo in [appliesTo] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_principal", r#"entity principal = {};
        entity Foo in [principal ] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_resource", r#"entity resource= {};
        entity Foo in [resource] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_action", r#"entity action= {};
        entity Foo in [action] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_context", r#"entity context= {};
        entity Foo in [context] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_attributes", r#"entity attributes= {};
        entity Foo in [attributes] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_bool", r#"entity Bool= {};
        entity Foo in [Bool] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_long", r#"entity Long= {};
        entity Foo in [Long] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_string", r#"entity String= {};
        entity Foo in [String] = {};"#,
    "ok"),
  ("cedar_schema/test.rs entity_named_if", r#"entity if = {};
        entity Foo in [if] = {};"#,
    "grammarAction"),
  ("cedar_schema/test.rs entity_named_like", r#"entity like = {};
        entity Foo in [like] = {};"#,
    "grammarAction"),
  ("cedar_schema/test.rs entity_named_true", r#"entity true = {};
        entity Foo in [true] = {};"#,
    "grammarAction"),
  ("cedar_schema/test.rs entity_named_false", r#"entity false = {};
        entity Foo in [false] = {};"#,
    "grammarAction"),
  ("cedar_schema/test.rs entity_named_has", r#"entity has = {};
        entity Foo in [has] = {};"#,
    "grammarAction"),
  ("cedar_schema/test.rs multiple_principal_decls 1", r#"entity foo;
        action a appliesTo { principal: A, principal: A };"#,
    "fragment"),
  ("cedar_schema/test.rs multiple_principal_decls 2", r#"entity foo;
        action a appliesTo { principal: A, resource: B, principal: A };"#,
    "fragment"),
  ("cedar_schema/test.rs multiple_resource_decls 1", r#"entity foo;
        action a appliesTo { resource: A, resource: A };"#,
    "fragment"),
  ("cedar_schema/test.rs multiple_resource_decls 2", r#"entity foo;
        action a appliesTo { resource: A, principal: B, resource: A };"#,
    "fragment"),
  ("cedar_schema/test.rs multiple_context_decls 1", r#"entity foo;
        action a appliesTo { context: A, context: A };"#,
    "fragment"),
  ("cedar_schema/test.rs multiple_context_decls 2", r#"entity foo;
        action a appliesTo { principal: C, context: A, context: A };"#,
    "fragment"),
  ("cedar_schema/test.rs multiple_context_decls 3", r#"entity foo;
        action a appliesTo { resource: C, context: A, context: A };"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_namespace 1", r#"namespace __cedar {
                entity foo;
            }"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_namespace 2", r#"namespace __cedar::A {
                entity foo;
            }"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_namespace 3", r#"entity __cedar;"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_empty_namespace 1", r#"type Entity = Long;"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_empty_namespace 2", r#"type Extension = Long;"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_empty_namespace 3", r#"type Set = Long;"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_empty_namespace 4", r#"type Record = Long;"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_nonempty_namespace 1", r#"namespace NS {
               type Entity = Long;
            }"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_nonempty_namespace 2", r#"namespace NS {
               type Extension = Long;
            }"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_nonempty_namespace 3", r#"namespace NS {
               type Set = Long;
            }"#,
    "fragment"),
  ("cedar_schema/test.rs reserved_json_schema_keyword_nonempty_namespace 4", r#"namespace NS {
               type Record = Long;
            }"#,
    "fragment"),
  ("cedar_schema/test.rs enumerated_entity_types 1", r#"entity Fruits enum ["🍍", "🥭", "🥝"];"#,
    "ok"),
  ("cedar_schema/test.rs enumerated_entity_types 2", r#"entity enum enum ["enum"];"#,
    "ok"),
  ("cedar_schema/test.rs basic 1", r#"type a = b;
        type b = Long;
        entity foo {
            a: a,
        };"#,
    "ok"),
  ("cedar_schema/test.rs basic 2", r#"type a = b;
        type b = c;
        type c = Long;
        entity foo {
            a: a,
        };"#,
    "ok"),
  ("cedar_schema/test.rs basic 3", r#"namespace A {
            type a = b;
            type b = c;
            type c = B::a;
            entity foo {
                a: a,
            };
        }
        namespace B {
            type a = Long;
        }"#,
    "ok"),
  ("cedar_schema/test.rs set 1", r#"type a = Set<b>;
        type b = Long;
        entity foo {
            a: a,
        };"#,
    "ok"),
  ("cedar_schema/test.rs set 2", r#"type a = Set<b>;
        type b = c;
        type c = Long;
        entity foo {
            a: a,
        };"#,
    "ok"),
  ("cedar_schema/test.rs set 3", r#"namespace A {
            type a = Set<b>;
            type b = c;
            type c = B::a;
            entity foo {
                a: a,
            };
        }
        namespace B {
            type a = Set<Long>;
        }"#,
    "ok"),
  ("cedar_schema/test.rs record 1", r#"type a = {a: b};
        type b = Long;
        entity foo {
            a: a,
        };"#,
    "ok"),
  ("cedar_schema/test.rs record 2", r#"type a = {a: b};
        type b = c;
        type c = Long;
        entity foo {
            a: a,
        };"#,
    "ok"),
  ("cedar_schema/test.rs record 3", r#"namespace A {
            type a = {a: b};
            type b = c;
            type c = B::a;
            entity foo {
                a: a,
            };
        }
        namespace B {
            type a = Set<Long>;
        }"#,
    "ok"),
  ("cedar_schema/test.rs cycles 1", r#"namespace A {
            type a = {a: b};
            type b = c;
            type c = B::a;
            entity foo {
                a: a,
            };
        }
        namespace B {
            type a = A::b;
        }"#,
    "schema"),
  ("cedar_schema/test.rs cycles 2", r#"namespace A {
            type a = {a: b};
            type b = c;
            type c = B::a;
            entity foo {
                a: a,
            };
        }
        namespace B {
            type a = A::a;
        }"#,
    "schema"),
  ("cedar_schema/test.rs cycles 3", r#"namespace A {
            type a = B::a;
            entity foo {
                a: a,
            };
        }
        namespace B {
            type a = C::a;
        }
        namespace C {
            type a = A::a;
        }"#,
    "schema"),
  ("cedar_schema/test.rs no_keys", r#"@doc("This entity defines our central user type")
entity User {
    @manager
    manager : User,
    @team
    team : String
};"#,
    "ok"),
  ("cedar_schema/test.rs duplicate_keys", r#"@doc("This entity defines our central user type")
        @doc
entity User {
    @manager
    manager : User,
    @team
    team : String
};"#,
    "grammarAction"),
  ("cedar_schema/test.rs rfc_examples 1", r#"@doc("This entity defines our central user type")
entity User {
    manager : User,
    team : String
};"#,
    "ok"),
  ("cedar_schema/test.rs rfc_examples 2", r#"@doc("this is namespace foo")
        namespace foo {
@doc("This entity defines our central user type")
entity User {
    manager : User,
    team : String
};
    }"#,
    "ok"),
  ("cedar_schema/test.rs rfc_examples 3", r#"@doc("This entity defines our central user type")
entity User {
    manager : User,

    @doc("Which team user belongs to")
    @docLink("https://schemaDocs.example.com/User/team")
    team : String
};"#,
    "ok"),
  ("cedar_schema/test.rs rfc_examples 4", r#"@doc("this is the namespace")
namespace TinyTodo {
    @doc("a common type representing a task")
    type Task = {
        "id": Long,
        "name": String,
        "state": String,
    };
    @doc("a common type representing a set of tasks")
    type Tasks = Set<Task>;

    @doc1("an entity type representing a list")
    @doc2("any entity type is a child of type `Application`")
    entity List in [Application] = {
        @doc("editors of a list")
        "editors": Team,
        "name": String,
        "owner": User,
        @doc("readers of a list")
        "readers": Team,
        "tasks": Tasks,
    };

    @doc("actions that a user can operate on a list")
    action DeleteList, GetList, UpdateList appliesTo {
        principal: [User],
        resource: [List]
    };
}"#,
    "schema"),
  ("cedar_schema/test.rs entity_named_external", r#"entity external = {};
        entity Foo in [external] = {};"#,
    "ok"),
  ("cedar_schema/test.rs external_entity_types", r#"external entity G;
        external entity F in [G];
        @doc("declared here")
        external entity H;"#,
    "external"),
  ("cedar_schema/test.rs external_actions", r#"external action WriteActions;
        external action DeleteActions in WriteActions;"#,
    "external"),
  ("cedar_schema/test.rs external_parent_is_an_entity_type_despite_a_common_type_of_that_name", r#"entity G;
        type G = Long;
        external entity F in G;
        entity E in G;"#,
    "external"),
  ("cedar_schema/test.rs external_entity_type_reaches_validator_schema 1", r#"external entity B;"#,
    "external"),
  ("cedar_schema/test.rs external_entity_type_reaches_validator_schema 2", r#"external entity B;
        entity A in [B] { b: B };"#,
    "external"),
  ("cedar_schema/test.rs external_action_reaches_validator_schema 1", r#"external action a;"#,
    "external"),
  ("cedar_schema/test.rs external_action_reaches_validator_schema 2", r#"external action a;
        action b in a;"#,
    "external"),
  ("cedar_schema/test.rs defined_action_without_applies_to", r#"action a;"#,
    "ok"),
  ("cedar_schema/test.rs schema_completeness 1", r#"entity Color enum ["red"];
            entity User in [Color] { name: String } tags String;
            action view appliesTo { principal: [User], resource: [User] };"#,
    "ok"),
  ("cedar_schema/test.rs schema_completeness 2", r#"external entity A;
                entity A;"#,
    "fragment"),
  ("cedar_schema/test.rs unresolved_declarations_and_check_complete", r#"external entity B;
            external entity A;
            entity Defined;
            entity Color enum ["red"];
            external action z;
            external action a;
            action defined appliesTo { principal: [Defined], resource: [Defined] };"#,
    "external"),
  ("cedar_schema/test.rs external_decl_with_dangling_parent 1", r#"external entity A in [Undeclared];"#,
    "schema"),
  ("cedar_schema/test.rs external_decl_with_dangling_parent 2", r#"entity A in [Undeclared];"#,
    "schema"),
  ("cedar_schema/test.rs external_decl_with_dangling_parent 3", r#"external action a in undeclared;"#,
    "schema"),
  ("schema.rs schema 1", r#"type Task = {
    "id": Long,
    "name": String,
    "state": String,
};

type Tasks = Set<Task>;
entity List in [Application] = {
  "editors": Team,
  "name": String,
  "owner": User,
  "readers": Team,
  "tasks": Tasks,
};
entity Application;
entity User in [Team, Application] = {
  "joblevel": Long,
  "location": String,
};

entity CoolList;

entity Team in [Team, Application];

action Read, Write, Create;

action DeleteList, EditShare, UpdateList, CreateTask, UpdateTask, DeleteTask in Write appliesTo {
    principal: [User],
    resource : [List]
};

action GetList in Read appliesTo {
    principal : [User],
    resource : [List, CoolList]
};

action GetLists in Read appliesTo {
    principal : [User],
    resource : [Application]
};

action CreateList in Create appliesTo {
    principal : [User],
    resource : [Application]
};"#,
    "ok"),
  ("schema.rs schema 2", r#"namespace Foo {
        type Task = {
    "id": Long,
    "name": String,
    "state": String,
};

type Tasks = Set<Task>;
entity List in [Application] = {
  "editors": Team,
  "name": String,
  "owner": User,
  "readers": Team,
  "tasks": Tasks,
};
entity Application;
entity User in [Team, Application] = {
  "joblevel": Long,
  "location": String,
};

entity CoolList;

entity Team in [Team, Application];

action Read, Write, Create;

action DeleteList, EditShare, UpdateList, CreateTask, UpdateTask, DeleteTask in Write appliesTo {
    principal: [User],
    resource : [List]
};

action GetList in Read appliesTo {
    principal : [User],
    resource : [List, CoolList]
};

action GetLists in Read appliesTo {
    principal : [User],
    resource : [Application]
};

action CreateList in Create appliesTo {
    principal : [User],
    resource : [Application]
};
    }"#,
    "ok"),
  ("schema.rs attr_named_tags", r#"entity E { tags: Set<{key: String, value: Set<String>}> };"#,
    "ok"),
  ("schema.rs common_common_conflict", r#"type T = String;
            namespace NS {
                type T = String;
                entity User { t: T };
            }"#,
    "schema"),
  ("schema.rs entity_entity_conflict 1", r#"entity T in T { foo: String };
            namespace NS {
                entity T { bar: String };
                entity User { t: T };
            }"#,
    "schema"),
  ("schema.rs entity_entity_conflict 2", r#"entity T { foo: String };
            namespace NS {
                entity T { bar: String };
            }"#,
    "schema"),
  ("schema.rs common_entity_conflict", r#"entity T in T { foo: String };
            namespace NS {
                type T = String;
                entity User { t: T };
            }"#,
    "schema"),
  ("schema.rs entity_common_conflict", r#"type T = String;
            namespace NS {
                entity T in T { foo: String };
                entity User { t: T };
            }"#,
    "schema"),
  ("schema.rs action_action_conflict", r#"action A;
            namespace NS {
                action A;
            }"#,
    "schema"),
  ("schema.rs action_common_conflict", r#"action A;
            action B; // same name as a common type in same (empty) namespace
            action C; // same name as a common type in different (nonempty) namespace
            type B = String;
            type E = String;
            namespace NS1 {
                type C = String;
                entity User { b: B, c: C, e: E };
            }
            namespace NS2 {
                type D = String;
                action D; // same name as a common type in same (nonempty) namespace
                action E; // same name as a common type in different (empty) namespace
                entity User { b: B, d: D, e: E };
            }"#,
    "ok"),
  ("schema.rs action_entity_conflict", r#"action A;
            action B; // same name as an entity type in same (empty) namespace
            action C; // same name as an entity type in different (nonempty) namespace
            entity B;
            entity E;
            namespace NS1 {
                entity C;
                entity User { b: B, c: C, e: E };
            }
            namespace NS2 {
                entity D;
                action D; // same name as an entity type in same (nonempty) namespace
                action E; // same name as an entity type in different (empty) namespace
                entity User { b: B, d: D, e: E };
            }"#,
    "ok"),
  ("schema.rs common_shadowing_entity_same_namespace", r#"entity T;
            type T = Bool; // works in the empty namespace
            namespace NS {
                entity E;
                type E = Bool; // works in a nonempty namespace
            }"#,
    "ok"),
  ("schema.rs common_shadowing_primitive 1", r#"type String = Long;
            entity E {
                a: String,
                b: __cedar::String,
                c: Long,
                d: __cedar::Long,
            };
            namespace NS {
                type Bool = Long;
                entity F {
                    a: Bool,
                    b: __cedar::Bool,
                    c: Long,
                    d: __cedar::Long,
                };
            }"#,
    "fragment"),
  ("schema.rs common_shadowing_primitive 2", r#"type _String = Long;
            entity E {
                a: _String,
                b: __cedar::String,
                c: Long,
                d: __cedar::Long,
            };
            namespace NS {
                type _Bool = Long;
                entity F {
                    a: _Bool,
                    b: __cedar::Bool,
                    c: Long,
                    d: __cedar::Long,
                };
            }"#,
    "ok"),
  ("schema.rs common_shadowing_extension", r#"type ipaddr = Long;
            entity E {
                a: ipaddr,
                b: __cedar::ipaddr,
                c: Long,
                d: __cedar::Long,
            };
            namespace NS {
                type decimal = Long;
                entity F {
                    a: decimal,
                    b: __cedar::decimal,
                    c: Long,
                    d: __cedar::Long,
                };
            }"#,
    "ok"),
  ("schema.rs entity_shadowing_primitive", r#"entity String;
            entity E {
                a: String,
                b: __cedar::String,
            };
            namespace NS {
                entity Bool;
                entity F {
                    a: Bool,
                    b: __cedar::Bool,
                };
            }"#,
    "ok"),
  ("schema.rs entity_shadowing_extension", r#"entity ipaddr;
            entity E {
                a: ipaddr,
                b: __cedar::ipaddr,
            };
            namespace NS {
                entity decimal;
                entity F {
                    a: decimal,
                    b: __cedar::decimal,
                };
            }"#,
    "ok"),
  ("schema.rs cedar_syntax_tags", r#"entity User = {
            jobLevel: Long,
          } tags Set<String>;
          entity Document = {
            owner: User,
          } tags Set<String>;"#,
    "ok"),
  ("schema.rs other_tag_types", r#"entity E;
            type Blah = {
                foo: Long,
                bar: Set<E>,
            };
            entity Foo1 in E {
                bool: Bool,
            } tags Bool;
            entity Foo2 in E {
                bool: Bool,
            } tags { bool: Bool };
            entity Foo3 in E tags E;
            entity Foo4 in E tags Set<E>;
            entity Foo5 in E tags { a: String, b: Long };
            entity Foo6 in E tags Blah;
            entity Foo7 in E tags Set<Set<{a: Blah}>>;
            entity Foo8 in E tags Foo7;"#,
    "ok"),
  ("schema.rs invalid_tags", r#"entity E tags Undef;"#,
    "schema")
]

/-- Builds the text of a schema from the wrapper `scene` and the declaration `use`, by replacing `#`
in the wrapper with `use`. -/
private def fillScene (scene use : String) : String :=
  String.intercalate use (scene.splitOn "#")

/-- The text of the schema of the case that has the wrapper `scene` and the position `pos`. A case
whose wrapper is empty is the position itself. -/
private def matrixText (scene pos : String) : String :=
  let p := (positions.lookup pos).getD ""
  if scene == "" then p else fillScene ((sceneTemplates.lookup scene).getD "") p

def testsForResolveKinds : TestSuite IO :=
  suite "Cedar.Api.Schema.fromCedarStr?: kind of result"
    (resolveKindCases.map fun (name, src, expected) => testResolveKind name src expected)

def testsForMatrix : TestSuite IO :=
  suite "Cedar.Api.Schema.fromCedarStr?: scope of a type name"
    (matrixCases.map fun (name, scene, pos, ok) =>
      testResolveKind s!"schema/test_579.rs {name}" (matrixText scene pos) (if ok then "ok" else "schema"))

section Entries

open Cedar.Validation (CedarType Qualified BoolType ExtType Schema RecordType)
open Cedar.Data (Map Set)

/-- The entity type with the name `n`, whose segments are separated by `::`. -/
private def ety (n : String) : Cedar.Spec.EntityType :=
  let parts := n.splitOn "::"
  ⟨parts.getLast!, parts.dropLast⟩

/-- The action `id` of the entity type `ty`. -/
private def act (ty id : String) : EntityUID := ⟨ety ty, id⟩

private def schemaOf (src : String) : Option Schema := (Cedar.Api.Schema.fromCedarStr? src).toOption

private def req (t : CedarType) : Qualified CedarType := .required t
private def opt (t : CedarType) : Qualified CedarType := .optional t
private def recT (as : List (String × Qualified CedarType)) : CedarType := .record (Map.make as)
private def entT (n : String) : CedarType := .entity (ety n)

private def ancestorsOf (src ty : String) : Option (List String) :=
  (schemaOf src).bind fun s => (s.ets.find? (ety ty)).map fun e => e.ancestors.toList.map toString

private def attrsOf (src ty : String) : Option RecordType :=
  (schemaOf src).bind fun s => (s.ets.find? (ety ty)).map (·.attrs)

private def tagsOf (src ty : String) : Option (Option CedarType) :=
  (schemaOf src).bind fun s => (s.ets.find? (ety ty)).map (·.tags?)

private def choicesOf (src ty : String) : Option (List String) :=
  (schemaOf src).bind fun s => (s.ets.find? (ety ty)).bind fun
    | .enum cs => some cs.toList
    | .standard _ => none

/-- The principal types, the resource types and the ancestors of the action `a`, as strings. -/
private def actionOf (src : String) (a : EntityUID) :
    Option (List String × List String × List String) :=
  (schemaOf src).bind fun s => (s.acts.find? a).map fun e =>
    (e.appliesToPrincipal.toList.map toString, e.appliesToResource.toList.map toString,
     e.ancestors.toList.map toString)

private def contextOf (src : String) (a : EntityUID) : Option RecordType :=
  (schemaOf src).bind fun s => (s.acts.find? a).map (·.context)

private def testAncestors (name src ty : String) (expected : List String) : TestCase IO :=
  test s!"ancestors of {ty}: {name}" ⟨λ _ => checkEq (ancestorsOf src ty) (some expected)⟩

private def testAttrs (name src ty : String) (expected : List (String × Qualified CedarType)) :
    TestCase IO :=
  test s!"attributes of {ty}: {name}" ⟨λ _ => checkEq (attrsOf src ty) (some (Map.make expected))⟩

private def testAction (name src : String) (a : EntityUID)
    (expected : List String × List String × List String) : TestCase IO :=
  test s!"action {a}: {name}" ⟨λ _ => checkEq (actionOf src a) (some expected)⟩

private def testContext (name src : String) (a : EntityUID)
    (expected : List (String × Qualified CedarType)) : TestCase IO :=
  test s!"context of {a}: {name}" ⟨λ _ => checkEq (contextOf src a) (some (Map.make expected))⟩

/-- The entry of a `Schema` that some texts are read as. -/
private def entryCases : List (TestCase IO) := [
  testAncestors "ancestors are closed" "entity A in [B]; entity B in [C]; entity C;" "A" ["B", "C"],
  testAncestors "a type that has no parents" "entity A in [B]; entity B in [C]; entity C;" "C" [],
  testAncestors "a cycle of parents gives the type itself as an ancestor"
    "entity A in [B]; entity B in [A];" "A" ["A", "B"],
  testAncestors "a type that is its own parent" "entity E in [E];" "E" ["E"],
  testAncestors "a parent in another namespace"
    "namespace A { entity B in [X::Y, A::C]; entity C; } namespace X { entity Y; }" "A::B"
    ["A::C", "X::Y"],
  testAncestors "a parent in the empty namespace" "entity E; namespace B { entity F in [E]; }" "B::F"
    ["E"],
  testAncestors "a parent that is an enumerated entity type"
    "entity E enum [\"a\"]; entity F in [E];" "F" ["E"],
  test "an enumerated entity type has a set of choices" ⟨λ _ =>
    checkEq (choicesOf "entity E enum [\"b\", \"a\", \"b\"];" "E") (some ["a", "b"])⟩,
  test "the entity type Action of the actions is not an entity type of the schema" ⟨λ _ =>
    checkEq ((schemaOf "action a;").map (·.ets.size)) (some 0)⟩,
  test "an entity type has tags" ⟨λ _ =>
    checkEq (tagsOf "entity E tags Set<String>;" "E") (some (some (.set .string)))⟩,
  test "an entity type has no tags" ⟨λ _ => checkEq (tagsOf "entity E;" "E") (some none)⟩,
  testAttrs "a common type is inlined"
    "type T = { a: Long, b?: Set<String> }; entity E { t: T, u: Bool };" "E"
    [("t", req (recT [("a", req .int), ("b", opt (.set .string))])), ("u", req (.bool .anyBool))],
  testAttrs "a chain of common types" "type a = b; type b = c; type c = Long; entity foo { a: a };"
    "foo" [("a", req .int)],
  testAttrs "a chain of common types through a namespace"
    "namespace A { type a = b; type b = c; type c = B::a; entity foo { a: a }; } namespace B { type a = Long; }"
    "A::foo" [("a", req .int)],
  testAttrs "a common type that refers to a set of a common type"
    "type a = Set<b>; type b = Long; entity foo { a: a };" "foo" [("a", req (.set .int))],
  testAttrs "a record in a record" "entity E { a: Set<{ b: Set<Long> }> };" "E"
    [("a", req (.set (recT [("b", req (.set .int))])))],
  testAttrs "the extension types" "entity E { a: ipaddr, b: decimal, c: datetime, d: duration };" "E"
    [("a", req (.ext .ipAddr)), ("b", req (.ext .decimal)), ("c", req (.ext .datetime)),
     ("d", req (.ext .duration))],
  testAttrs "an entity type that refers to itself" "entity A { x: A };" "A" [("x", req (entT "A"))],
  testAttrs "Action is the type of the actions of the namespace" "action a; entity E { x: Action };" "E"
    [("x", req (entT "Action"))],
  testAttrs "a declaration of a namespace replaces the builtin type of the same name in the namespace"
    "namespace Demo { entity Host { ip: ipaddr, bandwidth: decimal }; entity String { groups: Set<__cedar::String> }; type ipaddr = { repr: String, isV4: Bool }; }"
    "Demo::Host"
    [("bandwidth", req (.ext .decimal)),
     ("ip", req (recT [("isV4", req (.bool .anyBool)), ("repr", req (entT "Demo::String"))]))],
  testAttrs "an entity type named String in the empty namespace"
    "entity String; entity E { a: String, b: __cedar::String };" "E"
    [("a", req (entT "String")), ("b", req .string)],
  testAttrs "a common type named like a builtin type, in the empty namespace"
    "type ipaddr = Long; entity E { a: ipaddr, b: __cedar::ipaddr, c: Long };" "E"
    [("a", req .int), ("b", req (.ext .ipAddr)), ("c", req .int)],
  testAttrs "a common type is preferred to an entity type of the same name"
    "namespace A { entity B in [A::C] = { foo?: X::Y }; entity C; } namespace X { type Y = Bool; entity Y; }"
    "A::B" [("foo", opt (.bool .anyBool))],
  testAttrs "a common type that is an entity type"
    "namespace A { entity B in [A::C] = { foo?: X::Y }; entity C; } namespace X { type Y = X::Z; entity Z; }"
    "A::B" [("foo", opt (entT "X::Z"))],
  testAttrs "a name that the current namespace does not declare is read in the empty namespace"
    "entity Y; type Z = Long; namespace N { entity E { a: Y, b: Z }; }" "N::E"
    [("a", req (entT "Y")), ("b", req .int)],
  testAttrs "the name of an attribute is a string"
    "entity E { \"a b\": Long, \"c\\x41\": Bool };" "E"
    [("a b", req .int), ("cA", req (.bool .anyBool))],
  testAction "an action without appliesTo" "action a;" (act "Action" "a") ([], [], []),
  testAction "an action with principals, resources and a parent"
    "entity U, V, R; action p; action a in [p] appliesTo { principal: [V, U], resource: R };"
    (act "Action" "a") (["U", "V"], ["R"], ["Action::\"p\""]),
  testAction "the ancestors of an action are closed" "action a; action b in [a]; action c in [b];"
    (act "Action" "c") ([], [], ["Action::\"a\"", "Action::\"b\""]),
  testAction "a parent in the namespace of the action" "namespace N { action a; action b in [a]; }"
    (act "N::Action" "b") ([], [], ["N::Action::\"a\""]),
  testAction "a parent in the empty namespace" "action a; namespace N { action b in [a]; }"
    (act "N::Action" "b") ([], [], ["Action::\"a\""]),
  testAction "a parent in another namespace"
    "namespace N { action a; } namespace M { action b in [N::Action::\"a\"]; }"
    (act "M::Action" "b") ([], [], ["N::Action::\"a\""]),
  testAction "the principal and resource types are resolved in the namespace of the action"
    "entity Q; namespace N { entity P; entity R; action a appliesTo { principal: [P, Q], resource: [R] }; }"
    (act "N::Action" "a") (["N::P", "Q"], ["N::R"], []),
  testContext "the context is a record" "entity P; action a appliesTo { principal: P, resource: P, context: { x: Long } };"
    (act "Action" "a") [("x", req .int)],
  testContext "the context is a common type"
    "type T = { x: Long }; type U = T; entity P; action a appliesTo { principal: P, resource: P, context: U };"
    (act "Action" "a") [("x", req .int)],
  testContext "the context is a common type of another namespace"
    "namespace Bar { type flag = { value: Bool }; } entity E; namespace Baz { action a appliesTo { context: Bar::flag, principal: [E], resource: [E] }; }"
    (act "Baz::Action" "a") [("value", req (.bool .anyBool))],
  -- The shadowing that the check of RFC 70 does not cover (see `Cedar/Thm/Frontend/SchemaShadowing.lean`)
  testAttrs "a type N::Long replaces the builtin alias Long inside N"
    "namespace N { entity Long; entity E { a: Long }; }" "N::E" [("a", req (entT "N::Long"))],
  testAttrs "a type N::Long does not replace the builtin alias Long in the empty namespace"
    "entity E { a: Long }; namespace N { entity Long; }" "E" [("a", req .int)],
  testAttrs "the entity type Action of N replaces the one of the empty namespace inside N"
    "action a; namespace N { action b; entity E { x: Action }; }" "N::E" [("x", req (entT "N::Action"))],
  testAttrs "Action is the one of the empty namespace in a namespace without actions"
    "action a; namespace N { entity E { x: Action }; }" "N::E" [("x", req (entT "Action"))]
]

def testsForEntries : TestSuite IO := suite "Cedar.Api.Schema.fromCedarStr?: entries" entryCases

end Entries

----- Partial schemas and files -----

open Cedar.Validation in
private def partialOf (src : String) : Option PartialSchema := (parseSchema src).toOption

open Cedar.Validation in
def testsForPartial : TestSuite IO :=
  let src := "external entity B; external entity A in [B]; entity C in [A]; external action a; action b in [a];"
  suite "Cedar.Frontend.SchemaText.parseSchema: external declarations" [
    test "an external declaration gives an external entry" ⟨λ _ =>
      checkEq ((partialOf src).map fun p =>
        (p.ets.toList.map fun (n, e) => (toString n, e.isExternal, e.ancestors.toList.map toString)))
        (some [("A", true, ["B"]), ("B", true, []), ("C", false, ["A", "B"])])⟩,
    test "an external action gives an external entry" ⟨λ _ =>
      checkEq ((partialOf src).map fun p =>
        (p.acts.toList.map fun (u, e) => (toString u, e.isExternal, e.ancestors.toList.map toString)))
        (some [("Action::\"a\"", true, []), ("Action::\"b\"", false, ["Action::\"a\""])])⟩,
    test "a schema with an external declaration is not a Schema" ⟨λ _ =>
      checkEq (resolveKind src) "external"⟩,
    test "a schema without an external declaration is complete" ⟨λ _ =>
      checkEq ((partialOf "entity A; action a;").map (·.isComplete)) (some true)⟩
  ]

/-- Reads the file `example.cedarschema` and checks that it is accepted, with the entries of the
entity types and the action that it declares. -/
def testsForFile : TestSuite IO :=
  suite "Cedar.Api.Schema.fromCedarStr?: example.cedarschema" [
    test "example.cedarschema" ⟨λ _ => do
      let src ← IO.FS.readFile ("UnitTest" / "SchemaText-test-data" / "example.cedarschema")
      let r := Cedar.Api.Schema.fromCedarStr? src
      match r with
      | .error e => return .error s!"rejected: {repr e}"
      | .ok s =>
        let ets := s.ets.toList.map fun (n, _) => toString n
        let acts := s.acts.toList.map fun (u, _) => toString u
        checkEq (ets, acts) (["Ns::Resource", "TopLevel", "Ns::User"], ["Ns::Action::\"get\""])⟩
  ]

def tests : List (TestSuite IO) :=
  [testsForKinds, testsForFragments, testsForSize, testsForResolveKinds, testsForMatrix,
   testsForEntries, testsForPartial, testsForFile]

end UnitTest.SchemaText
