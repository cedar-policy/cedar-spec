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

import Cedar.Frontend
import Cedar.Spec
import UnitTest.Run

/-!
Unit tests for the first two stages of reading the Cedar schema format: the parser
(`Cedar/Frontend/Parsers/schema.lig`) and the translation of its syntax tree to a schema fragment
(`Cedar/Frontend/SchemaToFragment.lean`).

The tests come from three sources:
- `kindCases`: texts with the kind of result that they must have. The cases come from
  `ParserTestCedarSchema.lean` of LeanParserGenerator and from the grammar-level and translation tests
  of the Rust implementation (`cedar_schema/test.rs`);
- `whiteSpaceCases`: the characters that the lexer skips and the ones that it rejects;
- `fragmentCases`: the fragment that some texts are read as.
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

def tests : List (TestSuite IO) := [testsForKinds, testsForFragments, testsForSize]

end UnitTest.SchemaText
