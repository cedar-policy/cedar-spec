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
import Cedar.Spec
import UnitTest.Run

/-!
Unit tests for the text entity format: the parser (`Cedar/Frontend/Parsers/entities.lig`), its
translation (`Cedar/Frontend/EntityText.lean`) and `Cedar.Api.Entities.fromCedarStr?`.

The tests come from four sources:
- `kindCases`: texts with the kind of result that they must have. Whether each text is accepted
  was checked against the Rust implementation of the format (`Entities::from_cedar_str`);
- the corpus of LeanParserGenerator for this format, in `EntityText-test-data/corpus`;
- the test files of the Rust implementation (`input.cedarentities` and the JSON that it must
  read as), in `EntityText-test-data/testfiles`;
- tests of the entities that some texts are read as.
-/

namespace UnitTest.EntityText

open Cedar.Data
open Cedar.Spec
open Cedar.Frontend
open Cedar.Frontend.EntityText

private def kind : Except TextError α → String
  | .ok _ => "ok"
  | .error e => e.category

private def read (src : String) := Cedar.Api.Entities.fromCedarStr? src

private def testKind (name src expected : String) : TestCase IO :=
  test s!"{name}: {expected}" ⟨λ _ => checkEq (kind (read src)) expected⟩

private def uid (ty id : String) : EntityUID := { ty := { id := ty, path := [] }, eid := id }
private def uidIn (path : List String) (ty id : String) : EntityUID :=
  { ty := { id := ty, path := path }, eid := id }

/-- The data of `u` in the entities read from `src`, if the read succeeds and has `u`. -/
private def dataOf (src : String) (u : EntityUID) : Option EntityData :=
  match read src with
  | .ok es => es.toSpec.find? u
  | .error _ => none

private def attrOf (src : String) (u : EntityUID) (attr : String) : Option Value :=
  (dataOf src u).bind (·.attrs.find? attr)

private def testAttr (name src : String) (u : EntityUID) (attr : String) (expected : Option Value) :
    TestCase IO :=
  test name ⟨λ _ => checkEq (attrOf src u attr) expected⟩

/-- The uids of the entities read from `src`, in the order of the store. -/
private def uidsOf (src : String) : Option (List EntityUID) :=
  match read src with
  | .ok es => some (es.toSpec.toList.map (·.1))
  | .error _ => none

private def ancestorsOf (src : String) (u : EntityUID) : Option (List EntityUID) :=
  (dataOf src u).map (·.ancestors.toList)

private def kindCases : List (String × String × String) := [
  ("empty text",
    "",
    "ok"),
  ("only white space",
    " \t\r\n ",
    "ok"),
  ("only a comment",
    "// nothing here",
    "ok"),
  ("bare declaration",
    "instance User::\"alice\";",
    "ok"),
  ("attributes with =",
    "instance User::\"alice\" = { name: \"Alice\", age: 30 };",
    "ok"),
  ("attributes without =",
    "instance User::\"alice\" { name: \"Alice\" };",
    "ok"),
  ("single parent",
    "instance User::\"alice\" in Group::\"admins\";",
    "ok"),
  ("parent list",
    "instance User::\"alice\" in [Group::\"admins\", Group::\"users\"];",
    "ok"),
  ("empty parent list",
    "instance User::\"alice\" in [];",
    "ok"),
  ("trailing comma in parent list",
    "instance User::\"alice\" in [Group::\"a\",];",
    "ok"),
  ("tags only",
    "instance User::\"alice\" tags { role: \"admin\" };",
    "ok"),
  ("attributes and tags",
    "instance User::\"alice\" = { name: \"Alice\" } tags { role: \"admin\" };",
    "ok"),
  ("parents, attributes and tags",
    "instance User::\"alice\" in Group::\"g\" { a: 1 } tags { b: 2 };",
    "ok"),
  ("namespace block",
    "namespace PhotoApp { instance User::\"alice\"; instance User::\"bob\"; }",
    "ok"),
  ("empty namespace block",
    "namespace PhotoApp { }",
    "ok"),
  ("nested namespace path",
    "namespace A::B::C { instance U::\"1\"; }",
    "ok"),
  ("bare and namespaced declarations",
    "instance U::\"s\"; namespace App { instance U::\"i\"; }",
    "ok"),
  ("many declarations",
    "instance U::\"1\"; instance U::\"2\"; instance P::\"3\";",
    "ok"),
  ("vertical tab is not white space",
    "instance\x0bUser::\"alice\";",
    "syntax"),
  ("no-break space is not white space",
    "instance\u00a0User::\"alice\";",
    "syntax"),
  ("em space is not white space",
    "instance\u2003User::\"alice\";",
    "syntax"),
  ("ideographic space is not white space",
    "instance\u3000User::\"alice\";",
    "syntax"),
  ("non-ASCII character in code",
    "instance U::\"a\" = { \u00e9: 1 };",
    "syntax"),
  ("comments",
    "// c1\ninstance User::\"alice\"; // c2\n// c3\n",
    "ok"),
  ("comment ended by a carriage return",
    "// c\rinstance U::\"a\";",
    "ok"),
  ("comment with non-ASCII text",
    "// \u00e9 \u2713 \u3000\ninstance U::\"a\";",
    "ok"),
  ("comment at the end without a line feed",
    "instance U::\"a\"; // end",
    "ok"),
  ("a single slash",
    "instance U::\"a\" / ;",
    "syntax"),
  ("non-ASCII text in a string",
    "instance U::\"\u00e9\u2713\u3000\" = { k: \"\u65e5\u672c\u8a9e\" };",
    "ok"),
  ("unterminated string",
    "instance U::\"a",
    "syntax"),
  ("string with a raw line feed",
    "instance U::\"a\nb\";",
    "ok"),
  ("string with a raw carriage return",
    "instance U::\"a\rb\";",
    "escape"),
  ("string with a backslash before a carriage return",
    "instance U::\"a\\\rb\";",
    "escape"),
  ("string with a backslash before a line feed",
    "instance U::\"a\\\nb\";",
    "syntax"),
  ("identifier characters",
    "instance _U9::\"a\" = { _k_9: 1, K: 2 };",
    "ok"),
  ("identifier starting with a digit",
    "instance 9U::\"a\";",
    "syntax"),
  ("keyword prefix is an identifier",
    "instance instances::\"a\" = { tagsx: 1, inn: 2, trueish: 3 };",
    "ok"),
  ("annotation without value",
    "@a instance U::\"1\";",
    "ok"),
  ("annotation with value",
    "@doc(\"test entity\") instance U::\"1\";",
    "ok"),
  ("several annotations",
    "@a @b(\"x\") @c instance U::\"1\";",
    "ok"),
  ("annotation on a namespace",
    "@a(\"x\") namespace N { }",
    "ok"),
  ("annotation on a declaration in a namespace",
    "namespace N { @a instance U::\"1\"; }",
    "ok"),
  ("annotation with a keyword key",
    "@in @namespace @true @tags instance U::\"1\";",
    "ok"),
  ("duplicate annotation on a declaration",
    "@doc(\"a\") @doc(\"b\") instance U::\"1\";",
    "annotation"),
  ("duplicate annotation on a namespace",
    "@d @d namespace N { }",
    "annotation"),
  ("same annotation key on a namespace and a declaration",
    "@d namespace N { @d instance U::\"1\"; }",
    "ok"),
  ("annotation with an invalid escape",
    "@d(\"\\q\") instance U::\"1\";",
    "escape"),
  ("annotation before nothing",
    "@d",
    "syntax"),
  ("annotation with an unquoted value",
    "@d(x) instance U::\"1\";",
    "syntax"),
  ("keyword keys",
    "instance U::\"1\" = { in: true, tags: \"hello\", namespace: 42, instance: 1, true: 1, false: 2 };",
    "ok"),
  ("string keys",
    "instance U::\"1\" = { \"special key\": true, \"\": 1 };",
    "ok"),
  ("keyword as the type",
    "instance namespace::\"a\";",
    "ok"),
  ("keyword as a segment of the type",
    "instance instance::tags::\"a\";",
    "ok"),
  ("true is not a valid type",
    "instance true::\"a\";",
    "name"),
  ("in is not a valid type",
    "instance in::\"a\";",
    "name"),
  ("a type segment is __cedar",
    "instance __cedar::\"a\";",
    "name"),
  ("principal is a valid type",
    "instance principal::\"a\";",
    "ok"),
  ("a reserved word of the policy language as a type",
    "instance if::\"a\";",
    "name"),
  ("a reserved word as a key",
    "instance U::\"a\" = { if: 1, has: 2, like: 3, is: 4, then: 5, else: 6 };",
    "ok"),
  ("true as the type of a value",
    "instance U::\"a\" = { x: true::\"b\" };",
    "name"),
  ("keyword type in a value",
    "instance U::\"a\" = { x: tags::\"b\" };",
    "ok"),
  ("namespace with reserved segments and no declaration",
    "namespace in { }",
    "ok"),
  ("namespace with reserved segments and a declaration",
    "namespace in { instance U::\"a\"; }",
    "name"),
  ("namespace with reserved segments and a qualified declaration",
    "namespace in { instance A::U::\"a\"; }",
    "ok"),
  ("reference in a namespace with reserved segments",
    "namespace in { instance A::U::\"a\" in U::\"b\"; }",
    "name"),
  ("integers",
    "instance U::\"1\" = { a: 0, b: 42, c: -42, d: -0, e: 007, f: -007 };",
    "ok"),
  ("space after the minus sign",
    "instance U::\"1\" = { a: - 5 };",
    "ok"),
  ("largest and smallest integers",
    "instance U::\"1\" = { a: 9223372036854775807, b: -9223372036854775808 };",
    "ok"),
  ("integer above the range",
    "instance U::\"1\" = { a: 9223372036854775808 };",
    "integer"),
  ("integer below the range",
    "instance U::\"1\" = { a: -9223372036854775809 };",
    "integer"),
  ("integer far above the range",
    "instance U::\"1\" = { a: 99999999999999999999 };",
    "integer"),
  ("double minus",
    "instance U::\"1\" = { a: --1 };",
    "syntax"),
  ("plus sign",
    "instance U::\"1\" = { a: +1 };",
    "syntax"),
  ("decimal point",
    "instance U::\"1\" = { a: 1.5 };",
    "syntax"),
  ("strings with escapes",
    "instance U::\"1\" = { a: \"tab\\there\", b: \"q\\\"q\", c: \"back\\\\slash\", d: \"nul\\0\", e: \"\\x41\\u{1F600}\\n\\r\\'\" };",
    "ok"),
  ("string with an escaped star",
    "instance U::\"1\" = { a: \"\\*\" };",
    "escape"),
  ("string with an invalid escape",
    "instance U::\"1\" = { a: \"\\q\" };",
    "escape"),
  ("string with an invalid hex escape",
    "instance U::\"1\" = { a: \"\\x80\" };",
    "escape"),
  ("string with an invalid unicode escape",
    "instance U::\"1\" = { a: \"\\u{D800}\" };",
    "escape"),
  ("invalid escape in an id",
    "instance U::\"a\\q\";",
    "escape"),
  ("invalid escape in a key",
    "instance U::\"1\" = { \"k\\q\": 1 };",
    "escape"),
  ("invalid escape in a parent",
    "instance U::\"1\" in G::\"\\q\";",
    "escape"),
  ("invalid escape in a value reference",
    "instance U::\"1\" = { a: G::\"\\q\" };",
    "escape"),
  ("booleans",
    "instance U::\"1\" = { a: true, b: false };",
    "ok"),
  ("entity references",
    "instance U::\"1\" = { a: G::\"g\", b: A::B::\"g\", c: A::B::C::\"g\" };",
    "ok"),
  ("sets",
    "instance U::\"1\" = { a: [], b: [1, 2, 3], c: [1, 1, 2], d: [[1], [1]], e: [1,], f: [G::\"g\", \"s\", true, {a: 1}] };",
    "ok"),
  ("records",
    "instance U::\"1\" = { a: {}, b: { x: 1, y: { z: [1] } }, c: { x: 1, } };",
    "ok"),
  ("nested duplicate key",
    "instance U::\"1\" = { outer: { dup: 1, dup: 2 } };",
    "duplicateKey"),
  ("duplicate attribute",
    "instance U::\"1\" = { a: 1, a: 2 };",
    "duplicateKey"),
  ("duplicate tag",
    "instance U::\"1\" tags { a: 1, a: 2 };",
    "duplicateKey"),
  ("duplicate key given as identifier and string",
    "instance U::\"1\" = { a: 1, \"a\": 2 };",
    "duplicateKey"),
  ("duplicate key given with an escape",
    "instance U::\"1\" = { \"\\x61\": 1, a: 2 };",
    "duplicateKey"),
  ("same key in attributes and tags",
    "instance U::\"1\" = { a: 1 } tags { a: 2 };",
    "ok"),
  ("extension calls",
    "instance U::\"1\" = { a: ip(\"192.168.1.1\"), b: decimal(\"3.14\"), c: datetime(\"2024-01-01\"), d: duration(\"1d2h\") };",
    "ok"),
  ("extension call with a function as method name",
    "instance U::\"1\" = { a: isIpv4(ip(\"1.2.3.4\")), b: lessThan(decimal(\"1.0\"), decimal(\"2.0\")) };",
    "ok"),
  ("extension call in a set and a record",
    "instance U::\"1\" = { a: [ip(\"1.1.1.1\")], b: { c: decimal(\"1.0\") } };",
    "ok"),
  ("extension call with a trailing comma",
    "instance U::\"1\" = { a: ip(\"1.1.1.1\",) };",
    "ok"),
  ("unknown extension function",
    "instance U::\"1\" = { a: nonexistent(\"arg\") };",
    "extension"),
  ("the function unknown",
    "instance U::\"1\" = { a: unknown(\"x\") };",
    "extension"),
  ("extension function with an invalid argument",
    "instance U::\"1\" = { a: ip(\"not an ip\") };",
    "extension"),
  ("extension function with too many arguments",
    "instance U::\"1\" = { a: ip(\"1.2.3.4\", \"extra\") };",
    "extension"),
  ("extension function with no argument",
    "instance U::\"1\" = { a: ip() };",
    "extension"),
  ("extension function with an argument of the wrong type",
    "instance U::\"1\" = { a: ip(1) };",
    "extension"),
  ("extension function applied to a set",
    "instance U::\"1\" = { a: ip([1]) };",
    "extension"),
  ("keyword as a function name",
    "instance U::\"1\" = { a: tags(\"x\") };",
    "extension"),
  ("reserved word as a function name",
    "instance U::\"1\" = { a: in(\"x\") };",
    "name"),
  ("namespaced extension function",
    "instance U::\"1\" = { a: NS::ip(\"1.2.3.4\") };",
    "syntax"),
  ("method call",
    "instance H::\"1\" = { a: ip(\"127.0.0.1\").isLoopback() };",
    "syntax"),
  ("a call is not a reference",
    "instance U::\"1\" = { a: f(1)::\"x\" };",
    "syntax"),
  ("variable",
    "instance U::\"1\" = { a: principal };",
    "syntax"),
  ("expression",
    "instance U::\"1\" = { a: 1 + 2 };",
    "syntax"),
  ("identifier as a value",
    "instance U::\"1\" = { a: foo };",
    "syntax"),
  ("reference without an id",
    "instance U::\"1\" = { a: G:: };",
    "syntax"),
  ("reference with an unquoted id",
    "instance U::\"1\" = { a: G::x };",
    "syntax"),
  ("a reference to a declared type of the namespace",
    "namespace N { instance U::\"a\" in G::\"g\"; instance G::\"g\"; }",
    "ok"),
  ("a reference to a top-level type declared outside",
    "namespace N { instance U::\"a\" in G::\"g\"; } instance G::\"g\";",
    "ok"),
  ("namespaced and top-level declarations of the same name",
    "namespace N { instance U::\"a\" in G::\"g\"; instance G::\"g\"; } instance G::\"g\";",
    "ok"),
  ("a qualified reference in a namespace",
    "namespace N::M { instance U::\"a\" in M::U::\"g\"; }",
    "ok"),
  ("a bare declaration with a longer path",
    "instance A::B::\"a\";",
    "ok"),
  ("a declaration with a longer path in a namespace",
    "namespace N { instance A::B::\"a\"; }",
    "ok"),
  ("two equal declarations",
    "instance A::\"a\" { x: 1 }; instance A::\"a\" { x: 1 };",
    "ok"),
  ("two equal declarations with the parents in another order",
    "instance A::\"a\" in [B::\"b\", B::\"c\"]; instance A::\"a\" in [B::\"c\", B::\"b\", B::\"b\"];",
    "ok"),
  ("two declarations with different attributes",
    "instance A::\"a\" { x: 1 }; instance A::\"a\" { x: 2 };",
    "duplicate"),
  ("two declarations with different parents",
    "instance A::\"a\"; instance A::\"a\" in B::\"b\";",
    "duplicate"),
  ("two declarations with different tags",
    "instance A::\"a\"; instance A::\"a\" tags { x: 1 };",
    "duplicate"),
  ("a declaration in a namespace and a declaration outside with the same type",
    "namespace N { instance A::\"a\"; } instance N::A::\"a\";",
    "ok"),
  ("a parent that is not declared",
    "instance A::\"a\" in B::\"b\";",
    "ok"),
  ("an entity that is its own parent",
    "instance A::\"a\" in A::\"a\";",
    "cycle"),
  ("a cycle of two entities",
    "instance A::\"a\" in A::\"b\"; instance A::\"b\" in A::\"a\";",
    "cycle"),
  ("a cycle of three entities",
    "instance A::\"a\" in A::\"b\"; instance A::\"b\" in A::\"c\"; instance A::\"c\" in A::\"a\";",
    "cycle"),
  ("an action with a parent that is not an action",
    "instance Action::\"a\" in User::\"u\";",
    "actionParent"),
  ("a namespaced action with a parent that is not an action",
    "namespace N { instance Action::\"a\" in [Action::\"b\", Group::\"g\"]; }",
    "actionParent"),
  ("an action with action parents in other namespaces",
    "instance N::Action::\"a\" in [M::Action::\"b\", Action::\"c\"];",
    "ok"),
  ("a non-action entity with an action parent",
    "instance User::\"u\" in Action::\"a\";",
    "ok"),
  ("missing semicolon",
    "instance User::\"alice\"",
    "syntax"),
  ("invalid token",
    "instance User::\"alice\" = { x: $ };",
    "syntax"),
  ("schema text",
    "entity User in [Group] { name: String };",
    "syntax"),
  ("policy text",
    "permit(principal, action, resource);",
    "syntax"),
  ("missing entity id",
    "instance User;",
    "syntax"),
  ("missing instance keyword",
    "User::\"alice\";",
    "syntax"),
  ("unclosed namespace",
    "namespace N { instance U::\"a\";",
    "syntax"),
  ("namespace without a body",
    "namespace N;",
    "syntax"),
  ("namespace without a path",
    "namespace { }",
    "syntax"),
  ("namespace path ending with ::",
    "namespace N:: { }",
    "syntax"),
  ("missing comma in a record",
    "instance U::\"1\" = { a: 1 b: 2 };",
    "syntax"),
  ("missing colon in a record",
    "instance U::\"1\" = { a 1 };",
    "syntax"),
  ("leading comma in a record",
    "instance U::\"1\" = { , a: 1 };",
    "syntax"),
  ("double comma in a set",
    "instance U::\"1\" = { a: [1,,2] };",
    "syntax"),
  ("a lone comma in a set",
    "instance U::\"1\" = { a: [,] };",
    "syntax"),
  ("a lone comma in a record",
    "instance U::\"1\" = { , };",
    "syntax"),
  ("a lone comma in a parent list",
    "instance U::\"1\" in [,];",
    "syntax"),
  ("parents after the attributes",
    "instance U::\"1\" { a: 1 } in G::\"g\";",
    "syntax"),
  ("attributes after the tags",
    "instance U::\"1\" tags { a: 1 } { b: 2 };",
    "syntax"),
  ("tags twice",
    "instance U::\"1\" tags { a: 1 } tags { b: 2 };",
    "syntax"),
  ("double equals",
    "instance U::\"1\" = = { a: 1 };",
    "syntax"),
  ("equals before the tags",
    "instance U::\"1\" = tags { a: 1 };",
    "syntax"),
  ("equals without a record",
    "instance U::\"1\" = ;",
    "syntax"),
  ("nested parent lists",
    "instance U::\"1\" in [[G::\"g\"]];",
    "syntax"),
  ("a parent that is a string",
    "instance U::\"1\" in \"g\";",
    "syntax"),
  ("a parent that is a set of strings",
    "instance U::\"1\" in [\"g\"];",
    "syntax"),
  ("an extra semicolon",
    "instance U::\"1\";;",
    "syntax"),
  ("a stray closing brace",
    "instance U::\"1\"; }",
    "syntax"),
  ("empty path",
    "instance ::\"1\";",
    "syntax"),
  ("a declaration inside a declaration",
    "instance U::\"1\" = { instance V::\"2\"; };",
    "syntax"),
  ("a namespace inside a namespace",
    "namespace A { namespace B { } }",
    "syntax"),
  ("a keyword where a declaration is expected",
    "in U::\"1\";",
    "syntax"),
  ("white space between all tokens: space",
    " instance User::\"alice\" = { a : 1 } ; ",
    "ok"),
  ("white space between all tokens: tab",
    "\tinstance\tUser::\"alice\"\t=\t{\ta\t:\t1\t}\t;\t",
    "ok"),
  ("white space between all tokens: line feed",
    "\ninstance\nUser::\"alice\"\n=\n{\na\n:\n1\n}\n;\n",
    "ok"),
  ("white space between all tokens: carriage return",
    "\rinstance\rUser::\"alice\"\r=\r{\ra\r:\r1\r}\r;\r",
    "ok"),
  ("white space between all tokens: CRLF",
    "\r\ninstance\r\nUser::\"alice\"\r\n=\r\n{\r\na\r\n:\r\n1\r\n}\r\n;\r\n",
    "ok"),
  ("white space between all tokens: form feed",
    "\x0cinstance\x0cUser::\"alice\"\x0c=\x0c{\x0ca\x0c:\x0c1\x0c}\x0c;\x0c",
    "ok")
]


def testsForKinds : TestSuite IO :=
  suite "Cedar.Api.Entities.fromCedarStr?: kind of result"
    (kindCases.map fun (name, src, expected) => testKind name src expected)

private def int (n : Int64) : Value := .prim (.int n)
private def str (s : String) : Value := .prim (.string s)

private def alice := uid "User" "alice"

def testsForValues : TestSuite IO :=
  suite "Cedar.Api.Entities.fromCedarStr?: entities"
  [
    testAttr "integer" "instance User::\"alice\" = { a: 30 };" alice "a" (some (int 30)),
    testAttr "negative integer" "instance User::\"alice\" = { a: -30 };" alice "a" (some (int (-30))),
    testAttr "negative zero" "instance User::\"alice\" = { a: -0 };" alice "a" (some (int 0)),
    testAttr "leading zeros" "instance User::\"alice\" = { a: 007 };" alice "a" (some (int 7)),
    testAttr "smallest integer" "instance User::\"alice\" = { a: -9223372036854775808 };" alice "a"
      (some (int (-9223372036854775808))),
    testAttr "largest integer" "instance User::\"alice\" = { a: 9223372036854775807 };" alice "a"
      (some (int 9223372036854775807)),
    testAttr "string" "instance User::\"alice\" = { a: \"x y\" };" alice "a" (some (str "x y")),
    testAttr "string escapes" "instance User::\"alice\" = { a: \"t\\tq\\\"b\\\\n\\n\\x41\\u{e9}\" };"
      alice "a" (some (str "t\tq\"b\\n\nA\u00e9")),
    testAttr "boolean" "instance User::\"alice\" = { a: true, b: false };" alice "b"
      (some (.prim (.bool false))),
    testAttr "string key" "instance User::\"alice\" = { \"a b\": 1 };" alice "a b" (some (int 1)),
    testAttr "string key with an escape" "instance User::\"alice\" = { \"a\\x62\": 1 };" alice "ab"
      (some (int 1)),
    testAttr "keyword key" "instance User::\"alice\" = { in: 1, true: 2 };" alice "true" (some (int 2)),
    testAttr "set without repetition" "instance User::\"alice\" = { a: [2, 1, 2, 1] };" alice "a"
      (some (.set (Set.make [int 1, int 2]))),
    testAttr "record" "instance User::\"alice\" = { a: { y: 2, x: [1] } };" alice "a"
      (some (.record (Map.make [("x", .set (Set.make [int 1])), ("y", int 2)]))),
    testAttr "attribute that is a reference" "instance User::\"alice\" = { a: Group::\"g\" };" alice "a"
      (some (.prim (.entityUID (uid "Group" "g")))),
    testAttr "attribute that is a reference with a longer path"
      "instance User::\"alice\" = { a: A::B::\"g\" };" alice "a"
      (some (.prim (.entityUID (uidIn ["A"] "B" "g")))),
    testAttr "attribute that is a reference with an escape in its id"
      "instance User::\"alice\" = { a: G::\"a\\nb\" };" alice "a"
      (some (.prim (.entityUID (uid "G" "a\nb")))),
    testAttr "attribute that is a comparison of decimals"
      "instance User::\"alice\" = { a: lessThan(decimal(\"1.0\"), decimal(\"2.0\")) };" alice "a"
      (some (.prim (.bool true))),
    testAttr "attribute that is a test on an IP address"
      "instance User::\"alice\" = { a: isIpv4(ip(\"1.2.3.4\")), b: isIpv4(ip(\"::1\")) };" alice "b"
      (some (.prim (.bool false))),
    test "decimals with different spellings are equal in a set" ⟨λ _ =>
      checkEq ((attrOf "instance User::\"alice\" = { a: [decimal(\"1.0\"), decimal(\"1.00\")] };" alice "a").bind
        fun | .set s => some s.toList.length | _ => none) (some 1)⟩,
    test "tags are separate from attributes" ⟨λ _ =>
      checkEq ((dataOf "instance User::\"alice\" = { a: 1 } tags { a: 2, b: 3 };" alice).map
        fun d => (d.attrs.toList, d.tags.toList))
        (some ([("a", int 1)], [("a", int 2), ("b", int 3)]))⟩,
    test "annotations are dropped" ⟨λ _ =>
      checkEq (dataOf "@doc(\"x\") instance User::\"alice\" = { a: 1 };" alice).isSome true⟩,
    test "parents are the direct ancestors" ⟨λ _ =>
      checkEq (ancestorsOf "instance User::\"alice\" in [Group::\"a\", Group::\"b\", Group::\"a\"];" alice)
        (some [uid "Group" "a", uid "Group" "b"])⟩,
    test "the closure adds the ancestors of the parents" ⟨λ _ =>
      checkEq (ancestorsOf
        ("instance User::\"alice\" in Group::\"a\"; instance Group::\"a\" in Group::\"b\";"
          ++ "instance Group::\"b\" in Group::\"c\";") alice)
        (some [uid "Group" "a", uid "Group" "b", uid "Group" "c"])⟩,
    test "entities are in the order of their uids" ⟨λ _ =>
      checkEq (uidsOf "instance B::\"b\"; instance A::\"z\"; instance A::\"a\";")
        (some [uid "A" "a", uid "A" "z", uid "B" "b"])⟩,
    test "a declaration in a block has the type of the block" ⟨λ _ =>
      checkEq (uidsOf "namespace N::M { instance U::\"a\"; }") (some [uidIn ["N", "M"] "U" "a"])⟩,
    test "a declaration with a longer path in a block is not qualified" ⟨λ _ =>
      checkEq (uidsOf "namespace N { instance A::U::\"a\"; }") (some [uidIn ["A"] "U" "a"])⟩,
    test "a bare declaration is not qualified" ⟨λ _ =>
      checkEq (uidsOf "namespace N { } instance U::\"a\";") (some [uid "U" "a"])⟩,
    test "a parent is resolved to the type declared in the block" ⟨λ _ =>
      checkEq (ancestorsOf "namespace N { instance U::\"a\" in G::\"g\"; instance G::\"g\"; }"
        (uidIn ["N"] "U" "a")) (some [uidIn ["N"] "G" "g"])⟩,
    test "a parent is resolved to the type declared outside of the block" ⟨λ _ =>
      checkEq (ancestorsOf "namespace N { instance U::\"a\" in G::\"g\"; } instance G::\"g\";"
        (uidIn ["N"] "U" "a")) (some [uid "G" "g"])⟩,
    test "a parent is resolved to the type of the block when both are declared" ⟨λ _ =>
      checkEq (ancestorsOf
        "namespace N { instance U::\"a\" in G::\"g\"; instance G::\"g\"; } instance G::\"g\";"
        (uidIn ["N"] "U" "a")) (some [uidIn ["N"] "G" "g"])⟩,
    test "a parent that is not declared is resolved to the type of the block" ⟨λ _ =>
      checkEq (ancestorsOf "namespace N { instance U::\"a\" in G::\"g\"; }" (uidIn ["N"] "U" "a"))
        (some [uidIn ["N"] "G" "g"])⟩,
    test "a parent with a longer path is not qualified" ⟨λ _ =>
      checkEq (ancestorsOf "namespace N { instance U::\"a\" in M::G::\"g\"; }" (uidIn ["N"] "U" "a"))
        (some [uidIn ["M"] "G" "g"])⟩,
    test "a reference in a value is resolved as a parent" ⟨λ _ =>
      checkEq ((attrOf "namespace N { instance U::\"a\" = { r: G::\"g\" }; } instance G::\"g\";"
        (uidIn ["N"] "U" "a") "r")) (some (.prim (.entityUID (uid "G" "g"))))⟩,
    test "a type that is declared in a later block resolves a reference" ⟨λ _ =>
      checkEq (ancestorsOf
        "namespace N { instance U::\"a\" in G::\"g\"; } namespace N { instance G::\"g\"; }"
        (uidIn ["N"] "U" "a")) (some [uidIn ["N"] "G" "g"])⟩,
    test "a declaration is declared by the name of its block even when it is invalid elsewhere" ⟨λ _ =>
      checkEq (uidsOf "namespace in { instance A::U::\"a\"; }") (some [uidIn ["A"] "U" "a"])⟩,
    test "two equal declarations give one entity" ⟨λ _ =>
      checkEq (uidsOf "instance A::\"a\" { x: 1 }; instance A::\"a\" { x: 1 };") (some [uid "A" "a"])⟩,
    test "a key repeated in the attributes and the tags is accepted" ⟨λ _ =>
      checkEq (kind (read "instance U::\"1\" = { a: 1 } tags { a: 1 };")) "ok"⟩
  ]

/-- A text of `n` declarations, each with a parent. -/
private def manyDeclarations (n : Nat) : String :=
  String.join ((List.range n).map fun i => s!"instance U::\"{i}\" in G::\"g\" = \{ a: [1, 2] };\n")

/-- A set nested `n` levels. -/
private def nestedSets (n : Nat) : String :=
  "instance U::\"1\" = { a: " ++ "".pushn '[' n ++ "".pushn ']' n ++ " };"

/-- `n` nested records. -/
private def nestedRecords (n : Nat) : String :=
  "instance U::\"1\" = { a: " ++ String.join (List.replicate n "{ k: ") ++ "1" ++ "".pushn '}' n ++ " };"

def testsForSize : TestSuite IO :=
  suite "Cedar.Api.Entities.fromCedarStr?: large texts"
  [
    test "2000 declarations" ⟨λ _ =>
      checkEq (kind (read (manyDeclarations 2000))) "ok"⟩,
    test "50000 declarations are parsed" ⟨λ _ =>
      checkEq (parseDocument? (manyDeclarations 50000)).isSome true⟩,
    test "sets nested 1000 levels" ⟨λ _ => checkEq (kind (read (nestedSets 1000))) "ok"⟩,
    test "records nested 1000 levels" ⟨λ _ => checkEq (kind (read (nestedRecords 1000))) "ok"⟩,
    test "a long chain of parents" ⟨λ _ =>
      checkEq (kind (read (String.join ((List.range 300).map fun i =>
        s!"instance U::\"{i}\" in U::\"{i + 1}\";\n")))) "ok"⟩,
    test "a long cycle of parents" ⟨λ _ =>
      checkEq (kind (read (String.join ((List.range 300).map fun i =>
        s!"instance U::\"{i}\" in U::\"{(i + 1) % 300}\";\n")))) "cycle"⟩
  ]

----- Files -----

private def dataDir : System.FilePath := "UnitTest" / "EntityText-test-data"

private def positiveFiles : List String :=
  ["bare_instance", "empty", "empty_collections", "keyword_keys", "namespaces", "numeric_extremes",
   "parents", "photo_app", "record_body", "single_element_collections", "special_entity_ids",
   "string_escapes", "tags", "trailing_commas", "values"]

private def negativeFiles : List String :=
  ["bad_parents", "bare_path_value", "empty_path", "missing_colon", "missing_comma",
   "missing_instance_keyword", "missing_semicolon", "namespace_without_body", "ref_without_id",
   "unclosed_namespace", "unquoted_id", "unterminated_string"]

private def corpusFile (dir name : String) : System.FilePath :=
  dataDir / "corpus" / dir / (s!"{name}.cedarentities" : String)

/-- The corpus files that the grammar accepts but whose entities are not read: a call of the
function `point`, which is not an extension function. -/
private def corpusExtensionErrors : List String := ["trailing_commas"]

private def testParses (accepted : Bool) (path : System.FilePath) : TestCase IO :=
  test s!"{path}: {if accepted then "parsed" else "not parsed"}" ⟨λ _ => do
    let src ← IO.FS.readFile path
    checkEq (parseDocument? src).isSome accepted⟩

private def testCorpusRead (path : System.FilePath) : TestCase IO :=
  let expected := if corpusExtensionErrors.contains (path.fileStem.getD "") then "extension" else "ok"
  test s!"{path}: {expected}" ⟨λ _ => do
    let src ← IO.FS.readFile path
    checkEq (kind (read src)) expected⟩

/-- Each text of a test file of Rust is read as the entities of the JSON file next to it, by
the JSON reader `Cedar.Api.Entities.fromJsonStr?`. -/
private def testFixture (dir : System.FilePath) : TestCase IO :=
  test s!"{dir}: same entities as the JSON file" ⟨λ _ => do
    let src ← IO.FS.readFile (dir / "input.cedarentities")
    let json ← IO.FS.readFile (dir / "expected.json")
    match read src, Cedar.Api.Entities.fromJsonStr? json with
    | .ok es, .ok expected => checkEq es.toSpec expected.toSpec
    | .error e, _ => pure (.error s!"the text was not read: {e.category}")
    | _, .error e => pure (.error s!"the JSON was not read: {e.category}")⟩

private def fixtureNames : List String :=
  ["edge-cases", "extensions", "healthcare-app", "hierarchy", "namespaces", "nested-records",
   "refs-and-sets", "tags"]

def testsForFiles : TestSuite IO :=
  suite "Cedar.Api.Entities.fromCedarStr?: files"
    ((positiveFiles.map fun n => testParses true (corpusFile "positive" n))
      ++ (negativeFiles.map fun n => testParses false (corpusFile "negative" n))
      ++ (positiveFiles.map fun n => testCorpusRead (corpusFile "positive" n))
      ++ (fixtureNames.map fun n => testFixture (dataDir / "testfiles" / System.FilePath.mk n)))

def tests : List (TestSuite IO) := [testsForKinds, testsForValues, testsForSize, testsForFiles]

end UnitTest.EntityText
