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

/-! Unit tests for the generated policy parser (`PolicyParser.parseStr`) composed
    with the CST to AST translation (`Cst.Policies.toPolicies?`). -/

namespace UnitTest.PolicyParser

open Cedar.Spec
open Cedar.Data

/-- Parse and translate `src`. `none` if it does not lex, parse or translate. -/
def parsePolicies (src : String) : Option Policies := do
  let cst ← _root_.PolicyParser.parseStr src
  cst.toPolicies?

private def uid (ty eid : String) : EntityUID := ⟨⟨ty, []⟩, eid⟩

private def alice := uid "User" "alice"
private def admins := uid "Group" "admins"
private def view := uid "Action" "view"
private def photo := uid "Photo" "vacation"

private def request : Request :=
  ⟨alice, view, photo, Map.make [("n", .prim (.int 3)), ("tag", .prim (.string "beach"))]⟩

private def entities : Entities :=
  Map.make [
    (alice, ⟨Map.make [("name", .prim (.string "Alice")), ("age", .prim (.int 30))], Set.make [admins], Map.empty⟩),
    (admins, ⟨Map.empty, Set.empty, Map.empty⟩),
    (view, ⟨Map.empty, Set.empty, Map.empty⟩),
    (photo, ⟨Map.make [("owner", .prim (.entityUID alice))], Set.empty, Map.empty⟩)
  ]

/-- `src` parses and translates to one policy, and that policy evaluates to `expected`
    on `request`. -/
private def testEval (src : String) (expected : Bool) : TestCase IO :=
  test s!"{expected}: {src}" ⟨λ _ =>
    match parsePolicies src with
    | some [p] => checkEq (evaluate p.toExpr request entities) (.ok (.prim (.bool expected)))
    | some ps  => return .error s!"expected one policy, got {ps.length}"
    | none     => return .error "did not parse or translate"⟩

/-- `src` parses and translates to `n` policies. -/
private def testCount (src : String) (n : Nat) : TestCase IO :=
  test s!"{n} policies: {src}" ⟨λ _ => checkEq ((parsePolicies src).map List.length) (some n)⟩

/-- `src` does not lex or parse. -/
private def testSyntaxError (src : String) : TestCase IO :=
  test s!"syntax error: {src}" ⟨λ _ => checkEq (_root_.PolicyParser.parseStr src).isSome false⟩

/-- `src` parses, but the CST to AST translation rejects it. -/
private def testTranslationError (src : String) : TestCase IO :=
  test s!"translation error: {src}" ⟨λ _ =>
    match _root_.PolicyParser.parseStr src with
    | none     => return .error "did not parse"
    | some cst => checkEq cst.toPolicies?.isSome false⟩

/-- `src` parses and translates to exactly `expected`. -/
private def testAst (src : String) (expected : Policies) : TestCase IO :=
  test s!"ast: {src}" ⟨λ _ => checkEq (parsePolicies src) (some expected)⟩

def testsForAst :=
  suite "PolicyParser: translated AST"
  [
    testAst "permit(principal, action, resource);"
      [{ id := "", effect := .permit,
         principalScope := .principalScope .any,
         actionScope := .actionScope .any,
         resourceScope := .resourceScope .any,
         condition := [] }],
    testAst "@id(\"p\") forbid(principal == User::\"alice\", action in [Action::\"view\"], resource is Photo in Photo::\"vacation\") unless { false };"
      [{ id := "", effect := .forbid,
         principalScope := .principalScope (.eq alice),
         actionScope := .actionInAny [view],
         resourceScope := .resourceScope (.isMem ⟨"Photo", []⟩ photo),
         condition := [{ kind := .unless, body := .lit (.bool false) }] }]
  ]

def testsForEval :=
  suite "PolicyParser: evaluation of parsed policies"
  [
    testEval "permit(principal, action, resource);" true,
    testEval "permit(principal == User::\"alice\", action, resource);" true,
    testEval "permit(principal == User::\"bob\", action, resource);" false,
    testEval "permit(principal in Group::\"admins\", action == Action::\"view\", resource is Photo);" true,
    testEval "permit(principal is User in Group::\"admins\", action in [Action::\"edit\", Action::\"view\"], resource);" true,
    testEval "permit(principal, action, resource) when { 1 + 2 * 3 == 7 };" true,
    testEval "permit(principal, action, resource) when { (1 + 2) * 3 == 9 };" true,
    testEval "permit(principal, action, resource) when { 10 - 2 - 3 == 5 };" true,
    testEval "permit(principal, action, resource) when { -3 < 0 && !(1 > 2) };" true,
    testEval "permit(principal, action, resource) when { !!true };" true,
    testEval "permit(principal, action, resource) when { 1 != 1 || 2 >= 2 };" true,
    testEval "permit(principal, action, resource) when { if 1 <= 0 then false else true };" true,
    testEval "permit(principal, action, resource) when { context.n == 3 };" true,
    testEval "permit(principal, action, resource) when { context[\"tag\"] like \"b*h\" };" true,
    testEval "permit(principal, action, resource) when { context has tag && !(context has missing) };" true,
    testEval "permit(principal, action, resource) when { principal.name == \"Alice\" && principal.age > 18 };" true,
    testEval "permit(principal, action, resource) when { resource.owner == principal };" true,
    testEval "permit(principal, action, resource) when { principal in Group::\"admins\" };" true,
    testEval "permit(principal, action, resource) when { principal is User };" true,
    testEval "permit(principal, action, resource) when { [1, 2, 3].contains(2) };" true,
    testEval "permit(principal, action, resource) when { [1, 2].containsAll([2]) && [1].containsAny([3]) };" false,
    testEval "permit(principal, action, resource) when { [].isEmpty() };" true,
    testEval "permit(principal, action, resource) when { {a: 1, \"b c\": {d: true}}[\"b c\"].d };" true,
    testEval "permit(principal, action, resource) when { {a: {b: 1}} has a.b };" true,
    testEval "permit(principal, action, resource) when { ip(\"10.0.0.1\").isInRange(ip(\"10.0.0.0/8\")) };" true,
    testEval "permit(principal, action, resource) when { decimal(\"1.5\").lessThan(decimal(\"2.0\")) };" true,
    testEval "permit(principal, action, resource) when { \"a\\tb\" == \"a\tb\" };" true,
    testEval "permit(principal, action, resource) when { true } unless { false };" true,
    testEval "permit(principal, action, resource) when { true } when { false };" false,
    testEval "// comment\npermit(principal, action, resource) // trailing\n;" true
  ]

def testsForCount :=
  suite "PolicyParser: policy sets"
  [
    testCount "" 0,
    testCount "  // only a comment\n" 0,
    testCount "permit(principal, action, resource); forbid(principal, action, resource);" 2,
    testCount "@a @b(\"x\") permit(principal, action, resource,) when { true };" 1
  ]

def testsForErrors :=
  suite "PolicyParser: rejected inputs"
  [
    testSyntaxError "permit(principal, action, resource)",
    testSyntaxError "permit(principal, action, resource) when { true ;",
    testSyntaxError "permit(principal, action, resource) when { 1 + };",
    testSyntaxError "permit(principal, action, resource) when { \"unterminated };",
    testSyntaxError "permit(principal, action, resource) when { 1 # 2 };",
    -- a type annotation on a scope variable (Rust parses it and rejects it with `TypeConstraints`)
    testSyntaxError "permit(principal: User, action, resource);",
    testSyntaxError "permit(principal, action: Action == Action::\"view\", resource);",
    -- `=` instead of `==` (Rust `InvalidSingleEq`)
    testTranslationError "permit(principal, action, resource) when { 1 = 1 };",
    -- a number literal larger than `2 ^ 64 - 1` (Rust rejects it when it builds the CST); it is not
    -- reduced modulo `2 ^ 64`
    testTranslationError "permit(principal, action, resource) when { 18446744073709551616 == 0 };",
    testTranslationError "permit(principal, action, resource) when { !24693794068965295866 || true };",
    testTranslationError "permit(principal, action, resource) when { -18446744073709551616 == 0 };",
    -- more than four `!` (Rust `UnaryOpLimit`)
    testTranslationError "permit(principal, action, resource) when { !!!!!true };",
    -- templates are not supported yet (Rust parses this one as a template)
    testTranslationError "permit(principal == ?principal, action, resource);",
    testTranslationError "permit(principal, action, resource) when { ?principal == principal };",
    -- not an effect
    testTranslationError "allow(principal, action, resource);",
    -- scope variables out of order
    testTranslationError "permit(action, principal, resource);",
    -- relational operators do not chain
    testTranslationError "permit(principal, action, resource) when { 1 < 2 < 3 };",
    -- not a condition keyword
    testTranslationError "permit(principal, action, resource) whenever { true };",
    -- `if` is a reserved identifier (as in Rust)
    testTranslationError "permit(principal, action, resource) when { {if: 1}.if == 1 };",
    testTranslationError "permit(principal, action, resource) when { context has if.a };",
    -- unknown method
    testTranslationError "permit(principal, action, resource) when { [1].frobnicate() };",
    -- an integer literal of 2^64 or more is rejected (Rust: lexer error); it is not read modulo 2^64
    testTranslationError "permit(principal, action, resource) when { 92233720368547758808 == 1 };",
    testTranslationError "permit(principal, action, resource) when { 18446744073709551616 == 0 };",
    testTranslationError "permit(principal, action, resource) when { -18446744073709551616 == 0 };",
    testTranslationError "permit(principal, action, resource) when { 9223372036854775808 == 1 };",
    testCount "permit(principal, action, resource) when { -9223372036854775808 < 0 };" 1
  ]

/-- `Cedar.Frontend.parsePolicies?` reads `src` as `n` policies. -/
private def testCountText (src : String) (n : Option Nat) : TestCase IO :=
  test s!"{n} policies after normalizeSpaces: {src}" ⟨λ _ =>
    checkEq ((Cedar.Frontend.parsePolicies? src).map List.length) n⟩

/-- `Cedar.Frontend.parsePolicies?` reads `src` as one policy, which evaluates to `expected`. -/
private def testEvalText (src : String) (expected : Bool) : TestCase IO :=
  test s!"{expected} after normalizeSpaces: {src}" ⟨λ _ =>
    match Cedar.Frontend.parsePolicies? src with
    | some [p] => checkEq (evaluate p.toExpr request entities) (.ok (.prim (.bool expected)))
    | _ => return .error "expected one policy"⟩

/-- The characters with the Unicode property `White_Space` separate tokens, as `\s` in Rust's
lexer, and are kept in string literals and comments. -/
def testsForUnicodeSpace :=
  suite "PolicyParser: non-ASCII white space"
  [
    testCountText "\u00a0permit(principal, action, resource);" (some 1),
    testCountText "permit(principal,\u3000action,\u2028resource)\u0085when {\u2000true\u200a};\u205f" (some 1),
    testCountText "permit(principal, action, resource);\u1680\u2029\u202fforbid(principal, action, resource);" (some 2),
    -- U+2028 does not end a comment, in Rust and in Lean
    testCountText "permit(principal, action, resource); // c\u2028forbid(principal, action, resource);" (some 1),
    -- U+200B and U+FEFF do not have the property, and are rejected by Rust's lexer
    testCountText "\u200bpermit(principal, action, resource);" none,
    testCountText "\ufeffpermit(principal, action, resource);" none,
    -- longer than the default bound of `PolicyParser.parseStr` on the number of steps
    test "40000 policies after normalizeSpaces" ⟨λ _ =>
      checkEq ((Cedar.Frontend.parsePolicies?
        (String.join (List.replicate 40000 "permit(principal,action,resource);"))).map List.length)
        (some 40000)⟩,
    -- kept inside a string literal, also after an escaped quote
    testEvalText "permit(principal, action, resource) when { \"a\u00a0b\" == \"a b\" };" false,
    testEvalText "permit(principal, action, resource) when { \"\\\"\u00a0\" like \"\\\"\u00a0\" };" true,
    testEvalText "permit(principal, action, resource) when {\u00a0\"a b\" == \"a b\"\u00a0};" true
  ]

def tests := [testsForAst, testsForEval, testsForCount, testsForErrors, testsForUnicodeSpace]

-- Uncomment for interactive debugging
-- #eval TestSuite.runAll tests

end UnitTest.PolicyParser
