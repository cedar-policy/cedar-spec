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
public import Cedar.Frontend.Cst
public import Cedar.Frontend.Parsers.PolicyParser

/-!
# Policies from text

The text of Cedar policies is read by the verified parser (`PolicyParser.parseStr`) into a CST, and
the CST is translated to `Cedar.Spec.Policy` (`Cst.Policies.toPolicies?`). The result of the
translation has no ids: Rust assigns them when the policies are added to a set.

Before parsing, `normalizeSpaces` replaces by U+0020 every character outside a string literal and
a comment that has the Unicode property `White_Space` and is not ASCII. Rust's lexer skips
`\s*` (`grammar.lalrpop`), and `\s` of Rust's `regex` crate is the Unicode `White_Space`
property: U+0009 to U+000D, U+0020, U+0085, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029,
U+202F, U+205F and U+3000. The lexer of `policy.lig` skips only the ASCII ones, because
LeanParserGenerator 0.1.0 does not build a lexer with a rule for a non-ASCII character next to the
negated classes of the string and comment rules (the check `byteUnicodeValidated` fails). Inside
a string literal and a comment the characters are kept: there they are part of the token, in
Rust and in Lean.

`PolicyParser.parseStr` takes a bound `2 ^ k` on the number of steps of the parser, and fails when
the bound is reached. With its default `k = 20`, a text of about 35,000 copies of
`permit(principal,action,resource);` fails, and Rust accepts it. `parsePolicies?` passes
`k = log2 (n + 1) + 7` for a text of `n` bytes (and at least 20), so the bound is at least 64 steps
per byte. This margin is measured and not proved: the parser needs at most 2 steps per byte on
that text, and at most 16 steps per byte on the nested texts measured (parentheses, sets,
records, negations, `if`, sums and attribute accesses, nested up to 10,000 levels).

Not modeled: the depth limit of `PolicySet::from_str_with_depth_limit`, and the stack overflow
of Rust's recursive translation on deeply nested text.
-/

namespace Cedar.Frontend

/-- Returns true for the characters that have the Unicode property `White_Space` and are not
ASCII. -/
def isNonAsciiSpace (c : Char) : Bool :=
  let n := c.toNat
  n == 0x85 || n == 0xA0 || n == 0x1680 || (0x2000 ≤ n && n ≤ 0x200A) || n == 0x2028 ||
  n == 0x2029 || n == 0x202F || n == 0x205F || n == 0x3000

/-- Where `normalizeSpaces` is in the text: in code (`slash` is true after a `/`), in a string
literal (`esc` is true after a backslash), or in a `//` comment. -/
inductive TextState where
  | code (slash : Bool)
  | str (esc : Bool)
  | comment

/-- Reads one character `c` in the state `st`: returns the state after `c`, and the character
that `normalizeSpaces` writes for `c`. -/
def TextState.step (st : TextState) (c : Char) : TextState × Char :=
  match st with
  | .code slash =>
    if c == '"' then (.str false, c)
    else if c == '/' then (if slash then .comment else .code true, c)
    else if isNonAsciiSpace c then (.code false, ' ')
    else (.code false, c)
  | .str true => (.str false, c)
  | .str false => (if c == '\\' then .str true else if c == '"' then .code false else .str false, c)
  | .comment => (if c == '\n' || c == '\r' then .code false else .comment, c)

/-- Replaces by U+0020 each character outside a string literal and a comment for which
`isNonAsciiSpace` holds, and keeps every other character. A string literal starts and ends with
`"`, and a backslash in it escapes the next character. A comment starts with `//` outside a
string literal and ends before the next `\n` or `\r`. -/
public def normalizeSpaces (src : String) : String :=
  let step (acc : TextState × String) (c : Char) : TextState × String :=
    let (st, c') := acc.1.step c
    (st, acc.2.push c')
  (src.foldl step (.code false, "")).2

/-- Reads the text of a list of static policies, after `normalizeSpaces`. Returns `none` if the
text does not lex or parse, or if a policy does not translate (an invalid scope, effect or
condition, or a slot). The ids of the policies are empty. -/
public def parsePolicies? (src : String) : Option Spec.Policies := do
  let src := normalizeSpaces src
  let cst ← _root_.PolicyParser.parseStr src (max 20 (Nat.log2 (src.utf8ByteSize + 1) + 7))
  cst.toPolicies?

/-- Rust names the policies of a text `policy0`, `policy1`, ... in order
(`with_generated_policyids`). -/
public def namePolicies (ps : Spec.Policies) : Spec.Policies :=
  ps.mapIdx λ i p => { p with id := s!"policy{i}" }

end Cedar.Frontend
