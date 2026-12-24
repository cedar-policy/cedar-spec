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

The white space between tokens is ASCII white space: U+0009 to U+000D and U+0020. Any other
character outside of a string literal and a comment, including a non-ASCII white space, is an
error. Rust's lexer skips `\s*` (`grammar.lalrpop`), which also matches the non-ASCII characters
with the Unicode property `White_Space`; this specification does not accept them.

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

/-- Reads the text of a list of static policies. Returns `none` if the text does not lex or parse,
or if a policy does not translate (an invalid scope, effect or condition, or a slot). The ids of the policies are empty. -/
public def parsePolicies? (src : String) : Option Spec.Policies := do
  let cst ← _root_.PolicyParser.parseStr src (max 20 (Nat.log2 (src.utf8ByteSize + 1) + 7))
  cst.toPolicies?

/-- Rust names the policies of a text `policy0`, `policy1`, ... in order
(`with_generated_policyids`). -/
public def namePolicies (ps : Spec.Policies) : Spec.Policies :=
  ps.mapIdx λ i p => { p with id := s!"policy{i}" }

end Cedar.Frontend
