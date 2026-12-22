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
-/

namespace Cedar.Frontend

/-- Reads the text of a list of static policies. Returns `none` if the text does not lex or parse,
or if a policy does not translate (an invalid scope, effect or condition, or a slot). The ids of the
policies are empty. -/
public def parsePolicies? (src : String) : Option Spec.Policies := do
  let cst ← _root_.PolicyParser.parseStr src
  cst.toPolicies?

/-- Rust names the policies of a text `policy0`, `policy1`, ... in order
(`with_generated_policyids`). -/
public def namePolicies (ps : Spec.Policies) : Spec.Policies :=
  ps.mapIdx λ i p => { p with id := s!"policy{i}" }

end Cedar.Frontend
