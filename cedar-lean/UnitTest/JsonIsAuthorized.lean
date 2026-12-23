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
import Cedar.Api
import Cedar.Spec
import UnitTest.Run

/-! Unit tests for `Cedar.Api.JsonInterface.isAuthorized` in `Cedar/Api/JsonInterface.lean`. -/

namespace UnitTest.JsonIsAuthorized

open Cedar.Data
open Cedar.Spec
open Cedar.Frontend.Json

/-- Summary of the result: `allow`/`deny` with the reasons and the erroring policies, or the
category of the error. -/
private def summary : InputResult Response → String
  | .ok r =>
    s!"{if r.decision == .allow then "allow" else "deny"} {r.determiningPolicies.toList} {r.erroringPolicies.toList}"
  | .error e => e.category

private def testCall (name : String) (input : String) (expected : String) : TestCase IO :=
  test name ⟨λ _ => checkEq (summary (Cedar.Api.JsonInterface.isAuthorized input)) expected⟩

private def str (s : String) : String := (Lean.Json.str s).compress

private def alice := "{\"type\":\"User\",\"id\":\"alice\"}"
private def view := "{\"type\":\"Action\",\"id\":\"view\"}"
private def photo := "{\"type\":\"Photo\",\"id\":\"p\"}"

/-- A call with the given `policies` object, `entities` array, and extra fields (starting with a comma). -/
private def call (policies : String) (entities : String := "[]") (context : String := "{}")
    (extra : String := "") : String :=
  s!"\{\"principal\":{alice},\"action\":{view},\"resource\":{photo},\"context\":{context},\"entities\":{entities},\"policies\":{policies}{extra}}"

private def withText (text : String) : String := s!"\{\"staticPolicies\":{str text}}"

def testsForDecisions :=
  suite "isAuthorized decisions"
  [
    testCall "empty policy set denies" (call "{}") "deny [] []",
    testCall "permit all" (call (withText "permit(principal, action, resource);")) "allow [policy0] []",
    testCall "ids follow the order in the text"
      (call (withText "permit(principal, action, resource) when { false };
                       permit(principal == User::\"alice\", action, resource);"))
      "allow [policy1] []",
    testCall "forbid overrides permit"
      (call (withText "permit(principal, action, resource); forbid(principal, action, resource);"))
      "deny [policy1] []",
    testCall "evaluation error is reported, and the policy does not apply"
      (call (withText "permit(principal, action, resource) when { context.x == 1 };"))
      "deny [] [policy0]",
    testCall "context attribute"
      (call (withText "permit(principal, action, resource) when { context.x == 1 };") (context := "{\"x\":1}"))
      "allow [policy0] []",
    testCall "entity attribute"
      (call (withText "permit(principal, action, resource) when { principal.admin };")
        (entities := "[{\"uid\":" ++ alice ++ ",\"attrs\":{\"admin\":true},\"parents\":[]}]"))
      "allow [policy0] []",
    testCall "`in` uses the transitive closure of the parents"
      (call (withText "permit(principal in Group::\"g\", action, resource);")
        (entities := "[{\"uid\":" ++ alice ++ ",\"attrs\":{},\"parents\":[{\"type\":\"Group\",\"id\":\"h\"}]},"
          ++ "{\"uid\":{\"type\":\"Group\",\"id\":\"h\"},\"attrs\":{},\"parents\":[{\"type\":\"Group\",\"id\":\"g\"}]}]"))
      "allow [policy0] []",
    testCall "policies given as an object use their key as id"
      (call ("{\"staticPolicies\":{\"p\":" ++ str "permit(principal, action, resource);" ++ "}}"))
      "allow [p] []",
    testCall "`validateRequest` is accepted" (call "{}" (extra := ",\"validateRequest\":false"))
      "deny [] []",
    testCall "a null schema is the same as no schema" (call "{}" (extra := ",\"schema\":null"))
      "deny [] []",
    testCall "an empty array of policies" (call "{\"staticPolicies\":[]}") "deny [] []",
    testCall "a no-break space separates tokens, as in Rust"
      (call (withText "permit(principal,\u00a0action, resource);\u3000")) "allow [policy0] []",
    testCall "a no-break space in a policy of the object form"
      (call ("{\"staticPolicies\":{\"p\":" ++ str "\u00a0permit(principal, action, resource);" ++ "}}"))
      "allow [p] []"
  ]

def testsForErrors :=
  suite "isAuthorized errors"
  [
    testCall "a type annotation on a scope variable is rejected, as in Rust"
      (call (withText "permit(principal: User, action, resource);")) "failure",
    testCall "not JSON" "{" "malformed",
    testCall "not an object" "[]" "malformed",
    testCall "unknown top-level field" (call "{}" (extra := ",\"extra\":1")) "malformed",
    testCall "missing `entities`"
      s!"\{\"principal\":{alice},\"action\":{view},\"resource\":{photo},\"context\":\{},\"policies\":\{}}"
      "malformed",
    testCall "duplicate key in the context" (call "{}" (context := "{\"x\":1,\"x\":2}")) "malformed",
    testCall "`validateRequest` is not a boolean" (call "{}" (extra := ",\"validateRequest\":1")) "malformed",
    testCall "`policies` is not an object" (call "[]") "malformed",
    testCall "unknown field of `policies`" (call "{\"other\":1}") "malformed",
    testCall "`staticPolicies` is a number" (call "{\"staticPolicies\":1}") "malformed",
    testCall "a slot id that is not a slot"
      (call "{\"templateLinks\":[{\"templateId\":\"t\",\"newId\":\"n\",\"values\":{\"?x\":{}}}]}") "malformed",
    testCall "principal is not an entity uid"
      s!"\{\"principal\":1,\"action\":{view},\"resource\":{photo},\"context\":\{},\"entities\":[],\"policies\":\{}}"
      "failure",
    testCall "context is not a record" (call "{}" (context := "1")) "failure",
    testCall "entities is not an array" (call "{}" (entities := "{}")) "failure",
    testCall "duplicate entity uid with different attributes"
      (call "{}" (entities := "[{\"uid\":" ++ alice ++ ",\"attrs\":{\"a\":1},\"parents\":[]},{\"uid\":" ++ alice ++ ",\"attrs\":{\"a\":2},\"parents\":[]}]"))
      "failure",
    -- Rust accepts two equal entities with the same uid (`Entities::from_entities`)
    testCall "duplicate entity uid with equal entities"
      (call "{}" (entities := "[{\"uid\":" ++ alice ++ ",\"attrs\":{},\"parents\":[]},{\"uid\":" ++ alice ++ ",\"attrs\":{},\"parents\":[]}]"))
      "deny [] []",
    testCall "cyclic parents"
      (call "{}" (entities := "[{\"uid\":" ++ alice ++ ",\"attrs\":{},\"parents\":[" ++ alice ++ "]}]"))
      "failure",
    testCall "policy text that does not parse" (call (withText "permit(")) "failure",
    testCall "a template in the static policies"
      (call (withText "permit(principal == ?principal, action, resource);")) "failure",
    testCall "an object entry that is not one policy"
      (call ("{\"staticPolicies\":{\"p\":" ++ str "permit(principal, action, resource); permit(principal, action, resource);" ++ "}}"))
      "failure",
    testCall "a null context is a failure, as in Rust" (call "{}" (context := "null")) "failure",
    testCall "a null attribute is a failure, as in Rust"
      (call "{}" (entities := "[{\"uid\":" ++ alice ++ ",\"attrs\":{\"a\":null},\"parents\":[]}]"))
      "failure",
    testCall "an `__expr` escape in the context is a failure, as in Rust"
      (call "{}" (context := "{\"a\":{\"__expr\":\"1\"}}")) "failure",
    testCall "a schema" (call "{}" (extra := ",\"schema\":\"entity User;\"")) "unsupported",
    testCall "a template"
      (call ("{\"templates\":{\"t\":" ++ str "permit(principal == ?principal, action, resource);" ++ "}}"))
      "unsupported",
    testCall "a policy in the JSON format"
      (call "{\"staticPolicies\":{\"p\":{\"effect\":\"permit\"}}}") "unsupported",
    testCall "an array of policies" (call ("{\"staticPolicies\":[" ++ str "permit(principal, action, resource);" ++ "]}"))
      "unsupported"
  ]

def tests := [testsForDecisions, testsForErrors]

end UnitTest.JsonIsAuthorized
