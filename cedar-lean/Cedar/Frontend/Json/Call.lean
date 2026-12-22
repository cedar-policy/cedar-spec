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
public import Cedar.Api
public import Cedar.Frontend.Parsers.PolicyParser
public import Cedar.Frontend.Json.Value
public import Cedar.Frontend.Json.Request
public import Cedar.Frontend.Json.Entities

/-!
# Loading the call of the JSON API

This file specifies how the `isAuthorized` function of Cedar's JSON API (`cedar_policy::ffi`,
`AuthorizationCall`, which `cedar-wasm` exposes as `isAuthorized`) reads its input. The function takes
the text of a JSON document and returns either a decision with its diagnostics, or an error. Here
the document is loaded into an `AuthorizationCall`, and `isAuthorizedCall` evaluates it with
`Cedar.Api.isAuthorized`. The document is

```
{ "principal": <EntityUid>, "action": <EntityUid>, "resource": <EntityUid>, "context": <record>,
  "policies": { "staticPolicies": <string | array | object>,
                "templates": <object>, "templateLinks": <array> },
  "entities": <array of entities>,
  "schema": <string | object>?, "validateRequest": <bool>? }
```

`principal`, `action`, `resource` and `context` are read as in `Cedar.Frontend.Json.Request`.
`entities` is read as in `Cedar.Frontend.Json.Entities`, followed by the computation of the
transitive closure of the parents (`Cedar.Api.Entities.fromEntities?`), as `Entities::from_json_value`
does. The result is a `Cedar.Api.Entities`, and the authorizer is only called on those. The policies
are a `Cedar.Api.PolicySet`.
`staticPolicies` is the text of a set of policies, read by the verified policy parser
(`PolicyParser.parseStr`) and translated by `Cst.Policies.toPolicies?`, or an object from policy
ids to the text of one policy. The three inputs are then given to `Cedar.Api.isAuthorized`.

The function is intentionally more restrictive than Rust. Some documents that Rust accepts are an
artifact of how it uses `serde`, or are out of the model, and are rejected with the error
`unsupported`:
- A `schema` that is not `null`. The specification has no schema-directed parsing.
- A non-empty `templates` or `templateLinks`. The translation from the CST of a policy does not
  handle slots yet.
- A policy in the JSON policy format (an object in the `staticPolicies` object or array).
- A non-empty array in `staticPolicies`. Rust gives each policy of an array the id `policy0`,
  so an array of two policies or more is rejected for a duplicate id, and an array of one policy
  is accepted. That is a default of `Policy::parse` that the specification does not reproduce.
- What `Cedar.Frontend.Json.Value` does not model (partial values).

The errors are of three kinds, which correspond to the two ways in which Rust fails:
- `malformed`: the text is not the JSON of an `AuthorizationCall`. `is_authorized_json_str`
  returns a `serde_json::Error` and there is no answer. This includes an unknown key at the
  top level, a missing required key, a duplicate key anywhere, and a value of the wrong JSON type
  for `validateRequest` and `policies`.
- `failure`: the call has the right shape but one of its components is invalid (an entity uid, the
  context, the entities, or the policies). Rust returns `AuthorizationAnswer::Failure`.
- `unsupported`: the call is outside the model, as listed above.

The messages are not specified. In a successful answer, Rust reports an error for each policy that
fails to evaluate, with a message. The specification gives the set of ids of those policies
(`Response.erroringPolicies`), and not the messages.
-/

namespace Cedar.Frontend.Json

open Cedar.Data
open Cedar.Spec
open Lean (Json)

public inductive CallError where
  /-- The text is not the JSON of an `AuthorizationCall`. -/
  | malformed (msg : String)
  /-- A component of the call is invalid. -/
  | failure (msg : String)
  /-- The call is outside of what is specified. -/
  | unsupported (msg : String)

public abbrev CallResult (α) := Except CallError α

/-- A stable name for the kind of error, used by differential testing. -/
public def CallError.category : CallError → String
  | .malformed _ => "malformed"
  | .failure _ => "failure"
  | .unsupported _ => "unsupported"

public def CallError.message : CallError → String
  | .malformed m | .failure m | .unsupported m => m

/-- A `JsonError` in a component of the call. -/
def CallError.ofJson : JsonError → CallError
  | .unsupported m => .unsupported m
  | e => .failure s!"{e.category}: {e.message}"

----- Shape of the call -----

def topLevelKeys : List String :=
  ["principal", "action", "resource", "context", "schema", "validateRequest", "policies", "entities"]

def requiredKeys : List String :=
  ["principal", "action", "resource", "context", "policies", "entities"]

def policySetKeys : List String := ["staticPolicies", "templates", "templateLinks"]

def templateLinkKeys : List String := ["templateId", "newId", "values"]

/-- Fails with `malformed` if the object has a key outside of `allowed`. -/
def checkKeys (what : String) (allowed : List String) (kvs : List (String × Json)) :
    CallResult Unit :=
  match kvs.find? (λ (k, _) => !allowed.contains k) with
  | some (k, _) => .error (.malformed s!"unknown field `{k}` in {what}")
  | none => .ok ()

def checkRequired (what : String) (required : List String) (kvs : List (String × Json)) :
    CallResult Unit :=
  match required.find? (λ k => (field? kvs k).isNone) with
  | some k => .error (.malformed s!"missing field `{k}` in {what}")
  | none => .ok ()

/-- A template link is `{"templateId": String, "newId": String, "values": {SlotId: _}}`, where a
slot id is `?principal` or `?resource`, as `TemplateLink` is declared in Rust. -/
def checkTemplateLink (j : Json) : CallResult Unit :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    checkKeys "a template link" templateLinkKeys kvl
    checkRequired "a template link" templateLinkKeys kvl
    match field? kvl "templateId", field? kvl "newId", field? kvl "values" with
    | some (.str _), some (.str _), some (.obj slots) =>
      if slots.toList.all (λ (k, _) => k == "?principal" || k == "?resource") then .ok ()
      else .error (.malformed "a slot id must be `?principal` or `?resource`")
    | _, _, _ => .error (.malformed "a template link has fields of the wrong type")
  | _ => .error (.malformed "a template link must be an object")

/-- Checks the shape of `policies`, as `PolicySet` is declared in Rust: `staticPolicies` is a
string, an array or an object, `templates` is an object and `templateLinks` is an array of
template links. The elements of an array or of an object can be any JSON here. -/
def checkPolicySet (j : Json) : CallResult Unit :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    checkKeys "`policies`" policySetKeys kvl
    match field? kvl "staticPolicies" with
    | none | some (.str _) | some (.arr _) | some (.obj _) => pure ()
    | some _ => throw (.malformed "`staticPolicies` must be a string, an array or an object")
    match field? kvl "templates" with
    | none | some (.obj _) => pure ()
    | some _ => throw (.malformed "`templates` must be an object")
    match field? kvl "templateLinks" with
    | none => pure ()
    | some (.arr ls) => ls.toList.forM checkTemplateLink
    | some _ => throw (.malformed "`templateLinks` must be an array")
  | _ => .error (.malformed "`policies` must be an object")

/-- Checks the shape of the call, as `AuthorizationCall` is declared in Rust. The components
`principal`, `action`, `resource`, `context`, `entities` and `schema` can be any JSON here. -/
def checkCall (j : Json) : CallResult Unit :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    checkKeys "the call" topLevelKeys kvl
    checkRequired "the call" requiredKeys kvl
    match field? kvl "validateRequest" with
    | none | some (.bool _) => pure ()
    | some _ => throw (.malformed "`validateRequest` must be a boolean")
    match field? kvl "policies" with
    | some p => checkPolicySet p
    | none => pure ()
  | _ => .error (.malformed "the call must be a JSON object")

----- Policies -----

/-- Parses the text of policies, and translates them to `Spec.Policy`, without ids. -/
def parsePolicyText (src : String) : CallResult Policies :=
  match _root_.PolicyParser.parseStr src with
  | none => .error (.failure "the text is not a list of policies")
  | some cst =>
    match cst.toPolicies? with
    | some ps => .ok ps
    | none => .error (.failure "a policy does not translate (invalid scope, effect, condition or slot)")

/-- Rust names the policies of a text `policy0`, `policy1`, ... in order (`with_generated_policyids`). -/
def namePolicies (ps : Policies) : Policies :=
  ps.mapIdx λ i p => { p with id := s!"policy{i}" }

/-- Parses the text of exactly one policy, and gives it the id `id`. -/
def parseOnePolicy (id : String) (src : String) : CallResult Policy := do
  match ← parsePolicyText src with
  | [p] => .ok { p with id := id }
  | _ => .error (.failure s!"the text with id `{id}` is not exactly one policy")

/-- Reads `staticPolicies`. -/
def decodeStaticPolicies (j : Json) : CallResult Policies :=
  match j with
  | .str src => namePolicies <$> parsePolicyText src
  | .arr a =>
    if a.isEmpty then .ok []
    else .error (.unsupported "an array of policies")
  | .obj kvs => kvs.toList.mapM λ (id, p) =>
      match p with
      | .str src => parseOnePolicy id src
      | _ => .error (.unsupported "a policy in the JSON policy format")
  | _ => .error (.malformed "`staticPolicies` must be a string, an array or an object")

/-- Reads the policy set of a call whose shape was checked by `checkPolicySet`. -/
def decodePolicySet (j : Json) : CallResult Policies :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    match field? kvl "templates" with
    | some (.obj t) => if t.isEmpty then pure () else throw (.unsupported "policy templates")
    | _ => pure ()
    match field? kvl "templateLinks" with
    | some (.arr l) => if l.isEmpty then pure () else throw (.unsupported "template links")
    | _ => pure ()
    match field? kvl "staticPolicies" with
    | some p => decodeStaticPolicies p
    | none => .ok []
  | _ => .error (.malformed "`policies` must be an object")

----- The call -----

/-- A decoded call, corresponding to `cedar_policy::ffi::AuthorizationCall` without a schema: the
inputs of `Cedar.Api.isAuthorized`. -/
public structure AuthorizationCall where
  request : Api.Request
  policies : Api.PolicySet
  entities : Api.Entities

/-- Reads the components of a call, assuming that `checkCall` succeeded on it. -/
def decodeCall (j : Json) : CallResult AuthorizationCall :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    let get (k : String) : CallResult Json :=
      match field? kvl k with
      | some v => .ok v
      | none => .error (.malformed s!"missing field `{k}`")
    match field? kvl "schema" with
    | none | some .null => pure ()
    | some _ => throw (.unsupported "a schema")
    let principal ← (decodeUid (← get "principal")).mapError CallError.ofJson
    let action ← (decodeUid (← get "action")).mapError CallError.ofJson
    let resource ← (decodeUid (← get "resource")).mapError CallError.ofJson
    let context ← (decodeContext (← get "context")).mapError CallError.ofJson
    let entities ← (entitiesOfJson (← get "entities")).mapError CallError.ofJson
    let entities ← match Api.Entities.fromEntities? entities with
      | some es => .ok es
      | none => .error (.failure "the parents of the entities have a cycle")
    let policies ← decodePolicySet (← get "policies")
    let policies ← match Api.PolicySet.fromPolicies? policies with
      | some ps => .ok ps
      | none => .error (.failure "two policies have the same id")
    .ok { request := { principal, action, resource, context }, policies, entities }
  | _ => .error (.malformed "the call must be a JSON object")

/-- Reads a call from its JSON value. -/
public def callOfJson (j : Json) : CallResult AuthorizationCall := do
  checkCall j
  decodeCall j

/-- Reads a call from its text. -/
public def parseCall (s : String) : CallResult AuthorizationCall := do
  let s ← (prepareText s).mapError (λ e => .malformed s!"{e.category}: {e.message}")
  match Json.parse s with
  | .ok j => callOfJson j
  | .error e => .error (.malformed s!"json: {e}")

/-- The `isAuthorized` function of the JSON API: loads the call from its text with `parseCall`,
and evaluates it with `Cedar.Api.isAuthorized`. -/
public def isAuthorizedCall (s : String) : CallResult Response := do
  let c ← parseCall s
  .ok (Api.isAuthorized c.request c.policies c.entities)

end Cedar.Frontend.Json
