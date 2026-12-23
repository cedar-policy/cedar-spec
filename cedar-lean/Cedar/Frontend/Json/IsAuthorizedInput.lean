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
public import Cedar.Frontend.PolicyText
public import Cedar.Frontend.Parsers.PolicyParser
public import Cedar.Frontend.Json.Value
public import Cedar.Frontend.Json.Request
public import Cedar.Frontend.Json.Entities

/-!
# The input of the JSON interface

Cedar's JSON interface (`cedar_policy::ffi` in Rust, which `cedar-wasm` exposes to JavaScript)
takes all the inputs of an authorization in one JSON document, and returns a decision with its
diagnostics, or an error. The policies in the document are in the Cedar text format; the request,
the context and the entities are in their JSON formats. This file specifies which documents are
accepted and how they are read into an `IsAuthorizedInput`. `Cedar.Api.JsonInterface.isAuthorized`
builds the types of `Cedar.Api` from it and evaluates it. The interface is differentially tested
against Rust's `is_authorized_json_str` (`cedar-drt/fuzz/fuzz_targets/is-authorized-json-drt.rs`),
which defines the documents it accepts. The document is

```
{ "principal": <EntityUid>, "action": <EntityUid>, "resource": <EntityUid>, "context": <record>,
  "policies": { "staticPolicies": <string | array | object>,
                "templates": <object>, "templateLinks": <array> },
  "entities": <array of entities>,
  "schema": <string | object>?, "validateRequest": <bool>? }
```

`principal`, `action`, `resource` and `context` are read as in `Cedar.Frontend.Json.Request`, and
`entities` as in `Cedar.Frontend.Json.Entities`. `staticPolicies` is the text of a set of policies,
read by `Cedar.Frontend.parsePolicies?` (the verified policy parser `PolicyParser.parseStr`, after
`normalizeSpaces`) and translated by `Cst.Policies.toPolicies?`, or an object from policy ids to
the text of one policy. The entities
read here have `ancestors` equal to the parents. The transitive closure of the entities and the
check that the policy ids are distinct are done by `Cedar.Api`, as in Rust.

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

The errors are of three kinds:
- `malformed`: the text does not have the shape of the document. `is_authorized_json_str`
  returns a `serde_json::Error` and there is no answer. This includes an unknown key at the
  top level, a missing required key, a duplicate key anywhere, and a value of the wrong JSON type
  for `validateRequest` and `policies`.
- `failure`: the document has the right shape but one of its components is invalid (an entity uid, the
  context, the entities, or the policies). Rust returns `AuthorizationAnswer::Failure`. This
  includes a component with `null` or the removed `__expr` escape, which `Cedar.Frontend.Json.Value`
  rejects with its error `unsupported`: Rust rejects them too, so they are in the model. It also
  includes a partial value (`{"__extn": {"fn": "unknown", ...}}`), which is read as a call of a
  function that does not exist, as in Rust without the feature `partial-eval`.
- `unsupported`: the document is outside the model, as listed above.

The messages are not specified. In a successful answer, Rust reports an error for each policy that
fails to evaluate, with a message. The specification gives the set of ids of those policies
(`Response.erroringPolicies`), and not the messages.
-/

namespace Cedar.Frontend.Json

open Cedar.Data
open Cedar.Spec
open Lean (Json)

public inductive InputError where
  /-- The text is not the JSON of an `IsAuthorizedInput`. -/
  | malformed (msg : String)
  /-- A component of the document is invalid. -/
  | failure (msg : String)
  /-- The document is outside of what is specified. -/
  | unsupported (msg : String)

public abbrev InputResult (α) := Except InputError α

/-- A stable name for the kind of error, used by differential testing. -/
public def InputError.category : InputError → String
  | .malformed _ => "malformed"
  | .failure _ => "failure"
  | .unsupported _ => "unsupported"

public def InputError.message : InputError → String
  | .malformed m | .failure m | .unsupported m => m

/-- A `JsonError` in a component of the document. Every one is a `failure`, also the `JsonError`
`unsupported` (`null` and `__expr`), since Rust rejects those inputs with
`AuthorizationAnswer::Failure`. -/
def InputError.ofJson (e : JsonError) : InputError :=
  .failure s!"{e.category}: {e.message}"

----- Shape of the document -----

def topLevelKeys : List String :=
  ["principal", "action", "resource", "context", "schema", "validateRequest", "policies", "entities"]

def requiredKeys : List String :=
  ["principal", "action", "resource", "context", "policies", "entities"]

def policySetKeys : List String := ["staticPolicies", "templates", "templateLinks"]

def templateLinkKeys : List String := ["templateId", "newId", "values"]

/-- Fails with `malformed` if the object has a key outside of `allowed`. -/
def checkKeys (what : String) (allowed : List String) (kvs : List (String × Json)) :
    InputResult Unit :=
  match kvs.find? (λ (k, _) => !allowed.contains k) with
  | some (k, _) => .error (.malformed s!"unknown field `{k}` in {what}")
  | none => .ok ()

def checkRequired (what : String) (required : List String) (kvs : List (String × Json)) :
    InputResult Unit :=
  match required.find? (λ k => (field? kvs k).isNone) with
  | some k => .error (.malformed s!"missing field `{k}` in {what}")
  | none => .ok ()

/-- A template link is `{"templateId": String, "newId": String, "values": {SlotId: _}}`, where a
slot id is `?principal` or `?resource`, as `TemplateLink` is declared in Rust. -/
def checkTemplateLink (j : Json) : InputResult Unit :=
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
def checkPolicySet (j : Json) : InputResult Unit :=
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

/-- Checks the shape of the document, as `AuthorizationCall` is declared in Rust. The components
`principal`, `action`, `resource`, `context`, `entities` and `schema` can be any JSON here. -/
def checkInput (j : Json) : InputResult Unit :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    checkKeys "the document" topLevelKeys kvl
    checkRequired "the document" requiredKeys kvl
    match field? kvl "validateRequest" with
    | none | some (.bool _) => pure ()
    | some _ => throw (.malformed "`validateRequest` must be a boolean")
    match field? kvl "policies" with
    | some p => checkPolicySet p
    | none => pure ()
  | _ => .error (.malformed "the document must be a JSON object")

----- Policies -----

/-- Reads the text of policies, without ids. -/
def parsePolicyText (src : String) : InputResult Policies :=
  match parsePolicies? src with
  | some ps => .ok ps
  | none => .error (.failure "the text is not a list of policies that translate")

/-- Parses the text of exactly one policy, and gives it the id `id`. -/
def parseOnePolicy (id : String) (src : String) : InputResult Policy := do
  match ← parsePolicyText src with
  | [p] => .ok { p with id := id }
  | _ => .error (.failure s!"the text with id `{id}` is not exactly one policy")

/-- Reads `staticPolicies`. -/
def decodeStaticPolicies (j : Json) : InputResult Policies :=
  match j with
  | .str src => Frontend.namePolicies <$> parsePolicyText src
  | .arr a =>
    if a.isEmpty then .ok []
    else .error (.unsupported "an array of policies")
  | .obj kvs => kvs.toList.mapM λ (id, p) =>
      match p with
      | .str src => parseOnePolicy id src
      | _ => .error (.unsupported "a policy in the JSON policy format")
  | _ => .error (.malformed "`staticPolicies` must be a string, an array or an object")

/-- Reads the policy set of a document whose shape was checked by `checkPolicySet`. -/
def decodePolicySet (j : Json) : InputResult Policies :=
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

----- The input -----

/-- The inputs of an authorization, as read from the document: the entities and the policies are as
written in it, and are not yet the types of `Cedar.Api`. -/
public structure IsAuthorizedInput where
  request : Request
  policies : Policies
  entities : Entities

/-- Reads the inputs from the document, assuming that `checkInput` succeeded on it. -/
def decodeInput (j : Json) : InputResult IsAuthorizedInput :=
  match j with
  | .obj kvs => do
    let kvl := kvs.toList
    let get (k : String) : InputResult Json :=
      match field? kvl k with
      | some v => .ok v
      | none => .error (.malformed s!"missing field `{k}`")
    match field? kvl "schema" with
    | none | some .null => pure ()
    | some _ => throw (.unsupported "a schema")
    let principal ← (decodeUid (← get "principal")).mapError InputError.ofJson
    let action ← (decodeUid (← get "action")).mapError InputError.ofJson
    let resource ← (decodeUid (← get "resource")).mapError InputError.ofJson
    let context ← (decodeContext (← get "context")).mapError InputError.ofJson
    let entities ← (entitiesOfJson (← get "entities")).mapError InputError.ofJson
    let policies ← decodePolicySet (← get "policies")
    .ok { request := { principal, action, resource, context }, policies, entities }
  | _ => .error (.malformed "the document must be a JSON object")

/-- Reads the inputs from the JSON value of the document. -/
public def inputOfJson (j : Json) : InputResult IsAuthorizedInput := do
  checkInput j
  decodeInput j

/-- Reads the inputs from the text of the document. -/
public def parseIsAuthorizedInput (s : String) : InputResult IsAuthorizedInput := do
  let s ← (prepareText s).mapError (λ e => .malformed s!"{e.category}: {e.message}")
  match Json.parse s with
  | .ok j => inputOfJson j
  | .error e => .error (.malformed s!"json: {e}")

end Cedar.Frontend.Json
