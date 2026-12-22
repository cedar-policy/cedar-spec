/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

//! Differential test of the `isAuthorized` function of the JSON API, without a schema: Rust's
//! `cedar_policy::ffi::is_authorized_json_str` against Lean's
//! `Cedar.Api.JsonInterface.isAuthorized`.
//!
//! Both sides take the text of an `AuthorizationCall`. Rust has three outcomes: a
//! `serde_json::Error` (the text is not an `AuthorizationCall`), an `AuthorizationAnswer::Failure`,
//! and an `AuthorizationAnswer::Success`. They correspond to the Lean errors `malformed` and
//! `failure`, and to a response. When both sides succeed, the decision, the ids of the determining
//! policies and the ids of the policies with an error must be equal. Lean does not specify the error
//! messages. Lean rejects with `unsupported` what its specification leaves out (see
//! `Cedar/Frontend/Json/IsAuthorizedInput.lean`), and the target does not compare those calls.
//!
//! Most inputs are a well-formed call built from the generated hierarchy, policy and requests of
//! the ABAC fuzz targets, in which each field is sometimes dropped, replaced by arbitrary JSON, or
//! given another form, and which sometimes has an extra key. An eighth of the texts then get a few
//! small edits. The others are the raw fuzzer string or an arbitrary JSON document.
#![no_main]

use cedar_drt::logger::initialize_log;
use cedar_drt_inner::{
    abac,
    fuzz_target,
    json_text::{mutate, write_arbitrary_json, write_hierarchy},
};
use cedar_lean_ffi::{CedarLeanFfi, FfiError};
use cedar_policy::{Decision, EntityUid, PolicyId, Request};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::{debug, info, warn};
use std::collections::HashSet;

/// Input expected by this fuzz target
#[derive(Debug, Clone)]
pub struct FuzzTargetInput {
    /// the JSON text of the call, which is usually not a valid call
    pub json: String,
}

/// The ways to write `staticPolicies`.
fn write_static_policies(
    u: &mut Unstructured<'_>,
    text: &str,
    out: &mut String,
) -> arbitrary::Result<()> {
    let string = serde_json::Value::String(text.to_string()).to_string();
    match u.int_in_range(0..=17)? {
        0 => out.push_str(&format!("[{string}]")),
        1 => out.push_str("[]"),
        2 => out.push_str("{\"p\":{\"effect\":\"permit\"}}"),
        3 => out.push('1'),
        4 => write_arbitrary_json(u, out)?,
        5 | 6 => out.push_str(&format!("{{\"p\":{string}}}")),
        7 => out.push_str(&format!("{{\"a\":{string},\"b\":{string}}}")),
        8 => out.push_str(&format!("{{\"a\":{string},\"a\":{string}}}")),
        9 => {
            // many policies in the object form
            out.push('{');
            for i in 0..u.int_in_range(0..=24)? {
                if i > 0 {
                    out.push(',');
                }
                out.push_str(&format!("\"id{i}\":{string}"));
            }
            out.push('}');
        }
        _ => out.push_str(&string),
    }
    Ok(())
}

/// Writes the `policies` object: the policies of the call in `staticPolicies`, sometimes with
/// templates or template links, and sometimes with an extra key.
fn write_policies(
    u: &mut Unstructured<'_>,
    text: &str,
    out: &mut String,
) -> arbitrary::Result<()> {
    out.push('{');
    let mut members = 0;
    if !u.ratio(1, 16)? {
        out.push_str("\"staticPolicies\":");
        write_static_policies(u, text, out)?;
        members += 1;
    }
    for (key, forms) in [
        ("templates", ["{}", "{\"t\":\"permit(principal == ?principal, action, resource);\"}", "[]"]),
        (
            "templateLinks",
            [
                "[]",
                "[{\"templateId\":\"t\",\"newId\":\"n\",\"values\":{\"?principal\":{\"type\":\"User\",\"id\":\"a\"}}}]",
                "{}",
            ],
        ),
    ] {
        if u.ratio(1, 8)? {
            if members > 0 {
                out.push(',');
            }
            members += 1;
            out.push_str(&format!("\"{key}\":{}", u.choose(&forms)?));
        }
    }
    if u.ratio(1, 16)? {
        if members > 0 {
            out.push(',');
        }
        out.push_str("\"other\":1");
    }
    out.push('}');
    Ok(())
}

/// Writes a member of the call: the valid `value`, sometimes dropped (when `droppable`) and
/// sometimes replaced by arbitrary JSON.
fn write_member(
    u: &mut Unstructured<'_>,
    members: &mut usize,
    key: &str,
    value: &serde_json::Value,
    out: &mut String,
) -> arbitrary::Result<()> {
    if u.ratio(1, 24)? {
        return Ok(());
    }
    if *members > 0 {
        out.push(',');
    }
    *members += 1;
    out.push_str(&format!("\"{key}\":"));
    if u.ratio(1, 16)? {
        write_arbitrary_json(u, out)
    } else {
        out.push_str(&value.to_string());
        Ok(())
    }
}

/// Writes a call from the generated input.
fn write_call(
    u: &mut Unstructured<'_>,
    input: &abac::FuzzTargetInput<false>,
    out: &mut String,
) -> arbitrary::Result<()> {
    let request = Request::from(u.choose(&input.requests)?.clone());
    let uid = |u: Option<&cedar_policy::EntityUid>| {
        u.and_then(|u| u.to_json_value().ok())
            .unwrap_or(serde_json::Value::Null)
    };
    let context = request
        .context()
        .and_then(|c| c.to_json_value().ok())
        .unwrap_or(serde_json::Value::Null);
    let entities = input
        .entities
        .to_json_value()
        .unwrap_or(serde_json::Value::Null);
    let policy_text = input.policy.clone().link_to_static().to_string();
    let copies = u.int_in_range(1..=3)?;
    let text = vec![policy_text; copies].join("\n");

    out.push('{');
    let mut members = 0;
    write_member(u, &mut members, "principal", &uid(request.principal()), out)?;
    write_member(u, &mut members, "action", &uid(request.action()), out)?;
    write_member(u, &mut members, "resource", &uid(request.resource()), out)?;
    write_member(u, &mut members, "context", &context, out)?;
    write_member(u, &mut members, "entities", &entities, out)?;
    if !u.ratio(1, 24)? {
        if members > 0 {
            out.push(',');
        }
        members += 1;
        out.push_str("\"policies\":");
        write_policies(u, &text, out)?;
    }
    if u.ratio(1, 8)? {
        let extra = u.choose(&[
            "\"validateRequest\":true",
            "\"validateRequest\":false",
            "\"validateRequest\":1",
            "\"schema\":null",
            "\"schema\":\"entity User;\"",
            "\"schema\":{}",
            "\"schema\":1",
            "\"extra\":1",
        ])?;
        if members > 0 {
            out.push(',');
        }
        out.push_str(extra);
    }
    out.push('}');
    Ok(())
}

/// Policy bodies for the hierarchy mode. `{p}`, `{a}` and `{r}` are replaced by entity uids of the
/// generated hierarchy, and `{q}` by another one.
const HIERARCHY_POLICIES: &[&str] = &[
    "permit(principal in {p}, action, resource);",
    "permit(principal, action in {a}, resource);",
    "permit(principal, action in [{a}, {q}], resource);",
    "permit(principal, action, resource in {r});",
    "permit(principal == {p}, action == {a}, resource == {r});",
    "permit(principal is User in {p}, action, resource);",
    "permit(principal, action, resource) when { principal in resource };",
    "permit(principal, action, resource) when { resource in principal };",
    "forbid(principal, action, resource) when { action in principal };",
    "forbid(principal, action, resource) unless { principal in {q} };",
    "permit(principal, action, resource) when { principal in [{p}, {q}] };",
    "permit(principal, action, resource) when { {p} in {q} && {q} in {r} };",
    "permit(principal, action, resource) when { principal in resource && resource in {q} && !(principal in {q}) };",
    "permit(principal, action, resource) when { principal is Group && principal in {q} };",
    "permit(principal, action, resource) when { principal has a && principal.a == 1 };",
    "permit(principal, action, resource) when { principal.a.b == 1 };",
    "permit(principal, action, resource) when { principal.a == decimal(\"1.5\") };",
    "permit(principal, action, resource) when { context has x && context.x in principal };",
];

/// Writes a call whose entities come from [`write_hierarchy`] (cycles of several lengths, chains,
/// wide fan-out, action entities, parents that are not entities, one uid used as entity and as
/// parent) and whose policies test membership (`in`) between uids of that hierarchy. The request
/// and the policies use uids of the hierarchy. This mode is used for a third of the inputs, and
/// for all of them if `DRT_HIERARCHY_ONLY` is set.
fn write_hierarchy_call(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    let mut entities = String::new();
    let pool = write_hierarchy(u, &mut entities)?;
    // The JSON object and the Cedar text of a pool element, or of a uid outside the hierarchy.
    let pick = |u: &mut Unstructured<'_>| -> arbitrary::Result<(String, String)> {
        let (ty, id) = if u.ratio(1, 16)? {
            ("Ghost", "g".to_string())
        } else {
            let (ty, id) = u.choose(&pool)?;
            (*ty, id.clone())
        };
        let json = serde_json::json!({"type": ty, "id": id});
        let text = EntityUid::from_json(json.clone())
            .map(|e| e.to_string())
            .unwrap_or_else(|_| "User::\"a\"".to_string());
        Ok((json.to_string(), text))
    };
    let (pj, pt) = pick(u)?;
    let (aj, at) = pick(u)?;
    let (rj, rt) = pick(u)?;
    let (_, qt) = pick(u)?;
    let mut text = String::new();
    for _ in 0..u.int_in_range(1..=4)? {
        text.push_str(
            &u.choose(HIERARCHY_POLICIES)?
                .replace("{p}", &pt)
                .replace("{a}", &at)
                .replace("{r}", &rt)
                .replace("{q}", &qt),
        );
        text.push('\n');
    }
    let string = serde_json::Value::String(text).to_string();
    let static_policies = if u.ratio(1, 2)? {
        format!("{{\"p\":{string}}}")
    } else {
        string
    };
    let context = if u.ratio(1, 2)? {
        format!("{{\"x\":{{\"type\":{},\"id\":{}}}}}", "\"User\"", "\"a\"")
    } else {
        "{}".to_string()
    };
    out.push_str(&format!(
        "{{\"principal\":{pj},\"action\":{aj},\"resource\":{rj},\"context\":{context},\"entities\":{entities},\"policies\":{{\"staticPolicies\":{static_policies}}}}}"
    ));
    Ok(())
}

impl<'a> Arbitrary<'a> for FuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let mut json = String::new();
        if std::env::var_os("DRT_HIERARCHY_ONLY").is_some() || u.ratio(1, 3)? {
            write_hierarchy_call(u, &mut json)?;
            return Ok(Self { json });
        }
        match u.int_in_range(0..=15)? {
            // the raw string, which libFuzzer mutates byte by byte
            0 => {
                return Ok(Self {
                    json: u.arbitrary()?,
                });
            }
            1 => write_arbitrary_json(u, &mut json)?,
            _ => {
                let input = abac::FuzzTargetInput::<false>::arbitrary(u)?;
                write_call(u, &input, &mut json)?;
            }
        }
        if u.ratio(1, 8)? {
            json = mutate(u, json)?;
        }
        Ok(Self { json })
    }

    fn try_size_hint(
        depth: usize,
    ) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
        abac::FuzzTargetInput::<false>::try_size_hint(depth)
    }
}

/// What Rust did with the call.
#[derive(Debug)]
enum RustOutcome {
    /// `is_authorized_json_str` returned a `serde_json::Error`
    Malformed(String),
    /// `AuthorizationAnswer::Failure`
    Failure(String),
    /// `AuthorizationAnswer::Success`
    Success {
        decision: Decision,
        reason: HashSet<PolicyId>,
        errors: HashSet<PolicyId>,
    },
}

fn rust_authorize(json: &str) -> RustOutcome {
    let answer = match cedar_policy::ffi::is_authorized_json_str(json) {
        Ok(a) => a,
        Err(e) => return RustOutcome::Malformed(e.to_string()),
    };
    let answer: serde_json::Value = serde_json::from_str(&answer).expect("answer is JSON");
    let ids = |v: &serde_json::Value, project: fn(&serde_json::Value) -> &serde_json::Value| {
        v.as_array()
            .expect("an array")
            .iter()
            .map(|e| PolicyId::new(project(e).as_str().expect("a policy id")))
            .collect::<HashSet<_>>()
    };
    match answer["type"].as_str() {
        Some("failure") => RustOutcome::Failure(answer["errors"].to_string()),
        Some("success") => {
            let response = &answer["response"];
            let decision = match response["decision"].as_str() {
                Some("allow") => Decision::Allow,
                Some("deny") => Decision::Deny,
                _ => panic!("unexpected decision in {answer}"),
            };
            RustOutcome::Success {
                decision,
                reason: ids(&response["diagnostics"]["reason"], |e| e),
                errors: ids(&response["diagnostics"]["errors"], |e| &e["policyId"]),
            }
        }
        _ => panic!("unexpected answer {answer}"),
    }
}

/// True if the call gives a struct (the call, `policies`, or a template link) or an entity uid as
/// a JSON array. Rust derives `Deserialize` for these types with serde, and serde reads a struct
/// from a sequence of its fields in order, and `TypeAndId` from `["Type", "id"]`. This is an
/// artifact of the derive. It is not part of the documented format, and Lean does not accept it.
fn uses_serde_seq_form(json: &str) -> bool {
    let Ok(call) = serde_json::from_str::<serde_json::Value>(json) else {
        return false;
    };
    let is_arr = |v: Option<&serde_json::Value>| matches!(v, Some(serde_json::Value::Array(_)));
    let serde_json::Value::Object(call) = &call else {
        return call.is_array();
    };
    let uid_is_arr = |k: &str| {
        let uid = call.get(k);
        is_arr(uid) || is_arr(uid.and_then(|u| u.get("__entity")))
    };
    let policies = call.get("policies");
    uid_is_arr("principal")
        || uid_is_arr("action")
        || uid_is_arr("resource")
        || is_arr(policies)
        || policies
            .and_then(|p| p.get("templateLinks"))
            .and_then(|l| l.as_array())
            .is_some_and(|ls| ls.iter().any(|l| l.is_array()))
}

/// Known differences between Rust and Lean. Returns the reason if the disagreement is one of them.
///
/// - Partial values. Lean does not model them (see `Cedar.Frontend.Json.Value`), so Lean rejects
///   a call that contains `unknown` where Rust accepts it, and the reverse.
/// - Rust reads structs and entity uids from JSON arrays, see `uses_serde_seq_form`.
fn known_difference(json: &str) -> Option<&'static str> {
    if json.contains("unknown") {
        return Some("partial values are not modeled in Lean");
    }
    if uses_serde_seq_form(json) {
        return Some("Rust reads a struct from a JSON array (serde derive); Lean does not");
    }
    None
}

fuzz_target!(|input: FuzzTargetInput| {
    initialize_log();
    let engine = CedarLeanFfi::new();

    let rust = rust_authorize(&input.json);
    let lean = engine.is_authorized_json(&input.json);
    debug!("input: {:?}\nRust: {:?}\nLean: {:?}", input.json, rust, lean);

    let mismatch = |what: &str| -> ! {
        panic!(
            "{what}\nInput: {:?}\nRust: {rust:?}\nLean: {lean:?}",
            input.json
        )
    };
    match (&rust, &lean) {
        (_, Err(FfiError::LeanBackendError(msg))) if msg.starts_with("unsupported:") => {
            info!("not compared: Lean does not specify this call ({msg})");
        }
        (RustOutcome::Malformed(_), Err(FfiError::LeanBackendError(msg)))
            if msg.starts_with("malformed:") => {}
        (RustOutcome::Failure(_), Err(FfiError::LeanBackendError(msg)))
            if msg.starts_with("failure:") => {}
        (
            RustOutcome::Success {
                decision,
                reason,
                errors,
            },
            Ok(response),
        ) => {
            if *decision != response.decision()
                || reason != response.determining_policies()
                || errors != response.erroring_policies()
            {
                match known_difference(&input.json) {
                    Some(why) => warn!("known difference: {why}"),
                    None => mismatch("Rust and Lean read different responses"),
                }
            }
        }
        (_, Err(FfiError::LeanBackendError(msg))) => match known_difference(&input.json) {
            Some(why) => warn!("known difference: {why}"),
            None => mismatch(&format!("Rust and Lean disagree on the outcome ({msg})")),
        },
        (_, Err(e)) => panic!("Lean failed to run: {e}\nInput: {:?}", input.json),
        (_, Ok(_)) => match known_difference(&input.json) {
            Some(why) => warn!("known difference: {why}"),
            None => mismatch("Lean accepts a call that Rust rejects"),
        },
    }
});
