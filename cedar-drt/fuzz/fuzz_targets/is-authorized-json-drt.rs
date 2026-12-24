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
    abac, fuzz_target,
    json_text::{
        has_entity_array_beside_type_or_id, has_non_ascii_space_in_policies, has_unknown_call,
        has_unknown_call_in_policies, mutate,
        near_miss, want_near_miss, write_arbitrary_json, write_extn_value, write_hierarchy,
    },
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
fn write_policies(u: &mut Unstructured<'_>, text: &str, out: &mut String) -> arbitrary::Result<()> {
    out.push('{');
    let mut members = 0;
    if !u.ratio(1, 16)? {
        out.push_str("\"staticPolicies\":");
        write_static_policies(u, text, out)?;
        members += 1;
    }
    for (key, forms) in [
        (
            "templates",
            [
                "{}",
                "{\"t\":\"permit(principal == ?principal, action, resource);\"}",
                "[]",
            ],
        ),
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

/// Expressions of the corner mode: extension values and calls, integer limits and overflow,
/// string escapes and non-ASCII text, `like` patterns, tags, and `has` on quoted attributes.
const CORNER_CONDITIONS: &[&str] = &[
    "context.d == decimal(\"1.5\")",
    "context.d.lessThan(decimal(\"2.0\"))",
    "decimal(\"1.23456\") == decimal(\"1.2345\")",
    "decimal(\"-922337203685477.5808\") == decimal(\"-922337203685477.5808\")",
    "ip(\"192.168.0.1\").isInRange(ip(\"192.168.0.0/16\"))",
    "ip(\"::1\").isLoopback() && ip(\"1.2.3.4\").isIpv4()",
    "ip(\"::ffff:1.2.3.4\") == ip(\"1.2.3.4\")",
    "context.i == ip(\"10.0.0.1\")",
    "datetime(\"2024-01-01T00:00:00Z\").offset(duration(\"1d\")) == datetime(\"2024-01-02\")",
    "duration(\"1h30m\").toMinutes() == 90",
    "datetime(\"1970-01-01\").toTime() == duration(\"0ms\")",
    "-9223372036854775808 < 0",
    "9223372036854775807 + 1 > 0",
    "-(-9223372036854775808) > 0",
    "context.n * 3 > 0",
    "context.n - 9223372036854775807 < 0",
    "context.s like \"*a*b*\"",
    "context.s like \"\\*\"",
    "\"\\u{e9}\" == \"\u{e9}\"",
    "\"a\\0b\" like \"a*\"",
    "context.s == \"\\u{1F600}\"",
    "context.r has \"a b\" && context.r[\"a b\"] == 1",
    "context has \"\\u{e9}\"",
    "principal.hasTag(\"t\") && principal.getTag(\"t\") == 1",
    "principal has a && principal.a == 1",
    "{a: 1, a: 2}.a == 2",
    "[1, 2, 3].contains(context.n) || [1].containsAll([1, 1])",
    "[context.n, 2].containsAny(context.l)",
    "context.l.isEmpty()",
    "(if context.b then 1 else 2) == 1",
    "context.e == principal || context.e in principal",
    "context.e in [principal, resource]",
    "principal is User || principal is N::Action || principal is Action",
    "resource in action || action in resource",
    "1 / 0 == 0",
];

/// Values of the context attributes that the conditions of the corner mode read, as JSON text.
fn write_corner_context(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    const D: &[&str] = &[
        "{\"__extn\":{\"fn\":\"decimal\",\"arg\":\"1.5\"}}",
        "{\"__extn\":{\"fn\":\"decimal\",\"arg\":\"-0.0\"}}",
        "{\"__extn\":{\"fn\":\"decimal\",\"arg\":\"1.50000\"}}",
        "{\"fn\":\"decimal\",\"arg\":\"1.5\"}",
        "\"1.5\"",
    ];
    const I: &[&str] = &[
        "{\"__extn\":{\"fn\":\"ip\",\"arg\":\"10.0.0.1\"}}",
        "{\"__extn\":{\"fn\":\"ip\",\"arg\":\"::ffff:10.0.0.1\"}}",
        "{\"__extn\":{\"fn\":\"ip\",\"arg\":\"10.0.0.1/32\"}}",
        "{\"__extn\":{\"fn\":\"datetime\",\"arg\":\"2024-01-01\"}}",
        "{\"__extn\":{\"fn\":\"duration\",\"arg\":\"1d\"}}",
    ];
    const N: &[&str] = &[
        "0",
        "1",
        "-1",
        "2",
        "9223372036854775807",
        "-9223372036854775808",
        "3074457345618258603",
        "9223372036854775808",
        "1.0",
        "1e2",
        "-0",
    ];
    const S: &[&str] = &[
        "\"ab\"",
        "\"a*b\"",
        "\"*\"",
        "\"\\u00e9\"",
        "\"e\\u0301\"",
        "\"\\ud83d\\ude00\"",
        "\"\\ud83d\"",
        "\"a\\u0000b\"",
        "\"\\n\"",
        "\"\"",
    ];
    const R: &[&str] = &[
        "{\"a b\":1}",
        "{}",
        "{\"a b\":1,\"a b\":2}",
        "{\"\\u00e9\":null}",
    ];
    const L: &[&str] = &["[]", "[1]", "[2,3]", "[[1]]", "[{}]"];
    const E: &[&str] = &[
        "{\"__entity\":{\"type\":\"User\",\"id\":\"a\"}}",
        "{\"type\":\"User\",\"id\":\"a\"}",
        "{\"__entity\":{\"type\":\"Action\",\"id\":\"a\"}}",
        "{\"__entity\":{\"type\":\"Ghost\",\"id\":\"g\"}}",
    ];
    out.push('{');
    let mut first = true;
    for (key, vals) in [
        ("d", D),
        ("i", I),
        ("n", N),
        ("s", S),
        ("r", R),
        ("l", L),
        ("e", E),
        ("b", &["true", "false", "1"][..]),
    ] {
        if u.ratio(1, 6)? {
            continue;
        }
        if !first {
            out.push(',');
        }
        first = false;
        if (key == "d" || key == "i") && u.ratio(1, 3)? {
            // a near-miss of the syntax of the extension type
            out.push_str(&format!("\"{key}\":"));
            write_extn_value(u, out)?;
        } else {
            out.push_str(&format!("\"{key}\":{}", u.choose(vals)?));
        }
    }
    out.push('}');
    Ok(())
}

/// Writes a call with a context and policies built from [`CORNER_CONDITIONS`]: extension values,
/// integer limits, escapes and non-ASCII text. The entities are a small hierarchy with `tags`.
/// Used for a sixth of the inputs, and for all of them if `DRT_CORNER_ONLY` is set.
fn write_corner_call(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    let mut text = String::new();
    for _ in 0..u.int_in_range(1..=6)? {
        let cond = u.choose(CORNER_CONDITIONS)?;
        let effect = if u.ratio(1, 4)? { "forbid" } else { "permit" };
        let scope = u.choose(&[
            "(principal, action, resource)",
            "(principal is User, action, resource)",
            "(principal, action == Action::\"view\", resource)",
            "(principal in Group::\"g\", action in Action::\"all\", resource)",
        ])?;
        let cond_kind = if u.ratio(1, 4)? { "unless" } else { "when" };
        if u.ratio(1, 8)? {
            text.push_str("@id(\"x\\u{e9}\") ");
        }
        text.push_str(&format!("{effect}{scope} {cond_kind} {{ {cond} }};\n"));
    }
    let string = serde_json::Value::String(text).to_string();
    let static_policies = match u.int_in_range(0..=3)? {
        0 => string,
        1 => format!("{{\"p\":{string}}}"),
        2 => format!("{{\"p\":{string},\"p\":{string}}}"),
        _ => format!("{{\"\\u00e9\":{string},\"e\\u0301\":{string}}}"),
    };
    let ids = ["a", "\\u00e9", "\\ud83d\\ude00", "a\\\"b"];
    let id = u.choose(&ids)?;
    let action = u.choose(&["\"view\"", "\"all\""])?;
    let mut context = String::new();
    write_corner_context(u, &mut context)?;
    out.push_str(&format!(
        "{{\"principal\":{{\"type\":\"User\",\"id\":\"{id}\"}},\"action\":{{\"type\":\"Action\",\"id\":{action}}},\"resource\":{{\"type\":\"User\",\"id\":\"a\"}},\"context\":{context},\"entities\":[{{\"uid\":{{\"type\":\"User\",\"id\":\"{id}\"}},\"attrs\":{{\"a\":1}},\"parents\":[{{\"type\":\"Group\",\"id\":\"g\"}}],\"tags\":{{\"t\":1}}}},{{\"uid\":{{\"type\":\"Action\",\"id\":\"view\"}},\"attrs\":{{}},\"parents\":[{{\"type\":\"Action\",\"id\":\"all\"}}]}}],\"policies\":{{\"staticPolicies\":{static_policies}}}}}"
    ));
    Ok(())
}

/// Pieces of policy text for the text mode: the effect, scopes, annotations, whitespace and
/// comments, conditions, and lexical corner cases (reserved words, escapes, non-ASCII text).
const TEXT_EFFECTS: &[&str] = &[
    "permit",
    "forbid",
    "permit ",
    "Permit",
    "permit\n",
    "/*c*/permit",
    "permit//c\n",
];
const TEXT_SCOPES: &[&str] = &[
    "(principal, action, resource)",
    "( principal , action , resource )",
    "(principal == User::\"a\", action == Action::\"view\", resource == User::\"a\")",
    "(principal in Group::\"g\", action in [Action::\"view\", Action::\"all\"], resource)",
    "(principal is User, action, resource is User in Group::\"g\")",
    "(principal is N::User, action, resource)",
    "(principal is User in N::Group::\"\\u{e9}\", action, resource)",
    "(principal == N::Action::\"a\", action == N::Action::\"a\", resource)",
    "(principal, action == Action::\"a\\\"b\", resource)",
    "(principal == User::\"\\u{1F600}\", action, resource)",
    "(principal == User::\"\\0\", action, resource)",
    "(principal == User::\"\\*\", action, resource)",
    "(principal == __cedar::User::\"a\", action, resource)",
    "(principal == if::\"a\", action, resource)",
    "(principal, action in Action::\"all\", resource) ",
    "(principal == ?principal, action, resource)",
    "(principal, action, resource == ?resource)",
    "(principal, action)",
    "(principal, action, resource, context)",
    "(action, principal, resource)",
    "(principal in [Group::\"g\"], action, resource)",
    "(principal is in, action, resource)",
    "(principal, action is Action, resource)",
];
const TEXT_ANNOTATIONS: &[&str] = &[
    "@id(\"x\") ",
    "@id(\"x\") @id(\"y\") ",
    "@a(\"1\") @b ",
    "@a(\"\\u{e9}\") ",
    "@permit(\"p\") ",
    "@if(\"p\") ",
    "@id(1) ",
    "@ id(\"x\") ",
    "@__cedar(\"x\") ",
    "@(\"x\") ",
    "@a(\"1\") @a(\"2\") ",
    "// c\n@id(\"z\")\n",
    "@id(\"\") ",
];
const TEXT_CONDITIONS: &[&str] = &[
    " when { true }",
    " unless { false }",
    " when { true } when { true }",
    " when { true } unless { true }",
    " when { principal.if == 1 }",
    " when { principal has if }",
    " when { principal[\"if\"] == 1 }",
    " when { context.principal == 1 }",
    " when { context[\"a b\"] == 1 }",
    " when { \"a\\u{0}\" == \"a\\0\" }",
    " when { \"\\x41\" == \"A\" }",
    " when { \"\\u{110000}\" == \"\" }",
    " when { \"\\u{D800}\" == \"\" }",
    " when { \"\\u{0000000e9}\" == \"\u{e9}\" }",
    " when { \"a\" like \"\\*\" }",
    " when { \"a\" like \"**a*\" }",
    " when { \"a\" like \"\\u{2a}\" }",
    " when { 1 == 1 /* c */ && // d\n true }",
    " when { -9223372036854775808 == 1 }",
    " when { 9223372036854775808 == 1 }",
    " when { - 9223372036854775808 == 1 }",
    " when { --1 == 1 }",
    " when { !!true }",
    " when { 1 < 2 < 3 }",
    " when { 1 == 1 == true }",
    " when { true && false || true }",
    " when { principal in principal in principal }",
    " when { {a: 1}.a == 1 && {\"a\": 1}.a == 1 }",
    " when { [1][0] == 1 }",
    " when { principal is User in Group::\"g\" }",
    " when { principal is if }",
    " when { principal is User::A }",
    " when { ip(\"1.2.3.4\") == ip(\"1.2.3.4\") }",
    " when { ip(\"1.2.3.4\").isIpv4 }",
    " when { ip.isIpv4() }",
    " when { principal.contains(1) }",
    " when { 1.isEmpty() }",
    " when { datetime(\"2024-01-01T00:00:00.001+0100\") < datetime(\"2024-01-02\") }",
    " when { decimal(\"1.\") == decimal(\"1.0\") }",
    " when { unknown(\"x\") }",
    " when { ?principal == principal }",
    " when { }",
    " when { true",
    " when true",
    " when { Action::\"a\" in Action::\"a\" }",
    " when { User::\"a\" == User::\"a\\u{300}\" }",
    " when { User::\"a\".foo }",
    " when { context.x == \"\\u{e9}\" }",
    " when { principal == resource }",
];
const TEXT_TAILS: &[&str] = &[
    ";", ";\n", "; ", ";;", "", " ;", ";//c", ";/*", ";\u{e9}", "\u{0}",
];

/// Returns a `when` clause that applies an extension constructor to a near-miss argument (taken
/// from `write_extn_value`) and compares or tests the result, as policy text.
fn extn_condition(u: &mut Unstructured<'_>) -> arbitrary::Result<String> {
    let mut json = String::new();
    write_extn_value(u, &mut json)?;
    let call = match serde_json::from_str::<serde_json::Value>(&json) {
        Ok(v) => {
            let v = v.get("__extn").cloned().unwrap_or(v);
            match (
                v.get("fn").and_then(|f| f.as_str()),
                v.get("arg").and_then(|a| a.as_str()),
            ) {
                (Some(f), Some(a)) => format!("{f}({})", serde_json::Value::String(a.to_string())),
                _ => "1".to_string(),
            }
        }
        Err(_) => "1".to_string(),
    };
    Ok(match u.int_in_range(0..=5)? {
        0 => format!(" when {{ {call} == {call} }}"),
        1 => format!(" when {{ {call}.isIpv4() }}"),
        2 => format!(" when {{ {call}.lessThan({call}) }}"),
        3 => format!(" when {{ {call}.isInRange({call}) }}"),
        4 => format!(" when {{ {call}.toDays() == 0 }}"),
        _ => format!(" when {{ context.x == {call} }}"),
    })
}

/// Returns an expression of random arithmetic, comparison, `like`, `has` and `in` operations over
/// integer limits, strings and the request variables, as policy text. The evaluation of such a
/// condition can overflow, fail on a type error or an absent attribute, or succeed.
fn expr_text(u: &mut Unstructured<'_>, depth: u32) -> arbitrary::Result<String> {
    const ATOMS: &[&str] = &[
        "0",
        "1",
        "-1",
        "2",
        "9223372036854775807",
        "-9223372036854775808",
        "4611686018427387904",
        "true",
        "false",
        "\"a\"",
        "\"\"",
        "\"a*\"",
        "principal",
        "resource",
        "action",
        "context",
        "context.x",
        "principal.a",
        "principal.b",
        "principal.a.b",
        "User::\"a\"",
        "Group::\"g\"",
        "Action::\"view\"",
        "[1, 2]",
        "{a: 1}",
        "{}",
        "[]",
        "ip(\"::1\")",
        "decimal(\"1.5\")",
    ];
    if depth == 0 || u.ratio(1, 4)? {
        return Ok(u.choose(ATOMS)?.to_string());
    }
    let l = expr_text(u, depth - 1)?;
    let r = expr_text(u, depth - 1)?;
    Ok(match u.int_in_range(0..=17)? {
        0 => format!("({l} + {r})"),
        1 => format!("({l} - {r})"),
        2 => format!("({l} * {r})"),
        3 => format!("(-{l})"),
        4 => format!("({l} < {r})"),
        5 => format!("({l} <= {r})"),
        6 => format!("({l} == {r})"),
        7 => format!("({l} != {r})"),
        8 => format!("({l} && {r})"),
        9 => format!("({l} || {r})"),
        10 => format!("(!{l})"),
        11 => format!("(if {l} then {r} else {})", expr_text(u, depth - 1)?),
        12 => format!("({l} in {r})"),
        13 => format!(
            "({l} like \"{}\")",
            u.choose(&["a", "*", "a*", "*a*", "\\*", ""])?
        ),
        14 => format!("({l} has {})", u.choose(&["a", "b", "x", "\"a b\"", "if"])?),
        15 => format!("({l}.{})", u.choose(&["a", "b", "x"])?),
        16 => format!("({l}).contains({r})"),
        _ => format!("({l} is {})", u.choose(&["User", "Group", "Action"])?),
    })
}

/// Writes a call whose policy text is assembled from lexical and syntactic corner cases: comments,
/// annotations (repeated, with escapes, named like keywords), scopes with qualified names,
/// escapes and slots, conditions with number limits and chained operators, and a missing or
/// doubled semicolon. The entities are a small hierarchy. Used for all inputs if
/// `DRT_TEXT_ONLY` is set.
fn write_text_call(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    let mut text = String::new();
    for _ in 0..u.int_in_range(1..=8)? {
        if u.ratio(1, 2)? {
            text.push_str(u.choose(TEXT_ANNOTATIONS)?);
        }
        text.push_str(u.choose(TEXT_EFFECTS)?);
        text.push_str(u.choose(TEXT_SCOPES)?);
        for _ in 0..u.int_in_range(0..=2)? {
            if u.ratio(1, 4)? {
                text.push_str(&extn_condition(u)?);
            } else if u.ratio(1, 3)? {
                let kw = u.choose(&["when", "unless"])?;
                text.push_str(&format!(" {kw} {{ {} }}", expr_text(u, 3)?));
            } else {
                text.push_str(u.choose(TEXT_CONDITIONS)?);
            }
        }
        text.push_str(u.choose(TEXT_TAILS)?);
        text.push_str(u.choose(&["\n", " ", "", "\r\n", "\n// c\n", "\n/* c */\n"])?);
    }
    let text = if u.ratio(1, 8)? {
        mutate(u, text)?
    } else {
        text
    };
    let string = serde_json::Value::String(text).to_string();
    let static_policies = match u.int_in_range(0..=2)? {
        0 => string,
        1 => format!("{{\"p\":{string}}}"),
        _ => format!("{{\"p\":{string},\"q\":{string}}}"),
    };
    out.push_str(&format!(
        "{{\"principal\":{{\"type\":\"User\",\"id\":\"a\"}},\"action\":{{\"type\":\"Action\",\"id\":\"view\"}},\"resource\":{{\"type\":\"User\",\"id\":\"a\"}},\"context\":{{\"x\":\"\\u00e9\"}},\"entities\":[{{\"uid\":{{\"type\":\"User\",\"id\":\"a\"}},\"attrs\":{{\"a\":1}},\"parents\":[{{\"type\":\"Group\",\"id\":\"g\"}}]}},{{\"uid\":{{\"type\":\"Action\",\"id\":\"view\"}},\"attrs\":{{}},\"parents\":[{{\"type\":\"Action\",\"id\":\"all\"}}]}}],\"policies\":{{\"staticPolicies\":{static_policies}}}}}"
    ));
    Ok(())
}

impl<'a> Arbitrary<'a> for FuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let mut json = String::new();
        if std::env::var_os("DRT_HIERARCHY_ONLY").is_some() || u.ratio(1, 3)? {
            write_hierarchy_call(u, &mut json)?;
            if want_near_miss(u)? {
                json = near_miss(u, json)?;
            }
            return Ok(Self { json });
        }
        if std::env::var_os("DRT_TEXT_ONLY").is_some() || u.ratio(1, 8)? {
            write_text_call(u, &mut json)?;
            if want_near_miss(u)? {
                json = near_miss(u, json)?;
            }
            return Ok(Self { json });
        }
        if std::env::var_os("DRT_CORNER_ONLY").is_some() || u.ratio(1, 6)? {
            write_corner_call(u, &mut json)?;
            if want_near_miss(u)? {
                json = near_miss(u, json)?;
            }
            if u.ratio(1, 8)? {
                json = mutate(u, json)?;
            }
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
    /// True if some object, at any depth, has an `__entity` key whose value is an array.
    fn entity_array(v: &serde_json::Value) -> bool {
        match v {
            serde_json::Value::Object(o) => {
                matches!(o.get("__entity"), Some(serde_json::Value::Array(_)))
                    || o.values().any(entity_array)
            }
            serde_json::Value::Array(a) => a.iter().any(entity_array),
            _ => false,
        }
    }
    let Ok(call) = serde_json::from_str::<serde_json::Value>(json) else {
        return false;
    };
    let is_arr = |v: Option<&serde_json::Value>| matches!(v, Some(serde_json::Value::Array(_)));
    if entity_array(&call) {
        return true;
    }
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
/// - Partial values, detected by `has_unknown_call` (an object `{"__extn": {"fn": "unknown", ...}}`
///   anywhere in the document). Lean does not model them (see `Cedar.Frontend.Json.Value`). Rust
///   can accept such a document where Lean rejects it, reject it where Lean reads a record, or
///   evaluate the unknown to a different response; every disagreement on such a document is
///   ignored. The same holds for a policy that calls the function `unknown`
///   (`has_unknown_call_in_policies`), which Rust parses and Lean rejects. A document in which
///   `unknown` only occurs as a string is compared.
/// - Rust reads a struct or a uid from a JSON array (see `uses_serde_seq_form`). This is ignored only
///   when Lean rejects the document (`lean_rejects`), since Lean has no array form.
/// - An object with an `__entity` array and a `type` or `id` key (see
///   `has_entity_array_beside_type_or_id`): Rust reads the uid from the array and Lean from `type`
///   and `id`, so any disagreement is possible.
/// - A policy text with a non-ASCII white space character (see `has_non_ascii_space_in_policies`).
///   Rust skips it between tokens and Lean rejects it. This is ignored only when Lean rejects the
///   document.
fn known_difference(json: &str, lean_rejects: bool) -> Option<&'static str> {
    if has_unknown_call(json) || has_unknown_call_in_policies(json) {
        return Some("partial values are not modeled in Lean");
    }
    if lean_rejects && uses_serde_seq_form(json) {
        return Some("Rust reads a struct from a JSON array (serde derive); Lean does not");
    }
    if lean_rejects && has_non_ascii_space_in_policies(json) {
        return Some("Rust skips non-ASCII white space in policy text; Lean does not");
    }
    if has_entity_array_beside_type_or_id(json) {
        return Some(
            "Rust reads the uid from an `__entity` array and ignores `type` and `id`; Lean reads them",
        );
    }
    None
}

fuzz_target!(|input: FuzzTargetInput| {
    initialize_log();
    let engine = CedarLeanFfi::new();

    let rust = rust_authorize(&input.json);
    let lean = engine.is_authorized_json(&input.json);
    debug!(
        "input: {:?}\nRust: {:?}\nLean: {:?}",
        input.json, rust, lean
    );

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
                match known_difference(&input.json, false) {
                    Some(why) => warn!("known difference: {why}"),
                    None => mismatch("Rust and Lean read different responses"),
                }
            }
        }
        (_, Err(FfiError::LeanBackendError(msg))) => match known_difference(&input.json, true) {
            Some(why) => warn!("known difference: {why}"),
            None => mismatch(&format!("Rust and Lean disagree on the outcome ({msg})")),
        },
        (_, Err(e)) => panic!("Lean failed to run: {e}\nInput: {:?}", input.json),
        (_, Ok(_)) => match known_difference(&input.json, false) {
            Some(why) => warn!("known difference: {why}"),
            None => mismatch("Lean accepts a call that Rust rejects"),
        },
    }
});
