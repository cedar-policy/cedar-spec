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

//! Differential test of JSON request parsing without a schema: Rust against Lean's
//! `Cedar.Frontend.Json.parseRequest`, through `Cedar.Api.Request.fromJsonStr?`.
//!
//! Rust has no single function that reads a JSON request. The Rust side here reads the
//! document as `cedar-testing`'s `JsonRequest` does (a serde struct with `principal`, `action`,
//! `resource` and `context`, and `deny_unknown_fields`), converts the three uids with
//! `EntityUid::from_json` and the context with `Context::from_json_value(_, None)`, and builds
//! the request with `Request::new(_, _, _, _, None)`. The uid and context parsing is the library
//! code. The top-level object is as defined here and in the Lean file.
//!
//! The input is mostly not a well-formed request. A third of the inputs are the raw fuzzer
//! string. A sixth is an arbitrary JSON document. The others are requests written from the
//! vocabulary of the format (the four fields, usually, with extra and repeated keys), so that the
//! fuzzer reaches the escape-detection code in both parsers. A quarter of the generated texts
//! then get a few small edits, which makes them invalid or nearly valid JSON.
//!
//! When both parsers accept, Lean also compares the request it read with the request Rust read
//! (through protobuf, `parse_request_json_eq`). Differences that are known are logged and ignored; see
//! `known_difference`.
#![no_main]

use cedar_drt::logger::initialize_log;
use cedar_drt_inner::{
    fuzz_target,
    json_text::{
        Vocabulary, has_entity_array_beside_type_or_id, has_unknown_call, mutate, near_miss,
        want_near_miss, write_arbitrary_json, write_extn_value, write_json, write_key,
        write_string,
    },
};
use cedar_lean_ffi::{CedarLeanFfi, ValidationResponse};
use cedar_policy::{Context, EntityUid, Request};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::{debug, info, warn};
use serde::Deserialize;

/// Words that drive the parsers into their special cases.
const VOCABULARY: Vocabulary = Vocabulary {
    keys: &[
        "principal",
        "action",
        "resource",
        "context",
        "type",
        "id",
        "__entity",
        "__extn",
        "__expr",
        "fn",
        "arg",
        "args",
        "extra",
    ],
    strings: &[
        "User",
        "Action",
        "N::User",
        "A::",
        "",
        "if",
        "A B",
        "__cedar",
        "decimal",
        "ip",
        "datetime",
        "duration",
        "isLoopback",
        "lessThan",
        "unknown",
        "nope",
        "1.5",
        "127.0.0.1",
        "1970-01-01",
        "1h",
        "x",
        "principal",
        "permit",
        "when",
        "true",
        "in",
        "has",
        "like",
        "is",
        "then",
        "else",
        "__cedar::ip",
        "A::B::C",
        "::A",
        " User",
        "User ",
        "A ::B",
        "A::\"B\"",
        "A//c\n::B",
        "é",
        "A::é",
        "isIpv4",
        "isInRange",
        "greaterThan",
        "offset",
        "toDate",
        "toMilliseconds",
        "durationSince",
        "10.0.0.0/8",
        "::1",
        "1.2.3.4/33",
        "2024-01-01T00:00:00Z",
        "-1d",
        "9223372036854775807.0",
    ],
    literals: &[
        r#""\ud800""#,
        r#""\udc00""#,
        r#""\ud800\ud800""#,
        r#""\ud83d\ude00""#,
        r#""\ud83dx""#,
        r#""\u00e9""#,
        r#""\u0000""#,
        r#""\/""#,
        r#""\x41""#,
        r#""\a""#,
        r#""\uZZZZ""#,
    ],
};

/// The fields of a request.
const FIELDS: [&str; 4] = ["principal", "action", "resource", "context"];

/// Input expected by this fuzz target
#[derive(Debug, Clone)]
pub struct FuzzTargetInput {
    /// the JSON text to parse, which is usually not a valid request
    pub json: String,
}

/// Writes a uid: mostly well-formed, in either form, sometimes any JSON.
fn write_uid(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    let type_and_id = |u: &mut Unstructured<'_>, out: &mut String| -> arbitrary::Result<()> {
        out.push_str("\"type\":");
        write_string(u, &VOCABULARY, out)?;
        out.push_str(",\"id\":");
        write_string(u, &VOCABULARY, out)
    };
    match u.int_in_range(0..=5)? {
        0 | 1 => {
            out.push('{');
            type_and_id(u, out)?;
            out.push('}');
        }
        2 | 3 => {
            out.push_str("{\"__entity\":{");
            type_and_id(u, out)?;
            out.push_str("}}");
        }
        _ => write_json(u, &VOCABULARY, 2, out)?,
    }
    Ok(())
}

/// Writes the context: usually an object, otherwise any JSON.
fn write_context(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    // Extension values with near-miss arguments, in a quarter of the contexts (all of them if
    // `DRT_EXTN_ONLY` is set).
    if std::env::var_os("DRT_EXTN_ONLY").is_some() || u.ratio(1, 4)? {
        out.push('{');
        for i in 0..u.int_in_range(1..=3)? {
            if i > 0 {
                out.push(',');
            }
            out.push_str(&format!("\"k{i}\":"));
            match u.int_in_range(0..=5)? {
                0 => {
                    out.push('[');
                    write_extn_value(u, out)?;
                    out.push(']');
                }
                1 => {
                    out.push_str("{\"x\":");
                    write_extn_value(u, out)?;
                    out.push('}');
                }
                _ => write_extn_value(u, out)?,
            }
        }
        out.push('}');
        return Ok(());
    }
    if u.ratio(3, 4)? {
        out.push('{');
        for i in 0..u.int_in_range(0..=3)? {
            if i > 0 {
                out.push(',');
            }
            write_key(u, &VOCABULARY, out)?;
            out.push(':');
            write_json(u, &VOCABULARY, 3, out)?;
        }
        out.push('}');
        Ok(())
    } else {
        write_json(u, &VOCABULARY, 3, out)
    }
}

/// Writes a request object: usually the four fields, each dropped one time in sixteen, and
/// sometimes followed by one to three more members. The keys of the extra members are
/// drawn from the vocabulary, so they may repeat a field.
fn write_request(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    out.push('{');
    let mut members = 0;
    for field in FIELDS {
        if u.ratio(1, 16)? {
            continue;
        }
        if members > 0 {
            out.push(',');
        }
        members += 1;
        out.push_str(&format!("\"{field}\":"));
        if field == "context" {
            write_context(u, out)?;
        } else {
            write_uid(u, out)?;
        }
    }
    let extras = if u.ratio(1, 8)? {
        u.int_in_range(1..=3)?
    } else {
        0
    };
    for _ in 0..extras {
        if members > 0 {
            out.push(',');
        }
        members += 1;
        write_key(u, &VOCABULARY, out)?;
        out.push(':');
        write_json(u, &VOCABULARY, 2, out)?;
    }
    out.push('}');
    Ok(())
}

impl<'a> Arbitrary<'a> for FuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        let mut json = String::new();
        match u.int_in_range(0..=5)? {
            // the raw string, which libFuzzer mutates byte by byte
            0 | 1 => {
                return Ok(Self {
                    json: u.arbitrary()?,
                });
            }
            2 => write_arbitrary_json(u, &mut json)?,
            _ => write_request(u, &mut json)?,
        }
        if want_near_miss(u)? {
            json = near_miss(u, json)?;
        }
        if u.ratio(1, 4)? {
            json = mutate(u, json)?;
        }
        Ok(Self { json })
    }

    fn try_size_hint(
        _depth: usize,
    ) -> arbitrary::Result<(usize, Option<usize>), arbitrary::MaxRecursionReached> {
        // the amount of input that is consumed depends on the generated text
        Ok((1, None))
    }
}

/// The request document as read on the Rust side. See the header of this file.
#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct RequestJson {
    principal: serde_json::Value,
    action: serde_json::Value,
    resource: serde_json::Value,
    context: serde_json::Value,
}

fn rust_parse(json: &str) -> Result<Request, String> {
    let r: RequestJson = serde_json::from_str(json).map_err(|e| e.to_string())?;
    let uid = |v| EntityUid::from_json(v).map_err(|e| e.to_string());
    let principal = uid(r.principal)?;
    let action = uid(r.action)?;
    let resource = uid(r.resource)?;
    let context = Context::from_json_value(r.context, None).map_err(|e| e.to_string())?;
    Request::new(principal, action, resource, context, None).map_err(|e| e.to_string())
}

/// True if the document gives the request, or one of its uids, as a JSON array. Rust derives
/// `Deserialize` for the request struct and for `TypeAndId` with serde, and serde reads a struct
/// from a sequence in field order: `[principal, action, resource, context]` and
/// `["Type", "id"]`. This is an artifact of the derive, and the Lean parser does not accept it.
fn uses_serde_seq_form(json: &str) -> bool {
    let is_arr = |v: Option<&serde_json::Value>| matches!(v, Some(serde_json::Value::Array(_)));
    match serde_json::from_str::<serde_json::Value>(json) {
        Ok(serde_json::Value::Array(_)) => true,
        Ok(serde_json::Value::Object(o)) => ["principal", "action", "resource"].iter().any(|k| {
            let uid = o.get(*k);
            is_arr(uid) || is_arr(uid.and_then(|u| u.get("__entity")))
        }),
        _ => false,
    }
}

/// Known differences between the Rust and Lean parsers. Returns the reason if the
/// disagreement is one of them.
///
/// - Partial values, detected by `has_unknown_call` (an object `{"__extn": {"fn": "unknown", ...}}`
///   anywhere in the document). Lean does not model them: `unknown` is not an extension function, and no
///   JSON is read as an unknown before the escape rules, so an object that is not an escape is a
///   record. Rust has an `unknown` extension function, and also reads a value as an unknown with a
///   looser pattern at the top of the context (extra keys are ignored). So:
///   * Rust accepts a context that contains an unknown, and Lean rejects the call to `unknown`
///     with the category `extension`;
///   * Rust rejects a context that is an unknown ("expression is not a record: unknown(...)") and
///     Lean reads it as a record when it has extra keys.
/// - Lean rejects a duplicate key in any object. Rust reads the context and the uids into a
///   `serde_json::Value` first, which keeps the last of two equal keys, so it accepts them.
/// - Rust reads a struct or a uid from a JSON array (see `uses_serde_seq_form`). This is ignored only
///   when Lean rejects the document, since Lean has no array form.
/// - An object with an `__entity` array and a `type` or `id` key (see
///   `has_entity_array_beside_type_or_id`): Rust reads the uid from the array and Lean from `type`
///   and `id`, so any disagreement is possible.
fn known_difference(
    json: &str,
    rust: &Result<Request, String>,
    lean: &ValidationResponse,
) -> Option<&'static str> {
    match (rust, lean) {
        (Ok(_), ValidationResponse::Error(_)) if has_unknown_call(json) => {
            Some("Rust accepts an unknown (partial value); Lean has no such value")
        }
        (Err(e), ValidationResponse::Ok(()))
            if e.contains("unknown(") && has_unknown_call(json) =>
        {
            Some("Rust reads the context as an unknown; Lean reads it as a record")
        }
        (Ok(_), ValidationResponse::Error(msg))
            if msg.starts_with("json:") && msg.contains("duplicate object key") =>
        {
            Some("Lean rejects every duplicate key; Rust keeps the last one")
        }
        (_, ValidationResponse::Error(_)) if uses_serde_seq_form(json) => {
            Some("Rust reads a struct from a JSON array (serde derive); Lean does not")
        }
        _ if has_entity_array_beside_type_or_id(json) => Some(
            "Rust reads the uid from an `__entity` array and ignores `type` and `id`; Lean reads them",
        ),
        _ => None,
    }
}

fuzz_target!(|input: FuzzTargetInput| {
    initialize_log();
    let engine = CedarLeanFfi::new();

    let rust = rust_parse(&input.json);
    // When Rust accepts, Lean also compares the request it reads with Rust's. A partial value
    // (`unknown`) is not sent, because it has no counterpart in Lean.
    let lean = match match &rust {
        Ok(request) if !has_unknown_call(&input.json) => {
            engine.parse_request_json_eq(&input.json, request)
        }
        _ => engine.parse_request_json(&input.json),
    } {
        Ok(r) => r,
        Err(e) => panic!(
            "Lean request parsing failed to run: {e}\nInput: {:?}",
            input.json
        ),
    };
    debug!(
        "input: {:?}\nRust: {:?}\nLean: {:?}",
        input.json,
        rust.as_ref().map(|_| ()),
        lean
    );

    match (&rust, &lean) {
        (Ok(_), ValidationResponse::Ok(())) | (Err(_), ValidationResponse::Error(_)) => {}
        _ => match known_difference(&input.json, &rust, &lean) {
            Some(reason) => {
                info!("ignoring known difference ({reason})");
                warn!("input: {:?}", input.json);
            }
            None => panic!(
                "Rust and Lean disagree on parsing requests.\nInput: {:?}\nRust: {:?}\nLean: {:?}",
                input.json,
                rust.as_ref().map(|_| ()),
                lean
            ),
        },
    }
});
