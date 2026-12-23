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

//! Differential test of schema-less entity JSON parsing: Rust's
//! `Entities::from_json_str(_, None)` against Lean's `Cedar.Api.Entities.fromJsonStr?`, which reads
//! the entities and computes the transitive closure of the parents.
//!
//! The input is mostly *not* a well-formed entity document. Half of the inputs are the
//! raw fuzzer string. The other half is syntactically valid JSON built from the
//! vocabulary of the entity format (`uid`, `__entity`, `__extn`, ...) and from
//! arbitrary strings, so that the fuzzer reaches the escape-detection code in both parsers.
//!
//! When both sides accept, Lean also compares the closed entities (uids, attributes, tags and
//! ancestors) with Rust's, which it reads through the protobuf conversion of `Entities`. Otherwise
//! only accept/reject is compared. Differences that are known and intended are
//! logged and ignored; see `known_difference`.
#![no_main]

use cedar_drt::logger::initialize_log;
use cedar_drt_inner::{
    fuzz_target,
    json_text::{
        has_entity_array_beside_type_or_id, has_unknown_call, near_miss, want_near_miss,
        write_hierarchy,
    },
};
use cedar_lean_ffi::{CedarLeanFfi, ValidationResponse};
use cedar_policy::{Entities, entities_errors::EntitiesError};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::{debug, info, warn};

/// Words that drive the parsers into their special cases.
const KEYS: &[&str] = &[
    "uid", "attrs", "parents", "tags", "type", "id", "__entity", "__extn", "__expr", "fn", "arg",
    "args", "extra",
];

const STRINGS: &[&str] = &[
    "User",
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
];

/// Number tokens, including some that `serde_json` and `Lean.Json` read differently.
const NUMBERS: &[&str] = &[
    "0",
    "1",
    "-1",
    "101",
    "9223372036854775807",
    "9223372036854775808",
    "-9223372036854775808",
    "-9223372036854775809",
    "1.0",
    "1.5",
    "1e2",
    "1E2",
    "-0",
    "0.0",
    "1e-1",
];

#[derive(Debug, Clone)]
struct FuzzTargetInput {
    json: String,
}

fn write_string(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    let s: String = if u.ratio(3, 4)? {
        (*u.choose(STRINGS)?).to_string()
    } else {
        u.arbitrary()?
    };
    out.push_str(&serde_json::to_string(&s).unwrap_or_else(|_| "\"\"".into()));
    Ok(())
}

fn write_key(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    if u.ratio(3, 4)? {
        out.push_str(&format!("\"{}\"", u.choose(KEYS)?));
        Ok(())
    } else {
        write_string(u, out)
    }
}

/// Writes syntactically valid JSON. Objects may repeat keys.
fn write_json(u: &mut Unstructured<'_>, depth: usize, out: &mut String) -> arbitrary::Result<()> {
    let max_kind = if depth == 0 { 4 } else { 6 };
    match u.int_in_range(0..=max_kind)? {
        0 => out.push_str("null"),
        1 => out.push_str(if u.arbitrary()? { "true" } else { "false" }),
        2 => out.push_str(u.choose(NUMBERS)?),
        3 | 4 => write_string(u, out)?,
        5 => {
            out.push('[');
            for i in 0..u.int_in_range(0..=3)? {
                if i > 0 {
                    out.push(',');
                }
                write_json(u, depth - 1, out)?;
            }
            out.push(']');
        }
        _ => {
            out.push('{');
            for i in 0..u.int_in_range(0..=4)? {
                if i > 0 {
                    out.push(',');
                }
                write_key(u, out)?;
                out.push(':');
                write_json(u, depth - 1, out)?;
            }
            out.push('}');
        }
    }
    Ok(())
}

impl<'a> Arbitrary<'a> for FuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        if std::env::var_os("DRT_HIERARCHY_ONLY").is_some() || u.ratio(1, 3)? {
            let mut json = String::new();
            write_hierarchy(u, &mut json)?;
            if want_near_miss(u)? {
                json = near_miss(u, json)?;
            }
            return Ok(Self { json });
        }
        if u.arbitrary()? {
            return Ok(Self {
                json: u.arbitrary()?,
            });
        }
        let mut json = String::new();
        // A top-level array most of the time, since the format requires one.
        if u.ratio(7, 8)? {
            json.push('[');
            for i in 0..u.int_in_range(0..=3)? {
                if i > 0 {
                    json.push(',');
                }
                write_json(u, 4, &mut json)?;
            }
            json.push(']');
        } else {
            write_json(u, 4, &mut json)?;
        }
        Ok(Self { json })
    }

    fn size_hint(_depth: usize) -> (usize, Option<usize>) {
        (1, None)
    }
}

/// True if the document gives an entity or an entity uid as a JSON array. Rust derives
/// `Deserialize` for `EntityJson` and `TypeAndId` with serde, and serde reads a struct from
/// a sequence in field order: `[uid, attrs, parents]` and `["Type", "id"]`. This is an
/// artifact of the derive. It is not part of the documented format, and the Lean parser
/// does not accept it.
fn uses_serde_seq_form(json: &str) -> bool {
    let Ok(serde_json::Value::Array(entities)) = serde_json::from_str::<serde_json::Value>(json)
    else {
        return false;
    };
    let is_arr = |v: Option<&serde_json::Value>| matches!(v, Some(serde_json::Value::Array(_)));
    entities.iter().any(|e| match e {
        serde_json::Value::Array(_) => true,
        serde_json::Value::Object(o) => {
            let uid = o.get("uid");
            is_arr(uid)
                || is_arr(uid.and_then(|u| u.get("__entity")))
                || matches!(o.get("parents"), Some(serde_json::Value::Array(ps))
                    if ps.iter().any(|p| is_arr(Some(p)) || is_arr(p.get("__entity"))))
        }
        _ => false,
    })
}

/// Known differences between the Rust and Lean parsers. Returns the reason if the
/// disagreement is one of them.
///
/// - Rust accepts an object `{"__extn": {"fn": "unknown", ...}}` (a partial value, detected by
///   `has_unknown_call`), and Lean rejects the document. The Lean `Value` has no unknowns. The
///   category is `extension` for the call itself, and another one when the object that holds the
///   unknown also has a key that Lean rejects first (such as `null`).
/// - Lean rejects a duplicate key in any object. Rust rejects them in the fields it
///   reads, but not inside the values of fields it ignores (such as `"extra"`).
/// - Lean rejects a number that is out of the range of an `f64` and a `\u` escape of a lone
///   surrogate wherever they are in the text. `Entities::from_json_str` skips the value of an
///   unknown key of an entity object (`serde::de::IgnoredAny`) without checking either. The
///   JSON interface (`is_authorized_json_str`) reads the entities through
///   `JsonValueWithNoDuplicateKeys`, which checks them, so Lean agrees with Rust there. This
///   is detected as: Rust accepts, and the text is not valid for `serde_json::Value`.
/// - Rust reads a struct or a uid from a JSON array (see `uses_serde_seq_form`). This is ignored only
///   when Lean rejects the document, since Lean has no array form.
/// - An object with an `__entity` array and a `type` or `id` key (see
///   `has_entity_array_beside_type_or_id`): Rust reads the uid from the array and Lean from `type`
///   and `id`, so any disagreement is possible.
fn known_difference(
    json: &str,
    rust: &Result<Entities, EntitiesError>,
    lean: &ValidationResponse,
) -> Option<&'static str> {
    match (rust, lean) {
        (Ok(_), ValidationResponse::Error(_)) if has_unknown_call(json) => {
            Some("Rust accepts an unknown (partial value); Lean has no such value")
        }
        (Ok(_), ValidationResponse::Error(msg))
            if msg.starts_with("json:") && msg.contains("duplicate object key") =>
        {
            Some("Lean rejects every duplicate key; Rust ignores duplicates in fields it ignores")
        }
        (Ok(_), ValidationResponse::Error(msg))
            if msg.starts_with("json:")
                && serde_json::from_str::<serde_json::Value>(json).is_err() =>
        {
            Some(
                "Rust does not check numbers and \\u escapes in the unknown keys of an entity; Lean does",
            )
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

    let rust = Entities::from_json_str(&input.json, None);
    // When Rust accepts, Lean also compares the closed entities it reads with the ones Rust read
    // (through protobuf, `parse_entities_json_eq`). A partial value has no protobuf counterpart
    // in Lean, so those documents are only checked for accept/reject.
    let lean = match match &rust {
        Ok(entities) if !has_unknown_call(&input.json) => {
            engine.parse_entities_json_eq(&input.json, entities)
        }
        _ => engine.parse_entities_json(&input.json),
    } {
        Ok(r) => r,
        Err(e) => panic!(
            "Lean entity parsing failed to run: {e}\nInput: {:?}",
            input.json
        ),
    };

    debug!(
        "input: {:?}\nRust accepts: {}\nLean: {:?}",
        input.json,
        rust.is_ok(),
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
                "Rust and Lean disagree on parsing entities.\nInput: {:?}\nRust: {:?}\nLean: {:?}",
                input.json,
                rust.as_ref().map(|_| ()).map_err(|e| e.to_string()),
                lean
            ),
        },
    }
});
