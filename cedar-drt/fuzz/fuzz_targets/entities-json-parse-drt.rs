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
//! Only accept/reject is compared. Differences that are known and intended are
//! logged and ignored; see `known_difference`.
#![no_main]

use cedar_drt::logger::initialize_log;
use cedar_drt_inner::fuzz_target;
use cedar_lean_ffi::{CedarLeanFfi, ValidationResponse};
use cedar_policy::{Entities, entities_errors::EntitiesError};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::{debug, info, warn};

/// Words that drive the parsers into their special cases.
const KEYS: &[&str] = &[
    "uid",
    "attrs",
    "parents",
    "tags",
    "type",
    "id",
    "__entity",
    "__extn",
    "__expr",
    "fn",
    "arg",
    "args",
    "extra",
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

/// Entity types of the hierarchy generator: with and without namespaces, with the basename
/// `Action` (which Cedar treats as an action entity) and with the keyword-like names.
const TYPES: &[&str] = &[
    "User",
    "Group",
    "Action",
    "N::Action",
    "N::M::Action",
    "N::User",
    "Action::B",
    "action",
    "if::User",
];

/// Entity ids of the hierarchy generator, including escapes and non-ASCII characters.
const IDS: &[&str] = &[
    "a", "b", "c", "d", "", "A B", "a\"b", "a\\b", "a\nb", "\u{e9}", "e\u{301}", "\u{1F600}",
    "\u{0}", "\u{7f}", "\u{200b}", "*", "::", "Action",
];

/// Writes the JSON of the uid `{"type":..,"id":..}`, sometimes in the `__entity` escape form.
fn write_uid(u: &mut Unstructured<'_>, ty: &str, id: &str, out: &mut String) -> arbitrary::Result<()> {
    let body = format!(
        "{{\"type\":{},\"id\":{}}}",
        serde_json::to_string(ty).unwrap(),
        serde_json::to_string(id).unwrap()
    );
    if u.ratio(1, 4)? {
        out.push_str(&format!("{{\"__entity\":{body}}}"));
    } else {
        out.push_str(&body);
    }
    Ok(())
}

/// Writes a document whose entities form a hierarchy built to hit the closure computation: chains
/// up to 80 long, wide fan-out, self loops, cycles of several lengths, parents that are not
/// entities of the document, entities listed twice, and action entities with action and
/// non-action parents. Entity uids are drawn from a small pool so that the same uid is used as an
/// entity and as a parent. If `DRT_HIERARCHY_ONLY` is set, the target uses only this generator.
fn write_hierarchy(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    let pool_size = if u.ratio(1, 8)? { u.int_in_range(1..=80)? } else { u.int_in_range(1..=8)? };
    let pool: Vec<(&str, String)> = (0..pool_size)
        .map(|i| -> arbitrary::Result<(&str, String)> {
            let id = if pool_size > 18 || u.ratio(1, 2)? {
                format!("e{i}")
            } else {
                (*u.choose(IDS)?).to_string()
            };
            Ok((*u.choose(TYPES)?, id))
        })
        .collect::<arbitrary::Result<_>>()?;
    let mode = u.int_in_range(0..=4)?;
    let n = if u.ratio(1, 8)? { pool.len() * 2 } else { pool.len() };
    out.push('[');
    for i in 0..n {
        if i > 0 {
            out.push(',');
        }
        // `entity` is the index of the pool uid of this entity; a few documents repeat one.
        let entity = if i < pool.len() && !u.ratio(1, 32)? { i } else { u.int_in_range(0..=pool.len() - 1)? };
        let parents: Vec<usize> = match mode {
            // a chain, possibly closed into a cycle
            0 => vec![(entity + 1) % pool.len()],
            // a chain towards the head (no cycle)
            1 => if entity + 1 < pool.len() { vec![entity + 1] } else { vec![] },
            // a wide fan-out
            2 => (entity + 1..pool.len()).collect(),
            // arbitrary parents, self loops included
            _ => (0..u.int_in_range(0..=4)?).map(|_| u.int_in_range(0..=pool.len() - 1)).collect::<arbitrary::Result<_>>()?,
        };
        out.push_str("{\"uid\":");
        write_uid(u, pool[entity].0, &pool[entity].1, out)?;
        out.push_str(",\"attrs\":");
        match u.int_in_range(0..=7)? {
            0 => out.push_str("{\"a\":{\"__extn\":{\"fn\":\"decimal\",\"arg\":\"1.5\"}}}"),
            1 => out.push_str("{\"a\":{\"__entity\":{\"type\":\"User\",\"id\":\"a\"}},\"b\":[1,{\"c\":null}]}"),
            _ => out.push_str("{}"),
        }
        out.push_str(",\"parents\":[");
        for (j, p) in parents.iter().enumerate() {
            if j > 0 {
                out.push(',');
            }
            // Sometimes the parent is not in the pool.
            if u.ratio(1, 16)? {
                write_uid(u, "Ghost", "g", out)?;
            } else {
                write_uid(u, pool[*p].0, &pool[*p].1, out)?;
            }
        }
        out.push(']');
        if u.ratio(1, 24)? {
            out.push_str(",\"tags\":{\"t\":1}");
        }
        out.push('}');
    }
    out.push(']');
    Ok(())
}

impl<'a> Arbitrary<'a> for FuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        if std::env::var_os("DRT_HIERARCHY_ONLY").is_some() || u.ratio(1, 3)? {
            let mut json = String::new();
            write_hierarchy(u, &mut json)?;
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
/// - Rust accepts `{"__extn": {"fn": "unknown", ...}}` (a partial value). The Lean
///   `Value` has no unknowns, so Lean rejects the call with the category `extension`.
/// - Lean rejects a duplicate key in any object. Rust rejects them in the fields it
///   reads, but not inside the values of fields it ignores (such as `"extra"`).
/// - Rust reads entities and uids from JSON arrays, see `uses_serde_seq_form`.
fn known_difference(
    json: &str,
    rust: &Result<Entities, EntitiesError>,
    lean: &ValidationResponse,
) -> Option<&'static str> {
    match (rust, lean) {
        (Ok(_), ValidationResponse::Error(msg))
            if msg.starts_with("extension:") && json.contains("unknown") =>
        {
            Some("Rust accepts an unknown (partial value); Lean has no such value")
        }
        (Ok(_), ValidationResponse::Error(msg))
            if msg.starts_with("json:") && msg.contains("duplicate object key") =>
        {
            Some("Lean rejects every duplicate key; Rust ignores duplicates in fields it ignores")
        }
        (Ok(_), ValidationResponse::Error(msg))
            if msg.starts_with("shape:") && uses_serde_seq_form(json) =>
        {
            Some("Rust reads a struct from a JSON array (serde derive); Lean does not")
        }
        _ => None,
    }
}

fuzz_target!(|input: FuzzTargetInput| {
    initialize_log();
    let engine = CedarLeanFfi::new();

    let rust = Entities::from_json_str(&input.json, None);
    let lean = match engine.parse_entities_json(&input.json) {
        Ok(r) => r,
        Err(e) => panic!("Lean entity parsing failed to run: {e}\nInput: {:?}", input.json),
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
