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

//! Differential test of parsing the Cedar schema text format: Rust's `Schema::from_cedarschema_str`
//! against Lean's `Cedar.Api.Schema.fromCedarStr?`.
//!
//! Part of the inputs is the raw fuzzer string. Another part is a text written from the vocabulary
//! of the format (see `schema_text`), with the distribution of comments, white space and invalid
//! names chosen per input, and sometimes damaged by a few edits. The rest is a schema from the
//! schema generator, printed with `to_cedarschema`.
//!
//! When both sides accept and the schema is complete, Lean also compares the schema it reads
//! with Rust's, read through the protobuf conversion of `Schema`. Otherwise only accept/reject is
//! compared. Differences that are known and intended are logged and ignored; see
//! `known_difference`.
#![no_main]

use cedar_drt::logger::initialize_log;
use cedar_drt_inner::{
    fuzz_target,
    schema_text::{mutate, write_document},
};
use cedar_lean_ffi::{CedarLeanFfi, ValidationResponse};
use cedar_policy::{CedarSchemaError, Schema};
use cedar_policy_core::validator::json_schema;
use cedar_policy_generators::{schema, settings::ABACSettings};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::{debug, info, warn};
use std::collections::BTreeMap;

#[derive(Debug, Clone)]
struct FuzzTargetInput {
    text: String,
}

/// Settings of the schema generator.
const SETTINGS: ABACSettings = ABACSettings {
    max_depth: 3,
    max_width: 7,
    enable_action_groups_and_attrs: false,
    ..ABACSettings::undirected()
};

impl<'a> Arbitrary<'a> for FuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        if u.ratio(1, 8)? {
            return Ok(Self {
                text: u.arbitrary()?,
            });
        }
        // Distribution of the round: DRT_SCHEMA_TEXT_MODE = plain | noisy | wild | valid | gen. By
        // default the mode is drawn for each input.
        let mode = match std::env::var("DRT_SCHEMA_TEXT_MODE").as_deref() {
            Ok("plain") => 0,
            Ok("noisy") => 1,
            Ok("wild") => 2,
            Ok("valid") => 3,
            Ok("gen") => 4,
            _ => u.int_in_range(0..=4)?,
        };
        let mut text = String::new();
        if mode == 4 {
            let generated = schema::Schema::arbitrary(SETTINGS.clone(), u)?;
            let fragment =
                json_schema::Fragment(BTreeMap::from([(generated.namespace, generated.schema.0)]));
            text = fragment
                .to_cedarschema()
                .expect("Failed to print a generated schema");
        } else {
            let (noise, wild, valid) = match mode {
                0 => (0, false, false),
                1 => (3, false, false),
                2 => (2, true, false),
                _ => (6, false, true),
            };
            write_document(u, noise, wild, valid, &mut text)?;
        }
        if u.ratio(1, 4)? {
            text = mutate(u, text)?;
        }
        Ok(Self { text })
    }

    fn size_hint(_depth: usize) -> (usize, Option<usize>) {
        (1, None)
    }
}

/// Known differences between the Rust and Lean parsers. Returns the reason if the
/// disagreement is one of them.
///
/// - Rust skips Unicode white space, and Lean skips only ASCII white space. The condition is that
///   Rust accepts, Lean returns `syntax`, the text contains a non-ASCII character that is white
///   space, and Lean accepts the text in which each such character is replaced by a space (or
///   returns `external` if Rust's schema is not complete).
/// - Rust accepts a schema that has `external` declarations, and Lean requires a complete schema
///   and returns `external`. The condition is that Rust's schema is not complete.
fn known_difference(
    engine: &CedarLeanFfi,
    text: &str,
    rust: &Result<Schema, CedarSchemaError>,
    lean: &ValidationResponse,
) -> Option<&'static str> {
    match (rust, lean) {
        (Ok(schema), ValidationResponse::Error(msg)) if msg == "syntax" => {
            if !text.chars().any(|c| !c.is_ascii() && c.is_whitespace()) {
                return None;
            }
            let replaced: String = text
                .chars()
                .map(|c| {
                    if !c.is_ascii() && c.is_whitespace() {
                        ' '
                    } else {
                        c
                    }
                })
                .collect();
            // Only accept/reject is compared: the replacement also changes the characters inside
            // strings and comments, so the schema that Lean reads can differ from Rust's.
            let lean = engine.parse_schema_cedar(&replaced);
            match lean {
                Ok(ValidationResponse::Ok(())) if schema.is_complete() => {
                    Some("Rust skips Unicode white space; Lean skips only ASCII white space")
                }
                Ok(ValidationResponse::Error(msg))
                    if msg == "external" && !schema.is_complete() =>
                {
                    Some("Rust skips Unicode white space; Lean skips only ASCII white space")
                }
                _ => None,
            }
        }
        (Ok(schema), ValidationResponse::Error(msg))
            if msg == "external" && !schema.is_complete() =>
        {
            Some("Rust accepts a schema with external declarations; Lean requires a complete one")
        }
        _ => None,
    }
}

fuzz_target!(|input: FuzzTargetInput| {
    initialize_log();
    let engine = CedarLeanFfi::new();

    let rust = Schema::from_cedarschema_str(&input.text).map(|(s, _)| s);
    let lean = match match &rust {
        Ok(schema) if schema.is_complete() => engine.parse_schema_cedar_eq(&input.text, schema),
        _ => engine.parse_schema_cedar(&input.text),
    } {
        Ok(r) => r,
        Err(e) => panic!(
            "Lean schema parsing failed to run: {e}\nInput: {:?}",
            input.text
        ),
    };

    debug!(
        "input: {:?}\nRust accepts: {}\nLean: {:?}",
        input.text,
        rust.is_ok(),
        lean
    );
    match (&rust, &lean) {
        (Ok(s), ValidationResponse::Ok(())) if s.is_complete() => {}
        (Err(_), ValidationResponse::Error(_)) => {}
        _ => match known_difference(&engine, &input.text, &rust, &lean) {
            Some(reason) => {
                info!("ignoring known difference ({reason})");
                warn!("input: {:?}", input.text);
            }
            None => panic!(
                "Rust and Lean disagree on parsing a schema.\nInput: {:?}\nRust: {:?}\nLean: {:?}",
                input.text,
                rust.as_ref().map(|_| ()).map_err(|e| e.to_string()),
                lean
            ),
        },
    }
});
