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

//! Differential test of schema-less parsing of the Cedar text entity format (RFC 104): Rust's
//! `Entities::from_cedar_str(_, None)` against Lean's `Cedar.Api.Entities.fromCedarStr?`.
//!
//! Part of the inputs is the raw fuzzer string. The rest is a document written from the
//! vocabulary of the format (see `entity_text`), with the distribution of comments, white space
//! and invalid words chosen per input, and sometimes damaged by a few edits.
//!
//! When both sides accept, Lean also compares the closed entities (uids, attributes, tags and
//! ancestors) with Rust's, read through the protobuf conversion of `Entities`. Otherwise only
//! accept/reject is compared. Differences that are known and intended are logged and ignored;
//! see `known_difference`.
#![no_main]

use cedar_drt::logger::initialize_log;
use cedar_drt_inner::{
    entity_text::{mutate, write_document},
    fuzz_target,
};
use cedar_lean_ffi::{CedarLeanFfi, ValidationResponse};
use cedar_policy::{CedarEntitiesError, Entities};
use libfuzzer_sys::arbitrary::{self, Arbitrary, Unstructured};
use log::{debug, info, warn};

#[derive(Debug, Clone)]
struct FuzzTargetInput {
    text: String,
}

impl<'a> Arbitrary<'a> for FuzzTargetInput {
    fn arbitrary(u: &mut Unstructured<'a>) -> arbitrary::Result<Self> {
        if u.ratio(1, 8)? {
            return Ok(Self {
                text: u.arbitrary()?,
            });
        }
        // Distribution of the round: DRT_ENTITY_TEXT_MODE = plain | noisy | wild | valid. By default the
        // mode is drawn for each input.
        let mode = match std::env::var("DRT_ENTITY_TEXT_MODE").as_deref() {
            Ok("plain") => 0,
            Ok("noisy") => 1,
            Ok("wild") => 2,
            Ok("valid") => 3,
            _ => u.int_in_range(0..=3)?,
        };
        let (noise, wild, valid) = match mode {
            0 => (0, false, false),
            1 => (3, false, false),
            2 => (2, true, false),
            _ => (6, false, true),
        };
        let mut text = String::new();
        write_document(u, noise, wild, valid, &mut text)?;
        if u.ratio(1, 4)? {
            text = mutate(u, text)?;
        }
        Ok(Self { text })
    }

    fn size_hint(_depth: usize) -> (usize, Option<usize>) {
        (1, None)
    }
}

/// True if an attribute or a tag of an entity is a partial value (a residual that has an
/// `unknown`). Rust reads `unknown("x")` as such a value, and Lean has no partial values.
fn has_partial_value(entities: &Entities) -> bool {
    entities
        .iter()
        .any(|e| e.attrs().any(|(_, v)| v.is_err()) || e.tags().any(|(_, v)| v.is_err()))
}

/// True if some action entity (whose type has the basename `Action`) of `entities` has an ancestor
/// that is not an action.
fn action_with_non_action_ancestor(entities: &Entities) -> bool {
    entities.iter().any(|e| {
        let uid = e.uid();
        uid.type_name().basename() == "Action"
            && entities
                .ancestors(&uid)
                .is_some_and(|mut a| a.any(|p| p.type_name().basename() != "Action"))
    })
}

/// Known differences between the Rust and Lean parsers. Returns the reason if the
/// disagreement is one of them.
///
/// - Rust accepts a call of `unknown` and reads a partial value, and Lean rejects it as a call of
///   an extension function that does not exist. The condition is that an attribute or a tag of
///   an entity that Rust reads is a partial value, and that Lean rejects with the category
///   `extension`.
/// - Rust accepts an action entity with a parent that is not an action, and Lean rejects it with
///   the category `actionParent`. The JSON format rejects such an entity; the text format of the
///   pull request that adds it (cedar PR 2478) does not check it. The condition is that Rust's
///   entities have an action with an ancestor that is not an action.
fn known_difference(
    rust: &Result<Entities, CedarEntitiesError>,
    lean: &ValidationResponse,
) -> Option<&'static str> {
    match (rust, lean) {
        (Ok(es), ValidationResponse::Error(msg)) if msg == "extension" && has_partial_value(es) => {
            Some("Rust accepts an unknown (partial value); Lean has no such value")
        }
        (Ok(es), ValidationResponse::Error(msg))
            if msg == "actionParent" && action_with_non_action_ancestor(es) =>
        {
            Some(
                "Rust's text format does not check the parents of actions (cedar PR 2478); Lean does",
            )
        }
        _ => None,
    }
}

fuzz_target!(|input: FuzzTargetInput| {
    initialize_log();
    let engine = CedarLeanFfi::new();

    let rust = Entities::from_cedar_str(&input.text, None);
    // A partial value has no protobuf counterpart, so only accept/reject is compared then.
    let lean = match match &rust {
        Ok(entities) if !has_partial_value(entities) => {
            engine.parse_entities_cedar_eq(&input.text, entities)
        }
        _ => engine.parse_entities_cedar(&input.text),
    } {
        Ok(r) => r,
        Err(e) => panic!(
            "Lean entity parsing failed to run: {e}\nInput: {:?}",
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
        (Ok(_), ValidationResponse::Ok(())) | (Err(_), ValidationResponse::Error(_)) => {}
        _ => match known_difference(&rust, &lean) {
            Some(reason) => {
                info!("ignoring known difference ({reason})");
                warn!("input: {:?}", input.text);
            }
            None => panic!(
                "Rust and Lean disagree on parsing entities.\nInput: {:?}\nRust: {:?}\nLean: {:?}",
                input.text,
                rust.as_ref().map(|_| ()).map_err(|e| e.to_string()),
                lean
            ),
        },
    }
});
