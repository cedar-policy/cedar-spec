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

//! Parsing an arbitrary string as partial entities never panics, and anything it accepts is
//! written to JSON that parses back and writes the same JSON again.

#![no_main]
use cedar_drt_inner::fuzz_target;
use cedar_policy::{PartialEntities, Schema, tpe_err::EntitiesError};
use std::str::FromStr;
use std::sync::LazyLock;

/// Records (nested, optional and required), sets, entity references, extension values, tags, and a
/// record type with an `__extn` attribute (where a marker is ambiguous)
static SCHEMA: LazyLock<Schema> = LazyLock::new(|| {
    Schema::from_str(
        r#"
    type X = { "__extn": { "fn": String, "arg": String } };
    entity G;
    entity U in [G] { r: { a: Long, b?: Set<U> }, ip?: ipaddr, x?: X } tags { a?: Long };
"#,
    )
    .unwrap()
});

fuzz_target!(|input: String| {
    let schema = &*SCHEMA;
    let Ok(entities) = PartialEntities::from_json_str(&input, schema) else {
        return;
    };
    // Writing fails on a value shaped like a marker or a record with a reserved key, which parse.
    let json = match entities.to_json_value(schema) {
        Ok(json) => json,
        Err(EntitiesError::AmbiguousMarker(_) | EntitiesError::Serialization(_)) => return,
        Err(e) => panic!("parsed entities should serialize: {e}"),
    };
    let reparsed = PartialEntities::from_json_value(json.clone(), schema)
        .unwrap_or_else(|e| panic!("written JSON should parse: {e}\n{json}"));
    assert_eq!(
        reparsed.to_json_value(schema).ok(),
        Some(json),
        "JSON changed after a round trip"
    );
});
