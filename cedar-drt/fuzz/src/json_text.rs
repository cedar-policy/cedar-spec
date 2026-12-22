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

//! Generators of JSON text for fuzz targets that test JSON parsers.
//!
//! These write text, not `serde_json::Value`, because the parsers can differ on things that a
//! `Value` cannot hold because `serde` makes specific decisions. For example, on objects that
//! repeat a key, and number tokens such as `1e2` and `-0`.
//! The text is built from a [`Vocabulary`] of the words that the format under test treats specially, so that
//! the fuzzer reaches the code that handles them. [`mutate`] then damages some of the text.

use crate::arbitrary_json::ArbitraryJson;
use libfuzzer_sys::arbitrary::{self, Unstructured};

/// The words that the format under test treats specially.
pub struct Vocabulary {
    /// Object keys
    pub keys: &'static [&'static str],
    /// String values
    pub strings: &'static [&'static str],
    /// JSON text that is inserted as it is, for what cannot be written through a Rust string:
    /// a `\u` escape of a lone surrogate, an invalid escape, and so on
    pub literals: &'static [&'static str],
}

/// Number tokens, including some that `serde_json` and `Lean.Json` read differently.
pub const NUMBER_TOKENS: &[&str] = &[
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
    "0e0",
    "-0.0",
    "1E+2",
    "1e309",
    "-1e309",
    "1e-400",
    "1.7976931348623157e308",
    "1.7976931348623158e308",
    "100000000000000000000000000000000000000000000000000",
    "01",
    "1e",
    "1.",
    "+1",
];

/// Writes a JSON string literal: usually a word of the vocabulary, otherwise an arbitrary string.
pub fn write_string(
    u: &mut Unstructured<'_>,
    vocab: &Vocabulary,
    out: &mut String,
) -> arbitrary::Result<()> {
    let s: String = if u.ratio(3, 4)? {
        (*u.choose(vocab.strings)?).to_string()
    } else {
        u.arbitrary()?
    };
    out.push_str(&serde_json::to_string(&s).unwrap_or_else(|_| "\"\"".into()));
    Ok(())
}

/// Writes an object key (a JSON string literal): usually a key of the vocabulary.
pub fn write_key(
    u: &mut Unstructured<'_>,
    vocab: &Vocabulary,
    out: &mut String,
) -> arbitrary::Result<()> {
    if u.ratio(3, 4)? {
        out.push_str(&format!("\"{}\"", u.choose(vocab.keys)?));
        Ok(())
    } else {
        write_string(u, vocab, out)
    }
}

/// Writes a JSON value of an unrestricted shape, with the leaves and keys drawn from the
/// vocabulary. An object may repeat a key. Some subtrees come from [`ArbitraryJson`], which
/// produces floats and integers above the `i64` range.
pub fn write_json(
    u: &mut Unstructured<'_>,
    vocab: &Vocabulary,
    depth: usize,
    out: &mut String,
) -> arbitrary::Result<()> {
    let max_kind = if depth == 0 { 5 } else { 8 };
    match u.int_in_range(0..=max_kind)? {
        0 => out.push_str("null"),
        1 => out.push_str(if u.arbitrary()? { "true" } else { "false" }),
        2 => out.push_str(u.choose(NUMBER_TOKENS)?),
        3 | 4 => write_string(u, vocab, out)?,
        5 => out.push_str(u.choose(vocab.literals)?),
        6 => {
            out.push('[');
            for i in 0..u.int_in_range(0..=3)? {
                if i > 0 {
                    out.push(',');
                }
                write_json(u, vocab, depth - 1, out)?;
            }
            out.push(']');
        }
        7 => {
            out.push('{');
            for i in 0..u.int_in_range(0..=4)? {
                if i > 0 {
                    out.push(',');
                }
                write_key(u, vocab, out)?;
                out.push(':');
                write_json(u, vocab, depth - 1, out)?;
            }
            out.push('}');
        }
        _ => write_arbitrary_json(u, out)?,
    }
    Ok(())
}

/// Writes the text of an [`ArbitraryJson`] value.
pub fn write_arbitrary_json(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    let value: serde_json::Value = u.arbitrary::<ArbitraryJson>()?.into();
    out.push_str(&value.to_string());
    Ok(())
}

/// Characters that a mutation inserts: the structural characters of JSON, and an escape.
const INSERTED: &[char] = &['{', '}', '[', ']', ',', ':', '"', '\\'];

/// Makes between 0 and 3 small edits to `text`: it deletes or duplicates a character, swaps two
/// neighbors, inserts a structural character, or truncates the text. The result is often
/// invalid JSON, and often close to valid JSON.
pub fn mutate(u: &mut Unstructured<'_>, text: String) -> arbitrary::Result<String> {
    let mut chars: Vec<char> = text.chars().collect();
    for _ in 0..u.int_in_range(0..=3)? {
        if chars.is_empty() {
            break;
        }
        let i = u.int_in_range(0..=chars.len() - 1)?;
        match u.int_in_range(0..=4)? {
            0 => {
                chars.remove(i);
            }
            1 => chars.insert(i, chars[i]),
            2 => {
                let j = (i + 1).min(chars.len() - 1);
                chars.swap(i, j);
            }
            3 => chars.insert(i, *u.choose(INSERTED)?),
            _ => chars.truncate(i),
        }
    }
    Ok(chars.into_iter().collect())
}

/// Entity types of the hierarchy generator: with and without namespaces, with the basename
/// `Action` (which Cedar treats as an action entity) and with the keyword-like names.
pub const TYPES: &[&str] = &[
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
pub const IDS: &[&str] = &[
    "a", "b", "c", "d", "", "A B", "a\"b", "a\\b", "a\nb", "\u{e9}", "e\u{301}", "\u{1F600}",
    "\u{0}", "\u{7f}", "\u{200b}", "*", "::", "Action",
];

/// Writes the JSON of the uid `{"type":..,"id":..}`, sometimes in the `__entity` escape form.
pub fn write_uid(u: &mut Unstructured<'_>, ty: &str, id: &str, out: &mut String) -> arbitrary::Result<()> {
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
/// non-action parents. If `DRT_LARGE` is set, the pool has 100 to 300 uids. Entity uids are drawn from a small pool so that the same uid is used as an
/// entity and as a parent. Returns the pool, as the pairs of type and id that were drawn.
pub fn write_hierarchy(
    u: &mut Unstructured<'_>,
    out: &mut String,
) -> arbitrary::Result<Vec<(&'static str, String)>> {
    let pool_size = if std::env::var_os("DRT_LARGE").is_some() {
        u.int_in_range(100..=300)?
    } else if u.ratio(1, 8)? { u.int_in_range(1..=80)? } else { u.int_in_range(1..=8)? };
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
    Ok(pool)
}

