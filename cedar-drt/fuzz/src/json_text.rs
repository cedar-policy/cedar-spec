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
    "a",
    "b",
    "c",
    "d",
    "",
    "A B",
    "a\"b",
    "a\\b",
    "a\nb",
    "\u{e9}",
    "e\u{301}",
    "\u{1F600}",
    "\u{0}",
    "\u{7f}",
    "\u{200b}",
    "*",
    "::",
    "Action",
];

/// Writes the JSON of the uid `{"type":..,"id":..}`, sometimes in the `__entity` escape form.
pub fn write_uid(
    u: &mut Unstructured<'_>,
    ty: &str,
    id: &str,
    out: &mut String,
) -> arbitrary::Result<()> {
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
    } else if u.ratio(1, 8)? {
        u.int_in_range(1..=80)?
    } else {
        u.int_in_range(1..=8)?
    };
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
    let n = if u.ratio(1, 8)? {
        pool.len() * 2
    } else {
        pool.len()
    };
    out.push('[');
    for i in 0..n {
        if i > 0 {
            out.push(',');
        }
        // `entity` is the index of the pool uid of this entity; a few documents repeat one.
        let entity = if i < pool.len() && !u.ratio(1, 32)? {
            i
        } else {
            u.int_in_range(0..=pool.len() - 1)?
        };
        let parents: Vec<usize> = match mode {
            // a chain, possibly closed into a cycle
            0 => vec![(entity + 1) % pool.len()],
            // a chain towards the head (no cycle)
            1 => {
                if entity + 1 < pool.len() {
                    vec![entity + 1]
                } else {
                    vec![]
                }
            }
            // a wide fan-out
            2 => (entity + 1..pool.len()).collect(),
            // arbitrary parents, self loops included
            _ => (0..u.int_in_range(0..=4)?)
                .map(|_| u.int_in_range(0..=pool.len() - 1))
                .collect::<arbitrary::Result<_>>()?,
        };
        out.push_str("{\"uid\":");
        write_uid(u, pool[entity].0, &pool[entity].1, out)?;
        out.push_str(",\"attrs\":");
        match u.int_in_range(0..=7)? {
            0 => out.push_str("{\"a\":{\"__extn\":{\"fn\":\"decimal\",\"arg\":\"1.5\"}}}"),
            2 if u.ratio(1, 2)? => {
                out.push_str("{\"a\":");
                write_extn_value(u, out)?;
                out.push('}');
            }
            1 => out.push_str(
                "{\"a\":{\"__entity\":{\"type\":\"User\",\"id\":\"a\"}},\"b\":[1,{\"c\":null}]}",
            ),
            // Number edge cases (integer limits, exponents, `-0`, leading zeros) and repeated
            // keys, in nested attribute values.
            3 => {
                out.push('{');
                for t in 0..u.int_in_range(1..=3)? {
                    if t > 0 {
                        out.push(',');
                    }
                    out.push_str(&serde_json::to_string(*u.choose(IDS)?).unwrap());
                    out.push(':');
                    match u.int_in_range(0..=3)? {
                        0 => out.push_str(u.choose(NUMBER_TOKENS)?),
                        1 => {
                            out.push('[');
                            out.push_str(u.choose(NUMBER_TOKENS)?);
                            out.push(',');
                            out.push_str(u.choose(NUMBER_TOKENS)?);
                            out.push(']');
                        }
                        2 => {
                            out.push_str("{\"n\":");
                            out.push_str(u.choose(NUMBER_TOKENS)?);
                            out.push_str(",\"n\":");
                            out.push_str(u.choose(NUMBER_TOKENS)?);
                            out.push('}');
                        }
                        _ => write_arbitrary_json(u, out)?,
                    }
                }
                out.push('}');
            }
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
        if u.ratio(1, 8)? {
            // Tags: extension values, entity references, nested records, empty and escaped keys,
            // and sometimes a repeated key.
            out.push_str(",\"tags\":{");
            let k = u.int_in_range(0..=3)?;
            for t in 0..k {
                if t > 0 {
                    out.push(',');
                }
                let key = if u.ratio(1, 6)? {
                    "t".to_string()
                } else {
                    (*u.choose(IDS)?).to_string()
                };
                out.push_str(&serde_json::to_string(&key).unwrap());
                out.push(':');
                match u.int_in_range(0..=5)? {
                    0 => out.push('1'),
                    1 => write_extn_value(u, out)?,
                    2 => out.push_str("{\"__entity\":{\"type\":\"User\",\"id\":\"a\"}}"),
                    3 => out.push_str("{\"x\":[1,\"s\",{\"y\":null}]}"),
                    4 => out.push_str("\"s\""),
                    _ => out.push_str("[]"),
                }
            }
            out.push('}');
        }
        out.push('}');
    }
    out.push(']');
    Ok(pool)
}

/// Writes the JSON text of an extension value in the `__extn` escape form, with an argument built
/// from the grammar of the extension type and then edited, so that most arguments are near misses
/// of the syntax of `decimal`, `ip`, `datetime` or `duration` (signs, leading zeros, missing or
/// extra digits, bad separators, overflow, offsets, unit orders, IPv6 abbreviations). The
/// function name is sometimes wrong. The text is used in a context or an attribute.
pub fn write_extn_value(u: &mut Unstructured<'_>, out: &mut String) -> arbitrary::Result<()> {
    const DIGITS: &[&str] = &[
        "0",
        "00",
        "1",
        "5",
        "07",
        "9",
        "99999",
        "922337203685477",
        "9223372036854775807",
        "9223372036854775808",
        "18446744073709551616",
    ];
    const SIGNS: &[&str] = &["", "", "", "-", "+", "--"];
    const UNITS: &[&str] = &["d", "h", "m", "s", "ms", "w", "D", " ", ""];
    const HEX: &[&str] = &[
        "0", "1", "a", "F", "ff", "fff", "ffff", "10000", "g", "", "0000",
    ];
    let digits = |u: &mut Unstructured<'_>| -> arbitrary::Result<String> {
        Ok((*u.choose(DIGITS)?).to_string())
    };
    let (name, arg) = match u.int_in_range(0..=3)? {
        0 => {
            let frac = if u.ratio(1, 6)? {
                String::new()
            } else {
                format!(
                    ".{}",
                    u.choose(&[
                        "0",
                        "5",
                        "0000",
                        "00000",
                        "99999",
                        "",
                        "x",
                        "5000000000000000000000"
                    ])?
                )
            };
            (
                "decimal",
                format!("{}{}{}", u.choose(SIGNS)?, digits(u)?, frac),
            )
        }
        1 => {
            let arg = if u.ratio(1, 2)? {
                let mut s: Vec<String> = Vec::new();
                for _ in 0..u.int_in_range(3..=5)? {
                    s.push(
                        (*u.choose(&[
                            "0", "1", "255", "256", "010", "08", "-1", "1.5", "", "a", "0x1",
                            "1000",
                        ])?)
                        .to_string(),
                    );
                }
                let mut s = s.join(".");
                match u.int_in_range(0..=5)? {
                    0 => s.push_str(&format!(
                        "/{}",
                        u.choose(&["0", "8", "24", "32", "33", "-1", "", "008", "32 ", "a"])?
                    )),
                    1 => s.push_str(&format!("/{}", u.choose(&["31", "32", "0"])?)),
                    _ => {}
                }
                s
            } else {
                let mut groups: Vec<&str> = Vec::new();
                for _ in 0..u.int_in_range(0..=9)? {
                    groups.push(u.choose(HEX)?);
                }
                let mut s = groups.join(":");
                match u.int_in_range(0..=5)? {
                    0 => s = format!("::{s}"),
                    1 => s = format!("{s}::"),
                    2 => s = format!("{s}::{}", u.choose(HEX)?),
                    3 => s.push_str(&format!(
                        ":{}",
                        u.choose(&["1.2.3.4", "256.0.0.1", "1.2.3"])?
                    )),
                    _ => {}
                }
                if u.ratio(1, 4)? {
                    s.push_str(&format!(
                        "/{}",
                        u.choose(&["0", "64", "128", "129", "-1", ""])?
                    ));
                }
                if u.ratio(1, 16)? {
                    s = format!("[{s}]");
                }
                s
            };
            ("ip", arg)
        }
        2 => {
            let date = format!(
                "{}{}-{}-{}",
                u.choose(&["", "-", "+"])?,
                u.choose(&[
                    "1970", "2024", "0000", "9999", "10000", "99", "12345", "0001"
                ])?,
                u.choose(&["01", "02", "12", "13", "00", "1", "2"])?,
                u.choose(&["01", "28", "29", "30", "31", "32", "00", "1"])?
            );
            let time = if u.ratio(1, 3)? {
                String::new()
            } else {
                format!(
                    "T{}:{}:{}{}{}",
                    u.choose(&["00", "23", "24", "25", "7"])?,
                    u.choose(&["00", "59", "60", "6"])?,
                    u.choose(&["00", "59", "60", "61", "0"])?,
                    u.choose(&["", ".0", ".123", ".1234", ".", ".999"])?,
                    u.choose(&[
                        "Z", "z", "", "+0100", "-0100", "+01:00", "+2400", "+0160", "-0000", "+00",
                        "UTC"
                    ])?
                )
            };
            ("datetime", format!("{date}{time}"))
        }
        _ => {
            let mut s = String::from(*u.choose(SIGNS)?);
            for _ in 0..u.int_in_range(0..=4)? {
                s.push_str(&digits(u)?);
                s.push_str(u.choose(UNITS)?);
            }
            ("duration", s)
        }
    };
    let name = if u.ratio(1, 24)? {
        *u.choose(&["Decimal", "date", "ipaddr", "unknown", ""])?
    } else {
        name
    };
    let arg = serde_json::to_string(&arg).unwrap();
    let shape = u.int_in_range(0..=9)?;
    if shape == 0 {
        // the bare string, which is not an extension value
        out.push_str(&arg);
    } else if shape == 1 {
        // the escape without the `__extn` wrapper
        out.push_str(&format!("{{\"fn\":\"{name}\",\"arg\":{arg}}}"));
    } else {
        out.push_str(&format!(
            "{{\"__extn\":{{\"fn\":\"{name}\",\"arg\":{arg}}}}}"
        ));
    }
    Ok(())
}

/// Keys that the formats under test read, used by [`near_miss`] to repeat a key with another
/// value.
const NEAR_MISS_KEYS: &[&str] = &[
    "principal",
    "action",
    "resource",
    "context",
    "entities",
    "policies",
    "staticPolicies",
    "templates",
    "templateLinks",
    "uid",
    "attrs",
    "parents",
    "tags",
    "type",
    "id",
    "__entity",
    "__extn",
    "fn",
    "arg",
    "__expr",
    "sub",
    "Principal",
    "ID",
    "type ",
];

/// Values that [`near_miss`] puts in place of a value or after a repeated key.
const NEAR_MISS_VALUES: &[&str] = &[
    "null",
    "true",
    "0",
    "-0",
    "1.5",
    "1e2",
    "\"\"",
    "\"a\"",
    "\"User\"",
    "[]",
    "{}",
    "[\"User\",\"a\"]",
    "{\"type\":\"User\",\"id\":\"a\"}",
    "{\"__entity\":{\"type\":\"User\",\"id\":\"a\"}}",
    "{\"type\":\"User\"}",
    "{\"id\":\"a\"}",
    "{\"type\":\"Action\",\"id\":\"view\"}",
    "{\"__extn\":{\"fn\":\"ip\",\"arg\":\"1.2.3.4\"}}",
];

/// Byte ranges of the string tokens of `text`, as `(start, end)` with `end` after the closing
/// quote, and whether the token is followed by a colon (that is, it is an object key). The scan
/// does not parse: an unterminated string is dropped.
fn string_tokens(text: &str) -> Vec<(usize, usize, bool)> {
    let bytes = text.as_bytes();
    let mut tokens = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] != b'"' {
            i += 1;
            continue;
        }
        let start = i;
        i += 1;
        while i < bytes.len() && bytes[i] != b'"' {
            i += if bytes[i] == b'\\' { 2 } else { 1 };
        }
        if i >= bytes.len() {
            break;
        }
        i += 1;
        let mut j = i;
        while j < bytes.len() && bytes[j].is_ascii_whitespace() {
            j += 1;
        }
        tokens.push((start, i, j < bytes.len() && bytes[j] == b':'));
    }
    tokens
}

/// Applies one to three structural edits to JSON text without parsing it, so that repeated keys
/// survive. The edits repeat a known key with another value inside a random object (at the start
/// or at the end of the object), replace a string value with a value of another type, replace
/// a key with a near-miss spelling (case, trailing space, prefix), and delete a key and its
/// string value.
pub fn near_miss(u: &mut Unstructured<'_>, text: String) -> arbitrary::Result<String> {
    let mut text = text;
    for _ in 0..u.int_in_range(1..=3)? {
        let tokens = string_tokens(&text);
        match u.int_in_range(0..=3)? {
            0 => {
                let opens: Vec<usize> = text.match_indices('{').map(|(i, _)| i).collect();
                if opens.is_empty() {
                    continue;
                }
                let at = *u.choose(&opens)?;
                let key = *u.choose(NEAR_MISS_KEYS)?;
                let value = *u.choose(NEAR_MISS_VALUES)?;
                if u.arbitrary()? {
                    let rest_empty = text[at + 1..].trim_start().starts_with('}');
                    let sep = if rest_empty { "" } else { "," };
                    text.insert_str(at + 1, &format!("\"{key}\":{value}{sep}"));
                } else if let Some(close) = text[at..].find('}') {
                    // the first closing brace after the opening one, which closes this object
                    // when the object has no nested object before it
                    let close = at + close;
                    let sep = if text[at + 1..close].trim().is_empty() {
                        ""
                    } else {
                        ","
                    };
                    text.insert_str(close, &format!("{sep}\"{key}\":{value}"));
                }
            }
            1 => {
                let values: Vec<_> = tokens.iter().filter(|t| !t.2).collect();
                if values.is_empty() {
                    continue;
                }
                let &(s, e, _) = *u.choose(&values)?;
                text.replace_range(s..e, u.choose(NEAR_MISS_VALUES)?);
            }
            2 => {
                let keys: Vec<_> = tokens.iter().filter(|t| t.2).collect();
                if keys.is_empty() {
                    continue;
                }
                let &(s, e, _) = *u.choose(&keys)?;
                let key = text[s + 1..e - 1].to_string();
                let new = match u.int_in_range(0..=4)? {
                    0 => key.to_uppercase(),
                    1 => format!("{key} "),
                    2 => format!("_{key}"),
                    3 => key
                        .chars()
                        .take(key.chars().count().saturating_sub(1))
                        .collect(),
                    _ => format!("{key}s"),
                };
                text.replace_range(s + 1..e - 1, &new);
            }
            _ => {
                // delete `"key":"value"` together with one separating comma, when both are plain
                let keys: Vec<_> = tokens
                    .iter()
                    .enumerate()
                    .filter(|(_, t)| t.2)
                    .map(|(i, _)| i)
                    .collect();
                if keys.is_empty() {
                    continue;
                }
                let i = *u.choose(&keys)?;
                let (s, e, _) = tokens[i];
                let rest = &text[e..];
                let Some(colon) = rest.find(':') else {
                    continue;
                };
                let after = e + colon + 1;
                let value_end = match text[after..].trim_start().chars().next() {
                    Some('"') => tokens.iter().find(|t| t.0 >= after && !t.2).map(|t| t.1),
                    Some(c) if c != '{' && c != '[' => {
                        text[after..].find([',', '}', ']']).map(|k| after + k)
                    }
                    _ => None,
                };
                if let Some(end) = value_end {
                    let end = if text[end..].starts_with(',') {
                        end + 1
                    } else {
                        end
                    };
                    text.replace_range(s..end, "");
                }
            }
        }
    }
    Ok(text)
}

/// True if `DRT_NEARMISS` is set, which makes the targets apply [`near_miss`] to every generated
/// text; otherwise it is applied to one text in eight.
pub fn want_near_miss(u: &mut Unstructured<'_>) -> arbitrary::Result<bool> {
    Ok(std::env::var_os("DRT_NEARMISS").is_some() || u.ratio(1, 8)?)
}

/// True if some object in `v`, at any depth, satisfies `p`.
fn any_object(
    v: &serde_json::Value,
    p: &dyn Fn(&serde_json::Map<String, serde_json::Value>) -> bool,
) -> bool {
    match v {
        serde_json::Value::Object(o) => p(o) || o.values().any(|w| any_object(w, p)),
        serde_json::Value::Array(a) => a.iter().any(|w| any_object(w, p)),
        _ => false,
    }
}

/// True if `json` is a JSON document for `serde_json` in which some object has an `__extn` key
/// whose value is an object with `"fn": "unknown"`. Rust reads such an object as a partial value
/// (with the extension function `unknown`, or with its looser pattern, which ignores the other
/// keys of the object). The Lean specification has no partial values. A text in which `unknown`
/// only occurs as a string elsewhere (an id, an attribute name) does not count.
pub fn has_unknown_call(json: &str) -> bool {
    let Ok(v) = serde_json::from_str::<serde_json::Value>(json) else {
        return false;
    };
    any_object(&v, &|o| {
        matches!(o.get("__extn"), Some(serde_json::Value::Object(e))
            if e.get("fn") == Some(&serde_json::Value::String("unknown".into())))
    })
}

/// True if some string in the `policies` field of the JSON document `json` calls the function
/// `unknown` (the text `unknown`, white space, then `(`). With the feature `partial-eval`, Rust has
/// an extension function `unknown`, so such a policy parses and its evaluation is a partial value
/// or an error; Lean has no such function and rejects the policy text.
pub fn has_unknown_call_in_policies(json: &str) -> bool {
    policy_strings(json).iter().any(|t| {
        t.match_indices("unknown")
            .any(|(i, w)| t[i + w.len()..].trim_start().starts_with('('))
    })
}

/// True if `json` is a JSON document for `serde_json` in which a string under `policies` contains
/// a character that is white space (Unicode property `White_Space`) and is not ASCII. Rust's
/// policy lexer skips such a character between tokens (`\s` in `grammar.lalrpop`); the Lean
/// specification skips only ASCII white space and rejects the text.
pub fn has_non_ascii_space_in_policies(json: &str) -> bool {
    policy_strings(json)
        .iter()
        .any(|t| t.chars().any(|c| c.is_whitespace() && !c.is_ascii()))
}

/// Returns the strings under the key `policies` of the JSON document `json`, or no string if
/// `json` is not a JSON document for `serde_json`.
fn policy_strings(json: &str) -> Vec<String> {
    fn strings(v: &serde_json::Value, out: &mut Vec<String>) {
        match v {
            serde_json::Value::String(s) => out.push(s.clone()),
            serde_json::Value::Array(a) => a.iter().for_each(|w| strings(w, out)),
            serde_json::Value::Object(o) => o.values().for_each(|w| strings(w, out)),
            _ => {}
        }
    }
    let Ok(v) = serde_json::from_str::<serde_json::Value>(json) else {
        return vec![];
    };
    let mut texts = vec![];
    if let Some(p) = v.get("policies") {
        strings(p, &mut texts);
    }
    texts
}

/// True if `json` is a JSON document for `serde_json` in which some object has an `__entity` key
/// whose value is an array, and also a `type` or an `id` key. Rust reads the uid from the array
/// (serde's sequence form of `TypeAndId`) and ignores `type` and `id`; Lean reads `type` and `id`.
/// So the two sides can read different uids, in either direction of acceptance.
pub fn has_entity_array_beside_type_or_id(json: &str) -> bool {
    let Ok(v) = serde_json::from_str::<serde_json::Value>(json) else {
        return false;
    };
    any_object(&v, &|o| {
        matches!(o.get("__entity"), Some(serde_json::Value::Array(_)))
            && (o.contains_key("type") || o.contains_key("id"))
    })
}
