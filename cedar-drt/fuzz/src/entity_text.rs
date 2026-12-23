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

//! Generators of documents in the Cedar text entity format, for fuzz targets that test the
//! parsers of this format.
//!
//! A document is written from a vocabulary of the words that the format treats specially
//! (keywords, namespaces, entity types, entity ids, record keys, extension functions, comments and
//! white space). Entity uids are drawn from a small pool, so that one uid appears as a declared
//! entity, as a parent and as a value. [`mutate`] then damages some of the text, which produces
//! near misses of the format.

use libfuzzer_sys::arbitrary::{self, Unstructured};

/// Keywords of the format. They can also be used as path segments, record keys and annotation
/// keys.
pub const KEYWORDS: &[&str] = &["namespace", "instance", "in", "tags", "true", "false"];

/// Words that are reserved in Cedar policies and that Cedar does not accept in an entity type.
pub const RESERVED: &[&str] = &[
    "if",
    "then",
    "else",
    "has",
    "like",
    "is",
    "__cedar",
    "principal",
    "action",
    "resource",
    "context",
];

/// Entity types: plain, namespaced, with the basename `Action`, and with keywords.
pub const TYPES: &[&str] = &[
    "User",
    "Group",
    "Action",
    "N::User",
    "N::Group",
    "N::M::User",
    "N::Action",
    "Action::B",
    "action",
    "in::User",
    "tags",
    "namespace::instance",
    "true",
    "__cedar::User",
    "if::User",
    "User::if",
];

/// Namespaces of a block.
pub const NAMESPACES: &[&str] = &["N", "M", "N::M", "A", "Action", "in", "__cedar", "if"];

/// Entity ids and string contents, including escapes and non-ASCII characters. The text is
/// the content of the string, which is escaped by [`write_str`].
pub const IDS: &[&str] = &[
    "a",
    "b",
    "c",
    "",
    "A B",
    "a\"b",
    "a'b",
    "a\\b",
    "a\nb",
    "a\tb",
    "\u{e9}",
    "e\u{301}",
    "\u{1F600}",
    "\u{0}",
    "\u{7f}",
    "\u{200b}",
    "*",
    "::",
    "Action",
    "\u{85}",
    "\u{a0}",
];

/// Record keys and annotation keys.
pub const KEYS: &[&str] = &[
    "a",
    "b",
    "name",
    "age",
    "x",
    "if",
    "in",
    "tags",
    "namespace",
    "true",
    "false",
    "instance",
    "__extn",
    "__entity",
    "Action",
    "_",
    "a1",
];

/// Extension function names, with other names that are not extension functions.
pub const FUNCTIONS: &[&str] = &[
    "ip",
    "decimal",
    "datetime",
    "duration",
    "offset",
    "toDate",
    "toTime",
    "toDuration",
    "isIpv4",
    "isInRange",
    "lessThan",
    "unknown",
    "nope",
    "contains",
    "if",
    "in",
    "true",
];

/// String arguments of extension constructors, valid and invalid.
pub const EXTENSION_STRINGS: &[&str] = &[
    "127.0.0.1",
    "127.0.0.1/24",
    "::1",
    "::1/128",
    "192.168.0.256",
    "1.5",
    "1.50000",
    "1.",
    "-0.5",
    "922337203685477.5807",
    "922337203685477.5808",
    "1970-01-01",
    "2024-01-01T00:00:00Z",
    "2024-02-30",
    "2024-01-01T00:00:00.123+0100",
    "1h",
    "1d2h3m4s5ms",
    "-1ms",
    "0ms",
    "1h1h",
    "",
    "x",
    "1 h",
    " 1",
];

/// Integer tokens, including values at the limits of 64 bits.
pub const INTEGERS: &[&str] = &[
    "0",
    "1",
    "42",
    "00",
    "007",
    "9223372036854775807",
    "9223372036854775808",
    "9223372036854775809",
    "18446744073709551616",
    "99999999999999999999999",
];

/// White space between tokens. The first five are the white space of the format. The others are
/// not, and a document that contains them is rejected.
const SPACES: &[&str] = &[
    " ", "\n", "\t", "\r", "\u{c}", "  ", "\r\n", "\u{b}", "\u{a0}", "\u{2028}", "\u{feff}",
    "\u{85}",
];

/// Comments, each ending in a line feed or a carriage return.
const COMMENTS: &[&str] = &[
    "// c\n",
    "//\n",
    "// instance X::\"x\";\n",
    "// \"\n",
    "// \u{e9}\r",
    "//\r\n",
    "/* b */",
    "# h\n",
];

/// Generator state: the options that one document uses.
struct Gen<'a, 'b> {
    u: &'a mut Unstructured<'b>,
    out: String,
    /// Namespace of the block that is being written, if any.
    in_block: bool,
    /// Probability (as a denominator) that a token is followed by a comment, and the share of
    /// unusual white space. Zero for a plain document.
    noise: u32,
    /// Whether to draw the unusual choices (reserved words, bad escapes) at all.
    wild: bool,
    /// Whether to restrict entity types and namespaces to valid names, so that most documents
    /// are accepted and the translation (namespaces, closure, duplicates) is exercised.
    valid: bool,
}

impl<'a, 'b> Gen<'a, 'b> {
    fn pick(&mut self, xs: &[&'static str]) -> arbitrary::Result<&'static str> {
        Ok(*self.u.choose(xs)?)
    }

    /// Writes white space, and sometimes a comment, between two tokens.
    fn sp(&mut self) -> arbitrary::Result<()> {
        if self.noise > 0 && self.u.int_in_range(0..=self.noise)? == 0 {
            let c = if self.wild || self.u.ratio(3, 4)? {
                self.pick(COMMENTS)?
            } else {
                "// c\n"
            };
            self.out.push_str(c);
        }
        if self.noise > 0 && self.u.int_in_range(0..=self.noise)? == 0 {
            let s = if self.wild {
                self.pick(SPACES)?
            } else {
                self.pick(&SPACES[..5])?
            };
            self.out.push_str(s);
        } else {
            self.out.push(' ');
        }
        Ok(())
    }

    fn tok(&mut self, t: &str) -> arbitrary::Result<()> {
        self.out.push_str(t);
        self.sp()
    }

    /// Writes the string literal of `s`, with escapes. Sometimes writes an invalid escape.
    fn string(&mut self, s: &str) -> arbitrary::Result<()> {
        write_str(self.u, s, self.wild, &mut self.out)
    }

    /// Draws an entity type. With `valid`, only types that are valid names.
    fn ty(&mut self) -> arbitrary::Result<&'static str> {
        if self.valid {
            self.pick(&TYPES[..10])
        } else {
            self.pick(TYPES)
        }
    }

    fn ident_seg(&mut self) -> arbitrary::Result<&'static str> {
        if self.wild && self.u.ratio(1, 8)? {
            self.pick(RESERVED)
        } else if self.u.ratio(1, 6)? {
            self.pick(KEYWORDS)
        } else {
            self.pick(&["a", "b", "User", "X", "_x", "A1", "a_b"])
        }
    }

    /// Writes an entity reference `T::"id"` whose type is drawn from `TYPES`.
    fn entity_ref(&mut self, pool: &[(&'static str, &'static str)]) -> arbitrary::Result<()> {
        let (ty, id) = if !pool.is_empty() && self.u.ratio(7, 8)? {
            *self.u.choose(pool)?
        } else {
            (self.ty()?, self.pick(IDS)?)
        };
        let ty = if self.wild && self.u.ratio(1, 16)? {
            let seg = self.ident_seg()?;
            format!("{ty}::{seg}")
        } else {
            ty.to_string()
        };
        // Sometimes spaces around `::`.
        if self.noise > 0 && self.u.ratio(1, 6)? {
            let parts: Vec<&str> = ty.split("::").collect();
            for p in parts {
                self.out.push_str(p);
                self.sp()?;
                self.tok("::")?;
            }
        } else {
            self.out.push_str(&ty);
            self.out.push_str("::");
        }
        self.string(id)
    }

    fn call_args(
        &mut self,
        depth: usize,
        pool: &[(&'static str, &'static str)],
    ) -> arbitrary::Result<()> {
        self.tok("(")?;
        let n = if self.u.ratio(4, 5)? {
            1
        } else {
            self.u.int_in_range(0..=3)?
        };
        for i in 0..n {
            if i > 0 {
                self.tok(",")?;
            }
            if self.u.ratio(3, 4)? {
                let s = self.pick(EXTENSION_STRINGS)?;
                self.string(s)?;
            } else {
                self.value(depth, pool)?;
            }
            self.sp()?;
        }
        if n > 0 && self.u.ratio(1, 8)? {
            self.tok(",")?;
        }
        self.out.push(')');
        Ok(())
    }

    fn value(
        &mut self,
        depth: usize,
        pool: &[(&'static str, &'static str)],
    ) -> arbitrary::Result<()> {
        let max = if depth == 0 { 5 } else { 9 };
        match self.u.int_in_range(0..=max)? {
            0 => {
                if self.u.ratio(1, 4)? {
                    self.out.push('-');
                    if self.u.ratio(1, 4)? {
                        self.sp()?;
                    }
                }
                let n = self.pick(INTEGERS)?;
                self.out.push_str(n);
            }
            1 => {
                let s = self.pick(IDS)?;
                self.string(s)?;
            }
            2 => self
                .out
                .push_str(if self.u.arbitrary()? { "true" } else { "false" }),
            3 | 4 => self.entity_ref(pool)?,
            5 => {
                // An extension call.
                let f = self.pick(FUNCTIONS)?;
                self.out.push_str(f);
                self.call_args(depth, pool)?;
            }
            6 | 7 => {
                self.tok("[")?;
                for i in 0..self.u.int_in_range(0..=3)? {
                    if i > 0 {
                        self.tok(",")?;
                    }
                    self.value(depth - 1, pool)?;
                    self.sp()?;
                }
                if self.u.ratio(1, 8)? {
                    self.tok(",")?;
                }
                self.out.push(']');
            }
            _ => self.record(depth - 1, pool)?,
        }
        Ok(())
    }

    fn key(&mut self) -> arbitrary::Result<()> {
        if self.u.ratio(1, 4)? {
            let k = self.pick(KEYS)?;
            self.string(k)
        } else {
            let k = self.pick(KEYS)?;
            self.out.push_str(k);
            Ok(())
        }
    }

    /// Writes `{ k: v, ... }`. Keys may repeat.
    fn record(
        &mut self,
        depth: usize,
        pool: &[(&'static str, &'static str)],
    ) -> arbitrary::Result<()> {
        self.tok("{")?;
        let n = self.u.int_in_range(0..=4)?;
        for i in 0..n {
            if i > 0 {
                self.tok(",")?;
            }
            self.key()?;
            self.sp()?;
            self.tok(":")?;
            self.value(depth, pool)?;
            self.sp()?;
        }
        if n > 0 && self.u.ratio(1, 8)? {
            self.tok(",")?;
        }
        self.out.push('}');
        Ok(())
    }

    fn annotations(&mut self) -> arbitrary::Result<()> {
        if !self.u.ratio(1, 5)? {
            return Ok(());
        }
        for _ in 0..self.u.int_in_range(1..=3)? {
            self.tok("@")?;
            let k = self.pick(KEYS)?;
            self.out.push_str(k);
            if self.u.ratio(1, 2)? {
                self.sp()?;
                self.tok("(")?;
                let v = self.pick(IDS)?;
                self.string(v)?;
                self.tok(")")?;
            } else {
                self.sp()?;
            }
        }
        Ok(())
    }

    fn decl(&mut self, pool: &[(&'static str, &'static str)]) -> arbitrary::Result<()> {
        self.annotations()?;
        self.tok("instance")?;
        self.entity_ref(pool)?;
        self.sp()?;
        if self.u.ratio(1, 2)? {
            self.tok("in")?;
            if self.u.ratio(1, 3)? {
                self.entity_ref(pool)?;
            } else {
                self.tok("[")?;
                for i in 0..self.u.int_in_range(0..=3)? {
                    if i > 0 {
                        self.tok(",")?;
                    }
                    self.entity_ref(pool)?;
                    self.sp()?;
                }
                if self.u.ratio(1, 8)? {
                    self.tok(",")?;
                }
                self.out.push(']');
            }
            self.sp()?;
        }
        if self.u.ratio(1, 2)? {
            if self.u.ratio(1, 2)? {
                self.tok("=")?;
            }
            self.record(2, pool)?;
            self.sp()?;
        }
        if self.u.ratio(1, 5)? {
            self.tok("tags")?;
            self.record(2, pool)?;
            self.sp()?;
        }
        if self.in_block || !self.u.ratio(1, 64)? {
            self.tok(";")?;
        }
        Ok(())
    }

    fn document(&mut self) -> arbitrary::Result<()> {
        // A pool of uids, so that the same uid is declared, a parent and a value.
        let n = self.u.int_in_range(1..=6)?;
        let mut pool = Vec::new();
        for _ in 0..n {
            pool.push((self.ty()?, self.pick(IDS)?));
        }
        // Occasionally a single-identifier type, to exercise namespace resolution.
        if self.u.ratio(1, 2)? {
            pool.push(("User", self.pick(IDS)?));
            pool.push(("Group", self.pick(IDS)?));
        }
        for _ in 0..self.u.int_in_range(0..=6)? {
            if self.u.ratio(1, 4)? {
                self.annotations()?;
                self.tok("namespace")?;
                let ns = if self.valid {
                    self.pick(&NAMESPACES[..4])?
                } else {
                    self.pick(NAMESPACES)?
                };
                self.out.push_str(ns);
                self.sp()?;
                self.tok("{")?;
                self.in_block = true;
                for _ in 0..self.u.int_in_range(0..=3)? {
                    self.decl(&pool)?;
                    self.sp()?;
                }
                self.in_block = false;
                self.out.push('}');
                self.sp()?;
            } else {
                self.decl(&pool)?;
                self.sp()?;
            }
        }
        Ok(())
    }
}

/// Writes `s` as a Cedar string literal. Characters that need an escape are escaped, sometimes
/// as `\u{..}`. If `wild`, sometimes an escape that is not valid or a lone `\` is written.
pub fn write_str(
    u: &mut Unstructured<'_>,
    s: &str,
    wild: bool,
    out: &mut String,
) -> arbitrary::Result<()> {
    out.push('"');
    for c in s.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str(if u.ratio(1, 2)? { "\\n" } else { "\\u{a}" }),
            '\t' => out.push_str("\\t"),
            '\0' => out.push_str("\\0"),
            '\'' if u.ratio(1, 2)? => out.push_str("\\'"),
            c if u.ratio(1, 8)? => out.push_str(&format!("\\u{{{:x}}}", c as u32)),
            c => out.push(c),
        }
    }
    if wild && u.ratio(1, 16)? {
        out.push_str(u.choose(&[
            "\\q",
            "\\",
            "\\u{110000}",
            "\\u{d800}",
            "\\u{}",
            "\\u{1234567}",
            "\\u0041",
            "\\*",
            "\\x41",
            "\\x7f",
            "\\x80",
            "\\r",
            "\\u{0000000a}",
        ])?);
    }
    out.push('"');
    Ok(())
}

/// Characters that a mutation inserts: the punctuation of the format, quotes and a backslash.
const INSERTED: &[char] = &[
    '{', '}', '[', ']', '(', ')', ',', ':', ';', '=', '@', '"', '\\', '-', '/', '\'',
];

/// Makes between 0 and 3 small edits to `text`: it deletes or duplicates a character, swaps two
/// neighbors, inserts a punctuation character, or truncates the text. The result is often
/// invalid, and often close to a valid document.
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

/// Writes a document of the vocabulary. The arguments select a distribution: `noise`
/// is the rate of comments and unusual white space (0 for none), `wild` allows reserved words
/// in types, invalid escapes and white space that is not part of the format, and `valid`
/// restricts types and namespaces to valid names.
pub fn write_document(
    u: &mut Unstructured<'_>,
    noise: u32,
    wild: bool,
    valid: bool,
    out: &mut String,
) -> arbitrary::Result<()> {
    let mut g = Gen {
        u,
        out: String::new(),
        in_block: false,
        noise,
        wild,
        valid,
    };
    g.document()?;
    out.push_str(&g.out);
    Ok(())
}
