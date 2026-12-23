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

//! Generators of schemas in the Cedar schema text format, for fuzz targets that test the
//! parsers of this format.
//!
//! A schema is written from a vocabulary of the words that the format treats specially
//! (keywords, reserved names, namespaces, entity and common type names, action names, annotations,
//! comments and white space). The names come from small pools, so that one name appears as a
//! declaration and as a reference, and so that references resolve in the current namespace, in the
//! empty namespace, or not at all. [`mutate`] then damages some of the text, which produces near
//! misses of the format.

use libfuzzer_sys::arbitrary::{self, Unstructured};

pub use crate::entity_text::mutate;
use crate::entity_text::write_str;

/// Names of entity types and common types that are valid.
const NAMES: &[&str] = &["User", "Group", "Photo", "A", "B", "T"];

/// Names that the schema format treats specially: keywords, reserved identifiers, the base names
/// that common types cannot have, the extension types, and the names that Cedar reserves.
const SPECIAL: &[&str] = &[
    "Action",
    "String",
    "Long",
    "Bool",
    "Boolean",
    "Entity",
    "Extension",
    "Record",
    "Set",
    "ipaddr",
    "decimal",
    "datetime",
    "duration",
    "__cedar",
    "namespace",
    "external",
    "entity",
    "in",
    "type",
    "appliesTo",
    "principal",
    "resource",
    "context",
    "attributes",
    "tags",
    "enum",
    "action",
    "true",
    "false",
    "if",
    "then",
    "else",
    "has",
    "like",
    "is",
    "_x",
    "A1",
];

/// Namespaces of a block.
const NAMESPACES: &[&str] = &[
    "N", "M", "N::M", "A", "Action", "__cedar", "in", "if", "String",
];

/// Qualified names of entity and common types.
const QUALIFIED: &[&str] = &[
    "N::User",
    "N::A",
    "M::A",
    "N::M::B",
    "::User",
    "__cedar::String",
    "__cedar::ipaddr",
    "__cedar::Long",
    "N::Action",
    "Action::A",
];

/// Names of actions: identifiers and strings, with escapes.
const ACTIONS: &[&str] = &[
    "read",
    "write",
    "view",
    "a",
    "b",
    "",
    "A B",
    "a\"b",
    "a\\b",
    "\u{e9}",
    "\u{1F600}",
    "*",
    "\n",
];

/// Attribute names and annotation keys.
const KEYS: &[&str] = &[
    "a", "b", "name", "age", "x", "in", "tags", "entity", "Set", "String", "if", "true", "doc",
    "__x", "\u{e9}", "a b", "",
];

/// Contents of the string of an annotation.
const VALUES: &[&str] = &["", "v", "a b", "\"", "\\", "\n", "\u{e9}"];

/// White space between tokens. The first six are the white space of the format. The others are
/// not, and a text that contains them is rejected.
const SPACES: &[&str] = &[
    " ", "\n", "\t", "\r", "\u{c}", "\u{b}", "  ", "\r\n", "\u{a0}", "\u{2028}", "\u{feff}",
    "\u{85}", "\u{3000}",
];

/// Comments, each ending in a line feed or a carriage return.
const COMMENTS: &[&str] = &[
    "// c\n",
    "//\n",
    "// entity A;\n",
    "// \"\n",
    "// \u{e9}\r",
    "//\r\n",
    "/* b */",
    "# h\n",
];

/// Generator state: the options that one text uses.
struct Gen<'a, 'b> {
    u: &'a mut Unstructured<'b>,
    out: String,
    /// Probability (as a denominator) that a token is followed by a comment and the share of
    /// unusual white space. Zero for a plain text.
    noise: u32,
    /// Whether to draw the unusual choices (reserved names, bad escapes, white space that is not
    /// part of the format) at all.
    wild: bool,
    /// Whether to restrict names to valid ones, so that most texts are accepted and resolution
    /// is exercised.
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
                self.pick(&SPACES[..6])?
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

    fn string(&mut self, s: &str) -> arbitrary::Result<()> {
        write_str(self.u, s, self.wild, &mut self.out)
    }

    /// Writes an optional trailing comma.
    fn trailing_comma(&mut self) -> arbitrary::Result<()> {
        if self.u.ratio(1, 6)? {
            self.tok(",")?;
        }
        Ok(())
    }

    /// Draws a name for a declaration or a reference.
    fn name(&mut self) -> arbitrary::Result<&'static str> {
        if !self.valid && self.u.ratio(1, 5)? {
            self.pick(SPECIAL)
        } else if self.valid && self.u.ratio(1, 12)? {
            self.pick(&SPECIAL[..13])
        } else {
            self.pick(NAMES)
        }
    }

    /// Draws a path, which is a name or a qualified name.
    fn path(&mut self) -> arbitrary::Result<String> {
        if self.u.ratio(1, 5)? {
            let q = *self.u.choose(if self.valid {
                &QUALIFIED[..6]
            } else {
                QUALIFIED
            })?;
            Ok(q.to_string())
        } else {
            Ok(self.name()?.to_string())
        }
    }

    /// Writes a path, sometimes with white space around the `::`.
    fn write_path(&mut self, p: &str) -> arbitrary::Result<()> {
        if self.noise > 0 && self.u.ratio(1, 6)? {
            let mut first = true;
            for seg in p.split("::") {
                if !first {
                    self.tok("::")?;
                }
                first = false;
                self.out.push_str(seg);
                self.sp()?;
            }
        } else {
            self.out.push_str(p);
        }
        Ok(())
    }

    fn annotations(&mut self) -> arbitrary::Result<()> {
        if !self.u.ratio(1, 6)? {
            return Ok(());
        }
        for _ in 0..self.u.int_in_range(1..=3)? {
            self.tok("@")?;
            let k = if self.wild && self.u.ratio(1, 8)? {
                self.pick(SPECIAL)?
            } else {
                self.pick(KEYS)?
            };
            // A key that is not an identifier is written anyway; the lexer rejects it.
            self.out.push_str(k);
            self.sp()?;
            if self.u.ratio(1, 2)? {
                self.tok("(")?;
                let v = self.pick(VALUES)?;
                self.string(v)?;
                self.tok(")")?;
            }
        }
        Ok(())
    }

    /// Writes an entity type or common type reference.
    fn type_(&mut self, depth: usize) -> arbitrary::Result<()> {
        match self.u.int_in_range(0..=if depth == 0 { 3 } else { 6 })? {
            0 => self.out.push_str("Long"),
            1 => self.out.push_str("String"),
            2 => self.out.push_str("Bool"),
            3 => {
                let p = self.path()?;
                self.write_path(&p)?;
            }
            4 | 5 => {
                self.tok("Set")?;
                self.tok("<")?;
                self.type_(depth - 1)?;
                self.sp()?;
                self.out.push('>');
            }
            _ => self.record(depth - 1)?,
        }
        Ok(())
    }

    fn attr_name(&mut self) -> arbitrary::Result<()> {
        let k = self.pick(KEYS)?;
        if self.u.ratio(1, 3)? || !k.chars().all(|c| c.is_ascii_alphanumeric() || c == '_') {
            self.string(k)
        } else {
            self.out.push_str(k);
            Ok(())
        }
    }

    /// Writes `{ k: T, k?: T, ... }`. Names may repeat.
    fn record(&mut self, depth: usize) -> arbitrary::Result<()> {
        self.tok("{")?;
        for i in 0..self.u.int_in_range(0..=4)? {
            if i > 0 {
                self.tok(",")?;
            }
            self.annotations()?;
            self.attr_name()?;
            self.sp()?;
            if self.u.ratio(1, 4)? {
                self.tok("?")?;
            }
            self.tok(":")?;
            self.type_(depth)?;
            self.sp()?;
        }
        self.trailing_comma()?;
        self.out.push('}');
        Ok(())
    }

    /// Writes a list of paths, either `P` or `[P, Q]`. The single form is a syntax error where a
    /// list is required, and the generator uses it only where Rust accepts it.
    fn path_list(&mut self, bare_ok: bool) -> arbitrary::Result<()> {
        if bare_ok && self.u.ratio(1, 3)? {
            let p = self.path()?;
            return self.write_path(&p);
        }
        self.tok("[")?;
        for i in 0..self.u.int_in_range(0..=3)? {
            if i > 0 {
                self.tok(",")?;
            }
            let p = self.path()?;
            self.write_path(&p)?;
            self.sp()?;
        }
        self.trailing_comma()?;
        self.out.push(']');
        Ok(())
    }

    fn action_name(&mut self) -> arbitrary::Result<()> {
        let a = self.pick(ACTIONS)?;
        if self.u.ratio(1, 2)? && a.chars().all(|c| c.is_ascii_alphanumeric()) && !a.is_empty() {
            self.out.push_str(a);
            Ok(())
        } else {
            self.string(a)
        }
    }

    /// Writes `A`, `A, B` or the like: the names of one entity declaration.
    fn entity_names(&mut self) -> arbitrary::Result<()> {
        let max = if self.u.ratio(1, 6)? { 3 } else { 1 };
        for i in 0..self.u.int_in_range(1..=max)? {
            if i > 0 {
                self.tok(",")?;
            }
            let n = self.name()?;
            self.out.push_str(n);
            self.sp()?;
        }
        Ok(())
    }

    fn entity(&mut self) -> arbitrary::Result<()> {
        if self.wild && self.u.ratio(1, 8)? {
            self.tok("external")?;
            self.tok("entity")?;
            self.entity_names()?;
            if self.u.ratio(1, 2)? {
                self.tok("in")?;
                self.path_list(true)?;
                self.sp()?;
            }
            return Ok(());
        }
        self.tok("entity")?;
        self.entity_names()?;
        if self.u.ratio(1, 6)? {
            self.tok("enum")?;
            self.tok("[")?;
            for i in 0..self.u.int_in_range(0..=3)? {
                if i > 0 {
                    self.tok(",")?;
                }
                let s = self.pick(ACTIONS)?;
                self.string(s)?;
                self.sp()?;
            }
            self.trailing_comma()?;
            self.out.push(']');
            return Ok(());
        }
        if self.u.ratio(1, 2)? {
            self.tok("in")?;
            self.path_list(true)?;
            self.sp()?;
        }
        if self.u.ratio(1, 2)? {
            if self.u.ratio(1, 2)? {
                self.tok("=")?;
            }
            self.record(2)?;
            self.sp()?;
        }
        if self.u.ratio(1, 5)? {
            self.tok("tags")?;
            self.type_(2)?;
            self.sp()?;
        }
        Ok(())
    }

    fn action(&mut self) -> arbitrary::Result<()> {
        if self.wild && self.u.ratio(1, 8)? {
            self.tok("external")?;
        }
        self.tok("action")?;
        let max = if self.u.ratio(1, 6)? { 3 } else { 1 };
        for i in 0..self.u.int_in_range(1..=max)? {
            if i > 0 {
                self.tok(",")?;
            }
            self.action_name()?;
            self.sp()?;
        }
        if self.u.ratio(1, 3)? {
            self.tok("in")?;
            // Parents: `a`, `"a"`, `T::"a"`, or a list of these.
            let n = if self.u.ratio(1, 2)? { 1 } else { 2 };
            let list = n > 1 || self.u.ratio(1, 2)?;
            if list {
                self.tok("[")?;
            }
            for i in 0..n {
                if i > 0 {
                    self.tok(",")?;
                }
                if self.u.ratio(1, 2)? {
                    let p = self.pick(&["Action", "N::Action", "A", "User"])?;
                    self.write_path(p)?;
                    self.tok("::")?;
                }
                self.action_name()?;
                self.sp()?;
            }
            if list {
                self.trailing_comma()?;
                self.out.push(']');
            }
            self.sp()?;
        }
        if self.u.ratio(2, 3)? {
            self.tok("appliesTo")?;
            self.tok("{")?;
            let mut parts = vec!["principal", "resource", "context"];
            if self.wild && self.u.ratio(1, 6)? {
                parts.remove(self.u.int_in_range(0..=2)?);
            }
            if self.wild && self.u.ratio(1, 8)? {
                parts.push(*self.u.choose(&["principal", "context"])?);
            }
            for (i, part) in parts.iter().enumerate() {
                if i > 0 {
                    self.tok(",")?;
                }
                self.tok(part)?;
                self.tok(":")?;
                if *part == "context" {
                    if self.u.ratio(1, 3)? {
                        let p = self.path()?;
                        self.write_path(&p)?;
                    } else {
                        self.record(1)?;
                    }
                } else {
                    self.path_list(true)?;
                }
                self.sp()?;
            }
            self.trailing_comma()?;
            self.out.push('}');
            self.sp()?;
        }
        if self.wild && self.u.ratio(1, 10)? {
            self.tok("attributes")?;
            self.tok("{")?;
            self.out.push('}');
            self.sp()?;
        }
        Ok(())
    }

    fn decl(&mut self) -> arbitrary::Result<()> {
        self.annotations()?;
        match self.u.int_in_range(0..=5)? {
            0..=2 => self.entity()?,
            3 | 4 => self.action()?,
            _ => {
                self.tok("type")?;
                let n = self.name()?;
                self.out.push_str(n);
                self.sp()?;
                self.tok("=")?;
                self.type_(2)?;
                self.sp()?;
            }
        }
        if self.wild && self.u.ratio(1, 64)? {
            return Ok(());
        }
        self.tok(";")
    }

    fn document(&mut self) -> arbitrary::Result<()> {
        for _ in 0..self.u.int_in_range(0..=6)? {
            if self.u.ratio(1, 3)? {
                self.annotations()?;
                self.tok("namespace")?;
                let ns = if self.valid {
                    self.pick(&NAMESPACES[..4])?
                } else {
                    self.pick(NAMESPACES)?
                };
                self.write_path(ns)?;
                self.sp()?;
                self.tok("{")?;
                for _ in 0..self.u.int_in_range(0..=4)? {
                    self.decl()?;
                }
                self.out.push('}');
                self.sp()?;
            } else {
                self.decl()?;
            }
        }
        Ok(())
    }
}

/// Writes a text of the vocabulary. The arguments select a distribution: `noise` is the rate of
/// comments and unusual white space (0 for none), `wild` allows reserved names, bad escapes,
/// `external` declarations and white space that is not part of the format, and `valid` restricts
/// names to valid ones.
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
        noise,
        wild,
        valid,
    };
    g.document()?;
    out.push_str(&g.out);
    Ok(())
}
