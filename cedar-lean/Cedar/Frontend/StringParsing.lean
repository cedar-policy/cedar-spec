
/-
 Copyright Cedar Contributors

 Licensed under the Apache License, Version 2.0 (the "License");
 you may not use this file except in compliance with the License.
 You may obtain a copy of the License at

      https://www.apache.org/licenses/LICENSE-2.0

 Unless required by applicable law or agreed to in writing, software
 distributed under the License is distributed on an "AS IS" BASIS,
 WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 See the License for the specific language governing permissions and
 limitations under the License.
-/

module
public import Std.Internal.Parsec.String
public import Cedar.Spec.Policy
public import Cedar.Frontend.Cst.Syntax

---- String parsing and conversion utilities ---

-- Parsing hex numbers `\xHH` and unicode codepoints `\u{...}` is done with the
-- functions `Char.asHexNat` and `String.asHexNat`. We prove that the latter roundtrips
-- with `Nat.toHexString` implemented here, for natural numbers ≤ 0xFFFFFF.


/-- Parses a character into a `Nat` number, assuming the character is the hex reprsentation of
that natural number. -/
@[expose] public def Char.asHexNat (c : Char) : Except String Nat :=
  if '0' ≤ c && c ≤ '9' then .ok (c.toNat - '0'.toNat)
    else if 'a' ≤ c && c ≤ 'f' then .ok (c.toNat - 'a'.toNat + 10)
    else if 'A' ≤ c && c ≤ 'F' then .ok (c.toNat - 'A'.toNat + 10)
    else .error s!"invalid hex digit: '{c}'"

/-- Parses a string into a `Nat` number, assuming the string is the hex representation of that
    natural number. -/
@[expose] public def String.asHexNat (s : String) : Except String Nat :=
  if s.isEmpty then .error "empty hex string"
  else if s.length > 6 then .error "hex string too long"
  else s.toList.foldl (fun acc c => do
    let n ← acc
    let d ← c.asHexNat
    .ok (n * 16 + d)) (.ok 0)

/-- Simple recursive hex digit list with explicit termination. -/
@[expose] public def Nat.toHexChars (n : Nat) : List Char :=
  if n == 0 then ['0'] else go n []
where
  go : Nat → List Char → List Char
    | 0, acc => acc
    | n + 1, acc =>
      let val := n + 1
      let d := val % 16
      let r := val / 16
      go r (Nat.digitChar d :: acc)
  termination_by n => n

@[expose] public def Nat.toHexString (n : Nat) : String :=
  String.ofList (Nat.toHexChars n)


/-- Extension functions that Rust calls in function style, `f(args)`. -/
public def String.toCedarExtFunction? : String → Option Cedar.Spec.ExtFun
  | "decimal" => some .decimal
  | "ip" => some .ip
  | "datetime" => some .datetime
  | "duration" => some .duration
  | _ => none

/-- Extension functions that Rust calls in method style, `recv.f(args)`. -/
public def String.toCedarExtMethod? : String → Option Cedar.Spec.ExtFun
  | "lessThan" => some .lessThan
  | "lessThanOrEqual" => some .lessThanOrEqual
  | "greaterThan" => some .greaterThan
  | "greaterThanOrEqual" => some .greaterThanOrEqual
  | "isIpv4" => some .isIpv4
  | "isIpv6" => some .isIpv6
  | "isLoopback" => some .isLoopback
  | "isMulticast" => some .isMulticast
  | "isInRange" => some .isInRange
  | "offset" => some .offset
  | "durationSince" => some .durationSince
  | "toDate" => some .toDate
  | "toTime" => some .toTime
  | "toMilliseconds" => some .toMilliseconds
  | "toSeconds" => some .toSeconds
  | "toMinutes" => some .toMinutes
  | "toHours" => some .toHours
  | "toDays" => some .toDays
  | _ => none

public def String.toCedarMethodOp? : String → Option (Cedar.Spec.BinaryOp ⊕ Cedar.Spec.UnaryOp)
  | "contains" => some (.inl .contains)
  | "containsAll" => some (.inl .containsAll)
  | "containsAny" => some (.inl .containsAny)
  | "getTag" => some (.inl .getTag)
  | "hasTag" => some (.inl .hasTag)
  | "isEmpty" => some (.inr .isEmpty)
  | _ => none


--- Subparsers: parsing patterns and escaping strings  ---
namespace Cedar.Frontend.Cst

/-- Parse a `\u{...}` unicode escape body from `cs` (the characters *after* the
    opening `{`), like Rust's `unicode_escape`. On success, returns the decoded
    character together with the characters remaining *after* the closing `}`.
    The body is one or more hex digits, optionally separated by underscores but
    not starting with one. Returns `none` if the escape is malformed (missing `}`,
    empty body, leading underscore, invalid character, more than 6 hex digits,
    codepoint out of range, or surrogate codepoint). -/
def parseUnicodeEscape? (cs : List Char) :
    Option (Char × { remaining : List Char // remaining.length < cs.length }) :=
  let body := cs.takeWhile (· ≠ '}')
  let afterBrace := cs.drop body.length
  match hab : afterBrace with
  | '}' :: remaining => do
    let digits := body.filter (· ≠ '_')
    if body.head? = some '_' ∨ digits.isEmpty ∨ digits.length > 6 then none else do
    let codepoint ← digits.foldlM (fun acc d => do
      let v ← d.asHexNat.toOption
      some (acc * 16 + v)) 0
    if codepoint > 0x10FFFF ∨ (0xD800 ≤ codepoint ∧ codepoint ≤ 0xDFFF) then none
    have hlt : remaining.length < cs.length := by
      have hdig : body.length ≤ cs.length :=
        List.IsPrefix.length_le (List.takeWhile_prefix _)
      have hlen : afterBrace.length = cs.length - body.length := by
        simp [afterBrace, List.length_drop]
      have hrem : remaining.length + 1 = afterBrace.length := by simp [hab]
      omega
    some (Char.ofNat codepoint, ⟨remaining, hlt⟩)
  | _ => none

/-- Parse a `\xHH` escape body from `cs` (the characters after `x`), like Rust's
    `hex_escape` for strings: exactly two hex digits denoting an ASCII character. -/
def parseHexEscape? (cs : List Char) :
    Option (Char × { remaining : List Char // remaining.length < cs.length }) :=
  match cs with
  | hi :: lo :: remaining => do
    let h ← hi.asHexNat.toOption
    let l ← lo.asHexNat.toOption
    let v := h * 16 + l
    if v < 0x80 then some (Char.ofNat v, ⟨remaining, by simp; omega⟩) else none
  | _ => none

/-- Whitespace skipped after a line continuation (a backslash followed by a
    newline), like Rust's `skip_ascii_whitespace`. -/
def isContinuationWhitespace (c : Char) : Bool :=
  c == ' ' || c == '\t' || c == '\n' || c == '\r'

/-- Parse one escape sequence from `cs` (the characters after a backslash), like
    Rust's `unescape_str`. Returns the decoded character (`none` for a line
    continuation, which produces no character) and the remaining characters. -/
def parseEscape? (cs : List Char) :
    Option (Option Char × { remaining : List Char // remaining.length < cs.length }) :=
  match cs with
  | '\n'  :: rest =>
    some (none, ⟨rest.dropWhile isContinuationWhitespace,
      Nat.lt_of_le_of_lt (List.dropWhile_suffix _).length_le (by simp)⟩)
  | 'n'  :: rest => some (some '\n', ⟨rest, by simp⟩)
  | 'r'  :: rest => some (some '\r', ⟨rest, by simp⟩)
  | 't'  :: rest => some (some '\t', ⟨rest, by simp⟩)
  | '0'  :: rest => some (some '\x00', ⟨rest, by simp⟩)
  | '\\' :: rest => some (some '\\', ⟨rest, by simp⟩)
  | '"'  :: rest => some (some '"', ⟨rest, by simp⟩)
  | '\'' :: rest => some (some '\'', ⟨rest, by simp⟩)
  | 'x'  :: rest => do
    let (c, ⟨remaining, h⟩) ← parseHexEscape? rest
    some (some c, ⟨remaining, by simp; omega⟩)
  | 'u' :: '{' :: rest => do
    let (c, ⟨remaining, h⟩) ← parseUnicodeEscape? rest
    some (some c, ⟨remaining, by simp; omega⟩)
  | _ => none

/-- The pattern element for an unescaped character. Like Rust's `to_pattern`, any
    `*` produced by unescaping is a wildcard; only `\*` denotes a literal star. -/
def patternElem (c : Char) : Spec.PatElem :=
  if c = '*' then .star else .justChar c

def toPatternAux (input : List Char) : Option Spec.Pattern :=
  match input with
  | [] => some []
  | '\\' :: '*' :: cs => do let tail ← toPatternAux cs; some (.justChar '*' :: tail)
  | '\\' :: cs =>
    match parseEscape? cs with
    | some (c, remaining) => do
      let tail ← toPatternAux remaining.val
      some ((c.map patternElem).toList ++ tail)
    | none => none
  -- Like Rust's `unescape_str`, reject an unescaped `"` or carriage return.
  | '"' :: _ | '\r' :: _ => none
  | c :: cs => do let tail ← toPatternAux cs; some (patternElem c :: tail)
termination_by input.length
decreasing_by
  all_goals simp_wf
  all_goals (try omega)

/--
  `toPattern?` parse a string representing a Cedar pattern.
-/
public def toPattern? (s : String) : Option Spec.Pattern :=
  toPatternAux s.toList

def unescapeAux (input : List Char) : Option (List Char) :=
  match input with
  | [] => some []
  | '\\' :: cs =>
    match parseEscape? cs with
    | some (c, remaining) => do
      let tail ← unescapeAux remaining.val
      some (c.toList ++ tail)
    | none => none
  -- Like Rust's `unescape_str`, reject an unescaped `"` or carriage return.
  | '"' :: _ | '\r' :: _ => none
  | c :: cs => do
    let tail ← unescapeAux cs
    some (c :: tail)
termination_by input.length
decreasing_by
  all_goals simp_wf
  all_goals (try omega)

/-- `unescape?` un-escapes a string S.
-/
public def unescape? (s : String) : Option String := do
  let chars ← unescapeAux s.toList
  some (String.ofList chars)

end Cedar.Frontend.Cst
