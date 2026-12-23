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

/-!
# Errors of reading a schema from text

The reasons for which a text is not read as a schema. Each stage of the reader reports its own kind
of error, so that a caller can tell at which stage the text was rejected.
-/

@[expose] public section

namespace Cedar.Frontend.SchemaText

/-- The reasons for which a text is not read as a schema. Each constructor carries a message for
people; the message is not part of the specification. -/
inductive SchemaError where
  /-- The text has no tokenization or no parse tree. -/
  | syntax (msg : String)
  /-- A check that the grammar performs when it builds the syntax tree fails: an identifier is
  reserved, a string literal has an invalid escape sequence, or an annotation key is given twice
  for one item. -/
  | grammarAction (msg : String)
  /-- The syntax tree cannot be translated to a schema fragment: a declaration or a namespace is
  repeated, a name is reserved, or an `appliesTo` clause is incomplete or repeats an entry. -/
  | fragment (msg : String)
  /-- The schema fragment is not a valid schema. -/
  | schema (msg : String)
  /-- The schema has an `external` declaration, which a complete schema cannot have. -/
  | external (msg : String)
  deriving Repr, Inhabited, DecidableEq

/-- Returns the lowercase name of the kind of `e`, used by tests and differential testing. -/
def SchemaError.category : SchemaError → String
  | .syntax _ => "syntax"
  | .grammarAction _ => "grammarAction"
  | .fragment _ => "fragment"
  | .schema _ => "schema"
  | .external _ => "external"

/-- The result of a stage of the reader. -/
abbrev Result (α : Type) := Except SchemaError α

end Cedar.Frontend.SchemaText
