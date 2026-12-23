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

public import Cedar.Frontend.SchemaError
public import Cedar.Frontend.SchemaToFragment
public import Cedar.Frontend.SchemaResolve
public import Cedar.Frontend.Parsers.SchemaParser

/-!
# Schemas from text

This file reads the Cedar schema format into a schema fragment (`Cedar.Frontend.SchemaFragment`)
and into a partial schema (`Cedar.Validation.PartialSchema`).
The text is read by the verified parser `SchemaParser.parseStr` (grammar in
`Cedar/Frontend/Parsers/schema.lig`, concrete syntax tree in `Cedar.Frontend.SchemaCst`), the
tree is translated by `Cedar.Frontend.SchemaToFragment.toFragment`, and the fragment is resolved by
`Cedar.Frontend.SchemaResolve.resolve`. A text is a sequence of
declarations of entity types, actions and common types, each optionally annotated, and of namespace
blocks that contain declarations:

```
@doc("the photo application")
namespace PhotoApp {
  type Context = { ip: String, "x-id"?: Long };
  entity User in [Group] = { name: String } tags Set<String>;
  entity Group;
  action view, edit in [Action::"all"] appliesTo { principal: User, resource: Photo, context: Context };
}
```

**Lexical structure.** The white space is exactly the characters U+0009 to U+000D and U+0020
(tab, line feed, vertical tab, form feed, carriage return and space). Any other character outside of a
string literal and a comment, including a non-ASCII white space, is a `syntax` error: the text is
not changed before it is read. A comment starts with `//` and ends before the next line feed or
carriage return. The keywords are `namespace external entity in type Set appliesTo principal action
resource context attributes tags Long String Bool enum`. Each can still be used as a path segment, as
the name of an attribute or of an action, and as an annotation key. A digit that does not continue an
identifier is a `syntax` error.

**Errors.** `syntax` is the error of the parser, `grammarAction` and `fragment` are the errors of
`Cedar.Frontend.SchemaToFragment.toFragment`, and `schema` is the error of
`Cedar.Frontend.SchemaResolve.resolve`.
-/

@[expose] public section

namespace Cedar.Frontend.SchemaText

open Cedar.Frontend

/-- Parses the text of a schema into a syntax tree, or returns `none` if the text has no
tokenization or no parse tree. With a text of `n` bytes, the parser may take `2 ^ k` steps, where
`k` is `log2 (n + 1) + 7`, and at least `20`. -/
def parseCst? (src : String) : Option SchemaCst.Schema :=
  _root_.SchemaParser.parseStr src (max 20 (Nat.log2 (src.utf8ByteSize + 1) + 7))

/-- Reads the text of a schema into a schema fragment. Returns a `syntax` error if `parseCst?`
returns `none`, and otherwise the result of `SchemaToFragment.toFragment` on the syntax tree. -/
def parseFragment (src : String) : Result SchemaFragment.Fragment :=
  match parseCst? src with
  | some s => SchemaToFragment.toFragment s
  | none => .error (.syntax "the text is not a schema in the Cedar format")

/-- Reads the text of a schema into a partial schema: the result of `parseFragment`, resolved by
`SchemaResolve.resolve`. A declaration that is written `external` gives an `external` entry of the
partial schema. -/
def parseSchema (src : String) : Result Validation.PartialSchema := do
  SchemaResolve.resolve (← parseFragment src)

end Cedar.Frontend.SchemaText
