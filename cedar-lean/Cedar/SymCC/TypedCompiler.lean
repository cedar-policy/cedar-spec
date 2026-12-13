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

public import Cedar.SymCC.Compiler
public import Cedar.Validation.TypedExpr

/-!
Symbolic compilation of annotated expressions, including typed empty sets.
-/

@[expose] public section

namespace Cedar.SymCC

open Cedar.Data Cedar.Spec Cedar.Validation Factory

/--
Compile a set, using the supplied element type when there are no elements from
which to infer it. Nonempty sets retain the behavior of `compileSet`.
-/
def compileSetWithType (ts : List Term) (ty : TermType) : Result Term :=
  match ts with
  | [] => .ok (⊙setOf [] ty)
  | _ :: _ => compileSet ts

/--
Compile an annotated expression without erasing the element types of empty sets.
Set nodes must carry a set type. Other nodes use the same compilation rules as
`compile`. As with `compile`, well-typed inputs are required for type correctness.
-/
def compileTyped (x : TypedExpr) (εnv : SymEnv) : Result Term := do
  match x with
  | .lit l _ => compilePrim l εnv.entities
  | .var v _ => compileVar v εnv.request
  | .ite x₁ x₂ x₃ _ =>
    compileIf (← compileTyped x₁ εnv) (compileTyped x₂ εnv) (compileTyped x₃ εnv)
  | .and x₁ x₂ _ =>
    compileAnd (← compileTyped x₁ εnv) (compileTyped x₂ εnv)
  | .or x₁ x₂ _ =>
    compileOr (← compileTyped x₁ εnv) (compileTyped x₂ εnv)
  | .unaryApp op₁ x₁ _ =>
    let t₁ ← compileTyped x₁ εnv
    ifSome t₁ (← compileApp₁ op₁ (option.get t₁))
  | .binaryApp op₂ x₁ x₂ _ =>
    let t₁ ← compileTyped x₁ εnv
    let t₂ ← compileTyped x₂ εnv
    ifSome t₁ (ifSome t₂ (← compileApp₂ op₂ (option.get t₁) (option.get t₂) εnv.entities))
  | .hasAttr x a _ =>
    let t ← compileTyped x εnv
    ifSome t (← compileHasAttr (option.get t) a εnv.entities)
  | .extHasAttr x a as _ =>
    let t ← compileTyped x εnv
    compileExtHasAttr t (a :: as) εnv.entities
  | .getAttr x a _ =>
    let t ← compileTyped x εnv
    ifSome t (← compileGetAttr (option.get t) a εnv.entities)
  | .set xs ty =>
    let ts ← xs.mapM₁ (λ ⟨x₁, _⟩ => compileTyped x₁ εnv)
    match ty with
    | .set ty => compileSetWithType ts (TermType.ofType ty)
    | _ => .error .typeError
  | .record axs _ =>
    let ats ← axs.mapM₂ (λ ⟨(a₁, x₁), _⟩ => do .ok (a₁, ← compileTyped x₁ εnv))
    compileRecord ats
  | .call xfn xs _ =>
    let ts ← xs.mapM₁ (λ ⟨x₁, _⟩ => compileTyped x₁ εnv)
    compileCall xfn ts
termination_by x
decreasing_by
  all_goals
    simp_wf
    rename_i h
    try have := List.sizeOf_lt_of_mem h
    try simp at h
    omega

end Cedar.SymCC
