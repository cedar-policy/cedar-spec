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

import Cedar.SymCC.TypedCompiler
import Cedar.Thm.SymCC.Compiler.WellTyped
import Cedar.Thm.SymCC.Term.Same

/-!
Properties of typed symbolic compilation and typed empty sets.
-/

namespace Cedar.Thm

open Cedar.Data Cedar.Spec Cedar.SymCC Cedar.SymCC.Factory Cedar.Validation

theorem compileSetWithType_nil (ty : TermType) :
  compileSetWithType [] ty = .ok (⊙setOf [] ty)
:= by
  rfl

theorem compileSetWithType_nonempty {ts : List Term} (ty : TermType) :
  ts ≠ [] → compileSetWithType ts ty = compileSet ts
:= by
  intro h
  cases ts with
  | nil => contradiction
  | cons => rfl

/-- Typed set compilation succeeds with a well-formed result of the expected type. -/
theorem compileSetWithType_well_typed {ts : List Term} {ty : TermType} {εs : SymEntities} :
  ty.WellFormed εs →
  (∀ t ∈ ts, t.WellFormed εs) →
  (∀ t ∈ ts, t.typeOf = .option ty) →
  ∃ t : Term,
    compileSetWithType ts ty = .ok t ∧
    t.WellFormed εs ∧ t.typeOf = .option (.set ty)
:= by
  intro hwty hwf hty
  have hws := wf_some_setOf_map (wf_option_get_mem_of_type hwf hty) hwty
  cases ts with
  | nil =>
    exact ⟨_, rfl, hws⟩
  | cons hd tl =>
    have hhd := hty hd (by simp)
    have hall : (hd :: tl).all (Term.typeOf · = .option ty) := by
      simp only [List.all_eq_true, decide_eq_true_eq]
      exact hty
    have hwa := wf_ifAllSome hwf hws.left hws.right
    exact ⟨_, by simp [compileSetWithType, compileSet, hhd, hall, someOf], hwa⟩

/--
Typed compilation agrees with the original compiler on every expression admitted
by the existing well-typedness judgment, which excludes empty set literals.
-/
theorem compileTyped_eq_compile {Γ : TypeEnv} {tx : TypedExpr} (εnv : SymEnv) :
  TypedExpr.WellTyped Γ tx → compileTyped tx εnv = compile tx.toExpr εnv
:= by
  intro hwt
  induction hwt <;>
    simp_all only [compileTyped, TypedExpr.toExpr, compile]
  case set ls ty hwt htypes hne ih =>
    rw [List.mapM₁_eq_mapM (λ x => compileTyped x εnv)]
    rw [List.map₁_eq_map TypedExpr.toExpr]
    rw [List.mapM₁_eq_mapM (λ x => compile x εnv), List.mapM_map]
    simp only [Function.comp_def]
    rw [List.mapM_congr ih]
    cases hmap : ls.mapM (λ x => compile x.toExpr εnv) with
    | error => rfl
    | ok ts =>
      simp only [Except.bind_ok]
      apply compileSetWithType_nonempty
      intro hnil
      rw [hnil] at hmap
      have hls := List.mapM_implies_nil hmap
      simp [hls] at hne
  case record rty m hwt htypes ih =>
    have hmapTyped := List.mapM₂_eq_map_snd (xs := m) (λ x => compileTyped x εnv)
    simp only [pure, Except.pure] at hmapTyped
    rw [hmapTyped]
    rw [List.map₂_eq_map_snd TypedExpr.toExpr]
    have hmapExpr := List.mapM₂_eq_map_snd
      (xs := m.map (λ ax => (ax.fst, ax.snd.toExpr))) (λ x => compile x εnv)
    simp only [pure, Except.pure] at hmapExpr
    rw [hmapExpr, List.mapM_map]
    simp only [Function.comp_def]
    congr 1
    apply List.mapM_congr
    intro ax hax
    rw [ih ax.fst ax.snd hax]
  case call xfn args ty hwt hext ih =>
    rw [List.mapM₁_eq_mapM (λ x => compileTyped x εnv)]
    rw [List.map₁_eq_map TypedExpr.toExpr]
    rw [List.mapM₁_eq_mapM (λ x => compile x εnv), List.mapM_map]
    simp only [Function.comp_def]
    rw [List.mapM_congr ih]

/-- The annotation supplies the element type of an empty set. -/
theorem compileTyped_empty_set (ty : CedarType) (εnv : SymEnv) :
  compileTyped (.set [] (.set ty)) εnv = .ok (⊙setOf [] (TermType.ofType ty))
:= by
  simp [compileTyped, compileSetWithType, List.mapM₁, someOf]

/-- The newly supported empty set has the same value as concrete evaluation. -/
theorem compileTyped_empty_set_evaluate (ty : CedarType) (req : Request) (es : Entities) :
  Spec.evaluate (TypedExpr.toExpr (.set [] (.set ty))) req es ∼
    Term.some (setOf [] (TermType.ofType ty))
:= by
  simp only [TypedExpr.toExpr, Spec.evaluate, List.map₁_eq_map, List.map_nil]
  rw [List.mapM₁_eq_mapM (λ x => Spec.evaluate x req es)]
  simp only [List.mapM_nil, pure, Except.pure, Except.bind_ok]
  rw [same_ok_some_iff, same_values_def]
  simp [Term.value?, setOf, Set.make, List.canonicalize, List.mapM₁]
  rfl

/-- Empty set compilation produces a well-formed term when its element type is valid. -/
theorem compileTyped_empty_set_well_typed (ty : CedarType) (εnv : SymEnv) :
  (TermType.ofType ty).WellFormed εnv.entities →
  ∃ t : Term,
    compileTyped (.set [] (.set ty)) εnv = .ok t ∧
    t.WellFormed εnv.entities ∧ t.typeOf = .option (.set (TermType.ofType ty))
:= by
  intro hwty
  have h := compileSetWithType_well_typed (ts := []) hwty (by simp) (by simp)
  simpa only [compileTyped_empty_set, compileSetWithType_nil] using h

/-- Typed compilation retains the existing success, type, and well-formedness guarantee. -/
theorem compileTyped_well_typed {tx : TypedExpr} {Γ : TypeEnv} :
  Γ.WellFormed →
  TypedExpr.WellTyped Γ tx →
  ∃ t : Term,
    compileTyped tx (SymEnv.ofEnv Γ) = .ok t ∧
    t.WellFormed (SymEnv.ofEnv Γ).entities ∧
    t.typeOf = .option (TermType.ofType tx.typeOf)
:= by
  intro hwf hwt
  have hwtx := ofEnv_wf_for_expr hwf hwt
  have ⟨t, hok, hty⟩ := compile_well_typed_on_wf_expr ⟨rfl, hwt, hwtx⟩
  exact ⟨t, (compileTyped_eq_compile _ hwt).trans hok, (compile_wf hwtx hok).left, hty⟩

end Cedar.Thm
