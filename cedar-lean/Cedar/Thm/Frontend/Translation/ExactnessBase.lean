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

public import Cedar.Thm.Frontend.Translation.Completeness
public import Cedar.Thm.Frontend.Translation.ExprTranslation
import all Cedar.Thm.Frontend.Translation.Completeness
import all Cedar.Frontend.Cst.Common
import all Cedar.Frontend.Cst.ErrorCollectingSemantics
import all Cedar.Frontend.Cst.ToAst
import all Cedar.Frontend.Cst.Semantics
import all Cedar.Frontend.StringParsing
import all Cedar.Spec.Evaluator
import all Cedar.Spec.ExtFun
import all Cedar.Spec.Entities
import all Cedar.Spec.Value
import all Cedar.Spec.Expr
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
meta import Lean.Elab.Tactic.Basic

open Lean Elab Tactic in
local elab "unfoldResult" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  let a := t.appArg!
  let b := a.headBeta
  if a != b then
    return some (← g.change (mkApp t.appFn! b))
  let some r ← Meta.withTransparency .all (Meta.unfoldDefinition? b) | failure
  return some (← g.change (mkApp t.appFn! r))

public section

namespace Cedar.Spec

open Cedar.Data
open Cedar.Frontend

set_option linter.unusedSimpArgs false

private def cstFree {α : Type} : Result α → Prop
  | .ok _ => True
  | .error e => e.isCstError = false

private theorem freeBind {α β : Type} {r : Result α} {f : α → Result β}
    (h : cstFree r) (hf : ∀ x, cstFree (f x)) : cstFree (r >>= f) := by
  cases r with
  | ok x => exact hf x
  | error _ => exact h

private theorem freeMapM {α β : Type} {xs : List α} {f : α → Result β}
    (h : ∀ x ∈ xs, cstFree (f x)) : cstFree (xs.mapM f) := by
  induction xs with
  | nil => exact True.intro
  | cons x xs ih =>
    rw [List.mapM_cons]
    apply freeBind (h x (by simp))
    intro _
    apply freeBind (ih fun y hy => h y (by simp [hy]))
    intro _
    exact True.intro

private theorem freeIPAddrs (vs : List Value) :
    cstFree (vs.mapM fun x => match x with
      | .ext (.ipaddr a) => Except.ok a
      | _ => Except.error Error.typeError) := by
  apply freeMapM
  intro x _
  cases x with
  | ext e =>
    cases e <;> first | exact True.intro | exact Eq.refl false
  | _ => exact Eq.refl false

private theorem freeAsBool {r : Result Value} (h : cstFree r) :
    cstFree (r.as Bool) := by
  cases r with
  | error _ => exact h
  | ok v =>
    cases v <;> try exact Eq.refl false
    rename_i p
    cases p <;> first | exact True.intro | exact Eq.refl false

private theorem freeBool {r : Result Bool} (h : cstFree r) :
    cstFree (show Result Value from r) := by
  cases r with
  | error _ => exact h
  | ok _ => exact True.intro

private theorem freeHasAttrs (v : Value) (as : List Attr) (es : Entities) :
    cstFree (Spec.hasAttrs.loop v as es) := by
  induction as generalizing v with
  | nil => exact True.intro
  | cons a as ih =>
    rw [Spec.hasAttrs.loop]
    split
    · split
      · apply ih
      · exact True.intro
    · exact Eq.refl false

set_option maxHeartbeats 4000000 in
theorem spec_evaluate_noCstError (ae : Spec.Expr) (req : Request) (es : Entities) :
    noCstError (Cst.CollectResult.ofResult (Spec.evaluate ae req es)).1 := by
  rw [noCstError_ofResult]
  suffices h : cstFree (Spec.evaluate ae req es) by
    intro e he
    rw [he] at h
    exact h
  induction ae using (measure (fun x : Spec.Expr => sizeOf x)).wf.induction with
  | h ae ih =>
    change ∀ x : Spec.Expr, sizeOf x < sizeOf ae →
      cstFree (Spec.evaluate x req es) at ih
    rw [Spec.evaluate.eq_def]
    cases ae <;> try dsimp only
    all_goals
      repeat' first
        | exact True.intro
        | exact Eq.refl false
        | (apply ih
           simp
           omega)
        | apply freeHasAttrs
        | apply freeAsBool
        | apply freeBool
        | apply freeIPAddrs
        | (apply freeMapM
           intro x hx
           try have hs := List.sizeOf_lt_of_mem hx
           try
             have _ := x.property
             obtain ⟨y, hy⟩ := x
             try
               have _ : Attr × Spec.Expr := y
               cases y
             try
               have ht := List.sizeOf_lt_of_mem hy
               try simp at ht
           try dsimp only)
        | apply freeBind
        | intro x
        | split
        | unfoldResult

theorem eval_noCstError_of_eq {r : Result Value} {ae : Spec.Expr} {req : Request}
    {es : Entities} (h : r = Spec.evaluate ae req es) :
    noCstError (Cst.CollectResult.ofResult r).1 := by
  subst r
  exact spec_evaluate_noCstError ae req es

private def typesOfUIDs : EntityUID ⊕ List EntityUID → Spec.Name ⊕ List Spec.Name
  | .inl uid => .inl uid.ty
  | .inr uids => .inr (uids.map EntityUID.ty)

mutual

private theorem primaryTypes {p : Cst.Primary} {r : EntityUID ⊕ List EntityUID}
    (h : p.toMultipleEntityUID? = some r) :
    p.uidTypes? = some (typesOfUIDs r) := by
  cases p with
  | literal _ => simp [Cst.Primary.toMultipleEntityUID?] at h
  | name _ => simp [Cst.Primary.toMultipleEntityUID?] at h
  | slot _ => simp [Cst.Primary.toMultipleEntityUID?] at h
  | rInits _ => simp [Cst.Primary.toMultipleEntityUID?] at h
  | ref rf =>
    cases rf with
    | ref _ _ => simp [Cst.Primary.toMultipleEntityUID?] at h
    | uid path eid =>
      cases eid with
      | string s =>
        cases hp : path.toAName? with
        | none => simp [Cst.Primary.toMultipleEntityUID?, hp] at h
        | some ty =>
          cases hu : Cst.unescape? s with
          | none => simp [Cst.Primary.toMultipleEntityUID?, hp, hu] at h
          | some a =>
            simp [Cst.Primary.toMultipleEntityUID?, hp, hu] at h
            subst r
            simp [Cst.Primary.uidTypes?, hp, hu, typesOfUIDs]
  | expr e =>
    simp only [Cst.Primary.toMultipleEntityUID?] at h
    simp only [Cst.Primary.uidTypes?]
    exact exprTypes h
  | eList es =>
    simp [Cst.Primary.toMultipleEntityUID?, Option.bind_eq_some_iff] at h
    obtain ⟨us, hus, heq⟩ := h
    subst r
    simp [Cst.Primary.uidTypes?, Option.bind_eq_some_iff, typesOfUIDs]
    exact listTypes hus
termination_by (sizeOf p, 0)
decreasing_by all_goals (simp_wf; first | assumption | decreasing_tactic)

private theorem exprTypes {e : Cst.Expr} {r : EntityUID ⊕ List EntityUID}
    (h : e.toMultipleEntityUID? = some r) :
    e.uidTypes? = some (typesOfUIDs r) := by
  match he : e with
  | .expr ⟨.edIf _ _ _⟩ =>
    simp [Cst.Expr.toMultipleEntityUID?] at h
  | .expr ⟨.edOr o⟩ =>
    simp only [Cst.Expr.toMultipleEntityUID?] at h
    split at h
    · simp at h
    · rename_i hc1
      split at h <;> try simp at h
      rename_i ae ext heq
      simp at hc1
      obtain ⟨hoext, hoiext⟩ := hc1
      obtain ⟨⟨⟨⟨⟨hext, haeext⟩, hmext⟩, hop⟩, hacc⟩, hinner⟩ := h
      have hsz : sizeOf ae.initial.initial.item.item < sizeOf e := by
        have h1 := Cst.sizeOf_addExpr_primary_lt_orExpr o ae ext heq
        have h2 : sizeOf o < sizeOf e := by rw [he]; decreasing_tactic
        exact Nat.lt_trans h1 h2
      have ht := primaryTypes hinner
      simp only [Cst.Expr.uidTypes?]
      rw [heq]
      simp [hoext, hoiext, hext, haeext, hmext, hop, hacc, ht]
termination_by (sizeOf e, 1)
decreasing_by all_goals (simp_wf; first | assumption | decreasing_tactic)

private theorem listTypes {es : List Cst.Expr} {us : List EntityUID}
    (h : es.mapM (fun (x : Cst.Expr) => match x.toMultipleEntityUID? with
      | some (.inl u) => some u
      | _ => none) = some us) :
    es.mapM (fun (x : Cst.Expr) => match x.uidTypes? with
      | some (.inl ty) => some ty
      | _ => none) = some (us.map EntityUID.ty) := by
  cases es with
  | nil => simp_all
  | cons x xs =>
    rw [List.mapM_cons] at h
    simp only [bind, Option.bind_eq_some_iff] at h
    obtain ⟨u, hfx, rest, hrest, heq⟩ := h
    have hxm : x.toMultipleEntityUID? = some (.inl u) := by
      cases hx : x.toMultipleEntityUID? with
      | none => rw [hx] at hfx; simp at hfx
      | some rr =>
        cases rr with
        | inl v =>
          rw [hx] at hfx
          simp at hfx
          subst u
          rfl
        | inr _ => rw [hx] at hfx; simp at hfx
    have hty := exprTypes hxm
    have htail := listTypes hrest
    have hus : u :: rest = us := by simpa using heq
    subst us
    rw [List.mapM_cons]
    simp only [bind, Option.bind_eq_some_iff]
    exact ⟨u.ty, by simp [hty, typesOfUIDs], rest.map EntityUID.ty, htail, rfl⟩
termination_by (sizeOf es, 2)
decreasing_by all_goals (simp_wf; first | assumption | decreasing_tactic)

end

private theorem singleUID {e : Cst.Expr} {u : EntityUID}
    (h : e.toEntityUID? = some u) : e.isSingleUID? = true := by
  cases hm : e.toMultipleEntityUID? with
  | none => simp [Cst.Expr.toEntityUID?, hm] at h
  | some r =>
    cases r with
    | inl v =>
      have ht := exprTypes hm
      simp [Cst.Expr.isSingleUID?, ht, typesOfUIDs]
    | inr _ => simp [Cst.Expr.toEntityUID?, hm] at h

private theorem prValid (v : Cst.VariableDef) :
    v.toPRScope?.isSome → v.prScopeValid? = true := by
  obtain ⟨i, t, q⟩ := v
  rcases q with _ | ⟨op, e⟩
  · cases t with
    | none =>
      simp [Cst.VariableDef.toPRScope?, Cst.VariableDef.prScopeValid?]
    | some ty =>
      cases ht : ty.toEntityTypeName? <;>
        simp [Cst.VariableDef.toPRScope?, Cst.VariableDef.prScopeValid?,
          Cst.AddExpr.toEntityType?, ht]
  · cases hu : e.toEntityUID? with
    | none =>
      cases op <;> cases t <;>
        simp [Cst.VariableDef.toPRScope?, hu]
    | some u =>
      have hs := singleUID hu
      cases t with
      | none =>
        cases op <;>
          simp [Cst.VariableDef.toPRScope?, Cst.VariableDef.prScopeValid?, hu, hs]
      | some ty =>
        cases ht : ty.toEntityTypeName? <;> cases op <;>
          simp [Cst.VariableDef.toPRScope?, Cst.VariableDef.prScopeValid?,
            Cst.AddExpr.toEntityType?, ht, hu, hs]

set_option maxHeartbeats 1000000 in
private theorem actionValid (v : Cst.VariableDef) :
    v.toActionScope?.isSome → v.var = .idAction ∧ v.actionScopeValid? = true := by
  obtain ⟨i, t, q⟩ := v
  simp only [Cst.VariableDef.toActionScope?, Cst.VariableDef.toActionScopeAux?]
  split <;> [skip; simp]
  cases t with
  | some _ => simp
  | none =>
    rcases q with _ | ⟨op, e⟩
    · simp [Cst.VariableDef.actionScopeValid?, Cst.containsOnlyActionTypes?, *]
    rcases h : e.toMultipleEntityUID? with _ | (u | us)
    · cases op <;>
        simp [Cst.Expr.toEntityUID?, Cst.Expr.toEntityUIDs?, h]
    · have ht := exprTypes h
      cases op <;>
        simp [Cst.VariableDef.actionScopeValid?, Cst.Expr.toEntityUID?,
          Cst.Expr.toEntityUIDs?, Cst.Expr.isSingleUID?, ht, typesOfUIDs,
          Cst.containsOnlyActionTypes?, Cst.isAction?, List.all_map,
          Function.comp_def, *]
    · have ht := exprTypes h
      cases op <;>
        simp [Cst.VariableDef.actionScopeValid?, Cst.Expr.toEntityUID?,
          Cst.Expr.toEntityUIDs?, Cst.Expr.isSingleUID?, ht, typesOfUIDs,
          Cst.containsOnlyActionTypes?, Cst.isAction?, List.all_map,
          Function.comp_def, *]

theorem extractScope?_implies_scopeValid {vars : List Cst.VariableDef} :
    (Cst.extractScope? vars).isSome → Cst.scopeValid? vars = true := by
  unfold Cst.extractScope?
  split
  · rename_i p a r
    cases hp : p.toPrincipalScope? <;> cases ha : a.toActionScope? <;>
      cases hr : r.toResourceScope? <;> simp
    obtain ⟨hai, hav⟩ := actionValid a (by simp [ha])
    simp only [Cst.VariableDef.toPrincipalScope?] at hp
    simp only [Cst.VariableDef.toResourceScope?] at hr
    split at hp <;> [skip; contradiction]
    split at hr <;> [skip; contradiction]
    cases hp' : p.toPRScope? <;> simp [hp'] at hp
    cases hr' : r.toPRScope? <;> simp [hr'] at hr
    have hpv := prValid p (by simp [hp'])
    have hrv := prValid r (by simp [hr'])
    simp [Cst.scopeValid?, *]
  · simp

end Cedar.Spec
