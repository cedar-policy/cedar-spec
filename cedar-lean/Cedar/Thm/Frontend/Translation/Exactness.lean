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

public import Cedar.Thm.Frontend.Translation.ExactnessLeaf
import all Cedar.Thm.Frontend.Translation.ExactnessLeaf
import all Cedar.Thm.Frontend.Translation.ExprTranslation
import all Cedar.Thm.Frontend.Translation.AuxSound
import all Cedar.Frontend.Cst.Common
import all Cedar.Frontend.Cst.ErrorCollectingSemantics
import all Cedar.Frontend.Cst.ToAst
import all Cedar.Frontend.Cst.Semantics
import all Cedar.Frontend.StringParsing
import all Cedar.Spec.Evaluator
meta import Lean.Elab.Tactic.Basic

open Lean Elab Term in
local elab "soundFor% " id:ident : term => do
  let .str _ cls := id.getId | failure
  for (n, _) in (← getEnv).constants.toList do
    if let .str (.str (.str _ "Cst") c) "toAExpr?_sound" := n then
      if cls == c then return mkConst n
  throwError "unknown translation theorem {id}"

open Lean Elab Term in
local elab "attrsLemma%" : term => do
  for (n, ci) in (← getEnv).constants.toList do
    let .thmInfo t := ci | continue
    if t.levelParams.isEmpty &&
      (t.type.find? (·.isConstOf ``Cedar.Frontend.Cst.AddExpr.toHasRhs?)).isSome &&
      (t.type.find? (·.isConstOf ``Cedar.Frontend.Cst.AddExpr.toAttrs?)).isSome &&
      (t.type.find? (·.isConstOf ``Exists)).isNone then
      return mkConst n
  throwError "unknown attribute translation theorem"

public section

namespace Cedar.Spec

open Cedar.Data
open Cedar.Frontend

set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false

private theorem validAttrs {f : Cst.AddExpr} {z : String ⊕ List String}
    (h : f.toHasRhs? = some z) : ∃ a as, f.toAttrs? = some (a :: as) := by
  have ha := (attrsLemma%) h
  rcases z with s | (_ | ⟨a, as⟩)
  · exact ⟨s, [], ha⟩
  · have hstr (o : Option String) :
        o.map Sum.inl ≠ some (Sum.inr ([] : List String)) := by
      cases o <;> simp
    have hrest (s : String) (xs : List Cst.MemAccess) :
        (Cst.constructAttrs? s xs).map Sum.inr ≠
          some (Sum.inr [] : String ⊕ List String) := by
      cases ht : Cst.constructAttrsAux? xs <;> simp [Cst.constructAttrs?, ht]
    exfalso
    simp only [Cst.AddExpr.toHasRhs?] at h
    split at h <;> try contradiction
    split at h <;> try contradiction
    all_goals
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
      obtain ⟨_, _, ht⟩ := h
      split at ht <;> try split at ht
      all_goals
        first
        | contradiction
        | exact hstr _ ht
        | exact hrest _ _ ht
  · exact ⟨a, as, ha⟩

private abbrev LayerExact {α : Type} [SizeOf α] (n : Nat) (req : Request)
    (es : Entities) (tr : α → Option Expr)
    (collect : α → Request → Entities → Cst.CollectResult) :=
  ∀ x, sizeOf x < n → (tr x).isSome → noCstError (collect x req es).1

private theorem multLayerExact {n req es}
    (un : LayerExact n req es Cst.Unary.toAExpr? Cst.Unary.collectErrors) :
    LayerExact n req es Cst.MultExpr.toAExpr? Cst.MultExpr.collectErrors := by
  have tail (xs : List (Cst.MultOp × Cst.Unary)) :
      ∀ a b : Expr, sizeOf xs < n → Cst.MultExpr.foldExtended a xs = some b →
        noCstError (Cst.collectMults xs req es) := by
    induction xs with
    | nil =>
      intro _ _ _ _
      rw [Cst.collectMults]
      exact cleanEmpty
    | cons x xs ih =>
      obtain ⟨op, u⟩ := x
      intro a b hs hf
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hs
      rw [Cst.MultExpr.foldExtended] at hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
      obtain ⟨v, hv, ht⟩ := hf
      cases op <;> try contradiction
      rw [Cst.collectMults]
      exact cleanUnion (cleanUnion cleanEmpty (un u (by omega)
        (Option.isSome_iff_exists.mpr ⟨v, hv⟩))) (ih _ b (by omega) ht)
  intro x hx h
  obtain ⟨ae, hae⟩ := Option.isSome_iff_exists.mp h
  simp only [Cst.MultExpr.toAExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hae
  obtain ⟨p, hp, he⟩ := hae
  have hv := eval_noCstError_of_eq
    ((soundFor% Cst.MultExpr) (req := req) (es := es) hp ae he).symm
  rw [Cst.MultExpr.collectErrors]
  obtain ⟨i, xs⟩ := x
  simp only [Cst.MultExpr.mk.sizeOf_spec] at hx
  have hi := un i (by omega)
  cases xs with
  | nil =>
    simp only [Cst.MultExpr.toExprOrSpecial?] at hp
    simp only [Cst.collectMults]
    exact cleanUnion (cleanUnion hv (hi (by simp [Cst.Unary.toAExpr?, hp, he])))
      cleanEmpty
  | cons y ys =>
    simp only [Cst.MultExpr.toExprOrSpecial?, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hp
    obtain ⟨a, ha, b, hb, _⟩ := hp
    exact cleanUnion (cleanUnion hv (hi (by simp [ha])))
      (tail (y :: ys) a b (by omega) hb)

private theorem addLayerExact {n req es}
    (mul : LayerExact n req es Cst.MultExpr.toAExpr? Cst.MultExpr.collectErrors) :
    LayerExact n req es Cst.AddExpr.toAExpr? Cst.AddExpr.collectErrors := by
  have tail (xs : List (Cst.AddOp × Cst.MultExpr)) :
      ∀ a b : Expr, sizeOf xs < n → Cst.AddExpr.foldExtended a xs = some b →
        noCstError (Cst.collectAdds xs req es) := by
    induction xs with
    | nil =>
      intro _ _ _ _
      rw [Cst.collectAdds]
      exact cleanEmpty
    | cons x xs ih =>
      obtain ⟨op, m⟩ := x
      intro a b hs hf
      simp only [List.cons.sizeOf_spec, Prod.mk.sizeOf_spec] at hs
      rw [Cst.AddExpr.foldExtended] at hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
      obtain ⟨v, hv, ht⟩ := hf
      rw [Cst.collectAdds]
      refine cleanUnion (mul m (by omega) (Option.isSome_iff_exists.mpr ⟨v, hv⟩)) ?_
      cases op <;> exact ih _ b (by omega) ht
  intro x hx h
  obtain ⟨ae, hae⟩ := Option.isSome_iff_exists.mp h
  simp only [Cst.AddExpr.toAExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hae
  obtain ⟨p, hp, he⟩ := hae
  have hv := eval_noCstError_of_eq
    ((soundFor% Cst.AddExpr) (req := req) (es := es) hp ae he).symm
  rw [Cst.AddExpr.collectErrors]
  obtain ⟨i, xs⟩ := x
  simp only [Cst.AddExpr.mk.sizeOf_spec] at hx
  have hi := mul i (by omega)
  cases xs with
  | nil =>
    simp only [Cst.AddExpr.toExprOrSpecial?] at hp
    simp only [Cst.collectAdds]
    exact cleanUnion (cleanUnion hv (hi (by simp [Cst.MultExpr.toAExpr?, hp, he])))
      cleanEmpty
  | cons y ys =>
    simp only [Cst.AddExpr.toExprOrSpecial?, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hp
    obtain ⟨a, ha, b, hb, _⟩ := hp
    exact cleanUnion (cleanUnion hv (hi (by simp [ha])))
      (tail (y :: ys) a b (by omega) hb)

private theorem relationLayerExact {n req es}
    (add : LayerExact n req es Cst.AddExpr.toAExpr? Cst.AddExpr.collectErrors) :
    LayerExact n req es Cst.Relation.toAExpr? Cst.Relation.collectErrors := by
  intro r hr h
  obtain ⟨ae, hae⟩ := Option.isSome_iff_exists.mp h
  simp only [Cst.Relation.toAExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hae
  obtain ⟨eos, hp, he⟩ := hae
  have hv := eval_noCstError_of_eq
    ((soundFor% Cst.Relation) (req := req) (es := es) hp ae he).symm
  rw [Cst.Relation.collectErrors.eq_def]
  refine cleanUnion hv ?_
  cases r with
  | rCommon i xs =>
    rcases xs with _ | ⟨⟨op, y⟩, _ | ⟨z, zs⟩⟩
    · simp [Cst.Relation.toExprOrSpecial?] at hp
      simp only [Cst.Relation.rCommon.sizeOf_spec] at hr
      simp only [Cst.collectRels]
      exact cleanUnion (add i (by omega) (by simp [Cst.AddExpr.toAExpr?, hp, he]))
        cleanEmpty
    · simp [Cst.Relation.toExprOrSpecial?, Option.bind_eq_some_iff] at hp
      obtain ⟨p, hi, a, ha, b, hb, _⟩ := hp
      simp only [Cst.Relation.rCommon.sizeOf_spec, List.cons.sizeOf_spec,
        Prod.mk.sizeOf_spec] at hr
      simp only [Cst.collectRels]
      exact cleanUnion (add i (by omega) (by simp [Cst.AddExpr.toAExpr?, hi, ha]))
        (cleanUnion (add y (by omega) (by simp [hb])) cleanEmpty)
    · have hlen : ((op, y) :: z :: zs).length > 1 := by
        simp only [List.length_cons]
        omega
      simp only [Cst.Relation.toExprOrSpecial?, ite_eq_left hlen] at hp
      contradiction
  | rHas i f =>
    simp only [Cst.Relation.toExprOrSpecial?, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hp
    obtain ⟨_, hi, _, hf, _⟩ := hp
    obtain ⟨a, as, ha⟩ := validAttrs hf
    simp only [Cst.Relation.rHas.sizeOf_spec] at hr
    simp only [ha]
    exact cleanUnion (add i (by omega) (by simp [hi])) cleanEmpty
  | rLike i p =>
    simp only [Cst.Relation.toExprOrSpecial?, Cst.AddExpr.toPattern?,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨_, hi, _, ⟨s, hs, ht⟩, _⟩ := hp
    simp only [Cst.Relation.rLike.sizeOf_spec] at hr
    simp only [hs, ht]
    exact cleanUnion (add i (by omega) (by simp [hi])) cleanEmpty
  | rIsIn i t o =>
    simp only [Cst.Relation.toExprOrSpecial?, Cst.AddExpr.toEntityType?,
      Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
    obtain ⟨_, hi, _, ht, ho⟩ := hp
    simp only [Cst.Relation.rIsIn.sizeOf_spec] at hr
    have hc := add i (by omega) (by simp [hi])
    simp only [ht]
    refine cleanUnion (cleanUnion hc cleanEmpty) ?_
    cases o with
    | none => exact cleanEmpty
    | some y =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at ho
      obtain ⟨_, hy, _⟩ := ho
      simp only [Option.some.sizeOf_spec] at hr
      exact add y (by omega) (by simp [hy])

private theorem andLayerExact {n req es}
    (rel : LayerExact n req es Cst.Relation.toAExpr? Cst.Relation.collectErrors) :
    LayerExact n req es Cst.AndExpr.toAExpr? Cst.AndExpr.collectErrors := by
  have tail (xs : List Cst.Relation) :
      ∀ a b : Expr, sizeOf xs < n → Cst.AndExpr.foldExtended a xs = some b →
        noCstError (Cst.collectRelations xs req es) := by
    induction xs with
    | nil =>
      intro _ _ _ _
      rw [Cst.collectRelations]
      exact cleanEmpty
    | cons r xs ih =>
      intro a b hs hf
      simp only [List.cons.sizeOf_spec] at hs
      rw [Cst.AndExpr.foldExtended] at hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
      obtain ⟨v, hv, ht⟩ := hf
      rw [Cst.collectRelations]
      exact cleanUnion (rel r (by omega) (Option.isSome_iff_exists.mpr ⟨v, hv⟩))
        (ih _ b (by omega) ht)
  intro x hx h
  obtain ⟨ae, hae⟩ := Option.isSome_iff_exists.mp h
  simp only [Cst.AndExpr.toAExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hae
  obtain ⟨p, hp, he⟩ := hae
  have hv := eval_noCstError_of_eq
    ((soundFor% Cst.AndExpr) (req := req) (es := es) hp ae he).symm
  rw [Cst.AndExpr.collectErrors]
  obtain ⟨i, xs⟩ := x
  simp only [Cst.AndExpr.mk.sizeOf_spec] at hx
  have hi := rel i (by omega)
  cases xs with
  | nil =>
    simp only [Cst.AndExpr.toExprOrSpecial?] at hp
    simp only [Cst.collectRelations]
    exact cleanUnion (cleanUnion hv (hi (by simp [Cst.Relation.toAExpr?, hp, he])))
      cleanEmpty
  | cons y ys =>
    simp only [Cst.AndExpr.toExprOrSpecial?, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hp
    obtain ⟨a, ha, b, hb, _⟩ := hp
    exact cleanUnion (cleanUnion hv (hi (by simp [ha])))
      (tail (y :: ys) a b (by omega) hb)

private theorem orLayerExact {n req es}
    (conj : LayerExact n req es Cst.AndExpr.toAExpr? Cst.AndExpr.collectErrors) :
    LayerExact n req es Cst.OrExpr.toAExpr? Cst.OrExpr.collectErrors := by
  have tail (xs : List Cst.AndExpr) :
      ∀ a b : Expr, sizeOf xs < n → Cst.OrExpr.foldExtended a xs = some b →
        noCstError (Cst.collectAndExprs xs req es) := by
    induction xs with
    | nil =>
      intro _ _ _ _
      rw [Cst.collectAndExprs]
      exact cleanEmpty
    | cons x xs ih =>
      intro a b hs hf
      simp only [List.cons.sizeOf_spec] at hs
      rw [Cst.OrExpr.foldExtended] at hf
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hf
      obtain ⟨v, hv, ht⟩ := hf
      rw [Cst.collectAndExprs]
      exact cleanUnion (conj x (by omega) (Option.isSome_iff_exists.mpr ⟨v, hv⟩))
        (ih _ b (by omega) ht)
  intro x hx h
  obtain ⟨ae, hae⟩ := Option.isSome_iff_exists.mp h
  simp only [Cst.OrExpr.toAExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hae
  obtain ⟨p, hp, he⟩ := hae
  have hv := eval_noCstError_of_eq
    ((soundFor% Cst.OrExpr) (req := req) (es := es) hp ae he).symm
  rw [Cst.OrExpr.collectErrors]
  obtain ⟨i, xs⟩ := x
  simp only [Cst.OrExpr.mk.sizeOf_spec] at hx
  have hi := conj i (by omega)
  cases xs with
  | nil =>
    simp only [Cst.OrExpr.toExprOrSpecial?] at hp
    simp only [Cst.collectAndExprs]
    exact cleanUnion (cleanUnion hv (hi (by simp [Cst.AndExpr.toAExpr?, hp, he])))
      cleanEmpty
  | cons y ys =>
    simp only [Cst.OrExpr.toExprOrSpecial?, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hp
    obtain ⟨a, ha, b, hb, _⟩ := hp
    exact cleanUnion (cleanUnion hv (hi (by simp [ha])))
      (tail (y :: ys) a b (by omega) hb)

theorem expr_collect_exact (e : Cst.Expr) (req : Request) (es : Entities) :
    e.toAExpr?.isSome → noCstError (e.collectErrors req es).1 := by
  have below (x : Cst.Expr) (_hx : sizeOf x < sizeOf e) :=
    expr_collect_exact x req es
  have un : LayerExact (sizeOf e) req es Cst.Unary.toAExpr? Cst.Unary.collectErrors := by
    intro x hx
    exact unary_collect_exact_step x req es fun y hy => below y (Nat.lt_trans hy hx)
  have mul := multLayerExact un
  have add := addLayerExact mul
  have rel := relationLayerExact add
  have conj := andLayerExact rel
  have disj := orLayerExact conj
  obtain ⟨⟨d⟩⟩ := e
  suffices h : d.toAExpr?.isSome → noCstError (d.collectErrors req es).1 by
    simpa only [Cst.Expr.toAExpr?, Cst.Expr.toExprOrSpecial?,
      Cst.ExprImpl.toExprOrSpecial?, Cst.ExprData.toAExpr?,
      Cst.Expr.collectErrors, Cst.ExprImpl.collectErrors] using h
  intro h
  obtain ⟨ae, hae⟩ := Option.isSome_iff_exists.mp h
  simp only [Cst.ExprData.toAExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff] at hae
  obtain ⟨p, hp, he⟩ := hae
  have hv := eval_noCstError_of_eq
    ((soundFor% Cst.ExprData) (req := req) (es := es) hp ae he).symm
  rw [Cst.ExprData.collectErrors.eq_def]
  refine cleanUnion hv ?_
  cases d with
  | edOr o =>
    simp only [Cst.ExprData.toExprOrSpecial?] at hp
    have hs : sizeOf o < sizeOf (Cst.Expr.expr ⟨.edOr o⟩) := by
      simp only [Cst.Expr.expr.sizeOf_spec, Cst.ExprImpl.mk.sizeOf_spec,
        Cst.ExprData.edOr.sizeOf_spec]
      omega
    exact disj o hs (by simp [Cst.OrExpr.toAExpr?, hp, he])
  | edIf i t f =>
    simp [Cst.ExprData.toExprOrSpecial?, Option.bind_eq_some_iff] at hp
    obtain ⟨_, hi, _, ht, _, hf, _⟩ := hp
    have hsi : sizeOf i < sizeOf (Cst.Expr.expr ⟨.edIf i t f⟩) := by
      simp only [Cst.Expr.expr.sizeOf_spec, Cst.ExprImpl.mk.sizeOf_spec,
        Cst.ExprData.edIf.sizeOf_spec]
      omega
    have hst : sizeOf t < sizeOf (Cst.Expr.expr ⟨.edIf i t f⟩) := by
      simp only [Cst.Expr.expr.sizeOf_spec, Cst.ExprImpl.mk.sizeOf_spec,
        Cst.ExprData.edIf.sizeOf_spec]
      omega
    have hsf : sizeOf f < sizeOf (Cst.Expr.expr ⟨.edIf i t f⟩) := by
      simp only [Cst.Expr.expr.sizeOf_spec, Cst.ExprImpl.mk.sizeOf_spec,
        Cst.ExprData.edIf.sizeOf_spec]
      omega
    exact cleanUnion (cleanUnion (below i hsi (by simp [hi]))
      (below t hst (by simp [ht]))) (below f hsf (by simp [hf]))
termination_by sizeOf e
decreasing_by assumption

theorem collectConds_exact (cs : List Cst.Cond) (req : Request) (es : Entities) :
    (Cst.toConditions? cs).isSome → noCstError (Cst.collectConds cs req es) := by
  induction cs with
  | nil =>
    intro _
    rw [Cst.collectConds]
    exact cleanEmpty
  | cons c cs ih =>
    intro h
    obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp h
    rw [Cst.toConditions?] at hm
    obtain ⟨_, _, hc, ht, _⟩ := mapCons hm
    simp [Cst.Cond.toCondition?, Option.bind_eq_some_iff] at hc
    obtain ⟨_, hk, _, hb, _⟩ := hc
    rw [Cst.collectConds, hk]
    exact cleanUnion (cleanUnion cleanEmpty (expr_collect_exact c.body req es (by simp [hb])))
      (ih (by simp [Cst.toConditions?, ht]))

theorem policyImpl_collect_exact (p : Cst.PolicyImpl) (req : Request) (es : Entities) :
    p.toPolicy?.isSome → noCstError (p.collectErrors req es) := by
  intro h
  rcases hs : Cst.extractScope? p.vars with _ | ⟨pr, ac, re⟩ <;>
    cases he : p.effect.toEffect? <;> cases hc : Cst.toConditions? p.conds <;>
    cases ha : Cst.annotationsValid? p.annotations <;>
    simp [Cst.PolicyImpl.toPolicy?, hs, he, hc, ha] at h
  have hv := extractScope?_implies_scopeValid (vars := p.vars) (by simp [hs])
  simp only [Cst.PolicyImpl.collectErrors, he, hv, ha, ite_true]
  exact cleanUnion (cleanUnion (cleanUnion cleanEmpty cleanEmpty) cleanEmpty)
    (collectConds_exact p.conds req es (by simp [hc]))

theorem policy_collect_exact (p : Cst.Policy) (req : Request) (es : Entities) :
    p.toPolicy?.isSome → noCstError (p.collectErrors req es) := by
  obtain ⟨pi⟩ := p
  rw [Cst.Policy.toPolicy?, Cst.Policy.collectErrors]
  exact policyImpl_collect_exact pi req es

theorem collectPolicies_exact (pl : List Cst.Policy) (req : Request) (es : Entities) :
    (pl.mapM Cst.Policy.toPolicy?).isSome → noCstError (Cst.collectPolicies pl req es) := by
  induction pl with
  | nil =>
    intro _
    rw [Cst.collectPolicies]
    exact cleanEmpty
  | cons p ps ih =>
    intro h
    obtain ⟨_, hm⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨_, _, hp, ht, _⟩ := mapCons hm
    rw [Cst.collectPolicies]
    exact cleanUnion (policy_collect_exact p req es (by simp [hp])) (ih (by simp [ht]))

theorem policies_collect_exact (cps : Cst.Policies) (req : Request) (es : Entities) :
    cps.toPolicies?.isSome → noCstError (cps.collectErrors req es) := by
  intro h
  rw [Cst.Policies.collectErrors]
  apply collectPolicies_exact
  cases hm : cps.ps.mapM Cst.Policy.toPolicy? <;>
    simp [Cst.Policies.toPolicies?, hm] at h ⊢

end Cedar.Spec
