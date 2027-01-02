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

import Cedar.Thm.SymCC.ResidualCompilerTyped
import Cedar.Thm.TPE
import Cedar.Thm.SymCC.Authorizer
import Cedar.Thm.SymCC.Compiler

namespace Cedar.Thm

open Cedar.Data Cedar.Spec Cedar.Validation Cedar.TPE
open Cedar.Spec.Ext

inductive Residual.ValueUID (uid : EntityUID) : Value → Prop
  | entity :
      ValueUID uid (.prim (.entityUID uid))
  | set {vs : List Value} {v : Value}
      (hm : v ∈ vs)
      (hu : ValueUID uid v) :
      ValueUID uid (.set ⟨vs⟩)
  | record {fields : List (Attr × Value)} {a : Attr} {v : Value}
      (hm : (a, v) ∈ fields)
      (hu : ValueUID uid v) :
      ValueUID uid (.record ⟨fields⟩)

inductive Residual.NodeData (Γ : TypeEnv) (es : Entities) : Residual → Prop
  | val {v : Value} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (hv : v.WellFormed es)
      (hu : ∀ uid, Residual.ValueUID uid v → es.contains uid = true) :
      NodeData Γ es (.val v ty)
  | error {ty : CedarType}
      (ht : ty.WellFormed Γ) :
      NodeData Γ es (.error ty)
  | var {v : Var} {ty : CedarType}
      (ht : ty.WellFormed Γ) :
      NodeData Γ es (.var v ty)
  | ite {a b c : Residual} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (ha : NodeData Γ es a)
      (hb : NodeData Γ es b)
      (hc : NodeData Γ es c) :
      NodeData Γ es (.ite a b c ty)
  | and {a b : Residual} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (ha : NodeData Γ es a)
      (hb : NodeData Γ es b) :
      NodeData Γ es (.and a b ty)
  | or {a b : Residual} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (ha : NodeData Γ es a)
      (hb : NodeData Γ es b) :
      NodeData Γ es (.or a b ty)
  | unaryApp {op : UnaryOp} {a : Residual} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (ha : NodeData Γ es a) :
      NodeData Γ es (.unaryApp op a ty)
  | binaryApp {op : BinaryOp} {a b : Residual} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (ha : NodeData Γ es a)
      (hb : NodeData Γ es b) :
      NodeData Γ es (.binaryApp op a b ty)
  | hasAttr {r : Residual} {a : Attr} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (hr : NodeData Γ es r) :
      NodeData Γ es (.hasAttr r a ty)
  | extHasAttr {r : Residual} {a : Attr} {attrs : List Attr}
      {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (hr : NodeData Γ es r) :
      NodeData Γ es (.extHasAttr r a attrs ty)
  | getAttr {r : Residual} {a : Attr} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (hr : NodeData Γ es r) :
      NodeData Γ es (.getAttr r a ty)
  | set {rs : List Residual} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (hrs : ∀ r ∈ rs, NodeData Γ es r) :
      NodeData Γ es (.set rs ty)
  | record {ars : List (Attr × Residual)} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (hrs : ∀ a r, (a, r) ∈ ars → NodeData Γ es r) :
      NodeData Γ es (.record ars ty)
  | call {fn : ExtFun} {rs : List Residual} {ty : CedarType}
      (ht : ty.WellFormed Γ)
      (hrs : ∀ r ∈ rs, NodeData Γ es r) :
      NodeData Γ es (.call fn rs ty)

def Residual.SymCCPrecondition
    (Γ : TypeEnv) (es : Entities) (r : Residual) : Prop :=
  Residual.WellTyped Γ r ∧ Residual.NodeData Γ es r

theorem tpe_residual_satisfies_symcc_preconditions
    {Γ : TypeEnv} {req : Request} {es : Entities}
    {preq : PartialRequest} {pes : PartialEntities}
    {init : Residual}
    (henv : InstanceOfWellFormedEnvironment req es Γ)
    (href : RequestAndEntitiesRefine req es preq pes)
    (hinit : Residual.WellTyped Γ init)
    (hdata : Residual.NodeData Γ es (TPE.evaluate Γ init preq pes)) :
    Residual.SymCCPrecondition Γ es (TPE.evaluate Γ init preq pes) :=
  ⟨partial_eval_preserves_well_typed henv href hinit, hdata⟩

theorem tpe_evaluatePolicy_satisfies_symcc_preconditions
    {schema : Schema} {policy : Policy}
    {Γ : TypeEnv} {req : Request} {es : Entities}
    {preq : PartialRequest} {pes : PartialEntities}
    {residual : Residual}
    (heval : TPE.evaluatePolicy schema policy preq pes = .ok residual)
    (hschema :
      schema.environment? preq.principal.ty preq.resource.ty preq.action =
        .some Γ)
    (henv : InstanceOfWellFormedEnvironment req es Γ)
    (href : RequestAndEntitiesRefine req es preq pes)
    (hdata : Residual.NodeData Γ es residual) :
    Residual.SymCCPrecondition Γ es residual := by
  simp only [evaluatePolicy, validatePartialRequest, hschema] at heval
  by_cases hv : requestIsValid Γ preq <;>
    simp only [hv, Bool.false_eq_true, ↓reduceIte, reduceCtorEq] at heval
  split at heval <;> try cases heval
  cases hcheck :
      Except.mapError Error.invalidPolicy
        (checkEntities schema policy.toExpr) <;>
    simp only [hcheck, Except.bind_err, reduceCtorEq] at heval
  simp [do_ok_eq_ok] at heval
  rcases heval with ⟨_, ⟨_, htype⟩, hres⟩
  simp [Except.mapError] at htype
  split at htype <;> try cases htype
  rename_i tx _ _ htx
  have hwt := typechecked_is_well_typed_after_lifting htx
  have hinit : Residual.WellTyped Γ tx.liftBoolTypes.toResidual :=
    conversion_preserves_typedness hwt
  subst hres
  exact tpe_residual_satisfies_symcc_preconditions henv href hinit hdata

open Cedar.SymCC
open Cedar.SymCC.Factory

theorem compileResidual_val_well_typed
    {Γ : TypeEnv} {req : Request} {es : Entities}
    {v : Value} {ty : CedarType}
    (henv : InstanceOfWellFormedEnvironment req es Γ)
    (hr : Residual.SymCCPrecondition Γ es (.val v ty)) :
    ∃ t : Term,
      compileResidual (.val v ty) (SymEnv.ofEnv Γ) = .ok t ∧
      t.WellFormed (SymEnv.ofEnv Γ).entities ∧
      t.typeOf = .option (TermType.ofType ty) := by
  obtain ⟨hwt, hd⟩ := hr
  cases hwt with
  | val hi =>
    cases hd with
    | val ht hv _ =>
      obtain ⟨t, he, hw, hty, _⟩ :=
        compileValue_well_typed
          (env := { request := req, entities := es })
          henv ht hv hi
      refine ⟨⊙ t, ?_, hw, hty⟩
      rw [compileResidual]
      exact he

theorem tpe_value_compileResidual_well_typed
    {Γ : TypeEnv} {req : Request} {es : Entities}
    {preq : PartialRequest} {pes : PartialEntities}
    {init : Residual} {v : Value} {ty : CedarType}
    (henv : InstanceOfWellFormedEnvironment req es Γ)
    (href : RequestAndEntitiesRefine req es preq pes)
    (hinit : Residual.WellTyped Γ init)
    (heval : TPE.evaluate Γ init preq pes = .val v ty)
    (ht : ty.WellFormed Γ)
    (hv : v.WellFormed es)
    (hu : ∀ uid, Residual.ValueUID uid v → es.contains uid = true) :
    Residual.evaluate init req es = .ok v ∧
    Residual.SymCCPrecondition Γ es (.val v ty) ∧
    ∃ t : Term,
      compileResidual (.val v ty) (SymEnv.ofEnv Γ) = .ok t ∧
      t.WellFormed (SymEnv.ofEnv Γ).entities ∧
      t.typeOf = .option (TermType.ofType ty) := by
  have hwt := partial_eval_preserves_well_typed henv href hinit
  rw [heval] at hwt
  have hr : Residual.SymCCPrecondition Γ es (.val v ty) :=
    ⟨hwt, .val ht hv hu⟩
  refine ⟨?_, hr, compileResidual_val_well_typed henv hr⟩
  have hs := partial_evaluate_is_sound hinit henv href
  have hval : Residual.evaluate (.val v ty) req es = .ok v := by
    rw [Residual.evaluate]
  rw [heval, hval] at hs
  cases he : Residual.evaluate init req es with
  | error e =>
    rw [he] at hs
    cases hs
  | ok w =>
    rw [he] at hs
    have hw : w = v := Option.some.inj hs
    rw [hw]

private theorem filterMapM_residuals_well_typed
    {rps : List ResidualPolicy} {εnv : SymEnv}
    (effect : Effect)
    (h : ∀ rp ∈ rps, ∃ t : Term,
      compileResidual rp.residual εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .option .bool) :
    ∃ ts : List Term,
      rps.filterMapM (compileResidualWithEffect effect · εnv) =
        .ok ts ∧
      ∀ t ∈ ts, t.WellFormed εnv.entities ∧
        t.typeOf = .option .bool := by
  induction rps with
  | nil =>
    refine ⟨[], ?_, ?_⟩
    · simp
      rfl
    · intro t ht
      cases ht
  | cons rp rps ih =>
    obtain ⟨t, he, hw, ht⟩ := h rp List.mem_cons_self
    obtain ⟨ts, hes, hts⟩ :=
      ih (fun p hp => h p (List.mem_cons_of_mem rp hp))
    by_cases heff : (rp.effect == effect) = true
    · have hc :
          compileResidualWithEffect effect rp εnv = .ok (some t) := by
        unfold compileResidualWithEffect
        rw [ite_eq_left heff, he]
        rfl
      refine ⟨t :: ts, ?_, ?_⟩
      · simp only [List.filterMapM_cons, hc, Except.bind_ok, hes]
        rfl
      · intro u hu
        rcases List.mem_cons.mp hu with rfl | hu
        · exact ⟨hw, ht⟩
        · exact hts u hu
    · have hc :
          compileResidualWithEffect effect rp εnv = .ok .none := by
        unfold compileResidualWithEffect
        rw [ite_eq_right heff]
      refine ⟨ts, ?_, hts⟩
      rw [List.filterMapM_cons, hc]
      exact hes

theorem satisfiedResidualPolicies_well_typed
    {rps : List ResidualPolicy} {εnv : SymEnv}
    (effect : Effect)
    (h : ∀ rp ∈ rps, ∃ t : Term,
      compileResidual rp.residual εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .option .bool) :
    ∃ t : Term,
      satisfiedResidualPolicies effect rps εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .bool := by
  obtain ⟨ts, he, hw⟩ := filterMapM_residuals_well_typed effect h
  have heq : ∀ t ∈ ts,
      (eqSomeTrue t).WellFormed εnv.entities ∧
      (eqSomeTrue t).typeOf = .bool := by
    intro t ht
    obtain ⟨hwt, hty⟩ := hw t ht
    apply wf_eq hwt (Term.WellFormed.some_wf wf_bool)
    simp only [hty, typeOf_term_some, typeOf_bool]
  refine ⟨anyTrue eqSomeTrue ts, ?_, ?_⟩
  · unfold satisfiedResidualPolicies
    rw [he]
    rfl
  · exact wf_anyTrue heq

theorem isAuthorizedResiduals_well_typed
    {rps : List ResidualPolicy} {εnv : SymEnv}
    (h : ∀ rp ∈ rps, ∃ t : Term,
      compileResidual rp.residual εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .option .bool) :
    ∃ t : Term,
      isAuthorizedResiduals rps εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .bool := by
  obtain ⟨tf, hef, hwf, htf⟩ :=
    satisfiedResidualPolicies_well_typed .forbid h
  obtain ⟨tp, hep, hwp, htp⟩ :=
    satisfiedResidualPolicies_well_typed .permit h
  obtain ⟨hwn, htn⟩ := wf_not hwf htf
  refine ⟨Factory.and tp (Factory.not tf), ?_, ?_⟩
  · unfold isAuthorizedResiduals
    rw [hef, hep]
    rfl
  · apply wf_and <;> assumption

theorem tpe_symcc_isAuthorized_consistent
    {schema : Schema} {policies : List Policy}
    {req : Request} {es : Entities}
    {preq : PartialRequest} {pes : PartialEntities}
    {rps : List ResidualPolicy} {εnv : SymEnv}
    (hv : isValidAndConsistent schema req es preq pes = .ok ())
    (he :
      TPE.isAuthorized.evaluatePolicies schema policies preq pes =
        .ok rps)
    (h : ∀ rp ∈ rps, ∃ t : Term,
      compileResidual rp.residual εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .option .bool) :
    (∃ response : TPE.Response,
      TPE.isAuthorized schema policies preq pes = .ok response ∧
      response.reauthorize req es = Spec.isAuthorized req es policies) ∧
    ∃ t : Term,
      isAuthorizedResiduals rps εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .bool := by
  have ha : ∃ response : TPE.Response,
      TPE.isAuthorized schema policies preq pes = .ok response := by
    simp [TPE.isAuthorized, he]
  obtain ⟨response, hresponse⟩ := ha
  exact ⟨⟨response, hresponse, reauthorize_is_sound hv hresponse⟩,
    isAuthorizedResiduals_well_typed h⟩

theorem empty_set_node_not_well_typed
    {Γ : TypeEnv} {ty : CedarType} :
    ¬ Residual.WellTyped Γ (.set [] (.set ty)) := by
  intro h
  cases h with
  | set _ _ hn => simp at hn

theorem empty_set_symcc_precondition
    {Γ : TypeEnv} {es : Entities} :
    Residual.SymCCPrecondition Γ es
      (.val (.set ⟨[]⟩) (.set .int)) := by
  refine ⟨.val ?_, .val ?_ ?_ ?_⟩
  · constructor
    all_goals exact fun _ h => by cases h
  · constructor
    all_goals constructor
  · constructor
    all_goals
      first
      | exact fun _ h => by cases h
      | solve | simp
      | solve | repeat constructor
  · intro uid hu
    cases hu with
    | set hm _ => cases hm

theorem true_symcc_precondition
    {Γ : TypeEnv} {es : Entities} :
    Residual.SymCCPrecondition Γ es
      (.val (.prim (.bool true)) (.bool .anyBool)) := by
  refine ⟨well_typed_bool, .val ?_ ?_ ?_⟩
  · constructor
  · constructor
    constructor
  · intro uid hu
    cases hu

theorem compileResidual_empty_set_eq_true_counterexample
    {Γ : TypeEnv} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es Γ) :
    let r : Residual :=
      .binaryApp .eq
        (.val (.set ⟨[]⟩) (.set .int))
        (.val (.prim (.bool true)) (.bool .anyBool))
        (.bool .anyBool)
    Residual.SymCCPrecondition Γ es r ∧
      ¬ ∃ t : Term, compileResidual r (SymEnv.ofEnv Γ) = .ok t := by
  dsimp only
  have hs := empty_set_symcc_precondition (Γ := Γ) (es := es)
  have hb := true_symcc_precondition (Γ := Γ) (es := es)
  have ht : (CedarType.bool .anyBool).WellFormed Γ := by
    cases hb.2 with
    | val ht _ _ => exact ht
  refine ⟨⟨.binaryApp hs.1 hb.1 .eq_val,
    .binaryApp ht hs.2 hb.2⟩, ?_⟩
  obtain ⟨a, hea, hwa, hta⟩ :=
    compileResidual_val_well_typed henv hs
  obtain ⟨b, heb, hwb, htb⟩ :=
    compileResidual_val_well_typed henv hb
  have hga := (wf_option_get hwa hta).2
  have hgb := (wf_option_get hwb htb).2
  rintro ⟨t, he⟩
  rw [compileResidual, hea, heb] at he
  simp only [Except.bind_ok, compileApp₂, hga, hgb,
    TermType.ofType] at he
  cases he

theorem compileResidual_well_typed_impossible
    {Γ : TypeEnv} {req : Request} {es : Entities}
    (henv : InstanceOfWellFormedEnvironment req es Γ) :
    ¬ ∀ {r : Residual}, Residual.SymCCPrecondition Γ es r →
      ∃ t : Term,
        compileResidual r (SymEnv.ofEnv Γ) = .ok t ∧
        t.WellFormed (SymEnv.ofEnv Γ).entities ∧
        t.typeOf = .option (TermType.ofType r.typeOf) := by
  intro hall
  obtain ⟨hr, hfail⟩ :=
    compileResidual_empty_set_eq_true_counterexample henv
  obtain ⟨t, he, _, _⟩ := hall hr
  exact hfail ⟨t, he⟩

theorem compileResidual_well_typed_iff_no_environment :
    (∀ {Γ : TypeEnv} {req : Request} {es : Entities} {r : Residual},
      InstanceOfWellFormedEnvironment req es Γ →
      Residual.SymCCPrecondition Γ es r →
      ∃ t : Term,
        compileResidual r (SymEnv.ofEnv Γ) = .ok t ∧
        t.WellFormed (SymEnv.ofEnv Γ).entities ∧
        t.typeOf = .option (TermType.ofType r.typeOf)) ↔
    ¬ ∃ (Γ : TypeEnv) (req : Request) (es : Entities),
      InstanceOfWellFormedEnvironment req es Γ := by
  constructor
  · rintro hall ⟨Γ, req, es, henv⟩
    exact compileResidual_well_typed_impossible henv
      (fun {_} hr => hall henv hr)
  · intro h Γ req es _ henv _
    exact False.elim (h ⟨Γ, req, es, henv⟩)

end Cedar.Thm
