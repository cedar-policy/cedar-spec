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

public import Cedar.Thm.Validation.Relational.TypingSoundness
import Batteries.Data.List.Lemmas
import all Cedar.Data.Set
import all Cedar.Spec.Entities
import all Cedar.Validation.Typechecker
import all Cedar.Validation.Types

/-! # `HasType` reads its input capabilities only up to `CapsEquiv` -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec Cedar.Data Cedar.Validation

/-! ## Helper lemmas -/

theorem capMerge_nil_right (c : Capabilities) : CapMerge [] c c := by
  induction c with
  | nil => exact CapMerge.nil
  | cons hd tl ih => obtain ⟨x,k⟩ := hd; exact CapMerge.right x k [] tl tl ih

theorem capMerge_append (c₁ c₂ : Capabilities) : CapMerge c₁ c₂ (c₁ ++ c₂) := by
  induction c₁ with
  | nil => exact capMerge_nil_right c₂
  | cons hd tl ih => obtain ⟨x,k⟩ := hd; exact CapMerge.left x k tl c₂ (tl ++ c₂) ih

/-- A merge is equivalent to the concatenation of any caps equivalent to its inputs. -/
private theorem capMerge_equiv_append {c₁ c₂ m c₁' c₂' : Capabilities} (hm : CapMerge c₁ c₂ m)
    (h₁ : CapsEquiv c₁ c₁') (h₂ : CapsEquiv c₂ c₂') : CapsEquiv m (c₁' ++ c₂') :=
  (capMerge_capsEquiv_union hm).trans ((CapsEquiv.union h₁ h₂).trans
    (capMerge_capsEquiv_union (capMerge_append c₁' c₂')).symm)

private theorem capIntersect_congr {c₁ c₂ c₁' c₂' : Capabilities} (h₁ : CapsEquiv c₁ c₁')
    (h₂ : CapsEquiv c₂ c₂') : CapsEquiv (capIntersect c₁ c₂) (capIntersect c₁' c₂') :=
  (capIntersect_capsEquiv_inter c₁ c₂).trans ((CapsEquiv.inter h₁ h₂).trans
    (capIntersect_capsEquiv_inter c₁' c₂').symm)

theorem capAttrMem_congr {x a c c''} (h : CapAttrMem x a c) (he : CapsEquiv c c'') :
    CapAttrMem x a c'' := capAttrMem_iff.mpr ((he _).mp (capAttrMem_iff.mp h))

theorem capTagMem_congr {x e c c''} (h : CapTagMem x e c) (he : CapsEquiv c c'') :
    CapTagMem x e c'' := capTagMem_iff.mpr ((he _).mp (capTagMem_iff.mp h))

private theorem not_capAttrMem_congr {x a c c''} (h : ¬CapAttrMem x a c) (he : CapsEquiv c c'') :
    ¬CapAttrMem x a c'' := fun h' => h (capAttrMem_congr h' he.symm)

private theorem not_capTagMem_congr {x e c c''} (h : ¬CapTagMem x e c) (he : CapsEquiv c c'') :
    ¬CapTagMem x e c'' := fun h' => h (capTagMem_congr h' he.symm)

/-- A subderivation under the new input caps, by its induction hypothesis. -/
private theorem hasType_of_ih {decl syn x c env ty cout c''}
    (ih : ∀ {c''}, CapsEquiv c c'' →
      ∃ cout', HasType decl syn x c'' env ty cout' ∧ CapsEquiv cout cout')
    (he : CapsEquiv c c'') : HasType decl syn x c'' env ty (ih he).choose :=
  (ih he).choose_spec.1

open Lean Meta Elab Tactic in
/-- Rebuilds a derivation by the rule the induction case is named after, under the new input
    caps `c''` (with `he : CapsEquiv c c''` in context). The premises are closed last first, as
    the subderivations fix the variables of the side conditions: each by a hypothesis, by an
    induction hypothesis (`hasType_of_ih`), or by transporting the premise under the old input
    caps along `he` with a congruence lemma of this file (once declared); a merge is closed by
    concatenation (`capMerge_append`). -/
local elab "rebuild" : tactic => liftMetaTactic fun g => do
  let some I := (← g.getType').getAppFn.constName?
    | throwError "rebuild: the goal is not an application of an inductive"
  let rule ← mkConstWithFreshMVarLevels (I ++ (← g.getTag).getRoot)
  let lemmas ← [`hasType_of_ih, `capMerge_append, `capAttrMem_congr, `not_capAttrMem_congr,
    `capTagMem_congr, `not_capTagMem_congr, `hasAttrInRecord_congr, `getAttrInRecord_congr,
    `hasAttrOn_congr, `getAttrOn_congr].filterMapM fun n => do
      (← observing? (resolveGlobalConstNoOverload (mkIdent n))).mapM mkConstWithFreshMVarLevels
  let ihs ← (← getLCtx).getFVars.filterM fun h => return (← whnfR (← inferType h)).isForall
  for p in (← g.apply rule { newGoals := .nonDependentOnly }).reverse do
    unless (← p.isAssigned) || (← p.assumptionCore) do
      let closes l := return (← observing? do
        for p' in ← p.apply l { newGoals := .nonDependentOnly } do
          unless (← p'.isAssigned) || (← p'.assumptionCore) do throwError "")
        |>.isSome
      unless ← (lemmas ++ ihs.toList).anyM closes do
        throwError "rebuild: cannot close premise{indentExpr (← p.getType)}"
  return []

theorem hasAttrInRecord_congr {rty x a c b ty caps c''}
    (h : HasAttrInRecord rty x a c b ty caps) (he : CapsEquiv c c'') :
    HasAttrInRecord rty x a c'' b ty caps := by
  cases h <;> rebuild

theorem getAttrInRecord_congr {rty x a c ty c''}
    (h : GetAttrInRecord rty x a c ty) (he : CapsEquiv c c'') : GetAttrInRecord rty x a c'' ty := by
  cases h <;> rebuild

theorem hasAttrOn_congr {env ty x a c b ci c''}
    (h : HasAttrOn env ty x a c b ci) (he : CapsEquiv c c'') : HasAttrOn env ty x a c'' b ci := by
  cases h <;> rebuild

theorem getAttrOn_congr {env ty x a c aty c''}
    (h : GetAttrOn env ty x a c aty) (he : CapsEquiv c c'') : GetAttrOn env ty x a c'' aty := by
  cases h <;> rebuild

/-- `c ++ c'` witnesses a `CapMerge` whose output is equivalent to that of any other
    `CapMerge c₀ c' m` with `c₀ ≈ c`. -/
theorem capMerge_append_equiv {c₀ c c' m : Capabilities} (hm : CapMerge c₀ c' m)
    (he : CapsEquiv c₀ c) : CapsEquiv m (c ++ c') :=
  capMerge_equiv_append hm he (CapsEquiv.refl c')

theorem extHasAttrChain_congr {env ty x a as c b cout}
    (h : ExtHasAttrChain env ty x a as c b cout) :
    ∀ {c''}, CapsEquiv c c'' →
      ∃ cout', ExtHasAttrChain env ty x a as c'' b cout' ∧ CapsEquiv cout cout' := by
  induction h with
  | last | absent =>
    intro c'' he
    refine ⟨_, ?_, CapsEquiv.refl _⟩
    rebuild
  | restFf _ _ _ _ _ _ _ _ _ _ _ _ _ hm _ _ ih =>
    intro c'' he
    have hcc := capMerge_append_equiv hm he
    obtain ⟨_, hr, _⟩ := ih hcc
    refine ⟨[], ?_, CapsEquiv.refl _⟩
    rebuild
  | restTt _ _ _ _ _ _ _ ci _ _ _ _ _ _ hm _ _ hm₂ ih
  | restAnyBool _ _ _ _ _ _ _ ci _ _ _ _ _ _ hm _ _ hm₂ ih =>
    intro c'' he
    have hcc := capMerge_append_equiv hm he
    obtain ⟨cr', hr, hce⟩ := ih hcc
    refine ⟨ci ++ cr', ?_, capMerge_equiv_append hm₂ (CapsEquiv.refl ci) hce⟩
    rebuild

/-! ## Congruence theorem -/

/-- Input-capability congruence: `HasType` consults its input capabilities only up
to set-equality (`CapsEquiv`), and its output capabilities vary only up to
set-equality when the input caps do. -/
theorem hasType_capsCongr {decl syn x c env ty cout} (h : HasType decl syn x c env ty cout) :
    ∀ {c''}, CapsEquiv c c'' → ∃ cout', HasType decl syn x c'' env ty cout' ∧ CapsEquiv cout cout' := by
  induction h using HasType.rec
    (motive_2 := fun xs c env tys _ => ∀ {c''}, CapsEquiv c c'' → HasTypeList decl syn xs c'' env tys)
    (motive_3 := fun lb axs c env atys _ => ∀ {c''}, CapsEquiv c c'' →
      HasTypeRecord decl syn lb axs c'' env atys)
    (motive_4 := fun f args c env t _ => ∀ {c''}, CapsEquiv c c'' →
      HasTypeExtCall decl syn f args c'' env t)
    (motive_5 := fun b axs c env rty _ => ∀ {c''}, CapsEquiv c c'' →
      RecordTypeOf decl syn b axs c'' env rty)
    (motive_6 := fun axs c env atys _ => ∀ {c''}, CapsEquiv c c'' →
      HasTypeFields decl syn axs c'' env atys)
    with
  -- The rules typing their second operand under the caps merged with those of the first.
  | iteTt _ _ _ _ _ _ _ _ _ _ _ hm₁ _ hm₂ _ ih₁ ih₂
  | andTtTt _ _ _ _ _ _ _ _ _ hm₁ _ hm₂ ih₁ ih₂ | andTtAny _ _ _ _ _ _ _ _ _ hm₁ _ hm₂ ih₁ ih₂
  | andAnyTt _ _ _ _ _ _ _ _ _ hm₁ _ hm₂ ih₁ ih₂ | andAnyAny _ _ _ _ _ _ _ _ _ hm₁ _ hm₂ ih₁ ih₂ =>
    intro c'' he
    obtain ⟨c₁', h₁, hc₁⟩ := ih₁ he
    obtain ⟨c₂', h₂, hc₂⟩ := ih₂ (capMerge_equiv_append hm₁ he hc₁)
    refine ⟨c₁' ++ c₂', ?_, capMerge_equiv_append hm₂ hc₁ hc₂⟩
    rebuild
  | andTtFf _ _ _ _ _ _ _ _ hm₁ _ ih₁ ih₂ | andAnyFf _ _ _ _ _ _ _ _ hm₁ _ ih₁ ih₂ =>
    intro c'' he
    obtain ⟨c₁', h₁, hc₁⟩ := ih₁ he
    obtain ⟨_, h₂, _⟩ := ih₂ (capMerge_equiv_append hm₁ he hc₁)
    refine ⟨[], ?_, CapsEquiv.refl []⟩
    rebuild
  | iteAnyBool _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm₁ _ _ _ hm₂ ih₁ ih₂ ih₃ =>
    intro c'' he
    obtain ⟨c₁', h₁, hc₁⟩ := ih₁ he
    obtain ⟨c₂', h₂, hc₂⟩ := ih₂ (capMerge_equiv_append hm₁ he hc₁)
    obtain ⟨c₃', h₃, hc₃⟩ := ih₃ he
    refine ⟨capIntersect (c₁' ++ c₂') c₃', ?_,
      capIntersect_congr (capMerge_equiv_append hm₂ hc₁ hc₂) hc₃⟩
    rebuild
  -- The rules whose output caps are those of a premise, or the intersection of two.
  | iteFf _ _ _ _ _ _ _ _ _ _ _ _ ih | orFfThen _ _ _ _ _ _ _ _ _ _ ih
  | orAnyFf _ _ _ _ _ _ _ _ ih _ =>
    intro c'' he
    obtain ⟨c', h, hc⟩ := ih he
    refine ⟨c', ?_, hc⟩
    rebuild
  | orAnyAny _ _ _ _ _ _ _ _ ih₁ ih₂ =>
    intro c'' he
    obtain ⟨c₁', h₁, hc₁⟩ := ih₁ he
    obtain ⟨c₂', h₂, hc₂⟩ := ih₂ he
    exact ⟨capIntersect c₁' c₂', HasType.orAnyAny _ _ _ _ _ _ h₁ h₂, capIntersect_congr hc₁ hc₂⟩
  | extHasAttr _ _ _ _ _ _ _ _ _ _ hch _ _ =>
    intro c'' he
    obtain ⟨cout', h, hce⟩ := extHasAttrChain_congr hch he
    refine ⟨cout', ?_, hce⟩
    rebuild
  -- Every other rule: the same rule and output caps, with the premises rebuilt by `rebuild`.
  | _ =>
    intros
    first
    | (refine ⟨_, ?_, CapsEquiv.refl _⟩; rebuild)
    | rebuild

end Cedar.Validation.Relational
