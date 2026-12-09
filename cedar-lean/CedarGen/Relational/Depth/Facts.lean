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

import CedarGen.Relational.Depth.Basic
import Specimen.Correctness.WalkSGen
import Specimen.Correctness.SuccObs
import CedarGenProof.ExprGen.Sound
import Specimen.Correctness.Workers

namespace Cedar.Validation.Relational.Depth

open Cedar.Spec Cedar.Validation Cedar.Data Specimen.Correctness

theorem nat_div_eq_div (n k : Nat) : n.div k = n / k := rfl

theorem produces_vectorOf_length {α : Type} {g : SGen α} : ∀ (k : Nat) (xs : List α),
    Produces (_root_.vectorOf k g) xs → xs.length = k := by
  intro k; induction k with
  | zero => intro xs h; simp [_root_.vectorOf] at h; subst h; rfl
  | succ k ih =>
    intro xs h
    rw [_root_.vectorOf_succ] at h
    simp only [produces_bind_iff, produces_pure_iff] at h
    obtain ⟨y, -, ys, hys, rfl⟩ := h
    simp [ih ys hys]

theorem produces_chooseNat_le {lo hi : Nat} {h : lo ≤ hi} {k : Nat}
    (hk : Produces (_root_.chooseNat lo hi h : SGen Nat) k) : k ≤ hi := by
  unfold _root_.chooseNat at hk
  rw [map_eq_bind_pure_comp] at hk
  simp only [produces_bind_iff, produces_pure_iff, Function.comp] at hk
  obtain ⟨a, -, rfl⟩ := hk
  exact a.down.property.2

/-- An unconstrained list is no longer than its size. -/
theorem arb_list_succ {α : Type} [Basalt.ArbitrarySized α] (n : Nat) :
    succObs.spec (Basalt.ArbitrarySized.arbitrarySized n : SGen (List α)) (fun v => v.length ≤ n) := by
  intro xs h
  have h' : Produces ((_root_.chooseNat 0 n (Nat.zero_le n) : SGen Nat) >>= fun k =>
      _root_.vectorOf k (Basalt.ArbitrarySized.arbitrarySized n : SGen α)) xs := h
  simp only [produces_bind_iff] at h'
  obtain ⟨k, hk, hv⟩ := h'
  rw [produces_vectorOf_length k xs hv]; exact produces_chooseNat_le hk

theorem produces_vectorOf_mem {α : Type} {g : SGen α} : ∀ (k : Nat) (xs : List α),
    Produces (_root_.vectorOf k g) xs → ∀ x ∈ xs, Produces g x := by
  intro k; induction k with
  | zero => intro xs h x hx; simp [_root_.vectorOf] at h; subst h; simp at hx
  | succ k ih =>
    intro xs h x hx
    rw [_root_.vectorOf_succ] at h
    simp only [produces_bind_iff, produces_pure_iff] at h
    obtain ⟨y, hy, ys, hys, rfl⟩ := h
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hy
    · exact ih ys hys x hx

theorem listDepth_le {xs : List Expr} {k : Nat} (h : ∀ x ∈ xs, exprDepth x ≤ k) : listDepth xs ≤ k := by
  induction xs with
  | nil => simp [listDepth]
  | cons x xs ih => simp only [listDepth]; simp at h; exact Nat.max_le.mpr ⟨h.1, ih h.2⟩

theorem recDepth_le {axs : List (Attr × Expr)} {k : Nat} (h : ∀ ax ∈ axs, exprDepth ax.2 ≤ k) :
    recDepth axs ≤ k := by
  induction axs with
  | nil => simp [recDepth]
  | cons ax axs ih =>
    obtain ⟨a, x⟩ := ax; simp only [recDepth]; simp at h; exact Nat.max_le.mpr ⟨h.1, ih (fun ax hx => h.2 ax.1 ax.2 hx)⟩

/-- `anyExprB f b` is at most `b` deep: every constructor spends one of the budget, and an extended
`has` also its attributes. -/
theorem anyExprB_depth : ∀ f b, succObs.spec (anyExprB f b : SGen Expr) (fun x => exprDepth x ≤ b) := by
  intro f
  induction f with
  | zero => intro b; unfold anyExprB; walk; all_goals (simp only [exprDepth]; omega)
  | succ f ih =>
    intro b
    cases b with
    | zero => unfold anyExprB; walk; all_goals (simp only [exprDepth]; omega)
    | succ m =>
      have hv : ∀ k, succObs.spec (_root_.vectorOf k (anyExprB f m) : SGen (List Expr))
          (fun xs => listDepth xs ≤ m) := fun k xs hxs =>
        listDepth_le fun x hx => ih m x (produces_vectorOf_mem k xs hxs x hx)
      have hr : ∀ k, succObs.spec (_root_.vectorOf k (do
          let a ← Basalt.ArbitrarySized.arbitrarySized f
          let x ← anyExprB f m
          pure (a, x)) : SGen (List (Attr × Expr))) (fun axs => recDepth axs ≤ m) := fun k axs haxs =>
        recDepth_le fun ax hx => by
          have h := produces_vectorOf_mem k axs haxs ax hx
          simp only [produces_bind_iff, produces_pure_iff] at h
          obtain ⟨a, -, x, hx', rfl⟩ := h
          exact ih m x hx'
      have hk : ∀ j, succObs.spec (_root_.vectorOf j (Basalt.ArbitrarySized.arbitrarySized f) :
          SGen (List Attr)) (fun ks => ks.length = j) := fun j ks hks =>
        produces_vectorOf_length j ks hks
      unfold anyExprB
      walk [ih, hv, hr, hk]
      all_goals (simp only [exprDepth] at *; omega)

/-- `anyExpr n` is at most `n` deep. -/
theorem anyExpr_depth (n : Nat) : succObs.spec (anyExpr n : SGen Expr) (fun x => exprDepth x ≤ n) := by
  unfold anyExpr; exact anyExprB_depth n n

/-! ## The callees of the expression-producing block

Each fact bounds what one callee produces, mostly from its soundness theorem and a depth fact
about its relation. -/

open Cedar.Validation.Relational.ExprGen.RequestVars Cedar.Validation.Relational.DeadOperandGen

theorem succ_mono {α : Type} {g : SGen α} {P Q : α → Prop} (h : succObs.spec g P)
    (hpq : ∀ v, P v → Q v) : succObs.spec g Q := fun v hv => hpq v (h v hv)

theorem succ_true {α : Type} (g : SGen α) : succObs.spec g (fun _ => True) := fun _ _ => trivial

open Lean Meta Elab Tactic in
/-- Put into context, for every derived worker the goal calls, the fact that nothing is known of what
it produces (`succ_true`). The walk tries a hypothesis only after the facts passed to it, so these are
fallbacks: a callee whose output does not matter to the depth is passed over at once. (A single
fact for every generator would do the same, but the walk would unify it with every call.) -/
elab "add_trivial_succ_facts" : tactic => withMainContext do
  let sgen := mkConst ``Specimen.Correctness.SGen
  let env ← getEnv
  let mut goal ← getMainGoal
  for n in (← instantiateMVars (← getMainTarget)).getUsedConstants do
    unless Specimen.isDerivedWorker env n do continue
    let r ← observing? do
      let f ← try mkAppOptM n #[some sgen, none, none, none, none, none, none]
        catch _ => mkConstWithFreshMVarLevels n
      forallTelescopeReducing (← inferType f) fun xs body => do
        unless body.isAppOf ``Specimen.Correctness.SGen do failure
        let pf ← mkLambdaFVars xs (← mkAppM ``succ_true #[mkAppN f xs])
        return (pf, ← inferType pf)
    let some (pf, pty) := r | continue
    let (_, g) ← (← goal.assert (← mkFreshUserName `htriv) pty pf).intro1P
    goal := g
  replaceMainGoal [goal]

theorem CapTagMem.depth_le {x e c} (h : CapTagMem x e c) :
    exprDepth x ≤ capsDepth c ∧ exprDepth e ≤ capsDepth c := by
  induction h with
  | here => simp only [capsDepth, keyDepth]; omega
  | there _ _ _ _ ih => simp only [capsDepth]; omega

theorem capTagMem_depth (c : Capabilities) :
    succObs.spec (@Specimen.TotalFor.run _ (fun v : Expr × Expr => CapTagMem v.1 v.2 c) _ SGen
        (@instMonadOfGen SGen _) _ _)
      (fun v => exprDepth v.1 ≤ capsDepth c ∧ exprDepth v.2 ≤ capsDepth c) :=
  fun _ h => CapTagMem.depth_le (produces_run_iff (P := fun v : Expr × Expr => CapTagMem v.1 v.2 c) |>.mp h)

theorem capMerge_depth (a b : Capabilities) :
    succObs.spec (@Specimen.TotalFor.run _ (fun v => CapMerge a b v) _ SGen (@instMonadOfGen SGen _) _ _)
      (fun v => capsDepth v ≤ max (capsDepth a) (capsDepth b)) :=
  fun _ h => CapMerge.capsDepth_le (produces_run_iff (P := fun v => CapMerge a b v) |>.mp h)

theorem extHasAttrChain_depth (fuel iS sz : Nat) (env ty x a as c b) :
    succObs.spec ((worker% gen ExtHasAttrChain [7]) fuel iS sz env ty x a as c b)
      (fun v => capsDepth v ≤ exprDepth x + as.length) :=
  succ_mono ((worker% gen ExtHasAttrChain [7] sound) fuel iS sz env ty x a as c b)
    fun _ h => ExtHasAttrChain.capsDepth_le h

theorem extHasAttrChainBool_depth (fuel iS sz : Nat) (env ty x a as c) :
    succObs.spec ((worker% gen ExtHasAttrChain [6, 7]) fuel iS sz env ty x a as c)
      (fun v => capsDepth v.2 ≤ exprDepth x + as.length) :=
  succ_mono ((worker% gen ExtHasAttrChain [6, 7] sound) fuel iS sz env ty x a as c)
    fun _ h => ExtHasAttrChain.capsDepth_le h

theorem hasAttrInRecord_depth (fuel iS sz : Nat) (rty x c k ty) :
    succObs.spec ((worker% gen HasAttrInRecord [2, 6]) fuel iS sz rty x c k ty)
      (fun v => capsDepth v.2 ≤ exprDepth x) :=
  succ_mono ((worker% gen HasAttrInRecord [2, 6] sound) fuel iS sz rty x c k ty)
    fun _ h => HasAttrInRecord.capsDepth_le h

theorem hasAttrInRecordTy_depth (fuel iS sz : Nat) (rty x c k) :
    succObs.spec ((worker% gen HasAttrInRecord [2, 5, 6]) fuel iS sz rty x c k)
      (fun v => capsDepth v.2.2 ≤ exprDepth x) :=
  succ_mono ((worker% gen HasAttrInRecord [2, 5, 6] sound) fuel iS sz rty x c k)
    fun _ h => HasAttrInRecord.capsDepth_le h

/-- An `Idents` list drawn at size `sz` has at most `sz` names. -/
theorem idents_length : ∀ (fuel iS sz : Nat),
    succObs.spec ((worker% gen Idents [0]) fuel iS sz) (fun v => v.length ≤ sz)
  | 0, iS, sz => by unfold_worker gen Idents [0]; walk
  | f + 1, iS, sz => by
    rw [(worker% gen Idents [0] eq_body)]
    delta_worker gen Idents [0] body
    cases sz <;> walk [idents_length f iS] <;> simp only [List.length_nil, List.length_cons] at * <;> omega

theorem idents_gen_length (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := Idents) (G := SGen) s l) (fun v => v.length ≤ s) := by
  unfold_gen_instances []
  exact idents_length _ _ _

/-- The path of an extended `has` drawn as `ExtHasParsed` is at most the leaf size. -/
theorem extHasParsed_length (fuel iS sz : Nat) :
    succObs.spec ((worker% gen ExtHasParsed [0, 1]) fuel iS sz) (fun v => v.2.length ≤ iS) := by
  cases fuel with
  | zero => unfold_worker gen ExtHasParsed [0, 1]; walk
  | succ f =>
    rw [(worker% gen ExtHasParsed [0, 1] eq_body)]
    delta_worker gen ExtHasParsed [0, 1] body
    cases sz <;> walk [idents_gen_length] <;> simp only [List.length_nil, List.length_cons] at * <;> omega

/-- The attributes of an extended `has` are at most the leaf size. -/
theorem extHasIf_depth (fuel iS sz : Nat) (b : SyntaxCheck) :
    succObs.spec ((worker% gen ExtHasIf [1, 2]) fuel iS sz b)
      (fun v => v.2.length ≤ iS) := by
  cases fuel with
  | zero =>
    unfold_worker gen ExtHasIf [1, 2]
    walk
  | succ f =>
    rw [(worker% gen ExtHasIf [1, 2] eq_body)]
    delta_worker gen ExtHasIf [1, 2] body
    simp only [BacktrackGenFor.gen]
    walk [@arb_list_succ, extHasParsed_length]
    all_goals exact ‹_›

/-- The arithmetic of a budget linear in the size, `sz · k`. -/
theorem linear_budget (k n : Nat) :
    (n + 1) * k = n * k + k ∧ 2 * (n / 2 * k) ≤ n * k ∧ 3 * (n / 3 * k) ≤ n * k ∧
    n / 2 * k ≤ n * k ∧ n / 3 * k ≤ n * k := by
  have m2 : 2 * (n / 2 * k) ≤ n * k := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_div_le n 2)
  have m3 : 3 * (n / 3 * k) ≤ n * k := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_div_le n 3)
  exact ⟨by rw [Nat.add_mul, Nat.one_mul], m2, m3, Nat.mul_le_mul_right _ (Nat.div_le_self n 2),
    Nat.mul_le_mul_right _ (Nat.div_le_self n 3)⟩

/-- A dead operand's depth budget at a size, `sz · (iS + 2)`. -/
def Dd (iS sz : Nat) : Nat := sz * (iS + 2)

theorem Dd_facts (iS n : Nat) :
    Dd iS (n + 1) = Dd iS n + (iS + 2) ∧ 2 * Dd iS (n / 2) ≤ Dd iS n ∧ 3 * Dd iS (n / 3) ≤ Dd iS n ∧
    Dd iS (n / 2) ≤ Dd iS n ∧ Dd iS (n / 3) ≤ Dd iS n :=
  linear_budget (iS + 2) n

theorem Dd_zero (iS : Nat) : Dd iS 0 = 0 := by simp [Dd]

/-- Close a leaf of a dead operand's depth bound at size `n`: unfold the depths, add the budget's
    arithmetic, and `omega`. -/
macro "dead_leaf" i:term:max n:term:max : tactic => `(tactic| (
  simp only [listDepth, recDepth, exprDepth, List.length_cons, List.length_nil, nat_div_eq_div] at *
  have := Dd_facts $i $n
  have := Dd_zero $i
  omega))

/-- A dead operand drawn at size `sz` is at most `Dd iS sz` deep. -/
theorem deadOperand_depth_all : ∀ fuel,
    (∀ iS sz decl syn env, succObs.spec ((worker% gen DeadOperand [3]) fuel iS sz decl syn env)
      (fun x => exprDepth x ≤ Dd iS sz)) ∧
    (∀ iS sz decl syn env, succObs.spec ((worker% gen DeadOperandList [3]) fuel iS sz decl syn env)
      (fun xs => listDepth xs ≤ Dd iS sz)) ∧
    (∀ iS sz decl syn env, succObs.spec ((worker% gen DeadOperandFields [3]) fuel iS sz decl syn env)
      (fun axs => recDepth axs ≤ Dd iS sz))
  | 0 => ⟨fun _ _ _ _ _ => by unfold_worker gen DeadOperand [3]; walk,
          fun _ _ _ _ _ => by unfold_worker gen DeadOperandList [3]; walk,
          fun _ _ _ _ _ => by unfold_worker gen DeadOperandFields [3]; walk⟩
  | f + 1 => by
    obtain ⟨ih₁, ih₂, ih₃⟩ := deadOperand_depth_all f
    refine ⟨fun iS sz decl syn env => ?_, fun iS sz decl syn env => ?_, fun iS sz decl syn env => ?_⟩
    · rw [(worker% gen DeadOperand [3] eq_body)]
      delta_worker gen DeadOperand [3] body
      simp only [BacktrackGenFor.gen]
      cases sz with
      | zero => walk [ih₁, ih₂, ih₃, extHasIf_depth] <;> dead_leaf iS 0
      | succ n => walk [ih₁, ih₂, ih₃, extHasIf_depth] <;> dead_leaf iS n
    · rw [(worker% gen DeadOperandList [3] eq_body)]
      delta_worker gen DeadOperandList [3] body
      cases sz with
      | zero => walk [ih₁, ih₂, ih₃] <;> dead_leaf iS 0
      | succ n => walk [ih₁, ih₂, ih₃] <;> dead_leaf iS n
    · rw [(worker% gen DeadOperandFields [3] eq_body)]
      delta_worker gen DeadOperandFields [3] body
      cases sz with
      | zero => walk [ih₁, ih₂, ih₃] <;> dead_leaf iS 0
      | succ n => walk [ih₁, ih₂, ih₃] <;> dead_leaf iS n

theorem deadOperand_depth (fuel iS sz : Nat) (decl : EntityCheck) (syn : SyntaxCheck) (env : TypeEnv) :
    succObs.spec ((worker% gen DeadOperand [3]) fuel iS sz decl syn env) (fun x => exprDepth x ≤ Dd iS sz) :=
  (deadOperand_depth_all fuel).1 iS sz decl syn env

theorem capIntersect_depth (a b : Capabilities) (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun e => e = capIntersect a b) (G := SGen) s l)
      (fun e => capsDepth e ≤ capsDepth a) :=
  succ_mono (succ_gen_eqRight _ s l) fun _ h => h ▸ capsDepth_capIntersect a b

theorem isActionLitMemSet_depth {acts : ActionSchema} (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun (x₁, x₂) => IsActionLitMemSet x₁ x₂ acts) (G := SGen) s l)
      (fun p => exprDepth p.1 = 0 ∧ exprDepth p.2 ≤ 1) :=
  succ_mono (isActionLitMemSet_gen s l) fun p h => by
    obtain ⟨x₁, x₂⟩ := p
    cases h with
    | mk uid₁ uids xs acts entry _ hxs =>
      refine ⟨rfl, ?_⟩
      simp only [exprDepth]
      have : listDepth xs ≤ 0 := listDepth_le fun x hx => by
        obtain ⟨uid, rfl⟩ := entityUIDLits_iff.mp ⟨_, hxs⟩ x hx; simp [exprDepth]
      omega

theorem InsertSortedField.recDepth_eq {ax axs axs'} (h : InsertSortedField ax axs axs') :
    recDepth axs' = max (exprDepth ax.2) (recDepth axs) := by
  induction h with
  | nil => simp [recDepth]
  | here => simp only [recDepth]
  | there _ _ _ _ _ _ _ ih => simp only [recDepth] at *; omega

theorem SortsTo.recDepth_eq {axs axs'} (h : SortsTo axs axs') : recDepth axs = recDepth axs' := by
  induction h with
  | nil => rfl
  | cons ax _ _ _ _ hi ih =>
    obtain ⟨a, x⟩ := ax
    simp only [recDepth, InsertSortedField.recDepth_eq hi, ih]

theorem sortsTo_depth {axs' : List (Attr × Expr)} (s l : Nat) :
    succObs.spec (BacktrackGenFor.gen (P := fun axs => SortsTo axs axs') (G := SGen) s l)
      (fun axs => recDepth axs = recDepth axs') :=
  succ_mono (sortsTo_gen s l) fun _ h => SortsTo.recDepth_eq h

end Cedar.Validation.Relational.Depth
