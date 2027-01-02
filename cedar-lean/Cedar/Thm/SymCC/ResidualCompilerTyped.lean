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

import Lean
import Cedar.SymCC.ResidualCompiler
import Cedar.Thm.SymCC.Compiler.WellTyped
import Cedar.Thm.SymCC.Symbolizer
import Cedar.Thm.TPE.Conversion

namespace Cedar.Thm

open Cedar.Data Cedar.Spec Cedar.Validation Cedar.TPE Cedar.SymCC
open Cedar.SymCC.Factory

private theorem map_attached {α β : Type} (xs : List α) (f : α → β) :
    xs.attach.map (fun x => f x.val) = xs.map f := by
  calc
    _ = (xs.attach.map Subtype.val).map f := by
      rw [List.map_map]
      rfl
    _ = _ := by simp

private theorem map₁_plain {α β : Type} (xs : List α) (f : α → β) :
    xs.map₁ (fun x => f x.val) = xs.map f := by
  exact map_attached xs f

private theorem mapM_attached {α β : Type} {m : Type → Type}
    [Monad m] [LawfulMonad m] (xs : List α) (f : α → m β) :
    xs.attach.mapM (fun x => f x.val) = xs.mapM f := by
  calc
    _ = (xs.attach.map Subtype.val).mapM f := by
      rw [List.mapM_map]
      rfl
    _ = _ := by simp

private theorem mapM_converted {α β γ : Type} {m : Type → Type}
    [Monad m] [LawfulMonad m] (xs : List α) (f : α → β)
    (g : α → m γ) (k : β → m γ) (h : ∀ x ∈ xs, g x = k (f x)) :
    xs.attach.mapM (fun x => g x.val) =
      (xs.map f).attach.mapM (fun x => k x.val) := by
  rw [mapM_attached (xs.map f) k, List.mapM_map]
  refine Eq.trans ?_ (mapM_attached xs (k ∘ f))
  exact congrArg (fun u => xs.attach.mapM u) (funext fun x => h x.val x.property)

private theorem unattach_pmap_mk {α : Type} {p : α → Prop}
    (xs : List α) (h : ∀ x ∈ xs, p x) :
    (xs.pmap (@Subtype.mk α p) h).unattach = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    exact congrArg (List.cons x) (ih (fun a ha => h a (by simp [ha])))

private theorem map₂_plain {α β γ : Type} [SizeOf α] [SizeOf β]
    (xs : List (α × β)) (f : α × β → γ) :
    xs.map₂ (fun x => f x.val) = xs.map f := by
  unfold List.map₂ List.attach₂
  simp [unattach_pmap_mk]

private theorem mapM₂_plain {α β γ : Type} [SizeOf α] [SizeOf β]
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (xs : List (α × β)) (f : α × β → m γ) :
    xs.mapM₂ (fun x => f x.val) = xs.mapM f := by
  unfold List.mapM₂ List.attach₂
  simp [unattach_pmap_mk]

private theorem mapM₂_converted {α β γ δ : Type}
    [SizeOf α] [SizeOf β] [SizeOf γ]
    {m : Type → Type} [Monad m] [LawfulMonad m]
    (xs : List (α × β)) (f : α × β → α × γ)
    (g : α × β → m δ) (k : α × γ → m δ)
    (h : ∀ x ∈ xs, g x = k (f x)) :
    xs.mapM₂ (fun x => g x.val) =
      (xs.map₂ (fun x => f x.val)).mapM₂ (fun x => k x.val) := by
  rw [mapM₂_plain xs g, mapM₂_plain _ k, map₂_plain xs f]
  have hm := mapM_converted xs f g k h
  rw [mapM_attached xs g, mapM_attached (xs.map f) k] at hm
  exact hm

theorem compileTyped_eq_compile_of_well_typed
    {tx : TypedExpr} {Γ : TypeEnv} {εnv : SymEnv}
    (hwt : TypedExpr.WellTyped Γ tx) :
    compileTyped tx εnv = compile tx.toExpr εnv := by
  induction hwt <;> simp only [compileTyped, TypedExpr.toExpr, compile, *]
  case set xs ty _ _ hn ih =>
    rw [map₁_plain xs TypedExpr.toExpr]
    have hm := mapM_converted xs TypedExpr.toExpr
      (fun x => compileTyped x εnv) (fun x => compile x εnv) ih
    refine Eq.trans ?_ (congrArg (fun m => m >>= compileSet) hm)
    change
      (xs.attach.mapM (fun x => compileTyped x.val εnv) >>=
        fun ts => compileSetWithType ts (TermType.ofType ty)) =
      (xs.attach.mapM (fun x => compileTyped x.val εnv) >>= compileSet)
    rw [mapM_attached xs (fun x => compileTyped x εnv)]
    cases xs with
    | nil => simp at hn
    | cons x xs =>
      rw [List.mapM_cons]
      cases compileTyped x εnv <;>
        cases xs.mapM (fun y => compileTyped y εnv) <;> rfl
  case record _ xs _ _ ih =>
    have hm := mapM₂_converted xs (fun p => (p.1, p.2.toExpr))
      (fun p => compileTyped p.2 εnv >>= fun t => Except.ok (p.1, t))
      (fun p => compile p.2 εnv >>= fun t => Except.ok (p.1, t))
      (fun ⟨a, x⟩ hx => by simp only [ih a x hx])
    exact congrArg (fun m => m >>= fun ats => Except.ok (compileRecord ats)) hm
  case call xfn xs _ _ _ ih =>
    rw [map₁_plain xs TypedExpr.toExpr]
    have hm := mapM_converted xs TypedExpr.toExpr
      (fun x => compileTyped x εnv) (fun x => compile x εnv) ih
    exact congrArg (fun m => m >>= compileCall xfn) hm

theorem compileTyped_well_typed {tx : TypedExpr} {Γ : TypeEnv} {εnv : SymEnv}
    (h : CompileWellTypedCondition tx Γ εnv) :
    ∃ t : Term, compileTyped tx εnv = .ok t ∧ t.WellFormed εnv.entities ∧
      t.typeOf = .option (TermType.ofType tx.typeOf) := by
  rw [compileTyped_eq_compile_of_well_typed h.2.1]
  obtain ⟨t, he, ht⟩ := compile_well_typed_on_wf_expr h
  exact ⟨t, he, (compile_wf h.2.2 he).1, ht⟩

theorem compileTyped_empty_set_well_typed {elemTy : CedarType} {εnv : SymEnv}
    (hwf : (TermType.ofType elemTy).WellFormed εnv.entities) :
    ∃ t : Term, compileTyped (.set [] (.set elemTy)) εnv = .ok t ∧
      t.WellFormed εnv.entities ∧
      t.typeOf = .option (TermType.ofType (.set elemTy)) := by
  refine ⟨⊙setOf [] (TermType.ofType elemTy), ?_, ?_, ?_⟩
  · rw [compileTyped]
    rfl
  · constructor
    constructor
    · intro t ht
      cases ht
    · intro t ht
      cases ht
    · exact hwf
    · change (Set.empty : Set Term).WellFormed
      exact Set.empty_wf
  · change (Term.some (.set Set.empty (TermType.ofType elemTy))).typeOf = _
    simp only [Term.typeOf, TermType.ofType]

private theorem mapM_restore {α β : Type} (xs : List α) (f : α → Option β)
    (g : β → α) {ys : List β}
    (h : xs.attach.mapM (fun x => f x.val) = some ys)
    (ih : ∀ x ∈ xs, ∀ y, f x = some y → g y = x) :
    ys.map g = xs := by
  rw [mapM_attached xs f] at h
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    rfl
  | cons x xs i =>
    cases hx : f x <;> cases ht : xs.mapM f <;>
      simp [List.mapM_cons, hx, ht] at h
    subst ys
    rw [List.map_cons, ih x (by simp) _ hx, i ht (fun a ha => ih a (by simp [ha]))]

private theorem option_bind_some {α β : Type} {x : Option α}
    {f : α → Option β} {y : β} (h : (x >>= f) = some y) :
    ∃ a, x = some a ∧ f a = some y := by
  cases x with
  | none => contradiction
  | some a => exact ⟨a, rfl, h⟩

set_option maxHeartbeats 2000000 in
private theorem residual_toTypedExpr?_inverse {r : Residual} {tx : TypedExpr}
    (h : r.toTypedExpr? = some tx) : TypedExpr.toResidual tx = r := by
  induction r using (measure (fun x : Residual => sizeOf x)).wf.induction generalizing tx
  rename_i r ih
  cases r
  case val v ty =>
    cases v <;> simp [Residual.toTypedExpr?] at h
    subst tx
    rw [TypedExpr.toResidual]
  case error => simp [Residual.toTypedExpr?] at h
  case var =>
    simp only [Residual.toTypedExpr?, Option.some.injEq] at h
    subst tx
    rw [TypedExpr.toResidual]
  all_goals
    rw [Residual.toTypedExpr?] at h
    repeat obtain ⟨_, _, h⟩ := option_bind_some h
    have he := Option.some.inj h
    subst tx
    rw [TypedExpr.toResidual]
    try rw [map₁_plain _ TypedExpr.toResidual]
    try erw [map₂_plain _ (fun p : Attr × TypedExpr => (p.1, p.2.toResidual))]
    congr 1
  all_goals
    first
    | apply ih <;> first | assumption | (simp_wf; omega)
    | refine mapM_restore _ Residual.toTypedExpr? TypedExpr.toResidual
        (by assumption) ?_
      intro x hx y hy
      refine ih x ?_ hy
      have hs := List.sizeOf_lt_of_mem hx
      simp_wf
      omega
    | refine mapM_restore _ (fun p : Attr × Residual =>
        do pure (p.1, ← p.2.toTypedExpr?))
        (fun p : Attr × TypedExpr => (p.1, p.2.toResidual)) (by assumption) ?_
      intro ⟨a, x⟩ hx y hy
      cases he : x.toTypedExpr? <;> simp [he] at hy
      subst y
      congr 1
      refine ih x ?_ he
      have hs := List.sizeOf_lt_of_mem hx
      simp at hs
      simp_wf
      omega

theorem residual_toTypedExpr?_typeOf {r : Residual} {tx : TypedExpr} :
    r.toTypedExpr? = some tx → tx.typeOf = r.typeOf := by
  intro h
  rw [← residual_toTypedExpr?_inverse h]
  exact conversion_preserves_typeof tx

theorem residual_toTypedExpr?_evaluate {r : Residual} {tx : TypedExpr}
    (req : Request) (es : Entities) :
    r.toTypedExpr? = some tx → r.evaluate req es = Spec.evaluate tx.toExpr req es := by
  intro h
  rw [← residual_toTypedExpr?_inverse h]
  exact (conversion_preserves_evaluation tx req es).symm

private theorem toResidual_eq_val {x : TypedExpr} {v : Value} {ty : CedarType}
    (h : x.toResidual = .val v ty) :
    ∃ p : Prim, x = .lit p ty := by
  cases x <;> rw [TypedExpr.toResidual] at h <;> cases h
  exact ⟨_, rfl⟩

private theorem toResidual_eq_val_prim_iff {x : TypedExpr} {p : Prim} {ty : CedarType} :
    x.toResidual = .val (.prim p) ty ↔ x = .lit p ty := by
  constructor
  · intro h
    cases x <;> rw [TypedExpr.toResidual] at h <;> cases h
    rfl
  · rintro rfl
    rw [TypedExpr.toResidual]

private theorem map_eq_singleton {α β : Type} {xs : List α} {f : α → β} {y : β}
    (h : xs.map f = [y]) :
    ∃ x, xs = [x] ∧ f x = y := by
  cases xs with
  | nil => cases h
  | cons x xs =>
    rw [List.map_cons] at h
    obtain ⟨hx, hxs⟩ := List.cons.inj h
    have he : xs = [] := by simpa using hxs
    subst xs
    exact ⟨x, rfl, hx⟩

private theorem binary_well_typed_of_toResidual
    {Γ : TypeEnv} {op : BinaryOp} {a b : TypedExpr} {ty : CedarType}
    (h : BinaryResidualWellTyped Γ op a.toResidual b.toResidual ty) :
    BinaryOp.WellTyped Γ op a b ty := by
  generalize ha : a.toResidual = ra at h
  generalize hb : b.toResidual = rb at h
  cases h
  case eq_val =>
    obtain ⟨_, rfl⟩ := toResidual_eq_val ha
    obtain ⟨_, rfl⟩ := toResidual_eq_val hb
    exact .eq_lit
  all_goals
    subst_vars
    simp only [← conversion_preserves_typeof] at *
  case eq_entity => apply BinaryOp.WellTyped.eq_entity <;> assumption
  case eq => exact .eq (by assumption)
  case memₑ => apply BinaryOp.WellTyped.memₑ <;> assumption
  case memₛ => apply BinaryOp.WellTyped.memₛ <;> assumption
  case less_int => apply BinaryOp.WellTyped.less_int <;> assumption
  case less_datetime => apply BinaryOp.WellTyped.less_datetime <;> assumption
  case less_duration => apply BinaryOp.WellTyped.less_duration <;> assumption
  case lessEq_int => apply BinaryOp.WellTyped.lessEq_int <;> assumption
  case lessEq_datetime => apply BinaryOp.WellTyped.lessEq_datetime <;> assumption
  case lessEq_duration => apply BinaryOp.WellTyped.lessEq_duration <;> assumption
  case add => apply BinaryOp.WellTyped.add <;> assumption
  case sub => apply BinaryOp.WellTyped.sub <;> assumption
  case mul => apply BinaryOp.WellTyped.mul <;> assumption
  case contains => exact .contains (by assumption)
  case containsAll => apply BinaryOp.WellTyped.containsAll <;> assumption
  case containsAny => apply BinaryOp.WellTyped.containsAny <;> assumption
  case hasTag => apply BinaryOp.WellTyped.hasTag <;> assumption
  case getTag => apply BinaryOp.WellTyped.getTag <;> assumption

set_option maxHeartbeats 1000000 in
private theorem ext_well_typed_of_toResidual
    {f : ExtFun} {xs : List TypedExpr} {ty : CedarType}
    (hf : ExtResidualWellTyped f (xs.map TypedExpr.toResidual) ty) :
    ExtFun.WellTyped f xs ty := by
  cases xs with
  | nil =>
    rw [List.map_nil] at hf
    cases hf
  | cons a xs =>
    rw [List.map_cons] at hf
    generalize ha : a.toResidual = ra at hf
    generalize hs : xs.map TypedExpr.toResidual = rs at hf
    cases hf
    case isInRange h₁ h₂ h₃ =>
      rw [← ha] at h₁
      rw [← hs, List.length_map] at h₂
      rw [← hs] at h₃
      refine .isInRange ((conversion_preserves_typeof a).trans h₁) h₂ ?_
      intro x hx
      rw [conversion_preserves_typeof]
      exact h₃ _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    all_goals
      first
      | obtain ⟨b, rfl, hb⟩ := map_eq_singleton hs
      | have hnil : xs = [] := by simpa using hs
        subst xs
      try rw [toResidual_eq_val_prim_iff] at ha
      subst_vars
      try simp only [← conversion_preserves_typeof] at *
      constructor <;> assumption

theorem residual_toTypedExpr?_counterexample_of_refined_bool
    {Γ : TypeEnv} {b : Bool} {bty : BoolType}
    (hb : InstanceOfBoolType b bty) (hne : bty ≠ .anyBool) :
    ∃ (r : Residual) (tx : TypedExpr),
      Residual.WellTyped Γ r ∧ r.toTypedExpr? = some tx ∧
      ¬ TypedExpr.WellTyped Γ tx := by
  refine ⟨.val (.prim (.bool b)) (.bool bty), .lit (.bool b) (.bool bty),
    .val ?_, ?_, ?_⟩
  · constructor
    exact hb
  · simp [Residual.toTypedExpr?]
  · intro h
    cases h
    rename_i hp
    cases hp
    exact hne rfl

inductive BoolLiteralsValid : TypedExpr → Prop where
  | lit {p : Prim} {ty : CedarType}
    (h : ∀ b, p = .bool b → ty = .bool .anyBool) :
    BoolLiteralsValid (.lit p ty)
  | var {v : Var} {ty : CedarType} :
    BoolLiteralsValid (.var v ty)
  | ite {a b c : TypedExpr} {ty : CedarType}
    (ha : BoolLiteralsValid a)
    (hb : BoolLiteralsValid b)
    (hc : BoolLiteralsValid c) :
    BoolLiteralsValid (.ite a b c ty)
  | and {a b : TypedExpr} {ty : CedarType}
    (ha : BoolLiteralsValid a)
    (hb : BoolLiteralsValid b) :
    BoolLiteralsValid (.and a b ty)
  | or {a b : TypedExpr} {ty : CedarType}
    (ha : BoolLiteralsValid a)
    (hb : BoolLiteralsValid b) :
    BoolLiteralsValid (.or a b ty)
  | unaryApp {op : UnaryOp} {x : TypedExpr} {ty : CedarType}
    (hx : BoolLiteralsValid x) :
    BoolLiteralsValid (.unaryApp op x ty)
  | binaryApp {op : BinaryOp} {a b : TypedExpr} {ty : CedarType}
    (ha : BoolLiteralsValid a)
    (hb : BoolLiteralsValid b) :
    BoolLiteralsValid (.binaryApp op a b ty)
  | hasAttr {x : TypedExpr} {a : Attr} {ty : CedarType}
    (hx : BoolLiteralsValid x) :
    BoolLiteralsValid (.hasAttr x a ty)
  | extHasAttr {x : TypedExpr} {a : Attr} {attrs : List Attr} {ty : CedarType}
    (hx : BoolLiteralsValid x) :
    BoolLiteralsValid (.extHasAttr x a attrs ty)
  | getAttr {x : TypedExpr} {a : Attr} {ty : CedarType}
    (hx : BoolLiteralsValid x) :
    BoolLiteralsValid (.getAttr x a ty)
  | set {xs : List TypedExpr} {ty : CedarType}
    (h : ∀ x ∈ xs, BoolLiteralsValid x) :
    BoolLiteralsValid (.set xs ty)
  | record {xs : List (Attr × TypedExpr)} {ty : CedarType}
    (h : ∀ a x, (a, x) ∈ xs → BoolLiteralsValid x) :
    BoolLiteralsValid (.record xs ty)
  | call {f : ExtFun} {xs : List TypedExpr} {ty : CedarType}
    (h : ∀ x ∈ xs, BoolLiteralsValid x) :
    BoolLiteralsValid (.call f xs ty)

theorem well_typed_bool_literals_valid {Γ : TypeEnv} {tx : TypedExpr}
    (h : TypedExpr.WellTyped Γ tx) : BoolLiteralsValid tx := by
  induction h
  case lit hp =>
    apply BoolLiteralsValid.lit
    intro b he
    cases hp <;> cases he
    rfl
  all_goals constructor <;> assumption

set_option maxHeartbeats 4000000 in
private theorem well_typed_of_toResidual {Γ : TypeEnv} {tx : TypedExpr}
    (h : Residual.WellTyped Γ tx.toResidual)
    (hb : BoolLiteralsValid tx) :
    TypedExpr.WellTyped Γ tx := by
  revert h
  induction hb <;> (intro h; rw [TypedExpr.toResidual] at h)
  case set xs ty _ ih =>
    try rw [map₁_plain xs TypedExpr.toResidual] at h
    cases h
    rename_i hw ht hn
    refine .set (fun x hx => ih x hx (hw _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
      (fun x hx => ?_) ?_
    · rw [conversion_preserves_typeof]
      exact ht _ (List.mem_map.mpr ⟨x, hx, rfl⟩)
    · cases xs with
      | nil => simp at hn
      | cons => rfl
  case record xs ty _ ih =>
    try erw [map₂_plain xs (fun p => (p.1, p.2.toResidual))] at h
    cases h
    rename_i hw ht
    refine .record (fun a x hx => ih a x hx (hw a _ ?_)) ?_
    · exact List.mem_map.mpr ⟨(a, x), hx, rfl⟩
    · rw [ht, List.map_map]
      apply congrArg Map.make
      apply congrArg (fun f => xs.map f)
      funext p
      rcases p with ⟨a, x⟩
      simp only [Function.comp_apply, ← conversion_preserves_typeof]
  case call f xs ty _ ih =>
    try rw [map₁_plain xs TypedExpr.toResidual] at h
    cases h
    rename_i hw hf
    exact .call (fun x hx => ih x hx (hw _ (List.mem_map.mpr ⟨x, hx, rfl⟩)))
      (ext_well_typed_of_toResidual hf)
  case lit hbool =>
    cases h
    rename_i hv
    apply TypedExpr.WellTyped.lit
    cases hv
    case instance_of_bool =>
      have ht := hbool _ rfl
      cases ht
      exact .bool _
    case instance_of_entity =>
      rename_i he
      have ht := he.1
      subst_vars
      exact .entityUID _ he.2
    all_goals
      subst_vars
      constructor
  case var =>
    cases h
    constructor
    assumption
  case unaryApp ih =>
    cases h
    rename_i hw hop
    refine .unaryApp (ih hw) ?_
    cases hop <;> simp only [← conversion_preserves_typeof] at * <;>
      constructor <;> assumption
  case binaryApp ih₁ ih₂ =>
    cases h
    rename_i hw₁ hw₂ hop
    exact .binaryApp (ih₁ hw₁) (ih₂ hw₂)
      (binary_well_typed_of_toResidual hop)
  case ite ih₁ ih₂ ih₃ =>
    cases h
    simp only [← conversion_preserves_typeof] at *
    exact .ite (ih₁ (by assumption)) (ih₂ (by assumption))
      (ih₃ (by assumption)) (by assumption) (by assumption)
  case and ih₁ ih₂ =>
    cases h
    simp only [← conversion_preserves_typeof] at *
    exact .and (ih₁ (by assumption)) (ih₂ (by assumption))
      (by assumption) (by assumption)
  case or ih₁ ih₂ =>
    cases h
    simp only [← conversion_preserves_typeof] at *
    exact .or (ih₁ (by assumption)) (ih₂ (by assumption))
      (by assumption) (by assumption)
  case hasAttr ih =>
    cases h with
    | hasAttr_entity hw ht =>
      exact .hasAttr_entity (ih hw) ((conversion_preserves_typeof _).trans ht)
    | hasAttr_record hw ht =>
      exact .hasAttr_record (ih hw) ((conversion_preserves_typeof _).trans ht)
  case extHasAttr ih =>
    cases h with
    | extHasAttr_entity hw ht hc =>
      exact .extHasAttr_entity (ih hw)
        ((conversion_preserves_typeof _).trans ht) hc
    | extHasAttr_record hw ht hc =>
      exact .extHasAttr_record (ih hw)
        ((conversion_preserves_typeof _).trans ht) hc
  case getAttr ih =>
    cases h with
    | getAttr_entity hw ht ha hf =>
      exact .getAttr_entity (ih hw)
        ((conversion_preserves_typeof _).trans ht) ha hf
    | getAttr_record hw ht hf =>
      exact .getAttr_record (ih hw)
        ((conversion_preserves_typeof _).trans ht) hf

theorem residual_toTypedExpr?_well_typed {Γ : TypeEnv} {r : Residual} {tx : TypedExpr}
    (hb : BoolLiteralsValid tx) :
    Residual.WellTyped Γ r → r.toTypedExpr? = some tx → TypedExpr.WellTyped Γ tx := by
  intro h he
  rw [← residual_toTypedExpr?_inverse he] at h
  exact well_typed_of_toResidual h hb

theorem residual_toTypedExpr?_well_typed_iff
    {Γ : TypeEnv} {r : Residual} {tx : TypedExpr}
    (h : Residual.WellTyped Γ r) (he : r.toTypedExpr? = some tx) :
    TypedExpr.WellTyped Γ tx ↔ BoolLiteralsValid tx := by
  constructor
  · exact well_typed_bool_literals_valid
  · intro hb
    exact residual_toTypedExpr?_well_typed hb h he

theorem compileValue_well_typed {Γ : TypeEnv} {env : Env} {v : Value} {ty : CedarType}
    (hinst : InstanceOfWellFormedEnvironment env.request env.entities Γ)
    (hwf_ty : ty.WellFormed Γ) (hwf_v : v.WellFormed env.entities)
    (hwt_v : InstanceOfType Γ v ty) :
    ∃ t : Term, compileValue v ty = .ok (⊙ t) ∧
      (⊙ t).WellFormed (SymEnv.ofEnv Γ).entities ∧
      (⊙ t).typeOf = .option (TermType.ofType ty) ∧ t.value? = .some v := by
  obtain ⟨t, hs, hv⟩ := value?_symbolize?_id hinst.1 hwf_ty hwf_v hwt_v
  refine ⟨t, by simp [compileValue, hs], ?_, ?_, hv⟩
  · constructor
    exact value_symbolize?_wf (env := env) hinst hwf_ty hwf_v hwt_v hs
  · change (Term.some t).typeOf = _
    rw [Term.typeOf, value_symbolize?_well_typed hwf_ty hwt_v hs]

end Cedar.Thm
