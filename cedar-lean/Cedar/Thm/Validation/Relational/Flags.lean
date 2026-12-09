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
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Value
import all Cedar.Validation.Typechecker
import all Cedar.Validation.TypedExpr
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # The strictness flags of `HasType`

`HasType` is monotone in both flags (`HasType.mono`); strict typing (`⊢ˢ`) guarantees the syntactic
conditions (`HasType.strict_syntax`), and conversely (`HasType.strengthen`). -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec Cedar.Data Cedar.Validation

/-! ## The flag-indexed helpers -/

theorem IsTargetOf.mono {b b' : EntityCheck} {env : TypeEnv} {T : EntityType}
    (hb : b' = .declared → b = .declared) (h : IsTargetOf b env T) : IsTargetOf b' env T := by
  cases h with
  | strict _ _ _ hv => exact .strict _ _ _ hv
  | lax =>
    cases b' with
    | unchecked => exact .lax _ _
    | declared => nomatch hb rfl

theorem DeclIf.mono {b b' : EntityCheck} {ets : EntitySchema} {acts : ActionSchema} {x : Expr}
    (hb : b' = .declared → b = .declared) (h : DeclIf b ets acts x) : DeclIf b' ets acts x := by
  cases h with
  | yes _ _ _ _ hd => exact .yes _ _ _ _ hd
  | no =>
    cases b' with
    | unchecked => exact .no _ _ _
    | declared => nomatch hb rfl

theorem ExtHasIf.mono {b b' : SyntaxCheck} {a : Attr} {as : List Attr}
    (hb : b' = .parsed → b = .parsed) (h : ExtHasIf b a as) : ExtHasIf b' a as := by
  cases h with
  | yes _ _ _ hp => exact .yes _ _ _ hp
  | no =>
    cases b' with
    | any => exact .no _ _
    | parsed => nomatch hb rfl

theorem DistinctKeysIf.mono {b b' : SyntaxCheck} {axs : List (Attr × Expr)}
    (hb : b' = .parsed → b = .parsed) (h : DistinctKeysIf b axs) : DistinctKeysIf b' axs := by
  cases h with
  | yes => exact .yes _ _ ‹_›
  | no =>
    cases b' with
    | any => exact .no _
    | parsed => nomatch hb rfl

theorem CallArgsIf.mono {b b' : SyntaxCheck} {f : ExtFun} {xs : List Expr}
    (hb : b' = .parsed → b = .parsed) (h : CallArgsIf b f xs) : CallArgsIf b' f xs := by
  cases h with
  | yes => exact .yes _ _ _ ‹_›
  | no =>
    cases b' with
    | any => exact .no _ _
    | parsed => nomatch hb rfl

theorem CallArgsIf.parsed {f : ExtFun} {xs : List Expr} (h : CallArgsIf .parsed f xs) :
    CallArgsParsed f xs := by
  cases h; assumption

theorem DistinctKeysIf.distinctKeys {axs : List (Attr × Expr)} (h : DistinctKeysIf .parsed axs) :
    DistinctKeys axs := by
  cases h; assumption

theorem DeadOperand.mono {decl decl' : EntityCheck} {syn syn' : SyntaxCheck} {env : TypeEnv}
    {x : Expr} (hd : decl' = .declared → decl = .declared) (hs : syn' = .parsed → syn = .parsed)
    (h : DeadOperand decl syn env x) : DeadOperand decl' syn' env x := by
  induction h using DeadOperand.rec
    (motive_2 := fun xs _ => DeadOperandList decl' syn' env xs)
    (motive_3 := fun axs _ => DeadOperandFields decl' syn' env axs) with
  | lit _ hl => exact .lit _ _ (hl.mono hd)
  | is _ _ ht _ ih => exact .is _ _ _ (ht.mono hd) ih
  | extHasAttr _ _ _ he _ ih => exact .extHasAttr _ _ _ _ (he.mono hs) ih
  | record _ hk _ ih => exact .record _ _ (hk.mono hs) ih
  | call _ _ hc _ ih => exact .call _ _ _ (hc.mono hs) ih
  | _ => intros; constructor <;> assumption

theorem IsTargetOf.validEntityType {env : TypeEnv} {T : EntityType}
    (h : IsTargetOf .declared env T) : ValidEntityType T env.ets env.acts := by
  cases h with
  | strict _ _ _ hv => exact hv

theorem DeclIf.entitiesDeclared {ets : EntitySchema} {acts : ActionSchema} {x : Expr}
    (h : DeclIf .declared ets acts x) : EntitiesDeclared ets acts x := by
  cases h with
  | yes _ _ _ _ hd => exact hd

theorem ExtHasIf.parsed {a : Attr} {as : List Attr} (h : ExtHasIf .parsed a as) :
    ExtHasParsed a as := by
  cases h with
  | yes _ _ _ hp => exact hp

/-! ## Monotonicity -/

open Lean Elab Tactic in
/-- Applies the rule an induction case is named after: in the case of rule `r`, the goal
    `I …` (for one of the inductives `I` of the typing relation) is refined by `apply I.r`,
    leaving the premises of the rule. -/
local elab "apply_case_rule" : tactic => do
  let g ← getMainGoal
  let some I := (← instantiateMVars (← g.getType)).getAppFn.constName?
    | throwError "apply_case_rule: the goal is not an application of an inductive"
  let rule := mkIdent (I ++ (← g.getTag).getRoot)
  evalTactic (← `(tactic| apply $rule))

/-- **Monotonicity of `HasType` in its flags.** A derivation remains one when either flag is
    relaxed, to `.unchecked` or `.any`. -/
theorem HasType.mono {decl decl' : EntityCheck} {syn syn' : SyntaxCheck}
    (hd : decl' = .declared → decl = .declared) (hs : syn' = .parsed → syn = .parsed)
    {x : Expr} {c : Capabilities} {env : TypeEnv} {ty : CedarType} {cout : Capabilities}
    (h : HasType decl syn x c env ty cout) : HasType decl' syn' x c env ty cout := by
  induction h using HasType.rec
    (motive_2 := fun xs c env tys _ => HasTypeList decl' syn' xs c env tys)
    (motive_3 := fun lb axs c env atys _ => HasTypeRecord decl' syn' lb axs c env atys)
    (motive_4 := fun f args c env t _ => HasTypeExtCall decl' syn' f args c env t)
    (motive_5 := fun b axs c env rty _ => ∀ b', (b' = .parsed → b = .parsed) →
      RecordTypeOf decl' syn' b' axs c env rty)
    (motive_6 := fun axs c env atys _ => HasTypeFields decl' syn' axs c env atys)
    with
  | iteAnyBool _ _ _ _ _ _ _ _ _ _ _ _ _ _ hm₁ _ _ hl hm₂ ih₁ ih₂ ih₃ =>
    exact .iteAnyBool _ _ _ _ _ _ _ _ _ _ _ _ _ ih₁ hm₁ ih₂ ih₃ hl hm₂
  | lax _ _ _ _ _ ih b' hb =>
    cases b' with
    | any => exact .lax _ _ _ _ ih
    | parsed => nomatch hb rfl
  -- Every other rule: the same rule, with each premise replaced by its induction hypothesis, or
  -- relaxed by `mono` if it mentions a flag.
  | _ =>
    intros
    apply_case_rule
    solve_by_elim* [IsTargetOf.mono hd, DeadOperand.mono hd hs, ExtHasIf.mono hs]

/-- A derivation with any flags is one of `⊢ˡ`, i.e. of `typeOf`. -/
theorem HasType.weaken {decl : EntityCheck} {syn : SyntaxCheck} {x : Expr} {c : Capabilities}
    {env : TypeEnv} {ty : CedarType} {cout : Capabilities} (h : HasType decl syn x c env ty cout) :
    HasType .unchecked .any x c env ty cout :=
  HasType.mono (decl' := .unchecked) (syn' := .any) (fun h => nomatch h) (fun h => nomatch h) h

/-! ## The syntactic conditions -/

theorem DeadOperand.entitiesDeclared {syn : SyntaxCheck} {env : TypeEnv} {x : Expr}
    (h : DeadOperand .declared syn env x) : EntitiesDeclared env.ets env.acts x := by
  induction h using DeadOperand.rec
    (motive_2 := fun xs _ => EntitiesDeclaredList env.ets env.acts xs)
    (motive_3 := fun axs _ => EntitiesDeclaredRecord env.ets env.acts axs) with
  | lit _ hl => exact hl.entitiesDeclared
  | is _ _ ht _ ih => exact .is _ _ _ _ ht.validEntityType ih
  | _ => intros; constructor <;> assumption

theorem DeadOperand.parserImage {decl : EntityCheck} {env : TypeEnv} {x : Expr}
    (h : DeadOperand decl .parsed env x) : ParserImage x := by
  induction h using DeadOperand.rec
    (motive_2 := fun xs _ => ParserImageList xs)
    (motive_3 := fun axs _ => ParserImageFields axs) with
  | extHasAttr _ _ _ he _ ih => exact .extHasAttr _ _ _ he.parsed ih
  | record _ hk _ ih => exact .record _ hk.distinctKeys ih
  | call _ _ hc _ ih => exact .call _ _ hc.parsed ih
  | _ => intros; constructor <;> assumption

/-- The condition on a subexpression, from the same condition on the expression. -/
local macro "sub% " h:term:max : term => `(fun hh => by cases $h hh; assumption)

set_option hygiene false in
/-- The recursive call on a subexpression (or list of them), passing down the conditions `hd`
    and `hp` on the expression. -/
local macro "rec% " x:term:max : term => `(.of $x (sub% hd) (sub% hp))

mutual
/-- A skipped operand is any expression meeting the conditions its flags select. -/
theorem DeadOperand.of {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} :
    ∀ (x : Expr), (decl = .declared → EntitiesDeclared env.ets env.acts x) →
      (syn = .parsed → ParserImage x) → DeadOperand decl syn env x
  | .lit p, hd, _ => .lit _ _ (by cases decl with
      | declared => exact .yes _ _ _ _ (hd rfl)
      | unchecked => exact .no _ _ _)
  | .var v, _, _ => .var _ _
  | .ite a b c, hd, hp => .ite _ _ _ _ (rec% a) (rec% b) (rec% c)
  | .and a b, hd, hp => .and _ _ _ (rec% a) (rec% b)
  | .or a b, hd, hp => .or _ _ _ (rec% a) (rec% b)
  | .unaryApp (.is ety) a, hd, hp => .is _ _ _
      (by cases decl with
        | declared => cases hd rfl; exact .strict _ _ _ ‹_›
        | unchecked => exact .lax _ _)
      (rec% a)
  | .unaryApp .not a, hd, hp => .not _ _ (rec% a)
  | .unaryApp .neg a, hd, hp => .neg _ _ (rec% a)
  | .unaryApp .isEmpty a, hd, hp => .isEmpty _ _ (rec% a)
  | .unaryApp (.like _) a, hd, hp => .like _ _ _ (rec% a)
  | .binaryApp _ a b, hd, hp => .binaryApp _ _ _ _ (rec% a) (rec% b)
  | .getAttr a _, hd, hp => .getAttr _ _ _ (rec% a)
  | .hasAttr a _, hd, hp => .hasAttr _ _ _ (rec% a)
  | .extHasAttr a _ _, hd, hp => .extHasAttr _ _ _ _
      (by cases syn with
        | parsed => cases hp rfl; exact .yes _ _ _ ‹_›
        | any => exact .no _ _)
      (rec% a)
  | .set xs, hd, hp => .set _ _ (rec% xs)
  | .record axs, hd, hp => .record _ _
      (by cases syn with
        | parsed => cases hp rfl; exact .yes _ _ ‹_›
        | any => exact .no _)
      (rec% axs)
  | .call _ xs, hd, hp => .call _ _ _
      (by cases syn with
        | parsed => cases hp rfl; exact .yes _ _ _ ‹_›
        | any => exact .no _ _)
      (rec% xs)

theorem DeadOperandList.of {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} :
    ∀ (xs : List Expr), (decl = .declared → EntitiesDeclaredList env.ets env.acts xs) →
      (syn = .parsed → ParserImageList xs) → DeadOperandList decl syn env xs
  | [], _, _ => .nil _
  | x :: xs, hd, hp => .cons _ _ _ (rec% x) (rec% xs)

theorem DeadOperandFields.of {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} :
    ∀ (axs : List (Attr × Expr)), (decl = .declared → EntitiesDeclaredRecord env.ets env.acts axs) →
      (syn = .parsed → ParserImageFields axs) → DeadOperandFields decl syn env axs
  | [], _, _ => .nil _
  | (_, x) :: axs, hd, hp => .cons _ _ _ _ (rec% x) (rec% axs)
end

/-- **`DeadOperand` means what it did.** A skipped operand is exactly an expression with declared
    entities when `decl = .declared` and in the parser's image when `syn = .parsed`. -/
theorem deadOperand_iff {decl : EntityCheck} {syn : SyntaxCheck} {env : TypeEnv} {x : Expr} :
    DeadOperand decl syn env x ↔
      (decl = .declared → EntitiesDeclared env.ets env.acts x) ∧ (syn = .parsed → ParserImage x) :=
  ⟨fun h => ⟨fun hd => by subst hd; exact h.entitiesDeclared,
             fun hs => by subst hs; exact h.parserImage⟩,
   fun ⟨hd, hp⟩ => DeadOperand.of x hd hp⟩

/-- With `.unchecked` and `.any`, any expression is an acceptable skipped operand. -/
theorem DeadOperand.lax (env : TypeEnv) (x : Expr) : DeadOperand .unchecked .any env x :=
  DeadOperand.of x (fun h => nomatch h) (fun h => nomatch h)

theorem mapNotContainsKey_mk_iff {α β : Type} [DecidableEq α] {k : α} :
    ∀ {l : List (α × β)}, MapNotContainsKey k (Map.mk l) ↔ k ∉ l.map Prod.fst
  | [] => ⟨fun _ h => (nomatch h), fun _ => .empty k⟩
  | (k', v') :: l => by
    rw [List.map_cons, List.mem_cons, not_or, ← mapNotContainsKey_mk_iff]
    constructor
    · intro h; cases h; exact ⟨‹_›, ‹_›⟩
    · rintro ⟨hne, hr⟩; exact .skip _ _ _ _ hne hr

theorem distinctKeys_iff : ∀ {axs : List (Attr × Expr)}, DistinctKeys axs ↔ (axs.map Prod.fst).Nodup
  | [] => ⟨fun _ => .nil, fun _ => .nil⟩
  | (a, x) :: axs => by
    rw [List.map_cons, List.nodup_cons, ← mapNotContainsKey_mk_iff (β := Expr), ← distinctKeys_iff]
    constructor
    · intro h; cases h; exact ⟨‹_›, ‹_›⟩
    · rintro ⟨hn, hd⟩; exact .cons _ _ _ hn hd

theorem idents_iff : ∀ {as : List Attr}, Idents as ↔ as.all isCedarIdent = true
  | [] => ⟨fun _ => rfl, fun _ => .nil⟩
  | a :: as => by
    rw [List.all_cons, Bool.and_eq_true, ← idents_iff]
    constructor
    · intro h; cases h; exact ⟨‹_›, ‹_›⟩
    · rintro ⟨ha, hs⟩; exact .cons _ _ ha hs

theorem extHasParsed_iff {a : Attr} {as : List Attr} :
    ExtHasParsed a as ↔ extHasAttrsParsed a as = true := by
  cases as with
  | nil => exact ⟨fun _ => rfl, fun _ => .single a⟩
  | cons a' as =>
    simp only [extHasAttrsParsed, List.isEmpty_cons, Bool.false_or, ← idents_iff]
    constructor
    · intro h; cases h; assumption
    · exact .path _ _ _

/-- Inserting a field only adds it. -/
theorem InsertSortedField.perm {ax : Attr × Expr} {axs axs' : List (Attr × Expr)}
    (h : InsertSortedField ax axs axs') : axs'.Perm (ax :: axs) := by
  induction h with
  | nil | here => exact .refl _
  | there a x a' x' _ _ _ _ ih => exact (ih.cons _).trans (.swap _ _ _)

/-- Sorting only rearranges the fields. -/
theorem SortsTo.perm {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') : axs'.Perm axs := by
  induction h with
  | nil => exact .refl _
  | cons ax _ _ _ _ hins ih => exact hins.perm.trans (ih.cons ax)

theorem nodup_keys_of_sortedBy {l : List (Attr × Expr)} (h : List.SortedBy Prod.fst l) :
    (l.map Prod.fst).Nodup :=
  sortedBy_map_nodup h

/-- A record literal that sorts (`SortsTo`) has distinct keys. -/
theorem SortsTo.nodup_keys {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') :
    (axs.map Prod.fst).Nodup := by
  have hsorted := sortsTo_canonicalize h ▸ List.canonicalize_sortedBy Prod.fst axs
  exact ((h.perm.map Prod.fst).nodup_iff).mp (nodup_keys_of_sortedBy hsorted)

theorem entitiesDeclaredRecord_iff {ets : EntitySchema} {acts : ActionSchema} :
    ∀ {axs : List (Attr × Expr)},
      EntitiesDeclaredRecord ets acts axs ↔ ∀ ax ∈ axs, EntitiesDeclared ets acts ax.2
  | [] => ⟨fun _ _ h => (nomatch h), fun _ => EntitiesDeclaredRecord.nil _ _⟩
  | (a, x) :: axs => by
    rw [List.forall_mem_cons, ← entitiesDeclaredRecord_iff]
    constructor
    · intro h; cases h; constructor <;> assumption
    · rintro ⟨hx, hr⟩; exact .cons _ _ _ _ _ hx hr

/-- **Declared entities.** A derivation with `decl = .declared` types only expressions whose
    entity literals are valid and whose `is` targets are declared (`checkEntities` succeeds):
    typed entity literals are valid by `litEntity`, `is` targets by `IsTargetOf .declared`, and
    skipped operands by `DeadOperand .declared`. -/
theorem HasType.entitiesDeclared {syn : SyntaxCheck} {x : Expr} {c : Capabilities} {env : TypeEnv}
    {ty : CedarType} {cout : Capabilities} (h : HasType .declared syn x c env ty cout) :
    EntitiesDeclared env.ets env.acts x := by
  induction h using HasType.rec
    (motive_2 := fun xs _ env _ _ => EntitiesDeclaredList env.ets env.acts xs)
    (motive_3 := fun _ axs _ env _ _ => EntitiesDeclaredRecord env.ets env.acts axs)
    (motive_4 := fun _ args _ env _ _ => EntitiesDeclaredList env.ets env.acts args)
    (motive_5 := fun _ axs _ env _ _ => EntitiesDeclaredRecord env.ets env.acts axs)
    (motive_6 := fun axs _ env _ _ => EntitiesDeclaredRecord env.ets env.acts axs)
    with
  | unaryAppIsTrue _ _ _ _ ht _ ih => exact .is _ _ _ _ ht.validEntityType ih
  | unaryAppIsFalse _ _ _ _ _ _ ht _ _ ih => exact .is _ _ _ _ ht.validEntityType ih
  | iteTt _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdo ih₁ ih₂ =>
    exact .ite _ _ _ _ _ ih₁ ih₂ hdo.entitiesDeclared
  | iteFf _ _ _ _ _ _ _ _ _ _ hdo ih₁ ih₃ => exact .ite _ _ _ _ _ ih₁ hdo.entitiesDeclared ih₃
  | andShort _ _ _ _ _ _ hdo ih => exact .and _ _ _ _ ih hdo.entitiesDeclared
  | orShort _ _ _ _ _ _ hdo ih => exact .or _ _ _ _ ih hdo.entitiesDeclared
  | sorted _ _ _ _ _ _ hsort _ ih =>
    exact entitiesDeclaredRecord_iff.mpr fun ax hax =>
      entitiesDeclaredRecord_iff.mp ih ax (hsort.perm.mem_iff.mpr hax)
  | _ =>
    intros
    repeat' (first | assumption | constructor)

/-- **The parser's image.** A derivation with `syn = .parsed` types only expressions in the
    image of the parser: typed record literals have distinct keys by `RecordTypeOf.sorted`,
    typed extended `has` paths are identifiers by `ExtHasIf`, and skipped operands are covered
    by `DeadOperand`. -/
theorem HasType.parserImage {decl : EntityCheck} {x : Expr} {c : Capabilities} {env : TypeEnv}
    {ty : CedarType} {cout : Capabilities} (h : HasType decl .parsed x c env ty cout) :
    ParserImage x := by
  induction h using HasType.rec
    (motive_2 := fun xs _ _ _ _ => ParserImageList xs)
    (motive_3 := fun _ axs _ _ _ _ => ParserImageFields axs)
    (motive_4 := fun f args _ _ _ _ => CallArgsParsed f args ∧ ParserImageList args)
    (motive_5 := fun b axs _ _ _ _ => (b = .parsed → DistinctKeys axs) ∧ ParserImageFields axs)
    (motive_6 := fun axs _ _ _ _ => ParserImageFields axs)
    with
  | iteTt _ _ _ _ _ _ _ _ _ _ _ _ _ _ hdo ih₁ ih₂ =>
    exact .ite _ _ _ ih₁ ih₂ hdo.parserImage
  | iteFf _ _ _ _ _ _ _ _ _ _ hdo ih₁ ih₃ => exact .ite _ _ _ ih₁ hdo.parserImage ih₃
  | andShort _ _ _ _ _ _ hdo ih => exact .and _ _ ih hdo.parserImage
  | orShort _ _ _ _ _ _ hdo ih => exact .or _ _ ih hdo.parserImage
  | record _ _ _ _ _ ih => exact .record _ (ih.1 rfl) ih.2
  | callExt _ _ _ _ _ _ ih => exact .call _ _ ih.1 ih.2
  | extHasAttr _ _ _ _ _ _ _ _ _ _ _ hx ih => exact .extHasAttr _ _ _ hx.parsed ih
  | sorted _ _ _ _ _ _ hsort _ ih =>
    refine ⟨fun _ => distinctKeys_iff.mpr hsort.nodup_keys, parserImageFields_iff.mpr fun x hx => ?_⟩
    exact parserImageFields_iff.mp ih x ((hsort.perm.map Prod.snd).mem_iff.mpr hx)
  | lax _ _ _ _ _ ih => exact ⟨fun h => (nomatch h), ih⟩
  | _ =>
    intros
    repeat' (first | assumption | exact .method _ _ _ | constructor)

/-- **Strict derivations meet the syntactic conditions.** An expression typed by
    `⊢ˢ` has declared entities and is in the parser's image, the two conditions
    beyond `typeOf` that a validated, parsed policy meets. -/
theorem HasType.strict_syntax {x : Expr} {c : Capabilities} {env : TypeEnv} {ty : CedarType}
    {cout : Capabilities} (h : HasType .declared .parsed x c env ty cout) :
    EntitiesDeclared env.ets env.acts x ∧ ParserImage x :=
  ⟨h.entitiesDeclared, h.parserImage⟩

/-! ## Strengthening -/

/-- Inserting an attribute by key into the typed attributes of a literal types the literal with
    the attribute inserted, with `List.insertCanonical` on the attribute types. -/
theorem HasTypeFields.insertSortedField {decl : EntityCheck} {syn : SyntaxCheck} {ax : Attr × Expr}
    {axs axs' : List (Attr × Expr)} {c : Capabilities} {env : TypeEnv} {ty : CedarType}
    {oc : Capabilities} (hins : InsertSortedField ax axs axs')
    (hx : HasType decl syn ax.2 c env ty oc) :
    ∀ {atys}, HasTypeFields decl syn axs c env atys →
      HasTypeFields decl syn axs' c env
        (List.insertCanonical Prod.fst (ax.1, .required ty) atys) := by
  induction hins with
  | nil a x =>
    intro atys h
    cases h
    exact .cons _ _ _ _ _ _ _ hx (.nil _ _)
  | here a x a' x' axs hlt =>
    intro atys h
    cases h with
    | cons _ _ _ _ _ ty' atys' hx' h' =>
      simp only [List.insertCanonical, hlt, ↓reduceIte]
      exact .cons _ _ _ _ _ _ _ hx (.cons _ _ _ _ _ _ _ hx' h')
  | there a x a' x' axs axs' hlt _ ih =>
    intro atys h
    cases h with
    | cons _ _ _ _ _ ty' atys' hx' h' =>
      simp only [List.insertCanonical, StrictLT.asymmetric a' a hlt, hlt, ↓reduceIte]
      exact .cons _ _ _ _ _ _ _ hx' (ih hx h')

/-- Typing the attributes of a record literal in source order types them in key order too, with
    the attribute types canonicalized (`List.canonicalize`), as `Map.make` does. -/
theorem HasTypeFields.sortsTo {decl : EntityCheck} {syn : SyntaxCheck}
    {axs axs' : List (Attr × Expr)} {c : Capabilities} {env : TypeEnv} (hsort : SortsTo axs axs') :
    ∀ {atys}, HasTypeFields decl syn axs c env atys →
      HasTypeFields decl syn axs' c env (List.canonicalize Prod.fst atys) := by
  induction hsort with
  | nil => intro atys h; cases h; exact .nil _ _
  | cons ax axs axs' axs'' _ hins ih =>
    intro atys h
    obtain ⟨a, x⟩ := ax
    cases h with
    | cons _ _ _ _ _ ty atys' hx h' => exact (ih h').insertSortedField hins hx

/-- Attributes typed in strictly increasing key order are typed by `HasTypeRecord`. -/
theorem HasTypeFields.hasTypeRecord {decl : EntityCheck} {syn : SyntaxCheck} {c : Capabilities}
    {env : TypeEnv} :
    ∀ {axs : List (Attr × Expr)} {atys : List (Attr × QualifiedType)} {lb : Option Attr},
      HasTypeFields decl syn axs c env atys → (∀ ax ∈ axs, KeyAbove lb ax.1) →
      List.SortedBy Prod.fst axs → HasTypeRecord decl syn lb axs c env atys
  | [], _, _, h, _, _ => by cases h; exact .nil _ _ _
  | (a, x) :: axs, _, lb, h, hka, hsorted => by
    cases h with
    | cons _ _ _ _ _ ty atys hx h' =>
      exact .cons _ _ _ _ _ _ _ _ (hka (a, x) List.mem_cons_self) hx
        (h'.hasTypeRecord
          (fun ax hax => .some a ax.1 (List.sortedBy_implies_head_lt_tail hsorted ax hax))
          (List.tail_sortedBy hsorted))

/-- An attribute whose key is not in the list can be inserted into it. -/
theorem insertSortedField_exists {a : Attr} {x : Expr} :
    ∀ {axs : List (Attr × Expr)}, a ∉ axs.map Prod.fst → ∃ axs', InsertSortedField (a, x) axs axs'
  | [], _ => ⟨_, .nil a x⟩
  | (a', x') :: axs, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rcases StrictLT.connected a a' h.1 with hlt | hlt
    · exact ⟨_, .here a x a' x' axs hlt⟩
    · obtain ⟨axs', hins⟩ := insertSortedField_exists (x := x) h.2
      exact ⟨_, .there a x a' x' axs axs' hlt hins⟩

/-- A record literal with distinct keys can be sorted. -/
theorem sortsTo_of_nodup :
    ∀ {axs : List (Attr × Expr)}, (axs.map Prod.fst).Nodup → ∃ axs', SortsTo axs axs'
  | [], _ => ⟨[], .nil⟩
  | (a, x) :: axs, h => by
    simp only [List.map_cons, List.nodup_cons] at h
    obtain ⟨axs', hs⟩ := sortsTo_of_nodup h.2
    have hnot : a ∉ axs'.map Prod.fst := fun hmem => h.1 ((hs.perm.map Prod.fst).mem_iff.mp hmem)
    obtain ⟨axs'', hins⟩ := insertSortedField_exists (x := x) hnot
    exact ⟨axs'', .cons _ _ _ _ hs hins⟩

/-- With distinct keys, the `lax` record rule is an instance of the `sorted` one. -/
theorem HasTypeFields.recordTypeOf_sorted {decl : EntityCheck} {syn b : SyntaxCheck}
    {axs : List (Attr × Expr)}
    {c : Capabilities} {env : TypeEnv} {atys : List (Attr × QualifiedType)}
    (h : HasTypeFields decl syn axs c env atys) (hnd : (axs.map Prod.fst).Nodup) :
    RecordTypeOf decl syn b axs c env (Map.make atys) := by
  obtain ⟨axs', hsort⟩ := sortsTo_of_nodup hnd
  have hsorted := sortsTo_canonicalize hsort ▸ List.canonicalize_sortedBy Prod.fst axs
  exact .sorted _ _ _ _ _ _ hsort
    ((h.sortsTo hsort).hasTypeRecord (fun ax _ => .none ax.1) hsorted)

/-- A skipped operand meeting both syntactic conditions is acceptable with both flags set. -/
theorem DeadOperand.strict {env : TypeEnv} {x : Expr} (hd : EntitiesDeclared env.ets env.acts x)
    (hk : ParserImage x) : DeadOperand .declared .parsed env x :=
  DeadOperand.of x (fun _ => hd) (fun _ => hk)

/-- Closes the premises of a typing rule from the context, the induction hypotheses, and the
    syntactic conditions on the subexpressions. -/
local macro "premises" : tactic =>
  `(tactic| first | done | solve_by_elim* (maxDepth := 16) [IsTargetOf.strict, DeadOperand.strict, ExtHasIf.yes])

/-- A `⊢ˡ` derivation of an expression with declared entities, in the parser's
    image, is a `⊢ˢ` derivation. -/
theorem HasType.strengthen {x : Expr} {c : Capabilities} {env : TypeEnv} {ty : CedarType}
    {cout : Capabilities} (h : HasType .unchecked .any x c env ty cout)
    (hd : EntitiesDeclared env.ets env.acts x) (hk : ParserImage x) :
    HasType .declared .parsed x c env ty cout := by
  revert hd hk
  induction h using HasType.rec
    (motive_2 := fun xs c env tys _ => EntitiesDeclaredList env.ets env.acts xs →
      ParserImageList xs → HasTypeList .declared .parsed xs c env tys)
    (motive_3 := fun lb axs c env atys _ => EntitiesDeclaredRecord env.ets env.acts axs →
      ParserImageFields axs → HasTypeRecord .declared .parsed lb axs c env atys)
    (motive_4 := fun f args c env t _ => EntitiesDeclaredList env.ets env.acts args →
      ParserImageList args → HasTypeExtCall .declared .parsed f args c env t)
    (motive_5 := fun _ axs c env rty _ => EntitiesDeclaredRecord env.ets env.acts axs →
      DistinctKeys axs → ParserImageFields axs → RecordTypeOf .declared .parsed .parsed axs c env rty)
    (motive_6 := fun axs c env atys _ => EntitiesDeclaredRecord env.ets env.acts axs →
      ParserImageFields axs → HasTypeFields .declared .parsed axs c env atys)
    with
  -- The `RecordTypeOf` rules: `sorted` types the attributes in key order, and `lax` is an
  -- instance of `sorted` given distinct keys.
  | sorted _ _ _ _ _ _ hsort _ ih hd _ hk =>
    refine .sorted _ _ _ _ _ _ hsort (ih (entitiesDeclaredRecord_iff.mpr fun ax hax => ?_)
      (parserImageFields_iff.mpr fun x hx => ?_))
    · exact entitiesDeclaredRecord_iff.mp hd ax (hsort.perm.mem_iff.mp hax)
    · exact parserImageFields_iff.mp hk x ((hsort.perm.map Prod.snd).mem_iff.mp hx)
  | lax _ _ _ _ _ ih hd hnd hk => exact (ih hd hk).recordTypeOf_sorted (distinctKeys_iff.mp hnd)
  -- Every other rule: the same rule, with each premise replaced by its induction hypothesis.
  | _ =>
    intros
    (try cases ‹EntitiesDeclared _ _ _›); (try cases ‹ParserImage _›)
    repeat (first
      | cases ‹EntitiesDeclaredList _ _ (_ :: _)› | cases ‹EntitiesDeclaredRecord _ _ (_ :: _)›
      | cases ‹ParserImageList (_ :: _)› | cases ‹ParserImageFields (_ :: _)›)
    apply_case_rule
    premises

end Cedar.Validation.Relational
