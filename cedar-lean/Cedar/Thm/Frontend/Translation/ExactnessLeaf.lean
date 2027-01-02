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

public import Cedar.Thm.Frontend.Translation.ExactnessBase
import all Cedar.Thm.Frontend.Translation.ExactnessBase
import all Cedar.Thm.Frontend.Translation.Completeness
import all Cedar.Thm.Frontend.Translation.ExprTranslation
import all Cedar.Thm.Frontend.Translation.AuxSound
import all Cedar.Frontend.Cst.Common
import all Cedar.Frontend.Cst.ErrorCollectingSemantics
import all Cedar.Frontend.Cst.ToAst
import all Cedar.Frontend.Cst.Semantics
import all Cedar.Frontend.StringParsing
import all Cedar.Spec.Evaluator
import all Cedar.Spec.ExtFun
import all Cedar.Spec.Entities
import all Cedar.Spec.Value
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
meta import Lean.Elab.Tactic.Basic

open Lean Elab Tactic in
local elab "unfoldLeafResult" : tactic => liftMetaTactic1 fun g => do
  let t ← instantiateMVars (← g.getType)
  let a := t.appArg!
  let b := a.headBeta
  if a != b then return some (← g.change (mkApp t.appFn! b))
  let some r ← Meta.withTransparency .all (Meta.unfoldDefinition? b) | failure
  return some (← g.change (mkApp t.appFn! r))

open Lean Elab Term in
local elab "translationLemma%" id:ident : term => do
  let .str (.str _ cls) lemmaName := id.getId | failure
  for (n, _) in (← getEnv).constants.toList do
    if let .str (.str (.str _ "Cst") cls') lemmaName' := n then
      if cls == cls' && lemmaName == lemmaName' then
        return mkConst n
  throwError "unknown translation theorem {id}"

public section

namespace Cedar.Spec

open Cedar.Data
open Cedar.Frontend

set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private abbrev Below (n : Nat) (req : Request) (es : Entities) :=
  ∀ e : Cst.Expr, sizeOf e < n → e.toAExpr?.isSome →
    noCstError (e.collectErrors req es).1

private theorem cleanEmpty : noCstError ∅ :=
  noCstError_empty

private theorem cleanUnion {s t : Set Error} (hs : noCstError s) (ht : noCstError t) :
    noCstError (s ∪ t) := by
  first
  | exact noCstError_union hs ht
  | simp [noCstError] at *; grind

private theorem cleanResult {r : Result Value} (h : cstFree r) :
    noCstError (Cst.CollectResult.ofResult r).1 := by
  rw [noCstError_ofResult]
  intro e he
  rw [he] at h
  exact h

local macro "cleanStep" : tactic => `(tactic|
  (repeat' first
    | exact cleanEmpty
    | (apply cleanResult
       repeat' first
         | exact True.intro
         | exact Eq.refl false
         | apply freeHasAttrs
         | apply freeAsBool
         | apply freeBool
         | apply freeIPAddrs
         | apply freeBind
         | intro x
         | split
         | unfoldLeafResult
       done)
    | split))

private theorem mapCons {α β : Type} {f : α → Option β} {x : α}
    {xs : List α} {ys : List β} (h : (x :: xs).mapM f = some ys) :
    ∃ y zs, f x = some y ∧ xs.mapM f = some zs ∧ y :: zs = ys := by
  rw [List.mapM_cons] at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨y, hy, zs, hz, he⟩ := h
  exact ⟨y, zs, hy, hz, Option.some.inj he⟩

private theorem attachedExprs (xs : List Cst.Expr) :
    xs.mapM₁ (fun x => x.val.toAExpr?) = xs.mapM Cst.Expr.toAExpr? := by
  have aux (ys : List {x // x ∈ xs}) :
      ys.mapM (fun x => x.val.toAExpr?) =
        (ys.map Subtype.val).mapM Cst.Expr.toAExpr? := by
    induction ys <;> simp [List.mapM_cons, *]
  have hmap (f : Cst.Expr → Cst.Expr) :
      xs.attach.map (fun x => f x.val) = xs.map f := by
    rw [List.attach_map_val]
  have hv : xs.attach.map Subtype.val = xs := by
    change xs.attach.map (fun x => id x.val) = xs
    rw [hmap id, List.map_id]
  have h := aux xs.attach
  rw [hv] at h
  exact h

private theorem argsMap (xs : List Cst.Expr) :
    Cst.Expr.toAExprs? xs = xs.mapM Cst.Expr.toAExpr? := by
  induction xs <;> simp [Cst.Expr.toAExprs?, attachedExprs, List.mapM_cons, *]

private theorem cleanList {n req es} (ih : Below n req es)
    {xs : List Cst.Expr} {ys : List Expr} (hs : sizeOf xs < n)
    (h : xs.mapM Cst.Expr.toAExpr? = some ys) :
    noCstError (Cst.collectExprList xs req es).1 ∧ xs.length = ys.length := by
  induction xs generalizing ys with
  | nil =>
    simp at h
    subst ys
    rw [Cst.collectExprList]
    exact ⟨cleanEmpty, rfl⟩
  | cons x xs ind =>
    obtain ⟨y, zs, hx, ht, rfl⟩ := mapCons h
    simp at hs
    obtain ⟨he, hl⟩ := ind (by omega) ht
    rw [Cst.collectExprList]
    exact ⟨cleanUnion (ih x (by omega) (by simp [hx])) he, by simp [hl]⟩

private theorem cleanRecords {n req es} (ih : Below n req es)
    {rs : List Cst.RecInit} {m : List (Attr × Expr)} (hs : sizeOf rs < n)
    (h : Cst.rInitsToMap? rs = some m) :
    noCstError (Cst.collectRInits rs req es) ∧
      rs.mapM (·.attr.toAttr?) = some (m.map Prod.fst) := by
  induction rs generalizing m with
  | nil =>
    simp [Cst.rInitsToMap?] at h
    subst m
    rw [Cst.collectRInits]
    exact ⟨cleanEmpty, rfl⟩
  | cons r rs ind =>
    obtain ⟨k, v⟩ := r
    rw [Cst.rInitsToMap?] at h
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
    obtain ⟨p, hp, a, ha, b, hb, t, ht, he⟩ := h
    cases Option.some.inj he
    have hk : k.toAttr? = some a := by
      change k.toExprOrSpecial? = some p at hp
      rw [(translationLemma% Cst.Expr.toAttr?_consistent) k, hp]
      exact ha
    simp at hs
    obtain ⟨hc, hm⟩ := ind (by omega) ht
    rw [Cst.collectRInits]
    simp only [hk]
    exact ⟨cleanUnion (cleanUnion cleanEmpty (ih v (by omega) (by simp [hb]))) hc,
      by simp [List.mapM_cons, hk, hm]⟩

theorem primary_collect_exact_step (e : Cst.Primary) (req : Request) (es : Entities)
    (ih : ∀ ex : Cst.Expr, sizeOf ex < sizeOf e → ex.toAExpr?.isSome →
      noCstError (ex.collectErrors req es).1) :
    ∀ eos, e.toExprOrSpecial? = some eos → eos.toExpr?.isSome →
      noCstError (e.collectErrors req es).1 := by
  intro eos hp he
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp he
  have hv := eval_noCstError_of_eq
    ((translationLemma% Cst.Primary.toAExpr?_sound)
      (req := req) (es := es) hp a ha).symm
  cases e <;> rw [Cst.Primary.collectErrors] <;> try exact hv
  case expr x =>
    simp [Cst.Primary.toExprOrSpecial?, Option.bind_eq_some_iff] at hp
    obtain ⟨b, hb, _⟩ := hp
    exact ih x (by simp) (by simp [hb])
  case eList xs =>
    simp only [Cst.Primary.toExprOrSpecial?, attachedExprs, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hp
    obtain ⟨ys, hy, _⟩ := hp
    exact (cleanList ih (by simp) hy).1
  case rInits rs =>
    simp only [Cst.Primary.toExprOrSpecial?, Option.bind_eq_bind,
      Option.bind_eq_some_iff] at hp
    obtain ⟨m, hm, ht⟩ := hp
    split at ht <;> try contradiction
    rename_i hn
    obtain ⟨hc, hk⟩ := cleanRecords ih (by simp) hm
    simp only [hk, hn, ite_true]
    exact cleanUnion hc cleanEmpty

private theorem cleanAccess {n req es} (ih : Below n req es)
    {b : Expr} (xs : List Cst.MemAccess) :
    sizeOf xs < n →
    ∀ {ys : List Cst.AstAccessor},
      xs.mapM Cst.MemAccess.toAstAccessor? = some ys →
    ∀ {a : Expr}, Cst.memberAuxB a ys = some b →
    ∀ v : Option Value,
      noCstError (Cst.Member.collectAccessors v xs req es).1 := by
  induction xs using (measure (fun l : List Cst.MemAccess => sizeOf l)).wf.induction with
  | h xs ind =>
    intro hs ys hm a hb v
    cases xs with
    | nil =>
      rw [Cst.Member.collectAccessors]
      exact cleanEmpty
    | cons x xs =>
      obtain ⟨y, ys, hx, hy, rfl⟩ := mapCons hm
      have htail : sizeOf xs < sizeOf (x :: xs) := by simp; omega
      have tailOK (w : Option Value) {c : Expr} (h : Cst.memberAuxB c ys = some b) :=
        ind xs htail (Nat.lt_trans htail hs) hy h w
      cases x <;> simp only [Cst.MemAccess.toAstAccessor?, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hx
      case call args =>
        obtain ⟨_, _, he⟩ := hx
        cases Option.some.inj he
        simp [Cst.memberAuxB] at hb
      case index ex =>
        obtain ⟨s, hs', he⟩ := hx
        cases Option.some.inj he
        rw [Cst.memberAuxB] at hb
        rw [Cst.Member.collectAccessors, hs']
        exact cleanUnion (by cleanStep) (tailOK _ hb)
      case field i =>
        obtain ⟨s, hi, he⟩ := hx
        cases Option.some.inj he
        cases xs with
        | nil =>
          rw [Cst.Member.collectAccessors.eq_def]
          simp only [hi]
          exact cleanUnion (by cleanStep)
            (by rw [Cst.Member.collectAccessors]; exact cleanEmpty)
        | cons z zs =>
          obtain ⟨t, ts, hz, ht, rfl⟩ := mapCons hy
          cases z <;> simp only [Cst.MemAccess.toAstAccessor?, Option.bind_eq_bind,
            Option.bind_eq_some_iff] at hz
          case field j | index j =>
            obtain ⟨_, _, he⟩ := hz
            cases Option.some.inj he
            rw [Cst.memberAuxB.eq_def] at hb
            dsimp only at hb
            rw [Cst.Member.collectAccessors.eq_def]
            simp only [hi]
            exact cleanUnion (by cleanStep) (tailOK _ hb)
          case call args =>
            obtain ⟨as, ha, he⟩ := hz
            cases Option.some.inj he
            rw [argsMap] at ha
            have hrest : sizeOf zs <
                sizeOf (Cst.MemAccess.field i :: .call args :: zs) := by
              simp
              omega
            have hargs : sizeOf args < n := by
              simp at hs
              omega
            obtain ⟨hc, hl⟩ := cleanList ih hargs ha
            rw [Cst.memberAuxB] at hb
            simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hb
            obtain ⟨c, hmc, hb⟩ := hb
            have restOK (w : Option Value) :=
              ind zs hrest (Nat.lt_trans hrest hs) ht hb w
            rw [Cst.Member.collectAccessors, hi]
            cases i <;> simp only [Cst.Ident.toMeth?] at hmc <;> try contradiction
            simp only [Cst.Ident.toUnrestrictedString?] at hi
            split at hi <;> try contradiction
            cases Option.some.inj hi
            split at hmc
            · rename_i op hop
              have hlen : args.length = 1 := by
                rw [hl]
                rcases as with _ | ⟨_, _ | _⟩ <;> simp [Cst.oneArg?] at hmc ⊢
              obtain ⟨arg, rfl⟩ := List.length_eq_one_iff.mp hlen
              simp only [hop]
              exact cleanUnion (cleanUnion hc (by cleanStep)) (restOK _)
            · rename_i op hop
              have hnil : args = [] := by
                cases as <;> simp_all only [List.isEmpty_nil, List.isEmpty_cons,
                  Bool.false_eq_true, ite_true, ite_false, List.length_nil,
                  List.length_eq_zero_iff, reduceCtorEq]
              subst args
              simp only [hop, List.isEmpty_nil, ite_true]
              exact cleanUnion (by cleanStep) (restOK _)
            · rename_i hop
              simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hmc
              obtain ⟨xf, hxf, _⟩ := hmc
              simp only [hop, hxf]
              exact cleanUnion (cleanUnion hc (by cleanStep)) (restOK _)

private theorem auxBind (p : Cst.ExprOrSpecial) (xs : List Cst.AstAccessor) :
    (Cst.memberAux p xs).bind Cst.ExprOrSpecial.toExpr? =
      match p, xs with
      | .name n, .call args :: rest =>
        (Cst.toFunc? n args).bind (fun a => Cst.memberAuxB a rest)
      | _, _ => p.toExpr?.bind (fun a => Cst.memberAuxB a xs) := by
  cases p with
  | var _ | name _ =>
    rcases xs with _ | ⟨_ | _ | _, xs⟩ <;>
      try rcases xs with _ | ⟨_ | _ | _, _⟩
    all_goals simp [Cst.memberAux, Cst.memberAuxA, Cst.memberAuxB,
      Cst.ExprOrSpecial.toExpr?, Option.bind_eq_bind, Option.bind_assoc]
  | _ =>
    cases xs <;> simp [Cst.memberAux, Cst.memberAuxA, Cst.memberAuxB,
      Cst.ExprOrSpecial.toExpr?, Option.bind_eq_bind, Option.bind_assoc]

private theorem functionOrigin {p : Cst.Primary} {n : Name} {args : List Expr} {a : Expr}
    (hp : p.toExprOrSpecial? = some (.name n)) (hf : Cst.toFunc? n args = some a) :
    ∃ s h, p = .name ⟨[], .idIdent s h⟩ ∧ s.toCedarExtFunction?.isSome := by
  have hn : ∃ k : Cst.Name, p = .name k ∧ k.toAName? = some n := by
    cases p with
    | name k =>
      refine ⟨k, rfl, ?_⟩
      rw [Cst.Primary.toExprOrSpecial?] at hp
      split at hp <;> simp [Option.bind_eq_some_iff] at hp
      exact hp
    | literal l =>
      cases l <;> simp [Cst.Primary.toExprOrSpecial?, Cst.Literal.toExprOrSpecial?,
        Option.bind_eq_some_iff] at hp
    | ref r =>
      cases r with
      | uid _ eid =>
        cases eid
        simp [Cst.Primary.toExprOrSpecial?, Cst.Ref.toExprOrSpecial?,
          Option.bind_eq_some_iff] at hp
      | ref _ _ =>
        simp [Cst.Primary.toExprOrSpecial?, Cst.Ref.toExprOrSpecial?] at hp
    | rInits rs =>
      simp only [Cst.Primary.toExprOrSpecial?, Option.bind_eq_bind,
        Option.bind_eq_some_iff] at hp
      obtain ⟨_, _, h⟩ := hp
      split at h <;> simp at h
    | _ => simp [Cst.Primary.toExprOrSpecial?, Option.bind_eq_some_iff] at hp
  obtain ⟨⟨path, i⟩, rfl, hn⟩ := hn
  simp [Cst.Name.toAName?, Option.bind_eq_some_iff] at hn
  obtain ⟨s, hs, t, ht, rfl⟩ := hn
  cases path with
  | cons _ _ =>
    obtain ⟨_, _, _, _, rfl⟩ := mapCons ht
    simp [Cst.toFunc?] at hf
  | nil =>
    simp at ht
    subst t
    cases i <;> simp only [Cst.Ident.toUnrestrictedString?] at hs <;> try contradiction
    case idIdent u hu =>
      split at hs <;> try contradiction
      have he := Option.some.inj hs
      subst s
      refine ⟨u, hu, rfl, ?_⟩
      cases h : u.toCedarExtFunction? <;> simp [Cst.toFunc?, h] at hf ⊢
    all_goals
      cases Option.some.inj hs
      change none = some a at hf
      contradiction

theorem member_collect_exact_step (e : Cst.Member) (req : Request) (es : Entities)
    (ih : ∀ ex : Cst.Expr, sizeOf ex < sizeOf e → ex.toAExpr?.isSome →
      noCstError (ex.collectErrors req es).1) :
    ∀ eos, e.toExprOrSpecial? = some eos → eos.toExpr?.isSome →
      noCstError (e.collectErrors req es).1 := by
  intro eos hm he
  have hi : sizeOf e.item < sizeOf e := by
    cases e
    simp only [Cst.Member.mk.sizeOf_spec]
    omega
  have hs : sizeOf e.access < sizeOf e := by
    cases e
    simp only [Cst.Member.mk.sizeOf_spec]
    omega
  simp only [Cst.Member.toExprOrSpecial?, Option.bind_eq_bind,
    Option.bind_eq_some_iff] at hm
  obtain ⟨q, hp, ys, hy, hq⟩ := hm
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp he
  have h : (Cst.memberAux q ys).bind Cst.ExprOrSpecial.toExpr? = some b := by
    rw [hq]
    exact hb
  rw [auxBind] at h
  split at h
  · rename_i n args rest
    obtain ⟨a, hf, ha⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p, xs⟩ := e
    change p.toExprOrSpecial? = some (.name n) at hp
    change xs.mapM Cst.MemAccess.toAstAccessor? = some (.call args :: rest) at hy
    obtain ⟨s, hs', rfl, hf⟩ := functionOrigin hp hf
    obtain ⟨xf, hxf⟩ := Option.isSome_iff_exists.mp hf
    cases xs with
    | nil => simp at hy
    | cons x xs =>
      obtain ⟨y, ys, hx, ht, heq⟩ := mapCons hy
      cases heq
      cases x <;> simp [Cst.MemAccess.toAstAccessor?, Option.bind_eq_some_iff] at hx
      case call cs =>
        rw [argsMap] at hx
        have hc := (cleanList ih (by simp; omega) hx).1
        rw [Cst.Member.collectErrors, hxf]
        exact cleanUnion (cleanUnion hc (by cleanStep))
          (cleanAccess ih xs (by simp; omega) ht ha _)
  · obtain ⟨a, hqa, ha⟩ := Option.bind_eq_some_iff.mp h
    have hc := primary_collect_exact_step e.item req es
      (fun x hx => ih x (Nat.lt_trans hx hi)) q hp (by simp [hqa])
    have hr (v : Option Value) := cleanAccess ih e.access hs hy ha v
    rw [Cst.Member.collectErrors.eq_def]
    split
    · simp [Cst.Primary.toExprOrSpecial?, Cst.Name.toVar?,
        Option.bind_eq_some_iff] at hp
      obtain ⟨_, _, rfl⟩ := hp
      simp [Cst.ExprOrSpecial.toExpr?] at hqa
    · exact cleanUnion hc (hr _)

open Std in
theorem unary_collect_exact_step (e : Cst.Unary) (req : Request) (es : Entities)
    (ih : ∀ ex : Cst.Expr, sizeOf ex < sizeOf e → ex.toAExpr?.isSome →
      noCstError (ex.collectErrors req es).1) :
    e.toAExpr?.isSome → noCstError (e.collectErrors req es).1 := by
  intro h
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp h
  simp only [Cst.Unary.toAExpr?, Option.bind_eq_bind, Option.bind_eq_some_iff] at ha
  obtain ⟨p, hp, he⟩ := ha
  rw [Cst.Unary.collectErrors]
  refine cleanUnion (eval_noCstError_of_eq
    ((translationLemma% Cst.Unary.toAExpr?_sound)
      (req := req) (es := es) hp a he).symm) ?_
  split
  · exact cleanEmpty
  · rename_i hn
    have hs : sizeOf e.item < sizeOf e := by
      cases e
      simp only [Cst.Unary.mk.sizeOf_spec]
      omega
    have hm := member_collect_exact_step e.item req es
      (fun x hx => ih x (Nat.lt_trans hx hs))
    have direct (h : e.item.toExprOrSpecial? = some p) :=
      hm p h (by simp [he])
    cases hop : e.op with
    | none =>
      simp [Cst.Unary.toExprOrSpecial?, hop] at hp
      exact direct hp
    | some op =>
      cases op with
      | nBang n =>
        by_cases hz : n = 0
        · simp [Cst.Unary.toExprOrSpecial?, hop, hz] at hp
          exact direct hp
        simp [Cst.Unary.toExprOrSpecial?, hop, hz, Option.bind_eq_some_iff] at hp
        obtain ⟨q, hq, b, hb, _⟩ := hp
        exact hm q hq (by simp [hb])
      | nDash n =>
        by_cases hz : n = 0
        · simp [Cst.Unary.toExprOrSpecial?, hop, hz] at hp
          exact direct hp
        simp [Cst.Unary.toExprOrSpecial?, hop, hz] at hp
        split at hp
        · rename_i x hx
          split at hp
          · rename_i hc
            have heq := compare_eq_iff_eq.mp hc
            simp [Cst.Unary.isMinIntLit, hop, hz, hx, heq] at hn
          · split at hp <;> try contradiction
            rename_i y hy
            refine hm (.expr (.lit (.int y))) ?_ rfl
            generalize e.item = m at hx ⊢
            obtain ⟨prim, acc⟩ := m
            cases acc <;> cases prim <;> simp [Cst.Member.toLit?] at hx
            subst_vars
            simp [Cst.Member.toExprOrSpecial?, Cst.Primary.toExprOrSpecial?,
              Cst.Literal.toExprOrSpecial?, Cst.memberAux, Cst.memberAuxA, hy]
          · contradiction
        · simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at hp
          obtain ⟨q, hq, b, hb, _⟩ := hp
          exact hm q hq (by simp [hb])

end Cedar.Spec
