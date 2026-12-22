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

public import Cedar.Api
public import Cedar.Thm.Api
public import Cedar.Thm.Authorization.Evaluator
public import Cedar.Thm.Data.Set

/-!
# Membership (`in`) on the entity stores of the API

The Cedar operator `e in g` is evaluated by `Cedar.Spec.inₑ`, which reads the stored `ancestors` of
`e`. On an arbitrary `Cedar.Spec.Entities` the relation it computes can fail to be transitive. On an
`Cedar.Api.Entities` store, which is transitively closed and acyclic, it is a partial order: it is
reflexive by definition, transitive (`inₑ_trans`) and antisymmetric (`inₑ_antisymm`). This file proves
these properties for `inₑ`, for `inₛ` (the case where the right operand is a set), and for the
evaluation of the expression `x in y` (`evaluate_mem_trans`).
-/

namespace Cedar.Thm

open Cedar.Api
open Cedar.Data
open Cedar.Spec (inₑ inₛ evaluate)

/-- An entity uid `v` is in `es.ancestorsOrEmpty u` exactly when `u` is an entity of `es` and `v` is
one of its ancestors. -/
public theorem mem_ancestorsOrEmpty (es : Spec.Entities) (u v : Spec.EntityUID) :
  v ∈ es.ancestorsOrEmpty u ↔ ∃ d, es.find? u = some d ∧ v ∈ d.ancestors
:= by
  unfold Spec.Entities.ancestorsOrEmpty
  cases hf : es.find? u with
  | none =>
    constructor
    · intro h
      exact (Set.not_mem_empty v h).elim
    · intro ⟨d, h, _⟩
      cases h
  | some d => simp only [Option.some.injEq, exists_eq_left']

/-- **`in` is reflexive.** For every store `es` and entity uid `u`, `inₑ u u es` is `true`. -/
public theorem inₑ_refl (es : Spec.Entities) (u : Spec.EntityUID) :
  inₑ u u es = true
:= by
  simp only [inₑ, beq_self_eq_true, Bool.true_or]

/-- **`in` is transitive on transitive stores.** For every transitive store `es` and entity uids
`a`, `b` and `c`, if `inₑ a b es` and `inₑ b c es` are `true`, then `inₑ a c es` is `true`. The
store need not be acyclic. -/
public theorem inₑ_trans (es : Spec.Entities) (a b c : Spec.EntityUID) :
  Spec.Entities.Transitive es →
  inₑ a b es = true →
  inₑ b c es = true →
  inₑ a c es = true
:= by
  intro ht hab hbc
  simp only [inₑ, Bool.or_eq_true, beq_iff_eq, Set.contains_prop_bool_equiv] at hab hbc ⊢
  rcases hab with hab | hab
  · subst hab
    exact hbc
  · rcases hbc with hbc | hbc
    · subst hbc
      exact Or.inr hab
    · right
      have ⟨da, hfa, hda⟩ := (mem_ancestorsOrEmpty es a b).mp hab
      have ⟨db, hfb, hdb⟩ := (mem_ancestorsOrEmpty es b c).mp hbc
      exact (mem_ancestorsOrEmpty es a c).mpr
        ⟨da, hfa, (Set.subset_def.mp (ht a da b db hfa hfb hda)) c hdb⟩

/-- **`in` is antisymmetric on transitive and acyclic stores.** For every transitive and acyclic
store `es` and entity uids `a` and `b`, if `inₑ a b es` and `inₑ b a es` are `true`, then `a = b`. -/
public theorem inₑ_antisymm (es : Spec.Entities) (a b : Spec.EntityUID) :
  Spec.Entities.Transitive es →
  Spec.Entities.Acyclic es →
  inₑ a b es = true →
  inₑ b a es = true →
  a = b
:= by
  intro ht hac hab hba
  by_cases heq : a = b
  · exact heq
  · exfalso
    simp only [inₑ, Bool.or_eq_true, beq_iff_eq, Set.contains_prop_bool_equiv] at hab hba
    have ⟨da, hfa, hda⟩ := (mem_ancestorsOrEmpty es a b).mp (hab.resolve_left heq)
    have ⟨db, hfb, hdb⟩ := (mem_ancestorsOrEmpty es b a).mp (hba.resolve_left (Ne.symm heq))
    exact hac a da hfa ((Set.subset_def.mp (ht a da b db hfa hfb hda)) a hdb)

/-- **`in` is transitive on the stores of the API.** For every `Entities` store `es` and entity uids
`a`, `b` and `c`, if `inₑ a b es.toSpec` and `inₑ b c es.toSpec` are `true`, then `inₑ a c es.toSpec`
is `true`. -/
public theorem entities_inₑ_trans (es : Entities) (a b c : Spec.EntityUID) :
  inₑ a b es.toSpec = true →
  inₑ b c es.toSpec = true →
  inₑ a c es.toSpec = true
:= _root_.Cedar.Thm.inₑ_trans es.toSpec a b c (entities_transitive es)

/-- **`in` is antisymmetric on the stores of the API.** For every `Entities` store `es` and entity
uids `a` and `b`, if `inₑ a b es.toSpec` and `inₑ b a es.toSpec` are `true`, then `a = b`. -/
public theorem entities_inₑ_antisymm (es : Entities) (a b : Spec.EntityUID) :
  inₑ a b es.toSpec = true →
  inₑ b a es.toSpec = true →
  a = b
:= _root_.Cedar.Thm.inₑ_antisymm es.toSpec a b (entities_transitive es) (entities_acyclic es)

/-- **`in` with a set on the right is transitive.** For every transitive store `es`, entity uids
`a` and `b` and set of values `vs`, if `inₑ a b es` is `true` and `inₛ b vs es` returns `true`, then
`inₛ a vs es` returns `true`. -/
public theorem inₛ_trans (es : Spec.Entities) (a b : Spec.EntityUID) (vs : Set Spec.Value) :
  Spec.Entities.Transitive es →
  inₑ a b es = true →
  inₛ b vs es = .ok (.prim (.bool true)) →
  inₛ a vs es = .ok (.prim (.bool true))
:= by
  intro ht hab hbs
  unfold inₛ at hbs ⊢
  cases hm : vs.mapOrErr Spec.Value.asEntityUID Spec.Error.typeError with
  | error e => simp only [hm, bind, Except.bind] at hbs; contradiction
  | ok uids =>
    simp only [hm, bind, Except.bind, Except.ok.injEq, Spec.Value.prim.injEq,
      Spec.Prim.bool.injEq, Set.any_eq_true] at hbs ⊢
    have ⟨x, hx, hbx⟩ := hbs
    exact ⟨x, hx, inₑ_trans es a b x ht hab hbx⟩

/-- **`x in y` is transitive at the level of expressions, on transitive stores.** For every transitive
store `es`, request `req` and expressions `x`, `y` and `z`, if `x in y` and `y in z` both evaluate to
`true` on `req` and `es`, then `x in z` evaluates to `true` on `req` and `es`. The right operand `z`
can evaluate to an entity or to a set of entities. -/
public theorem evaluate_mem_trans (es : Spec.Entities) (req : Spec.Request) (x y z : Spec.Expr) :
  Spec.Entities.Transitive es →
  evaluate (.binaryApp .mem x y) req es = .ok true →
  evaluate (.binaryApp .mem y z) req es = .ok true →
  evaluate (.binaryApp .mem x z) req es = .ok true
:= by
  intro ht h1 h2
  simp only [evaluate, bind, Except.bind] at h1 h2 ⊢
  cases hx : evaluate x req es with
  | error e => simp only [hx] at h1; contradiction
  | ok vx =>
  cases hy : evaluate y req es with
  | error e => simp only [hy] at h2; contradiction
  | ok vy =>
  cases hz : evaluate z req es with
  | error e => simp only [hy, hz] at h2; contradiction
  | ok vz =>
    simp only [hx, hy, hz] at h1 h2 ⊢
    -- `y` is an entity because it is the left operand of the second `in`
    cases vy with
    | prim py =>
      cases py with
      | entityUID ub =>
        cases vx with
        | prim px =>
          cases px with
          | entityUID ua =>
            simp only [Spec.apply₂] at h1 h2 ⊢
            cases vz with
            | prim pz =>
              cases pz with
              | entityUID uc =>
                simp only [Except.ok.injEq, Spec.Value.prim.injEq, Spec.Prim.bool.injEq] at h1 h2 ⊢
                exact inₑ_trans es ua ub uc ht h1 h2
              | _ => simp only [Spec.apply₂] at h2; contradiction
            | set vs =>
              exact inₛ_trans es ua ub vs ht (by simpa only [Except.ok.injEq, Spec.Value.prim.injEq,
                Spec.Prim.bool.injEq] using h1) h2
            | _ => simp only [Spec.apply₂] at h2; contradiction
          | _ => simp only [Spec.apply₂] at h1; contradiction
        | _ => simp only [Spec.apply₂] at h1; contradiction
      | _ => simp only [Spec.apply₂] at h2; contradiction
    | _ => simp only [Spec.apply₂] at h2; contradiction

/-- **`x in y` is transitive at the level of expressions, on the stores of the API.** For every
`Entities` store `es`, request `req` and expressions `x`, `y` and `z`, if `x in y` and `y in z` both
evaluate to `true` on `req` and `es.toSpec`, then `x in z` evaluates to `true` on `req` and
`es.toSpec`. -/
public theorem entities_evaluate_mem_trans (es : Entities) (req : Spec.Request) (x y z : Spec.Expr) :
  evaluate (.binaryApp .mem x y) req es.toSpec = .ok true →
  evaluate (.binaryApp .mem y z) req es.toSpec = .ok true →
  evaluate (.binaryApp .mem x z) req es.toSpec = .ok true
:= evaluate_mem_trans es.toSpec req x y z (entities_transitive es)

/-- **A conjunction of two `in` is stronger than the transitive `in`.** For every `Entities` store
`es`, request `req` and expressions `x`, `y` and `z`, if `x in y && y in z` evaluates to `true` on
`req` and `es.toSpec`, then `x in z` evaluates to `true` on `req` and `es.toSpec`. -/
public theorem entities_evaluate_and_mem_trans
  (es : Entities) (req : Spec.Request) (x y z : Spec.Expr) :
  evaluate (.and (.binaryApp .mem x y) (.binaryApp .mem y z)) req es.toSpec = .ok true →
  evaluate (.binaryApp .mem x z) req es.toSpec = .ok true
:= by
  intro h
  exact entities_evaluate_mem_trans es req x y z
    (and_true_implies_left_true h) (and_true_implies_right_true h)

end Cedar.Thm
