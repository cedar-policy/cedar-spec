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

import CedarGen.Relational.Depth.ExprDepth
import CedarGen.Relational.Sound.ForestF
import CedarGen.Relational.Sound.VarietyF

/-! # What the Cedar generators produce

The properties of the derived schema and expression generators, stated with the usual notation for
probability. Each is a restatement of a theorem in `Sound` or `Depth`.

A generator is a subdistribution over its results, since a run can fail: `Pr[x ← g : E x]` is the
probability that a run succeeds with a result satisfying `E`, and a conditional probability or mean
divides by the probability of its condition. `x ∈ supp g` says `g` can produce `x`. -/

namespace Cedar.Validation.Relational.Claims

open Cedar.Spec Cedar.Validation Cedar.Validation.Relational Cedar.Validation.Relational.Schema
open Cedar.Validation.Relational.SchemaGen Cedar.Validation.Relational.Depth
open Cedar.Validation.Relational.ExprGen.RequestVars
open Specimen.Correctness Basalt ENNReal

variable {α : Type}

/-! ## Notation -/

/-- What `g` can produce. -/
def supp (g : SGen α) : Set α := {x | Produces g x}

/-- The probability that `g` produces a value satisfying `E`. -/
noncomputable def prob (g : SGen α) (E : α → Prop) : ℝ≥0∞ := sprob g {x | E x}

/-- The probability that `g` produces a value satisfying `E`, given that it satisfies `C`. -/
noncomputable def condProb (g : SGen α) (E C : α → Prop) : ℝ≥0∞ :=
  prob g (fun x => C x ∧ E x) / prob g C

/-- The mean of `f` over what `g` produces, given `C`. -/
noncomputable def condMean (g : SGen α) (f : α → ℝ≥0∞) (C : α → Prop) : ℝ≥0∞ :=
  sexpect g ({x | C x}.indicator f) / prob g C

/-- `Pr[x ← g : E x]`, `Pr[x ← g : E x | C x]`, `𝔼[x ← g : f x | C x]`; `x` may be a pattern. -/
syntax "Pr[" term " ← " term " : " term "]" : term
@[inherit_doc prob] syntax "Pr[" term " ← " term " : " term " | " term "]" : term
@[inherit_doc condMean] syntax "𝔼[" term " ← " term " : " term " | " term "]" : term
/-- `Pr[g succeeds]`: the probability that a run of `g` succeeds. -/
syntax "Pr[" term " succeeds" "]" : term

macro_rules
  | `(Pr[$x ← $g : $E]) => `(prob $g fun y => match y with | $x => $E)
  | `(Pr[$x ← $g : $E | $C]) =>
    `(condProb $g (fun y => match y with | $x => $E) (fun y => match y with | $x => $C))
  | `(𝔼[$x ← $g : $f | $C]) =>
    `(condMean $g (fun y => match y with | $x => $f) (fun y => match y with | $x => $C))
  | `(Pr[$g succeeds]) => `(sok $g)

/-! ## The generators -/

/-- The schema generator with budget `b`, at size `s` and leaf size `l`, every flag on (the schemas
Cedar's validator accepts, shaped as Rust's are). It produces a type environment `Γ`, and the mode
`m` (flat, sparse or dense) it built `Γ`'s entity hierarchy in. -/
noncomputable abbrev schemaGen (b s l : Nat) : SGen (HierMode × TypeEnv) :=
  BacktrackGenFor.gen
    (P := fun p : HierMode × TypeEnv => GenTypeEnvF true true true true true true p.1 b p.2) (G := SGen) s l

/-- The expression generator at size `n` and leaf size `l`: expressions `e` of type `τ` in `Γ`, with
the capabilities `c` in scope, together with the capabilities `c'` that `e` earns. -/
noncomputable abbrev exprGen (decl : EntityCheck) (syn : SyntaxCheck) (c : Capabilities) (Γ : TypeEnv) (τ : CedarType) (n l : Nat) :
    SGen (Expr × Capabilities) :=
  BacktrackGenFor.gen (P := fun (p : Expr × Capabilities) => match p with
    | (e, c') => HasType decl syn e c Γ τ c') (G := SGen) n l

/-- `Γ`'s standard entity types, each with its ancestors. -/
def hierarchy (Γ : TypeEnv) : List (EntityType × List EntityType) := SureF.standardPairs Γ.ets.toList

/-- The ancestors `Γ` declares for an entity type (none for an enumeration or an undeclared type). -/
def ancestorsOf (Γ : TypeEnv) (p : EntityType) : List EntityType := lookupAncs entAncs Γ.ets.toList p

/-- The mean, over `Γ`'s standard entity types, of how many ancestors each has. -/
noncomputable def meanAncestors (Γ : TypeEnv) : ℝ :=
  ((hierarchy Γ).map (fun t => t.2.length)).sum / (hierarchy Γ).length

/-! ## Unfolding the notation -/

theorem prob_le_one (g : SGen α) (E : α → Prop) : prob g E ≤ 1 :=
  sexpect_le_one g fun a => by unfold Set.indicator; split <;> simp

theorem mem_standardPairs : ∀ {es : List (EntityType × EntitySchemaEntry)} {t},
    t ∈ SureF.standardPairs es → ∃ q ∈ es, entAncs q.2 = t.2
  | [], _, h => by cases h
  | (_, .standard e) :: rest, t, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨_, List.mem_cons_self, rfl⟩
    · obtain ⟨q, hq, h⟩ := mem_standardPairs h; exact ⟨q, List.mem_cons_of_mem _ hq, h⟩
  | (_, .enum _) :: rest, t, h => by
    obtain ⟨q, hq, h⟩ := mem_standardPairs (es := rest) h; exact ⟨q, List.mem_cons_of_mem _ hq, h⟩

theorem ancStatsF_eq : ∀ es : List (EntityType × EntitySchemaEntry),
    SureF.ancStats es = (((SureF.standardPairs es).map (fun t => t.2.length)).sum,
      (SureF.standardPairs es).length)
  | [] => rfl
  | (_, .standard e) :: rest => by
    simp [SureF.ancStats, SureF.standardPairs, ancStatsF_eq rest, Nat.add_comm]
  | (_, .enum _) :: rest => by simp only [SureF.ancStats, SureF.standardPairs, ancStatsF_eq rest]

theorem meanAncestors_eqF (Γ : TypeEnv) : meanAncestors Γ = SureF.meanAnc Γ.ets.toList := by
  simp only [meanAncestors, hierarchy, SureF.meanAnc, ancStatsF_eq]
  split <;> simp_all

/-! ## The claims -/

/-- **Schemas are well formed.** Every generated schema passes Cedar's `validateWellFormed`. -/
theorem schema_well_formed (b s l : Nat) (m : HierMode) (Γ : TypeEnv)
    (h : (m, Γ) ∈ supp (schemaGen b s l)) : Γ.validateWellFormed = .ok () :=
  (genTypeEnvF_instance_validateWellFormed true true b s l m Γ h).1

/-- **Schemas are shaped as Rust's are.** Entity type names are identifier paths, action types
`ns::Action`, no name shadows one in the empty namespace, and the entity hierarchy is transitively
closed. -/
theorem schema_rust_shape (b s l : Nat) (m : HierMode) (Γ : TypeEnv)
    (h : (m, Γ) ∈ supp (schemaGen b s l)) :
    (∀ p ∈ Γ.ets.toList, isIdentName p.1 = true) ∧ (∀ p ∈ Γ.acts.toList, isActionType p.1.ty = true) ∧
      isUnshadowed (Γ.ets.toList.map Prod.fst) (Γ.acts.toList.map Prod.fst) = true ∧
      isClosed entAncs Γ.ets.toList = true :=
  have hg := genTypeEnvF_instance_generated true true true true true true b s l m Γ h
  ⟨hg.idents.1, hg.idents.2.1, hg.idents.2.2, hg.closed⟩

/-- **At most `b` type combinations.** Every generated schema has at most `b` request
environments. -/
theorem schema_combinations (b s l : Nat) (m : HierMode) (Γ : TypeEnv)
    (h : (m, Γ) ∈ supp (schemaGen b s l)) : Γ.schema.environments.length ≤ b :=
  (genTypeEnvF_instance_envAssumptions _ _ _ _ _ _ b s l m Γ h).2

/-- **Sparse hierarchies are forests.** In a schema generated in the sparse mode, every entity
type has no ancestors, or a parent `p` together with exactly `p`'s own ancestors. -/
theorem sparse_hierarchy_forest (b s l : Nat) (Γ : TypeEnv) (h : (.sparse, Γ) ∈ supp (schemaGen b s l)) :
    ∀ t ∈ hierarchy Γ, t.2 = [] ∨ ∃ p ∈ t.2, ∀ x, x ∈ t.2 ↔ x = p ∨ x ∈ ancestorsOf Γ p := by
  intro t ht
  obtain ⟨q, hq, hqt⟩ := mem_standardPairs ht
  have := genTypeEnvF_instance_sparse_forest true true true true true b s l .sparse trivial Γ h q hq
  rwa [hqt] at this

/-- **The schema generator never fails** when its budget allows a request environment and its leaf
size a name and an action. -/
theorem schema_never_fails (b s l : Nat) (hb : 1 ≤ b) (hl : 1 ≤ l) : Pr[schemaGen b s l succeeds] = 1 :=
  SureF.sok_genTypeEnvF_decl true true true true true b s l hb hl

/-- **Sparse hierarchies are logarithmic.** In a schema generated in the sparse mode, a standard
entity type has on average at most `ln l` ancestors, `l` the leaf size (`H_l - 1`, the `l`-th
harmonic number less one, exactly when all `l` types are standard). -/
theorem sparse_mean_ancestors (b s l : Nat) :
    𝔼[(m, Γ) ← schemaGen b s l : .ofReal (meanAncestors Γ) | m = .sparse ∧ hierarchy Γ ≠ []]
      ≤ .ofReal (Real.log l) := by
  refine ENNReal.div_le_of_le_mul ?_
  have h := SureF.genTypeEnvF_sparse_mean true true true true b s l
  have hG : SureF.Gh l ≤ .ofReal (Real.log l) := by
    rcases Nat.eq_zero_or_pos l with rfl | hl
    · simp [SureF.Gh]
    · exact SureF.Gh_le_log l hl
  refine le_trans ?_ (mul_le_mul' hG le_rfl)
  convert h using 2
  · funext ⟨m, Γ⟩
    simp only [Set.indicator, Set.mem_ofPred_eq, meanAncestors_eqF]
    by_cases hr : m = .sparse
    · by_cases hh : hierarchy Γ = []
      · simp only [hierarchy] at hh
        simp [hr, hh, SureF.meanAnc, ancStatsF_eq]
      · simp [hr, hh]
    · simp [hr]
  · simp only [prob, hierarchy, ancStatsF_eq, Nat.one_le_iff_ne_zero, ne_eq, List.length_eq_zero_iff]

/-- **The condition is met.** With a request environment in the budget, at every large enough size
and leaf size, a schema is generated in the sparse mode with a standard entity type with positive
probability. -/
theorem sparse_hierarchy_possible (b : Nat) (hb : 1 ≤ b) : ∃ k, ∀ s l, k ≤ s → k ≤ l →
    Pr[(m, Γ) ← schemaGen b s l : m = .sparse ∧ hierarchy Γ ≠ []] ≠ 0 := by
  obtain ⟨k, hk⟩ := SureF.genTypeEnvF_sparse_pos b hb
  refine ⟨k, fun s l hs hl => ?_⟩
  unfold prob
  convert hk s l hs hl using 2
  ext ⟨m, Γ⟩
  simp only [Set.mem_ofPred_eq, hierarchy, ancStatsF_eq, Nat.one_le_iff_ne_zero, ne_eq,
    List.length_eq_zero_iff]

theorem seven_fifteen : (7 / 22 : ℝ≥0∞) + 15 / 22 = 1 := by
  rw [ENNReal.div_add_div_same, show (7 : ℝ≥0∞) + 15 = 22 by norm_num,
    ENNReal.div_self (by norm_num) (by norm_num)]

/-- **Schemas are varied.** With a budget of at least two and a leaf size of at least one, a generated
schema has at least two entity types and two request environments at least `7/22` as often as it has
two entity types. -/
theorem schema_varied (b s l : Nat) (hb : 2 ≤ b) (hl : 1 ≤ l) :
    Pr[(_, Γ) ← schemaGen b s l : 2 ≤ Γ.schema.environments.length ∧ 2 ≤ Γ.ets.toList.length] ≥
      7 / 22 * Pr[(_, Γ) ← schemaGen b s l : 2 ≤ Γ.ets.toList.length] := by
  have h := SureF.genTypeEnvF_varied b s l hb hl
  unfold MeanLeW at h
  set g := schemaGen b s l
  set P := Pr[(_, Γ) ← g : 2 ≤ Γ.schema.environments.length ∧ 2 ≤ Γ.ets.toList.length]
  set T := Pr[(_, Γ) ← g : 2 ≤ Γ.ets.toList.length]
  have hT : T = sexpect g (fun p => if 2 ≤ p.2.ets.toList.length then 1 else 0) := by
    simp only [T, prob, sprob]; congr 1; funext ⟨m, Γ⟩; simp [Set.indicator]
  have hsplit : T = P + sexpect g (fun p =>
      if 2 ≤ p.2.ets.toList.length ∧ p.2.schema.environments.length < 2 then 1 else 0) := by
    rw [hT]
    simp only [P, prob, sprob]
    rw [← sexpect_add]
    congr 1; funext ⟨m, Γ⟩
    by_cases h₁ : 2 ≤ Γ.ets.toList.length <;> rcases Nat.lt_or_ge Γ.schema.environments.length 2 with h₂ | h₂
    · simp [Set.indicator, h₁, h₂, Nat.not_le.mpr h₂]
    · simp [Set.indicator, h₁, h₂, Nat.not_lt.mpr h₂]
    · simp [Set.indicator, h₁]
    · simp [Set.indicator, h₁]
  have hT1 : T ≤ 1 := prob_le_one _ _
  have hfin : 15 / 22 * T ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num)) (ne_top_of_le_ne_top one_ne_top hT1)
  rw [← hT] at h
  rw [ge_iff_le]
  refine (ENNReal.add_le_add_iff_right hfin).mp ?_
  calc 7 / 22 * T + 15 / 22 * T = T := by rw [← add_mul, seven_fifteen, one_mul]
    _ = P + _ := hsplit
    _ ≤ P + 15 / 22 * T := by gcongr

/-- **The condition is met.** With a request environment in the budget, at every large enough size
and leaf size, a schema has two entity types with positive probability. -/
theorem schema_two_types_possible (b : Nat) (hb : 1 ≤ b) : ∃ k, ∀ s l, k ≤ s → k ≤ l →
    Pr[(_, Γ) ← schemaGen b s l : 2 ≤ Γ.ets.toList.length] ≠ 0 := by
  obtain ⟨k, hk⟩ := SureF.genTypeEnvF_two_types_pos b hb
  exact ⟨k, fun s l hs hl => by unfold prob; convert hk s l hs hl using 2⟩

/-- **Schemas are varied, conditionally.** Given two entity types (which `schema_two_types_possible`
makes likely at large sizes), two request environments with probability at least `7/22`. -/
theorem schema_varied_given (b s l : Nat) (hb : 2 ≤ b) (hl : 1 ≤ l)
    (hT : Pr[(_, Γ) ← schemaGen b s l : 2 ≤ Γ.ets.toList.length] ≠ 0) :
    Pr[(_, Γ) ← schemaGen b s l : 2 ≤ Γ.schema.environments.length | 2 ≤ Γ.ets.toList.length]
      ≥ 7 / 22 := by
  rw [ge_iff_le, condProb, ENNReal.le_div_iff_mul_le (.inl hT)
    (.inl (ne_top_of_le_ne_top one_ne_top (prob_le_one _ _)))]
  refine le_trans (schema_varied b s l hb hl) (le_of_eq ?_)
  unfold prob; congr 1; ext ⟨m, Γ⟩; simp only [Set.mem_ofPred_eq, and_comm]

/-- **Expression depth is linear.** A generated expression is at most `n (l + 1) (l + 2)` deeper than
the capabilities in scope, that is, than the attribute checks that enclose it. -/
theorem expr_depth (decl : EntityCheck) (syn : SyntaxCheck) (c : Capabilities) (Γ : TypeEnv) (τ : CedarType) (n l : Nat)
    (e : Expr) (c' : Capabilities) (h : (e, c') ∈ supp (exprGen decl syn c Γ τ n l)) :
    exprDepth e ≤ n * ((l + 1) * (l + 2)) + capsDepth c :=
  hasType_instance_gen_depth (decl := decl) (syn := syn) (env := Γ) (ty := τ) (cout := c') h

end Cedar.Validation.Relational.Claims
