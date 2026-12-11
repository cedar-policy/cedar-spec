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

import Cedar.TPE.Input
import Cedar.Spec
import Cedar.Validation
import Cedar.Thm.Validation

/-!
This file defines theorems related to the inputs of TPE.
-/

namespace Cedar.Thm

open Cedar.TPE
open Cedar.Spec
open Cedar.Validation
open Cedar.Thm

theorem decide_eq_implies_eq {α} [DecidableEq α] {y : α} :
  ∀ x, decide (x = y) → x = y := by
      simp only [decide_eq_true_eq, imp_self, implies_true]

inductive PartialIsValid {α} (p : α → Prop) (o : Option α) : Prop
  | some (x : α) (heq : o = .some x) (h : p x) :
    PartialIsValid p o
  | none (heq : o = .none) :
    PartialIsValid p o

@[simp]
theorem PartialIsValid.some_inv {p : α → Prop} {x : α} :  (PartialIsValid p (.some x)) ↔ p x := by
  constructor
  · intro h
    cases h with
    | some y heq hy => simp only [Option.some.injEq] at heq; subst heq; exact hy
    | none heq => simp at heq
  · exact some _ rfl

theorem partial_is_valid_rfl {f : α → Bool} {p : α → Prop} {o : Option α} :
  (∀ x, f x = true → p x) → partialIsValid o f → PartialIsValid p o
:= by
  intro h₁ h₂
  cases o with
  | none => exact .none rfl
  | some x =>
    simp only [partialIsValid, Option.map_some, Option.getD_some] at h₂
    exact .some x rfl (h₁ x h₂)

/-- What the partial attribute state `s` claims about a concrete lookup result.-/
inductive AttrStateConsistent : AttrState → Option Value → Prop where
  | value {v : Value} :
    AttrStateConsistent (.value v) (.some v)
  | partialRecord {r : PartialRecord} {m : Data.Map Attr Value}
    (hrwf : r.attrs.WellFormed) (hmwf : m.WellFormed)
    (h : ∀ a, AttrStateConsistent (r.attr a) (m.find? a)) :
    AttrStateConsistent (.partialRecord r) (.some (.record m))
  | present {v : Value} :
    AttrStateConsistent .present (.some v)
  | absent :
    AttrStateConsistent .absent .none
  | unknown {o : Option Value} :
    AttrStateConsistent .unknown o

attribute [simp] AttrStateConsistent.value AttrStateConsistent.present AttrStateConsistent.absent
  AttrStateConsistent.unknown

def PartialRecordConsistent (r : PartialRecord) (m : Data.Map Attr Value) : Prop :=
  ∀ a, AttrStateConsistent (r.attr a) (m.find? a)

theorem AttrStateConsistent.value_inv {v : Value} {o : Option Value}
  (h : AttrStateConsistent (.value v) o) : o = .some v
:= by cases h; rfl

theorem AttrStateConsistent.absent_inv {o : Option Value}
  (h : AttrStateConsistent .absent o) : o = .none
:= by cases h; rfl

theorem AttrStateConsistent.partialRecord_inv {r : PartialRecord} {o : Option Value}
  (h : AttrStateConsistent (.partialRecord r) o) :
  ∃ m, o = .some (.record m) ∧ r.attrs.WellFormed ∧ m.WellFormed ∧ PartialRecordConsistent r m
:= by cases h; simp_all [PartialRecordConsistent]

theorem AttrStateConsistent.exists_inv {s : AttrState} {o : Option Value}
  (hs : s.exists? = true) (h : AttrStateConsistent s o) : ∃ v, o = .some v
:= by cases h <;> simp_all [AttrState.exists?]

def RequestRefines (req : Request) (preq : PartialRequest) : Prop :=
  PartialIsValid (· = req.principal) preq.principal.asEntityUID ∧
  req.action = preq.action ∧
  PartialIsValid (· = req.resource) preq.resource.asEntityUID  ∧
  AttrStateConsistent (.partialRecord preq.context) (.some (.record req.context)) ∧
  preq.principal.ty = req.principal.ty ∧
  preq.resource.ty = req.resource.ty

def EntitiesRefine (es : Entities) (pes : PartialEntities) : Prop :=
   ∀ a e₂, pes.find? a = some e₂ → (∃ e₁, es.find? a = some e₁ ∧
    PartialRecordConsistent e₂.attrs e₁.attrs ∧
    PartialIsValid (· = e₁.ancestors) e₂.ancestors  ∧
    PartialRecordConsistent e₂.tags e₁.tags)

theorem find?_map_values_with_key {α β γ} [DecidableEq α] {m : Data.Map α β} {f : α → β → γ} {k : α} :
  (Data.Map.mk (m.toList.map λ (k, v) => (k, f k v))).find? k = (m.find? k).map (f k)
:= by
  rw [Data.Map.find?_eq_toList_find?, Data.Map.find?_eq_toList_find? m]
  simp only [Data.Map.toList_mk_id, List.find?_map, Function.comp_def]
  cases hf : m.toList.find? (·.fst == k) with
  | none => simp
  | some kv =>
    obtain rfl : kv.fst = k := by simpa using List.find?_some hf
    simp

/--
Every record in `m`, at any depth through record attributes, is a well-formed map. Folding a
partial record back into a value (`asValues?`) always builds a well-formed map, so it can only give
back a concrete record that is well-formed.
-/
inductive RecordsWF : Data.Map Attr Value → Prop where
  | mk {m : Data.Map Attr Value} (hwf : m.WellFormed)
    (h : ∀ k m', m.find? k = .some (.record m') → RecordsWF m') : RecordsWF m

theorem RecordsWF.wf {m : Data.Map Attr Value} (h : RecordsWF m) : m.WellFormed := by
  cases h; assumption

theorem RecordsWF.find? {m m' : Data.Map Attr Value} {k : Attr}
  (h : RecordsWF m) (hf : m.find? k = .some (.record m')) : RecordsWF m'
:= by cases h with | mk _ h => exact h k m' hf

/--
What `close_refines` needs of the concrete inputs: their records are well-formed at every depth.
Only the entities that the partial store lists matter.
-/
def ConcreteRecordsWF (req : Request) (es : Entities) (pes : PartialEntities) : Prop :=
  RecordsWF req.context ∧
  ∀ uid d, es.find? uid = .some d → (pes.find? uid).isSome →
    RecordsWF d.attrs ∧ ∀ m, .record m ∈ d.tags.values → RecordsWF m

/-- A check made on every entry of `r.toList.attach₂` holds of each entry `find?` returns. -/
theorem attach₂_all_find? {α} [SizeOf α] {r : Data.Map Attr α} {k : Attr} {s : α}
  {p : { x : Attr × α // sizeOf x.snd < 1 + sizeOf r.toList } → Bool}
  (h : r.toList.attach₂.all p = true) (hf : r.find? k = .some s) :
  p ⟨(k, s), List.sizeOf_snd_lt_sizeOf_list (Data.Map.find?_mem_toList hf)⟩ = true
:= List.all_eq_true.mp h _ (List.mem_attach₂_iff.mpr (Data.Map.find?_mem_toList hf))

mutual

theorem partial_record_consistent_of_consistentWith {r : PartialRecord} {m : Data.Map Attr Value}
  (h : r.consistentWith m = true) : PartialRecordConsistent r m
:= by
  intro a
  rw [PartialRecord.consistentWith, Bool.and_eq_true] at h
  cases hf : r.attrs.find? a with
  | none =>
    simp only [PartialRecord.attr, hf, Option.getD_none]
    cases hc : r.closed
    · simp
    · -- a closed record lists every attribute `m` has
      cases hm : m.find? a with
      | none => simp
      | some v =>
        have h₂ : ∀ kv ∈ m.toList, r.attrs.contains kv.fst = true := by simpa [hc] using h.2
        have := h₂ (a, v) (Data.Map.find?_mem_toList hm)
        simp [Data.Map.contains, hf] at this
  | some s =>
    have := Data.Map.sizeOf_lt_of_find? hf
    simp only [PartialRecord.attr, hf, Option.getD_some]
    exact attr_state_consistent_of_consistentWith (attach₂_all_find? h.1 hf)
termination_by sizeOf r
decreasing_by
  rcases r with ⟨⟨_⟩, _⟩
  simp only [PartialRecord.mk.sizeOf_spec, Data.Map.mk.sizeOf_spec] at *
  omega

theorem attr_state_consistent_of_consistentWith {s : AttrState} {o : Option Value}
  (h : s.consistentWith o = true) : AttrStateConsistent s o
:= by
  rw [AttrState.consistentWith.eq_def] at h
  split at h <;> simp only [Bool.and_eq_true, beq_iff_eq, Bool.false_eq_true] at h
  case h_2 =>
    exact .partialRecord (Data.Map.wellFormed_correct.mp h.1.1)
      (Data.Map.wellFormed_correct.mp h.1.2) (partial_record_consistent_of_consistentWith h.2)
  all_goals simp_all
termination_by sizeOf s

end

/-- Concrete request `req` and entities `es` refine their partial counterparts
`peq` and `pes`.
-/
def RequestAndEntitiesRefine (req : Request) (es : Entities) (preq : PartialRequest) (pes : PartialEntities) : Prop :=
  RequestRefines req preq ∧ EntitiesRefine es pes

theorem validatePartialRequest_ok_environment? {schema : Schema} {req : PartialRequest} {env : TypeEnv} :
  validatePartialRequest schema req = .ok env →
  schema.environment? req.principal.ty req.resource.ty req.action = .some env
:= by
  intro h
  simp only [validatePartialRequest] at h
  split at h
  · rename_i env' heq
    split at h <;> try contradiction
    simp only [Except.ok.injEq] at h
    simp [h, heq]
  · contradiction

theorem entitiesIsConsistent_implies_refines {es : Entities} {pes : PartialEntities} :
  entitiesIsConsistent es pes → EntitiesRefine es pes
:= by
  intro h uid data₂ hᵢ
  replace hᵢ := Data.Map.find?_mem_toList hᵢ
  simp only [entitiesIsConsistent, List.all_eq_true, Prod.forall] at h
  specialize h uid data₂ hᵢ
  split at h <;> simp only [Bool.false_eq_true, Bool.and_eq_true] at h
  rcases h with ⟨⟨h₂₁, h₂₂⟩, h₂₃⟩
  rename_i data₁ heq
  exists data₁
  and_intros
  · exact heq
  · exact partial_record_consistent_of_consistentWith h₂₁
  · exact partial_is_valid_rfl decide_eq_implies_eq h₂₂
  · exact partial_record_consistent_of_consistentWith h₂₃

theorem requestIsConsistent_implies_refines {req : Request} {preq : PartialRequest} :
  requestIsConsistent req preq →
  RequestRefines req preq
:= by
  intro h₁
  simp only [requestIsConsistent, Bool.and_eq_true, decide_eq_true_eq] at h₁
  obtain ⟨⟨⟨⟨⟨h_pty, h_rty⟩, h₁₁⟩, h₁₂⟩, h₁₃⟩, h₁₄⟩ := h₁
  and_intros
  · exact partial_is_valid_rfl decide_eq_implies_eq h₁₁
  · exact h₁₂
  · exact partial_is_valid_rfl decide_eq_implies_eq h₁₃
  · exact attr_state_consistent_of_consistentWith h₁₄
  · exact h_pty
  · exact h_rty

/--
Requests and entities that pass `isValidAndConsistent` satisfy `RequestAndEntitiesRefine`, once the
schema is applied to them as TPE does.
-/
theorem consistent_checks_ensure_refinement {schema : Schema} {req : Request} {es : Entities} {preq : PartialRequest} {pes : PartialEntities} {env : TypeEnv}
  (henv : schema.environment? preq.principal.ty preq.resource.ty preq.action = .some env) :
  isValidAndConsistent schema req es preq pes = .ok () →
  RequestAndEntitiesRefine req es (preq.close env) (pes.close env.ets)
:= by
  intro h
  simp only [isValidAndConsistent] at h
  split at h <;> try cases h
  rename_i env' heq
  obtain rfl : env' = env :=
    Option.some.inj ((validatePartialRequest_ok_environment? heq).symm.trans henv)
  rcases do_eq_ok₂ h with ⟨h₁, h₂⟩
  constructor
  case _ =>
    have h_consistent : requestIsConsistent req (preq.close env') := by
      simp only [isValidAndConsistent.requestIsValidAndConsistent] at h₁
      split at h₁ <;> simp_all
    exact requestIsConsistent_implies_refines h_consistent
  case _ =>
    have h₃ : isValidAndConsistent.entitiesIsValidAndConsistent es pes env' = .ok ()
    := by
      simp only [isValidAndConsistent.envIsWellFormed, bind, Except.bind] at h₂
      split at h₂ <;> simp_all
    have h_consistent : entitiesIsConsistent es (pes.close env'.ets) := by
      simp only [isValidAndConsistent.entitiesIsValidAndConsistent] at h₃
      split at h₃ <;> simp_all
    exact entitiesIsConsistent_implies_refines h_consistent

end Cedar.Thm
