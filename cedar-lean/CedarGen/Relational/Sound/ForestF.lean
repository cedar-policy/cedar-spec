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

import CedarGen.Relational.SchemaGenFClosure
import CedarGen.Relational.SchemaGenFThm

/-! # Sparse hierarchies are forests

In the sparse mode an entity type draws at most one parent; with `closed`, the hierarchy is then
closed, so each entity type's ancestors are none, or one parent `p` together with `p`'s own
ancestors (`closeAll_forest`). Stated on the relation, then on the derived generator's outputs
through its soundness. -/

namespace Cedar.Validation.Relational.SchemaGen

open Cedar.Spec Cedar.Data Cedar.Validation Specimen.Correctness

/-- None, or one parent `p` and exactly `p`'s ancestors besides: a node of a forest, `ancs` giving
each entity type's ancestors. -/
def ForestNode (ancs : EntityType → List EntityType) (a : List EntityType) : Prop :=
  a = [] ∨ ∃ p ∈ a, ∀ x, x ∈ a ↔ x = p ∨ x ∈ ancs p

/-- The modes that draw at most one parent. -/
def OneParent : HierMode → Prop
  | .sparse | .chain => True
  | _ => False

theorem EntsF.sparse_one {m e d i r ks sks eks ats seen seenStd kinds ents}
    (h : EntsF m e d i r ks sks eks ats seen seenStd kinds ents) (hr : OneParent r) :
    ∀ q ∈ ents, entAncs q.2 = [] ∨ ∃ p, entAncs q.2 = [p] := by
  induction h with
  | nil => simp
  | std _ _ _ _ _ _ _ _ hpar _ _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · show (Cedar.Data.Set.mk _).elts = [] ∨ ∃ p, (Cedar.Data.Set.mk _).elts = [p]
      simp only [Cedar.Data.Set.elts]
      cases hpar
      case sparse hp =>
        rcases PickET.cases hp with h | ⟨p, -, h⟩ <;> rw [h]
        · exact .inl rfl
        · exact .inr ⟨p, rfl⟩
      case chainPick hp =>
        rcases PickET.cases hp with h | ⟨p, -, h⟩ <;> rw [h]
        · exact .inl rfl
        · exact .inr ⟨p, rfl⟩
      case chainLast => exact .inr ⟨_, rfl⟩
      case flat => exact .inl rfl
      all_goals exact absurd hr (by simp [OneParent])
    · exact ih q hq
  | enum _ _ _ _ _ _ _ _ ih =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact .inl rfl
    · exact ih q hq

theorem EntsAll.sparse_forest {m e d i r sk ents} (h : EntsAll m e d true i r sk ents) (hr : OneParent r)
    {a} (hsk : SkelInv m a i sk) :
    ∀ q ∈ ents, ForestNode (lookupAncs entAncs ents) (entAncs q.2) := by
  cases h
  case mk pre hpre hclose =>
    have hk : ∀ p ∈ sk.kinds, p.1 ∈ sk.ks := fun p hp => by
      rw [← hsk.kinds_keys]; exact List.mem_map.mpr ⟨p, hp, rfl⟩
    have hnd : (pre.map Prod.fst).Nodup := by
      rw [(hpre.ok (by simp) hk).1, hsk.kinds_keys]; exact hsk.ks_nodup
    cases hclose with
    | closeS => exact closeAll_forest setsAncs_ent true hnd (hpre.sparse_one hr)
    | closeA => exact closeAll_forest setsAncs_ent false hnd (hpre.sparse_one hr)

/-- **Sparse and chain hierarchies, for the generator.** With `closed`, a schema the derived
generator produces in the sparse or chain mode has a forest for its entity hierarchy: each entity
type's ancestors are none, or one parent followed by the parent's own ancestors. -/
theorem genTypeEnvF_instance_sparse_forest (m a e d i : Bool) (b s l : Nat) (r : HierMode)
    (hr : OneParent r) (env : TypeEnv)
    (h : Produces (BacktrackGenFor.gen
      (P := fun p : HierMode × TypeEnv => GenTypeEnvF m a e d true i p.1 b p.2) (G := SGen) s l)
      (r, env)) :
    ∀ q ∈ env.ets.toList, ForestNode (lookupAncs entAncs env.ets.toList) (entAncs q.2) := by
  match genTypeEnvF_instance_generated m a e d true i b s l r env h with
  | .decl _ _ _ _ _ _ _ ents _ _ _ _ hsk hents _ => exact hents.sparse_forest hr hsk.inv
  | .free _ _ _ _ _ _ _ ents _ _ _ _ hsk hents _ _ => exact hents.sparse_forest hr hsk.inv

end Cedar.Validation.Relational.SchemaGen

#print axioms Cedar.Validation.Relational.SchemaGen.genTypeEnvF_instance_sparse_forest
