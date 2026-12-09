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

public import Cedar.Thm.Validation.Relational.Lemmas
public import Cedar.Thm.Validation.Typechecker.LUB
public import Cedar.Validation.Relational.Assumptions
import Batteries.Data.List.Lemmas
import all Cedar.Data.List
import all Cedar.Data.Map
import all Cedar.Data.Set
import all Cedar.Spec.Entities
import all Cedar.Spec.Policy
import all Cedar.Spec.Value
import all Cedar.Validation.Subtyping
import all Cedar.Validation.Typechecker
import all Cedar.Validation.TypedExpr
import all Cedar.Validation.Types
import all Cedar.Validation.Validator

/-! # Soundness of the relational typing spec

Every `HasType` derivation is a successful run of `typeOf` (`hasType_sound`), with the output
capabilities equal up to `CapsEquiv`. -/

@[expose] public section

namespace Cedar.Validation.Relational

open Cedar.Spec
open Cedar.Data
open Cedar.Validation

/-! ## `EnvAssumptions` read through lookups -/

theorem entitySchemaWf_iff {env : TypeEnv} {l : List (EntityType × EntitySchemaEntry)} :
    EntitySchemaWf env l ↔ ∀ p ∈ l, TyWf (.record p.2.attrs) ∧ TypeValid env (.record p.2.attrs) ∧
      TagsWf env p.2.tags? :=
  list_rel_iff_forall .nil fun (_, _) _ =>
    ⟨fun (.cons _ _ _ ha hv ht hl) => ⟨⟨ha, hv, ht⟩, hl⟩,
      fun ⟨⟨ha, hv, ht⟩, hl⟩ => .cons _ _ _ ha hv ht hl⟩

theorem find?_eq_some_of_mem_nodup {α β} [BEq α] [LawfulBEq α] {l : List (α × β)} {k : α} {v : β}
    (hnd : (l.map Prod.fst).Nodup) (hm : (k, v) ∈ l) :
    (Map.mk l).find? k = some v := by
  simp only [Map.find?, Map.toList]
  induction l with
  | nil => exact nomatch hm
  | cons p l ih =>
    obtain ⟨k', v'⟩ := p
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.1 hm with h | h
    · cases h; simp
    · have hne : k' ≠ k := fun he => hnd.1 ⟨(k, v), h, he ▸ rfl⟩
      have hb : (k' == k) = false := beq_false_of_ne hne
      simp only [List.find?_cons, hb]
      exact ih hnd.2 h

theorem entitySchemaWf_of_find? {env : TypeEnv} {ets : EntitySchema} {ety : EntityType}
    {e : EntitySchemaEntry} (h : EntitySchemaWf env ets.toList) (hf : ets.find? ety = some e) :
    TyWf (.record e.attrs) ∧ TypeValid env (.record e.attrs) ∧ TagsWf env e.tags? :=
  entitySchemaWf_iff.1 h (ety, e) (Map.find?_mem_toList hf)

private theorem EnvAssumptions.attrs_wf {env : TypeEnv} (hwf : EnvAssumptions env) {ety rty}
    (h : EntitySchema.attrs? env.ets ety = some rty) :
    TyWf (.record rty) ∧ TypeValid env (.record rty) := by
  simp only [EntitySchema.attrs?, Option.map_eq_some_iff] at h
  obtain ⟨e, hf, rfl⟩ := h
  exact (entitySchemaWf_of_find? hwf.ets_wf hf).imp_right And.left

private theorem EnvAssumptions.tags_wf {env : TypeEnv} (hwf : EnvAssumptions env) {ety ty}
    (h : EntitySchema.tags? env.ets ety = some (some ty)) : TyWf ty ∧ TypeValid env ty := by
  simp only [EntitySchema.tags?, Option.map_eq_some_iff] at h
  obtain ⟨e, hf, ht⟩ := h
  have h3 := (entitySchemaWf_of_find? hwf.ets_wf hf).2.2
  rw [ht] at h3
  cases h3 with | some _ h h' => exact ⟨h, h'⟩

theorem EnvAssumptions.attrs_tyWf {env : TypeEnv} (hwf : EnvAssumptions env) {ety rty}
    (h : EntitySchema.attrs? env.ets ety = some rty) : TyWf (.record rty) :=
  (hwf.attrs_wf h).1

theorem EnvAssumptions.attrs_typeValid {env : TypeEnv} (hwf : EnvAssumptions env) {ety rty}
    (h : EntitySchema.attrs? env.ets ety = some rty) : TypeValid env (.record rty) :=
  (hwf.attrs_wf h).2

theorem EnvAssumptions.tags_tyWf {env : TypeEnv} (hwf : EnvAssumptions env) {ety ty}
    (h : EntitySchema.tags? env.ets ety = some (some ty)) : TyWf ty :=
  (hwf.tags_wf h).1

theorem EnvAssumptions.tags_typeValid {env : TypeEnv} (hwf : EnvAssumptions env) {ety ty}
    (h : EntitySchema.tags? env.ets ety = some (some ty)) : TypeValid env ty :=
  (hwf.tags_wf h).2

/-- `EnvAssumptions` from its properties read through `attrs?` and `tags?` lookups. -/
theorem EnvAssumptions.ofLookups {env : TypeEnv}
    (ets_keys_nodup : (env.ets.toList.map Prod.fst).Nodup)
    (acts_keys_nodup : (env.acts.toList.map Prod.fst).Nodup)
    (attrs_tyWf : ∀ {ety rty}, EntitySchema.attrs? env.ets ety = some rty → TyWf (.record rty))
    (tags_tyWf : ∀ {ety ty}, EntitySchema.tags? env.ets ety = some (some ty) → TyWf ty)
    (context_tyWf : TyWf (.record env.reqty.context))
    (attrs_typeValid :
      ∀ {ety rty}, EntitySchema.attrs? env.ets ety = some rty → TypeValid env (.record rty))
    (tags_typeValid :
      ∀ {ety ty}, EntitySchema.tags? env.ets ety = some (some ty) → TypeValid env ty)
    (reqty_valid :
      ValidEntityType env.reqty.principal env.ets env.acts ∧
      ValidEntityType env.reqty.resource env.ets env.acts ∧
      ValidEntityType env.reqty.action.ty env.ets env.acts ∧
      TypeValid env (.record env.reqty.context)) :
    EnvAssumptions env where
  ets_keys_nodup := ets_keys_nodup
  acts_keys_nodup := acts_keys_nodup
  ets_wf := by
    refine entitySchemaWf_iff.2 fun ⟨ety, e⟩ hm => ?_
    have hf : env.ets.find? ety = some e := find?_eq_some_of_mem_nodup ets_keys_nodup hm
    have ha : EntitySchema.attrs? env.ets ety = some e.attrs := by
      simp only [EntitySchema.attrs?, hf, Option.map_some]
    refine ⟨attrs_tyWf ha, attrs_typeValid ha, ?_⟩
    cases ht : e.tags? with
    | none => exact .none
    | some ty =>
      have htg : EntitySchema.tags? env.ets ety = some (some ty) := by
        simp only [EntitySchema.tags?, hf, Option.map_some, ht]
      exact .some ty (tags_tyWf htg) (tags_typeValid htg)
  context_tyWf := context_tyWf
  reqty_valid := reqty_valid

/-! ## Foundational lemmas about the auxiliary relations

These are self-contained (no induction over `HasType`) and establish that each
structural relation faithfully mirrors the function it replaces. -/

/-- `PrimNeq` faithfully witnesses primitive disequality. -/
theorem primNeq_ne {p₁ p₂ : Prim} (h : PrimNeq p₁ p₂) : p₁ ≠ p₂ := by
  cases h <;> simp_all

/-- `BoolTypeNeq` faithfully witnesses `BoolType` disequality. -/
theorem boolTypeNeq_ne {b₁ b₂ : BoolType} (h : BoolTypeNeq b₁ b₂) : b₁ ≠ b₂ := by
  cases h <;> simp

/-- Membership in `capIntersect` is membership in both operands. -/
theorem capIntersect_mem (c₁ c₂ : Capabilities) (k : Expr × Key) :
    k ∈ capIntersect c₁ c₂ ↔ k ∈ c₁ ∧ k ∈ c₂ := by
  obtain ⟨ke, kk⟩ := k
  simp only [capIntersect, List.mem_filter, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  grind

/-- `capIntersect` is set-equivalent to the functional `∩`. -/
theorem capIntersect_capsEquiv_inter (c₁ c₂ : Capabilities) :
    CapsEquiv (capIntersect c₁ c₂) (c₁ ∩ c₂) := by
  intro k
  rw [capIntersect_mem c₁ c₂ k, List.mem_inter_iff]

/-- `SetContains` is exactly list membership on the underlying elements. -/
theorem setContains_mem {α} [BEq α] {x : α} {s : Set α} (h : SetContains x s) :
    x ∈ s.elts := by
  induction h with
  | here => simp [Set.elts]
  | there _ _ _ ih => simp only [Set.elts] at *; exact List.mem_cons_of_mem _ ih

/-! ## Structural map/set membership ↔ lookup

`MapContains`/`SetContains` mirror `Map.find?`/`Set.contains`. The `find?`
direction needs the map to have distinct keys, which `EnvAssumptions` supplies. -/

/-- `MapContains` implies the pair is in the underlying list (well-formedness free). -/
theorem mapContains_mem {α β : Type} {k : α} {v : β} {m : Map α β} (h : MapContains k v m) :
    (k, v) ∈ m.toList := by
  induction h with
  | here => simp [Map.toList]
  | there _ _ _ _ ih => exact List.mem_cons_of_mem _ ih

/-- Converse of `mapContains_mem`: list membership rebuilds a `MapContains` witness. -/
theorem mem_toList_mapContains {α β : Type} {k : α} {v : β} {m : Map α β}
    (h : (k, v) ∈ m.toList) : MapContains k v m := by
  obtain ⟨l⟩ := m
  simp only [Map.toList] at h
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨k', v'⟩ := hd
    rcases List.mem_cons.mp h with heq | hmem
    · simp only [Prod.mk.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact MapContains.here _ _ _
    · exact MapContains.there _ _ _ _ _ (ih hmem)

/-- On a map with duplicate-free keys, `MapContains` agrees with `find?`. -/
theorem mapContains_find?_nodup {α β : Type} [BEq α] [LawfulBEq α]
    {k : α} {v : β} {m : Map α β}
    (h : MapContains k v m) (hnd : (m.toList.map Prod.fst).Nodup) :
    m.find? k = some v := by
  induction h with
  | here rest => simp [Map.find?, Map.toList]
  | there k' v' rest hmc ih =>
    simp only [Map.toList, List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hnotin, hnd'⟩ := hnd
    have hkin : k ∈ rest.map Prod.fst :=
      List.mem_map.mpr ⟨(k, v), by simpa only [Map.toList] using mapContains_mem hmc, rfl⟩
    have hne : (k' == k) = false := by
      rw [beq_eq_false_iff_ne]; exact fun heq => hnotin (heq ▸ hkin)
    have hih := ih hnd'
    simp only [Map.find?, Map.toList, List.find?_cons, hne] at hih ⊢
    exact hih

/-- `MapNotContainsKey` mirrors `find? = none`. -/
theorem mapNotContainsKey_find? {α β : Type} [DecidableEq α] [BEq α] [LawfulBEq α]
    {k : α} {m : Map α β} (h : MapNotContainsKey k m) : m.find? k = none := by
  induction h with
  | empty => simp [Map.find?, Map.toList]
  | skip k' v' rest hne hrec ih =>
    have : (k' == k) = false := by rw [beq_eq_false_iff_ne]; exact fun heq => hne heq.symm
    simp only [Map.find?, Map.toList, List.find?_cons, this] at ih ⊢
    exact ih

/-- Converse of `setContains_mem`. -/
theorem mem_elts_setContains {α} {x : α} {s : Set α} (h : x ∈ s.elts) : SetContains x s := by
  obtain ⟨l⟩ := s
  simp only [Set.elts] at h
  induction l with
  | nil => simp at h
  | cons hd tl ih =>
    rcases List.mem_cons.mp h with rfl | hmem
    · exact SetContains.here _ _
    · exact SetContains.there _ _ _ (ih hmem)

/-- `SetContains` mirrors `Set.contains`. -/
theorem setContains_iff_contains {α} [DecidableEq α] {x : α} {s : Set α} :
    SetContains x s ↔ s.contains x = true := by
  constructor
  · intro h; simp only [Set.contains, List.elem_eq_mem, decide_eq_true_eq]; exact setContains_mem h
  · intro h; simp only [Set.contains, List.elem_eq_mem, decide_eq_true_eq] at h
    exact mem_elts_setContains h

/-- `CapTagMem` mirrors capability membership. -/
theorem capTagMem_iff {x e : Expr} {c : Capabilities} :
    CapTagMem x e c ↔ (x, Key.tag e) ∈ c := by
  constructor
  · intro h; induction h with
    | here => simp
    | there _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
  · intro h; induction c with
    | nil => simp at h
    | cons hd tl ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact CapTagMem.here _ _ _
      · obtain ⟨x', k'⟩ := hd; exact CapTagMem.there _ _ _ _ _ (ih hmem)

/-- `CapAttrMem` mirrors attribute-capability membership. -/
theorem capAttrMem_iff {x : Expr} {a : Attr} {c : Capabilities} :
    CapAttrMem x a c ↔ (x, Key.attr a) ∈ c := by
  constructor
  · intro h; induction h with
    | here => simp
    | there _ _ _ _ ih => exact List.mem_cons_of_mem _ ih
  · intro h; induction c with
    | nil => simp at h
    | cons hd tl ih =>
      rcases List.mem_cons.mp h with rfl | hmem
      · exact CapAttrMem.here _ _ _
      · obtain ⟨x', k'⟩ := hd; exact CapAttrMem.there _ _ _ _ _ (ih hmem)

/-! ## Least-upper-bound soundness

`Lub` mirrors `⊔`/`lub?`.  Mutual with `LubRecord`/`LubQualified`. -/

mutual

theorem lub_sound {t₁ t₂ t : CedarType} (h : Lub t₁ t₂ t) : (t₁ ⊔ t₂) = some t := by
  cases h with
  | boolSame b => simp [lub?, lubBool]
  | boolDiff b₁ b₂ hne => simp [lub?, lubBool, ite_eq_right (boolTypeNeq_ne hne)]
  | int => simp [lub?]
  | string => simp [lub?]
  | entity ety => simp [lub?]
  | ext xty => simp [lub?]
  | set s₁ s₂ s hs => simp [lub?, lub_sound hs]
  | record r₁ r₂ r hr => simp [lub?, lubRecord_sound hr]

theorem lubQualified_sound {q₁ q₂ q : QualifiedType} (h : LubQualified q₁ q₂ q) :
    lubQualifiedType q₁ q₂ = some q := by
  cases h with
  | optional t₁ t₂ t ht => simp [lubQualifiedType, lub_sound ht]
  | required t₁ t₂ t ht => simp [lubQualifiedType, lub_sound ht]

theorem lubRecord_sound {r₁ r₂ r : List (Attr × QualifiedType)} (h : LubRecord r₁ r₂ r) :
    lubRecordType r₁ r₂ = some r := by
  cases h with
  | nil => simp [lubRecordType]
  | cons k v₁ v₂ v a b c hq hr => simp [lubRecordType, lubQualified_sound hq, lubRecord_sound hr]

end

/-! ## `typeOf` capability congruence -/

/-- `hasAttrInRecord` reads capabilities only via `(x, .attr a) ∈ c`, so
    `≈`-equivalent capabilities give an identical result. -/
theorem hasAttrInRecord_capsEquiv {rty : RecordType} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} {b : Bool} (h : CapsEquiv c₁ c₂) :
    hasAttrInRecord rty x a c₁ b = hasAttrInRecord rty x a c₂ b := by
  unfold hasAttrInRecord
  simp only [h (x, .attr a)]

/-- `getAttrInRecord` reads capabilities only via `(x, .attr a) ∈ c`. -/
theorem getAttrInRecord_capsEquiv {ty : CedarType} {rty : RecordType} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} (h : CapsEquiv c₁ c₂) :
    getAttrInRecord ty rty x a c₁ = getAttrInRecord ty rty x a c₂ := by
  unfold getAttrInRecord
  simp only [h (x, .attr a)]

/-- `typeOfHasTag` reads capabilities only via `(x, .tag t) ∈ c`. -/
theorem typeOfHasTag_capsEquiv {ety : EntityType} {x t : Expr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfHasTag ety x t c₁ env = typeOfHasTag ety x t c₂ env := by
  unfold typeOfHasTag
  simp only [h (x, .tag t)]

/-- `typeOfGetTag` reads capabilities only via `(x, .tag t) ∈ c`. -/
theorem typeOfGetTag_capsEquiv {ety : EntityType} {x t : Expr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfGetTag ety x t c₁ env = typeOfGetTag ety x t c₂ env := by
  unfold typeOfGetTag
  simp only [h (x, .tag t)]

theorem typeOfBinaryApp_capsEquiv {op : BinaryOp} {ty₁ ty₂ : TypedExpr} {x₁ x₂ : Expr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c₁ env = typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c₂ env := by
  unfold typeOfBinaryApp
  simp only [typeOfHasTag_capsEquiv h, typeOfGetTag_capsEquiv h]

theorem typeOfHasAttr_capsEquiv {ty : TypedExpr} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfHasAttr ty x a c₁ env = typeOfHasAttr ty x a c₂ env := by
  unfold typeOfHasAttr
  simp only [hasAttrInRecord_capsEquiv h]

theorem typeOfGetAttr_capsEquiv {ty : TypedExpr} {x : Expr} {a : Attr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfGetAttr ty x a c₁ env = typeOfGetAttr ty x a c₂ env := by
  unfold typeOfGetAttr
  simp only [getAttrInRecord_capsEquiv h]

/-- The extended-`has` chain reads capabilities only through `typeOfHasAttr` and
    `typeOfGetAttr`, so its result is unchanged under `≈`-equivalent capabilities. -/
theorem typeOfExtHasAttr_capsEquiv {ty : TypedExpr} {x : Expr} {attrs : List Attr}
    {c₁ c₂ : Capabilities} {env : TypeEnv} (h : CapsEquiv c₁ c₂) :
    typeOfExtHasAttr ty x attrs c₁ env = typeOfExtHasAttr ty x attrs c₂ env := by
  induction attrs generalizing ty x c₁ c₂ with
  | nil => simp only [typeOfExtHasAttr]
  | cons a rest ih =>
    cases rest with
    | nil => simp only [typeOfExtHasAttr, typeOfHasAttr_capsEquiv h]
    | cons b rest' =>
      simp only [typeOfExtHasAttr, typeOfHasAttr_capsEquiv h]
      cases hhas : typeOfHasAttr ty x a c₂ env with
      | error e => rfl
      | ok r =>
        obtain ⟨tyHas, ci⟩ := r
        have hu : CapsEquiv (c₁ ∪ ci) (c₂ ∪ ci) := CapsEquiv.union h (CapsEquiv.refl ci)
        simp only [Except.bind_ok, typeOfGetAttr_capsEquiv hu, ih hu]

/-- `mapM` keeps a success when each element's success carries over from `f` to `g`. -/
private theorem mapM_ok_of_forall {α β ε} {f g : α → Except ε β} {xs : List α} {ys : List β}
    (hfg : ∀ x ∈ xs, ∀ {y}, f x = .ok y → g x = .ok y) (h : xs.mapM f = .ok ys) :
    xs.mapM g = .ok ys := by
  rw [List.mapM_ok_iff_forall₂] at h ⊢
  induction h with
  | nil => exact .nil
  | cons hr _ ih =>
    exact .cons (hfg _ List.mem_cons_self hr) (ih fun x hx => hfg x (List.mem_cons_of_mem _ hx))

/-- Capability-congruence for a `mapM` of `justType ∘ typeOf` (the `set`/`call`
    element pass): given per-element congruence, a successful run under `c₁`
    reruns identically under `≈`-equivalent `c₂`. -/
theorem typeOfList_capsEquiv {xs : List Expr} {c₁ c₂ : Capabilities} {env : TypeEnv}
    (ih : ∀ x ∈ xs, ∀ {tx : TypedExpr} {o : Capabilities}, typeOf x c₁ env = .ok (tx, o) →
            ∃ o', typeOf x c₂ env = .ok (tx, o') ∧ CapsEquiv o o') :
    ∀ {tys : List TypedExpr}, xs.mapM (fun x => justType (typeOf x c₁ env)) = .ok tys →
             xs.mapM (fun x => justType (typeOf x c₂ env)) = .ok tys := by
  refine mapM_ok_of_forall fun x hx t hj => ?_
  obtain ⟨⟨t, o⟩, hx1, rfl⟩ := except_map_eq_ok.mp hj
  obtain ⟨o', hx2, _⟩ := ih x hx hx1
  exact except_map_eq_ok.mpr ⟨_, hx2, rfl⟩

/-- Capability-congruence for the `record` element pass (`mapM₂`). -/
theorem typeOfRecordList_capsEquiv {axs : List (Attr × Expr)} {c₁ c₂ : Capabilities} {env : TypeEnv}
    (ih : ∀ ax ∈ axs, ∀ {tx : TypedExpr} {o : Capabilities}, typeOf ax.2 c₁ env = .ok (tx, o) →
            ∃ o', typeOf ax.2 c₂ env = .ok (tx, o') ∧ CapsEquiv o o') :
    ∀ {atys : List (Attr × TypedExpr)},
      axs.mapM (fun ax => (typeOf ax.2 c₁ env).map (fun r => (ax.1, r.1))) = .ok atys →
      axs.mapM (fun ax => (typeOf ax.2 c₂ env).map (fun r => (ax.1, r.1))) = .ok atys := by
  refine mapM_ok_of_forall fun ax hx t hj => ?_
  obtain ⟨⟨t, o⟩, hx1, rfl⟩ := except_map_eq_ok.mp hj
  obtain ⟨o', hx2, _⟩ := ih ax hx hx1
  exact except_map_eq_ok.mpr ⟨_, hx2, rfl⟩

/-- An `ok` result carries over to `≈`-equivalent output capabilities. -/
private theorem ok_capsEquiv {tx tx' : TypedExpr} {c c' o : Capabilities}
    (h : (ok tx c : ResultType) = .ok (tx', o)) (hc : CapsEquiv c c') :
    ∃ o', (ok tx c' : ResultType) = .ok (tx', o') ∧ CapsEquiv o o' := by
  obtain ⟨rfl, rfl⟩ := ok_inj h
  exact ⟨_, rfl, hc⟩

/-- A `do` step whose output capabilities the continuation ignores can be replaced by one
    producing the same typed expression. -/
private theorem bind_fst_ok {α} {r₁ r₂ : ResultType}
    {f₁ f₂ : TypedExpr × Capabilities → Except TypeError α} {v : α} (h : r₁ >>= f₁ = .ok v)
    (hr : ∀ {tx o}, r₁ = .ok (tx, o) → ∃ o', r₂ = .ok (tx, o') ∧ CapsEquiv o o')
    (hf : ∀ {tx o o'}, f₁ (tx, o) = .ok v → f₂ (tx, o') = .ok v) : r₂ >>= f₂ = .ok v := by
  obtain ⟨⟨tx, o⟩, h₁, h⟩ := do_eq_ok.mp h
  obtain ⟨o', h₂, _⟩ := hr h₁
  simp only [h₂, Except.bind_ok]
  exact hf h

theorem typeOf_capsEquiv {x : Expr} {c₁ c₂ : Capabilities} {env : TypeEnv}
    {tx : TypedExpr} {o₁ : Capabilities}
    (h : CapsEquiv c₁ c₂) (h1 : typeOf x c₁ env = .ok (tx, o₁)) :
    ∃ o₂, typeOf x c₂ env = .ok (tx, o₂) ∧ CapsEquiv o₁ o₂ := by
  induction x, c₁ using typeOf.induct generalizing c₂ tx o₁ with
  -- lit, var: `typeOfLit` and `typeOfVar` ignore capabilities
  | case1 | case2 =>
    simp only [typeOf] at h1 ⊢
    exact ⟨o₁, h1, .refl _⟩
  -- ite: the then-branch runs under `c ∪ c₁`; the outputs combine via `∪`/`∩`
  | case3 c x₁ x₂ x₃ ihA ihB ihC =>
    simp only [typeOf] at h1 ⊢
    obtain ⟨⟨ty₁, cc₁⟩, hx1, h1⟩ := do_eq_ok.mp h1
    obtain ⟨cc₁', hx1', hcc1⟩ := ihA h hx1
    have hu : CapsEquiv (c ∪ cc₁) (c₂ ∪ cc₁') := .union h hcc1
    simp only [hx1', Except.bind_ok, typeOfIf] at h1 ⊢
    split at h1
    next => -- condition : .bool .tt
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB cc₁ hu hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      exact ok_capsEquiv h1 (.union hcc1 hc2)
    next => -- condition : .bool .ff
      obtain ⟨⟨ty₃, c3⟩, hx3, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c3', hx3', hc3⟩ := ihC h hx3
      simp only [hx3', Except.bind_ok] at h1 ⊢
      exact ok_capsEquiv h1 hc3
    next => -- condition : .bool .anyBool
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨⟨ty₃, c3⟩, hx3, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB cc₁ hu hx2
      obtain ⟨c3', hx3', hc3⟩ := ihC h hx3
      simp only [hx2', hx3', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 (.inter (.union hcc1 hc2) hc3)
      next => simp [err] at h1
    next => simp [err] at h1 -- condition : non-boolean
  -- and: the second operand runs under `c ∪ c₁`
  | case4 c x₁ x₂ ihA ihB =>
    simp only [typeOf] at h1 ⊢
    obtain ⟨⟨ty₁, cc₁⟩, hx1, h1⟩ := do_eq_ok.mp h1
    obtain ⟨cc₁', hx1', hcc1⟩ := ihA h hx1
    simp only [hx1', Except.bind_ok, typeOfAnd] at h1 ⊢
    split at h1
    next => exact ok_capsEquiv h1 (.refl _) -- ty₁ = .bool .ff : short-circuit, output ∅
    next => -- ty₁ = .bool _ (tt / anyBool)
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB cc₁ (.union h hcc1) hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 (.refl _) -- ty₂ = .bool .ff : output ∅
      next => exact ok_capsEquiv h1 (.union hcc1 hc2) -- ty₂ = .bool .tt
      next => exact ok_capsEquiv h1 (.union hcc1 hc2) -- ty₂ = .bool .anyBool
      next => simp [err] at h1 -- ty₂ non-boolean
    next => simp [err] at h1 -- ty₁ non-boolean
  -- or: the second operand runs under `c` (not threaded)
  | case5 c x₁ x₂ ihA ihB =>
    simp only [typeOf] at h1 ⊢
    obtain ⟨⟨ty₁, cc₁⟩, hx1, h1⟩ := do_eq_ok.mp h1
    obtain ⟨cc₁', hx1', hcc1⟩ := ihA h hx1
    simp only [hx1', Except.bind_ok, typeOfOr] at h1 ⊢
    split at h1
    next => exact ok_capsEquiv h1 (.refl _) -- ty₁ = .bool .tt : output ∅
    next => -- ty₁ = .bool .ff
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB h hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 hc2 -- ty₂ = .bool _ : output c₂
      next => simp [err] at h1
    next => -- ty₁ = .bool .anyBool
      obtain ⟨⟨ty₂, c2⟩, hx2, h1⟩ := do_eq_ok.mp h1
      obtain ⟨c2', hx2', hc2⟩ := ihB h hx2
      simp only [hx2', Except.bind_ok] at h1 ⊢
      split at h1
      next => exact ok_capsEquiv h1 (.refl _) -- ty₂ = .bool .tt : output ∅
      next => exact ok_capsEquiv h1 hcc1 -- ty₂ = .bool .ff : output c₁
      next => exact ok_capsEquiv h1 (.inter hcc1 hc2) -- ty₂ = .bool .anyBool : output c₁ ∩ c₂
      next => simp [err] at h1
    next => simp [err] at h1 -- ty₁ non-boolean
  -- unaryApp, binaryApp, hasAttr, extHasAttr, getAttr: the operands' output capabilities are
  -- discarded, and the helpers read `c` only through `≈`-invariant membership tests
  | case6 c op x₁ ih =>
    simp only [typeOf] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  | case7 c op x₁ x₂ ih₁ ih₂ =>
    simp only [typeOf, typeOfBinaryApp_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih₁ h) (bind_fst_ok · (ih₂ h) id), .refl _⟩
  | case8 c x₁ a ih =>
    simp only [typeOf, typeOfHasAttr_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  | case9 c x₁ a as ih =>
    simp only [typeOf, typeOfExtHasAttr_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  | case10 c x₁ a ih =>
    simp only [typeOf, typeOfGetAttr_capsEquiv h] at h1 ⊢
    exact ⟨o₁, bind_fst_ok h1 (ih h) id, .refl _⟩
  -- set, call: the element pass via `typeOfList_capsEquiv`; `typeOfSet`/`typeOfCall` are cap-free
  | case11 c xs ih | case13 c _ xs ih =>
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)),
      List.mapM₁_eq_mapM (fun x => justType (typeOf x c₂ env))] at h1 ⊢
    obtain ⟨tys, hm, h1⟩ := do_eq_ok.mp h1
    simp only [typeOfList_capsEquiv (fun x hx => ih x hx h) hm, Except.bind_ok]
    exact ⟨_, h1, .refl _⟩
  -- record: the element pass via `typeOfRecordList_capsEquiv`; the builder is cap-free
  | case12 c axs ih =>
    simp only [typeOf,
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c env).map (fun r => (p.1, r.1))),
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c₂ env).map (fun r => (p.1, r.1)))]
      at h1 ⊢
    obtain ⟨atys, hm, h1⟩ := do_eq_ok.mp h1
    simp only [typeOfRecordList_capsEquiv
      (fun ax hx => ih ax.1 ax.2 (List.sizeOf_snd_lt_sizeOf_list hx) h) hm, Except.bind_ok]
    exact ⟨_, h1, .refl _⟩

/-! ## Action ancestry -/

/-- `MaybeActionDescendentOf` mirrors `ActionSchema.maybeDescendentOf`. -/
theorem maybeActionDescendentOf_iff {acts : ActionSchema} {ety₁ ety₂ : EntityType} :
    MaybeActionDescendentOf acts ety₁ ety₂ ↔ acts.maybeDescendentOf ety₁ ety₂ = true := by
  simp only [ActionSchema.maybeDescendentOf, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Prod.exists, Set.any, beq_iff_eq]
  constructor
  · intro h
    cases h with
    | mk uid entry anc hmc hsc =>
      exact ⟨uid, entry, mapContains_mem hmc, rfl, anc, setContains_mem hsc, rfl⟩
  · rintro ⟨uid, entry, hmem, rfl, anc, hanc, rfl⟩
    exact .mk _ _ _ _ (mem_toList_mapContains hmem) (mem_elts_setContains hanc)

/-! ## Structural extractors ↔ schema lookups -/

theorem mapContainsAttrs_mc {ety rty ets} (h : MapContainsAttrs ety rty ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.attrs entry = rty := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ _ _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hmc, he⟩

theorem mapContainsTagType_mc {ety ty ets} (h : MapContainsTagType ety ty ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.tags? entry = some ty := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hmc, he⟩

theorem mapContainsNoTags_mc {ety ets} (h : MapContainsNoTags ety ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.tags? entry = none := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hmc, he⟩

theorem mapContainsEnum_mc {ety eids ets} (h : MapContainsEnum ety eids ets) :
    MapContains ety (.enum eids) ets := by
  induction h with
  | here => exact MapContains.here _ _ _
  | there _ _ _ _ _ ih => exact MapContains.there _ _ _ _ _ ih

theorem mapContainsAncestors_mc {ety ancs ets} (h : MapContainsAncestors ety ancs ets) :
    ∃ entry, MapContains ety entry ets ∧ EntitySchemaEntry.ancestors entry = ancs := by
  induction h with
  | here => exact ⟨_, MapContains.here _ _ _, rfl⟩
  | there _ _ _ _ ih =>
    obtain ⟨e, hmc, he⟩ := ih
    exact ⟨e, MapContains.there _ _ _ _ _ hmc, he⟩

theorem mapContainsPairKey_mc {v : Type} {ety : EntityType} {eid : String} {entry : v}
    {acts : Map EntityUID v} (h : MapContainsPairKey ety eid entry acts) :
    MapContains ⟨ety, eid⟩ entry acts := by
  induction h with
  | here => exact MapContains.here _ _ _
  | nextA hne _ ih => exact MapContains.there _ _ _ _ _ ih
  | nextB hne _ ih => exact MapContains.there _ _ _ _ _ ih

/-- A `MapContainsPairKey` witness makes the type an action type (`actionType?`). -/
theorem mapContainsPairKey_actionType? {ety eid entry acts}
    (h : MapContainsPairKey ety eid entry acts) : ActionSchema.actionType? acts ety = true := by
  simp only [ActionSchema.actionType?, Set.any, Map.keys, Map.toList, List.any_eq_true]
  induction h with
  | here => exact ⟨_, List.mem_cons_self, by simp⟩
  | nextA hne hrec ih => obtain ⟨x, hx, hxe⟩ := ih; exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
  | nextB hne hrec ih => obtain ⟨x, hx, hxe⟩ := ih; exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩

/-- `MapContainsAttrs` gives `EntitySchema.attrs?` (on distinct-keyed store). -/
theorem mapContainsAttrs_attrs? {ety rty ets} (h : MapContainsAttrs ety rty ets)
    (hnd : (ets.toList.map Prod.fst).Nodup) : EntitySchema.attrs? ets ety = some rty := by
  obtain ⟨entry, hmc, he⟩ := mapContainsAttrs_mc h
  simp only [EntitySchema.attrs?, mapContains_find?_nodup hmc hnd, Option.map_some, he]

/-- `HasTagSchema` gives `EntitySchema.tags? = some (some ty)`. -/
theorem hasTagSchema_tags? {ety ty ets} (h : HasTagSchema ets ety ty)
    (hnd : (ets.toList.map Prod.fst).Nodup) : EntitySchema.tags? ets ety = some (some ty) := by
  cases h with
  | mk hmct =>
    obtain ⟨entry, hmc, he⟩ := mapContainsTagType_mc hmct
    simp only [EntitySchema.tags?, mapContains_find?_nodup hmc hnd, Option.map_some, he]

/-- `NoTags` gives `EntitySchema.tags? = some none`. -/
theorem noTags_tags? {ety ets} (h : NoTags ets ety)
    (hnd : (ets.toList.map Prod.fst).Nodup) : EntitySchema.tags? ets ety = some none := by
  cases h with
  | none hmcn =>
    obtain ⟨entry, hmc, he⟩ := mapContainsNoTags_mc hmcn
    simp only [EntitySchema.tags?, mapContains_find?_nodup hmc hnd, Option.map_some, he]
  | enum eids hmce =>
    have hmc := mapContainsEnum_mc hmce
    simp only [EntitySchema.tags?, mapContains_find?_nodup hmc hnd, Option.map_some,
      EntitySchemaEntry.tags?]

/-- `lub?` of two distinct entity types is `none`. -/
theorem lub_entity_ne {ety₁ ety₂ : EntityType} (h : ety₁ ≠ ety₂) :
    lub? (.entity ety₁) (.entity ety₂) = none := by
  simp only [lub?, CedarType.entity.injEq, ite_eq_right_iff]
  intro heq; exact absurd heq h

/-! ## Entity/action hierarchy ↔ `descendentOf` -/

/-- `DescendentOf` gives `TypeEnv.descendentOf = true`. -/
theorem descendentOf_sound {ets acts ety₁ ety₂ reqty} (h : DescendentOf ets acts ety₁ ety₂)
    (hnd : (ets.toList.map Prod.fst).Nodup) :
    TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = true := by
  cases h with
  | refl => simp only [TypeEnv.descendentOf, ↓reduceIte]
  | ancestor _ _ hanc hsc =>
    by_cases heq : ety₁ = ety₂
    · simp only [TypeEnv.descendentOf, heq, ↓reduceIte]
    · obtain ⟨entry, hmc, he⟩ := mapContainsAncestors_mc hanc
      simp only [TypeEnv.descendentOf, ite_eq_right heq, mapContains_find?_nodup hmc hnd, he,
        (setContains_iff_contains).mp hsc]
  | action _ hnc hmd =>
    by_cases heq : ety₁ = ety₂
    · simp only [TypeEnv.descendentOf, heq, ↓reduceIte]
    · simp only [TypeEnv.descendentOf, heq, ↓reduceIte, mapNotContainsKey_find? hnc]
      exact maybeActionDescendentOf_iff.mp hmd

/-- `NotDescendentOf` gives `TypeEnv.descendentOf = false`. -/
theorem notDescendentOf_sound {ets acts ety₁ ety₂ reqty} (h : NotDescendentOf ets acts ety₁ ety₂)
    (hnd : (ets.toList.map Prod.fst).Nodup) :
    TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = false := by
  cases h with
  | diff _ hne hanc hnsc =>
    obtain ⟨entry, hmc, he⟩ := mapContainsAncestors_mc hanc
    have hc : Set.contains _ ety₂ = false :=
      Bool.eq_false_iff.mpr (fun hcon => hnsc ((setContains_iff_contains).mpr hcon))
    simp only [TypeEnv.descendentOf, ite_eq_right hne, mapContains_find?_nodup hmc hnd, he, hc]
  | enum eids hne hmce =>
    have hmc := mapContainsEnum_mc hmce
    have hc : Set.contains (EntitySchemaEntry.enum eids).ancestors ety₂ = false := by
      simp [EntitySchemaEntry.ancestors, Set.contains, Set.elts_empty]
    simp only [TypeEnv.descendentOf, ite_eq_right hne, mapContains_find?_nodup hmc hnd, hc]

/-- `ActionDescendentOf` gives `ActionSchema.descendentOf = true`. -/
theorem actionDescendentOf_sound {acts uid₁ uid₂} (h : ActionDescendentOf acts uid₁ uid₂)
    (hnd : (acts.toList.map Prod.fst).Nodup) :
    ActionSchema.descendentOf acts uid₁ uid₂ = true := by
  cases h with
  | refl => simp only [ActionSchema.descendentOf, beq_self_eq_true, ↓reduceIte]
  | ancestor _ _ hmc hsc =>
    by_cases heq : uid₁ = uid₂
    · simp only [ActionSchema.descendentOf, heq, beq_self_eq_true, ↓reduceIte]
    · simp only [ActionSchema.descendentOf, beq_iff_eq, ite_eq_right heq,
        mapContains_find?_nodup hmc hnd, (setContains_iff_contains).mp hsc]

/-- `NotActionDescendentOf` gives `ActionSchema.descendentOf = false`. -/
theorem notActionDescendentOf_sound {acts uid₁ uid₂} (h : NotActionDescendentOf acts uid₁ uid₂)
    (hnd : (acts.toList.map Prod.fst).Nodup) :
    ActionSchema.descendentOf acts uid₁ uid₂ = false := by
  cases h with
  | diff _ hne hmc hnsc =>
    have hc : Set.contains _ uid₂ = false :=
      Bool.eq_false_iff.mpr (fun hcon => hnsc ((setContains_iff_contains).mpr hcon))
    simp only [ActionSchema.descendentOf, beq_iff_eq, ite_eq_right hne,
      mapContains_find?_nodup hmc hnd, hc]

/-! ## `AllLub` ↔ `foldlM lub?` -/

/-- `AllLub` mirrors the `foldlM lub?` pass in `typeOfSet`. -/
theorem allLub_foldlM {acc tyList result} (h : AllLub acc tyList result) :
    tyList.foldlM lub? acc = some result := by
  induction h with
  | nil => simp [List.foldlM]
  | cons acc hd tl lubTy result hlub hrest ih =>
    rw [List.foldlM_cons, lub_sound hlub]; exact ih

/-! ## `ValidEntityUID` ↔ `typeOfLit` entity validity -/

/-- `ValidEntityUID` gives the `typeOfLit` validity guard holds. -/
theorem validEntityUID_lit {ety eid ets acts}
    (h : ValidEntityUID ety eid ets acts)
    (hndE : (ets.toList.map Prod.fst).Nodup) (hndA : (acts.toList.map Prod.fst).Nodup) :
    (EntitySchema.isValidEntityUID ets ⟨ety, eid⟩ || ActionSchema.contains acts ⟨ety, eid⟩) =
      true := by
  cases h with
  | standard _ _ _ hmc =>
    simp only [EntitySchema.isValidEntityUID, mapContains_find?_nodup hmc hndE,
      EntitySchemaEntry.isValidEntityEID, Bool.true_or]
  | enum _ _ _ hmc hsc =>
    simp only [EntitySchema.isValidEntityUID, mapContains_find?_nodup hmc hndE,
      EntitySchemaEntry.isValidEntityEID, (setContains_iff_contains).mp hsc, Bool.true_or]
  | action _ _ _ hpk =>
    simp only [ActionSchema.contains, mapContains_find?_nodup (mapContainsPairKey_mc hpk) hndA,
      Option.isSome_some, Bool.or_true]

/-! ## `lub?` succeeds on `LubCompat` types -/

mutual
/-- `LubCompat` gives the two types have a least upper bound. -/
theorem lubCompat_lub? {t₁ t₂} (h : LubCompat t₁ t₂) : ∃ t, lub? t₁ t₂ = some t := by
  cases h with
  | bool b₁ b₂ => exact ⟨.bool (lubBool b₁ b₂), by simp [lub?]⟩
  | int => exact ⟨.int, by simp [lub?]⟩
  | string => exact ⟨.string, by simp [lub?]⟩
  | entity ety => exact ⟨.entity ety, by simp [lub?]⟩
  | ext xty => exact ⟨.ext xty, by simp [lub?]⟩
  | set s₁ s₂ hs => obtain ⟨t, ht⟩ := lubCompat_lub? hs; exact ⟨.set t, by simp [lub?, ht]⟩
  | record r₁ r₂ hr =>
    obtain ⟨r, hrr⟩ := lubCompatRecord_lubRecord hr; exact ⟨.record (.mk r), by simp [lub?, hrr]⟩
theorem lubCompatRecord_lubRecord {r₁ r₂} (h : LubCompatRecord r₁ r₂) :
    ∃ r, lubRecordType r₁ r₂ = some r := by
  cases h with
  | nil => exact ⟨[], by simp [lubRecordType]⟩
  | consReq k t₁ t₂ r₁ r₂ ht hr =>
    obtain ⟨t, htt⟩ := lubCompat_lub? ht; obtain ⟨r, hrr⟩ := lubCompatRecord_lubRecord hr
    exact ⟨(k, .required t) :: r, by simp [lubRecordType, lubQualifiedType, htt, hrr]⟩
  | consOpt k t₁ t₂ r₁ r₂ ht hr =>
    obtain ⟨t, htt⟩ := lubCompat_lub? ht; obtain ⟨r, hrr⟩ := lubCompatRecord_lubRecord hr
    exact ⟨(k, .optional t) :: r, by simp [lubRecordType, lubQualifiedType, htt, hrr]⟩
end

/-! ## Action-literal membership: `entityUID?`/`actionUID?` inversion + `typeOfIn` fallback -/

/-- `MapContains` reconstructs from `contains = true` (converse via `find?`). -/
theorem contains_mapContains {α β : Type} [DecidableEq α] [LT α] [DecidableLT α] [StrictLT α]
    {k : α} {m : Map α β} (h : m.contains k = true) : ∃ v, MapContains k v m := by
  simp only [Map.contains, Option.isSome_iff_exists] at h
  obtain ⟨v, hv⟩ := h
  exact ⟨v, mem_toList_mapContains (Map.find?_mem_toList hv)⟩

theorem entityUID?_some {x : Expr} {uid : EntityUID} (h : entityUID? x = some uid) :
    x = .lit (.entityUID uid) := by unfold entityUID? at h; split at h <;> simp_all

theorem actionUID?_some {x : Expr} {acts : ActionSchema} {uid : EntityUID}
    (h : actionUID? x acts = some uid) : x = .lit (.entityUID uid) ∧ acts.contains uid = true := by
  unfold actionUID? at h
  obtain ⟨uid', he, h⟩ := Option.bind_eq_some_iff.mp h
  split at h
  next hc =>
    obtain rfl := Option.some.inj h
    exact ⟨entityUID?_some he, hc⟩
  next => nomatch h

theorem mapM_entityUID?_lits {xs : List Expr} {uids : List EntityUID}
    (h : xs.mapM entityUID? = some uids) : ∀ y ∈ xs, ∃ uid, y = .lit (.entityUID uid) := by
  intro y hy
  obtain ⟨uid, _, hu⟩ := List.mapM_some_implies_all_some h y hy
  exact ⟨uid, entityUID?_some hu⟩

theorem entityUIDs?_some {x : Expr} {uids : List EntityUID} (h : entityUIDs? x = some uids) :
    ∃ xs, x = .set xs ∧ ∀ y ∈ xs, ∃ uid, y = .lit (.entityUID uid) := by
  unfold entityUIDs? at h
  split at h
  next xs => exact ⟨xs, rfl, mapM_entityUID?_lits h⟩
  · simp at h

/-- When `x₁ in x₂` is not a known action-literal membership, `typeOfInₑ` takes the
    entity-hierarchy fallback branch. -/
theorem typeOfInₑ_fallback {ety₁ ety₂ : EntityType} {x₁ x₂ : Expr} {env : TypeEnv}
    (h : ¬ IsActionLitMem x₁ x₂ env.acts) :
    typeOfInₑ ety₁ ety₂ x₁ x₂ env = if env.descendentOf ety₁ ety₂ then .anyBool else .ff := by
  unfold typeOfInₑ
  cases ha : actionUID? x₁ env.acts with
  | none => simp
  | some uid₁ =>
    cases he : entityUID? x₂ with
    | none => simp
    | some uid₂ =>
      exfalso
      obtain ⟨hx1, hcont⟩ := actionUID?_some ha
      obtain ⟨entry, hmc⟩ := contains_mapContains hcont
      refine h ?_; rw [hx1, entityUID?_some he]
      exact IsActionLitMem.mk uid₁ uid₂ env.acts entry hmc

/-- Set analogue of `typeOfInₑ_fallback`. -/
theorem typeOfInₛ_fallback {ety₁ ety₂ : EntityType} {x₁ x₂ : Expr} {env : TypeEnv}
    (h : ¬ IsActionLitMemSet x₁ x₂ env.acts) :
    typeOfInₛ ety₁ ety₂ x₁ x₂ env = if env.descendentOf ety₁ ety₂ then .anyBool else .ff := by
  unfold typeOfInₛ
  cases ha : actionUID? x₁ env.acts with
  | none => simp
  | some uid₁ =>
    cases he : entityUIDs? x₂ with
    | none => simp
    | some uids =>
      exfalso
      obtain ⟨hx1, hcont⟩ := actionUID?_some ha
      obtain ⟨entry, hmc⟩ := contains_mapContains hcont
      obtain ⟨xs, hxs, hall⟩ := entityUIDs?_some he
      refine h ?_; rw [hx1, hxs]
      obtain ⟨uids', hl⟩ := entityUIDLits_iff.mpr hall
      exact IsActionLitMemSet.mk uid₁ uids' xs env.acts entry hmc hl

/-! ## `typeOf` produces record types with distinct keys (`TyWf`) -/

/-- `lub?` preserves `TyWf`: the least upper bound of two well-formed types is
    well-formed. Proven by functional induction on `lub?` (with motives for the
    mutually-recursive `lubQualifiedType`/`lubRecordType`). The record arm relies
    on `lubRecordType` keeping the left operand's keys, so `Nodup` transfers. -/
theorem lub_tyWf (ty₁ ty₂ : CedarType) :
    TyWf ty₁ → TyWf ty₂ → ∀ {t : CedarType}, lub? ty₁ ty₂ = some t → TyWf t := by
  induction ty₁, ty₂ using lub?.induct
    (motive_1 := fun q₁ q₂ =>
      TyWfQ q₁ → TyWfQ q₂ → ∀ {q}, lubQualifiedType q₁ q₂ = some q → TyWfQ q)
    (motive_3 := fun r₁ r₂ =>
      (∀ q ∈ r₁.map Prod.snd, TyWfQ q) → (∀ q ∈ r₂.map Prod.snd, TyWfQ q) →
        ∀ {r}, lubRecordType r₁ r₂ = some r →
          r.map Prod.fst = r₁.map Prod.fst ∧ ∀ q ∈ r.map Prod.snd, TyWfQ q) with
  | case1 b₁ b₂ =>
    intro _ _ a h; simp only [lub?, Option.some.injEq] at h; subst h; exact TyWf.bool _
  | case2 s₁ s₂ ih =>
    intro h1 h2 a h
    simp only [lub?] at h
    obtain ⟨lub, hlub, rfl⟩ := do_some.mp h
    cases h1 with | set _ hs1 => cases h2 with | set _ hs2 =>
      exact TyWf.set _ (ih hs1 hs2 hlub)
  | case3 r₁ r₂ ih3 =>
    intro h1 h2 a h
    simp only [lub?] at h
    obtain ⟨lub, hlub, rfl⟩ := do_some.mp h
    cases h1 with | record _ hnd1 hfs1 => cases h2 with | record _ _ hfs2 =>
      obtain ⟨hkeys, hfields⟩ := ih3 (tyWfFields_iff.mp hfs1) (tyWfFields_iff.mp hfs2) hlub
      refine TyWf.record _ ?_ (tyWfFields_iff.mpr hfields)
      simp only [show (Map.mk lub).toList = lub from rfl, hkeys]
      exact hnd1
  | case4 ty₂ _ _ _ =>
    intro h1 _ a h
    rw [Cedar.Thm.lub_refl] at h; simp only [Option.some.injEq] at h; subst h; exact h1
  | case5 a ty₂ hne _ _ _ =>
    intro _ _ t h
    simp only [lub?] at h; split at h <;> simp_all
  | case6 => rename_i _ _ r h; simp only [lubRecordType, Option.some.injEq] at h; subst h; simp
  | case7 k₁ v₁ r₁ k₂ v₂ r₂ hbne =>
    rename_i _ _ _ h; simp [lubRecordType, hbne] at h
  | case8 k₁ v₁ r₁ k₂ v₂ r₂ hbne ihq ihr =>
    rename_i hf1 hf2 r h
    have hk : k₁ = k₂ := by simpa using hbne
    subst hk
    simp only [lubRecordType] at h; rw [ite_eq_right hbne] at h
    obtain ⟨ty, hty, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tys, htys, rfl⟩ := do_some.mp h
    rw [List.map_cons, List.forall_mem_cons] at hf1 hf2
    obtain ⟨hkeys, hflds⟩ := ihr hf1.2 hf2.2 htys
    refine ⟨by simp only [List.map_cons, hkeys], ?_⟩
    rw [List.map_cons, List.forall_mem_cons]
    exact ⟨ihq hf1.1 hf2.1 hty, hflds⟩
  | case9 t ty₂ _ _ =>
    rename_i _ _ _ h; simp [lubRecordType] at h
  | case10 ty₁ ty₂ ih =>
    rename_i hq1 hq2 q h
    simp only [lubQualifiedType] at h
    obtain ⟨ty, hlub, rfl⟩ := do_some.mp h
    cases hq1 with | optional _ ht1 => cases hq2 with | optional _ ht2 =>
      exact TyWfQ.optional _ (ih ht1 ht2 hlub)
  | case11 ty₁ ty₂ ih =>
    rename_i hq1 hq2 q h
    simp only [lubQualifiedType] at h
    obtain ⟨ty, hlub, rfl⟩ := do_some.mp h
    cases hq1 with | required _ ht1 => cases hq2 with | required _ ht2 =>
      exact TyWfQ.required _ (ih ht1 ht2 hlub)
  | case12 t q₂ _ _ =>
    rename_i _ _ _ h; simp [lubQualifiedType] at h

/-! ## `TyWf` preservation lemmas -/

/-- A strictly-sorted-by-`f` list has duplicate-free `f`-images. -/
theorem sortedBy_map_nodup {α β} [LT β] [StrictLT β] {f : α → β} {xs : List α}
    (h : List.SortedBy f xs) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih (List.tail_sortedBy h)⟩
    intro hmem
    simp only [List.mem_map] at hmem
    obtain ⟨y, hy, hfy⟩ := hmem
    have hlt := List.sortedBy_implies_head_lt_tail h y hy
    rw [hfy] at hlt
    exact absurd hlt (StrictLT.irreflexive (f x))

/-- The value found by `Map.find?` in a `TyWf` record is itself well-formed. -/
theorem tyWf_record_find {rty : Map Attr QualifiedType} {a : Attr} {qty : QualifiedType}
    (h : TyWf (.record rty)) (hf : rty.find? a = some qty) : TyWfQ qty := by
  cases h with
  | record _ _ hfields =>
    exact tyWfFields_iff.mp hfields _ (List.mem_map_of_mem (Map.find?_mem_toList hf))

/-- `foldlM lub?` over well-formed types yields a well-formed type. -/
theorem foldlM_lub_tyWf {init : CedarType} {rest : List CedarType} {ty : CedarType}
    (hinit : TyWf init) (hrest : ∀ t ∈ rest, TyWf t)
    (h : List.foldlM lub? init rest = some ty) : TyWf ty := by
  induction rest generalizing init with
  | nil => simp only [List.foldlM_nil, pure, Option.some.injEq] at h; subst h; exact hinit
  | cons hd tl ih =>
    simp only [List.foldlM_cons] at h
    obtain ⟨m, hlub, h⟩ := Option.bind_eq_some_iff.mp h
    exact ih (lub_tyWf init hd hinit (hrest hd (by simp)) hlub)
      (fun t ht => hrest t (by simp [ht])) h

/-! ## `TyWf` for each `typeOf` helper -/

theorem typeOfLit_tyWf {p env tx c'} (h : typeOfLit p env = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfLit] at h
  split at h
  case' h_5 => split at h
  all_goals simp only [ok, err, Function.comp, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h
  all_goals obtain ⟨rfl, _⟩ := h
  all_goals first | exact TyWf.bool _ | exact TyWf.int | exact TyWf.string | exact TyWf.entity _

theorem typeOfVar_tyWf {v env tx c'} (hwf : EnvAssumptions env)
    (h : typeOfVar v env = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfVar] at h
  split at h <;>
    simp only [ok, Function.comp, Except.ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, _⟩ := h <;>
    simp only [TypedExpr.typeOf]
  · exact TyWf.entity _
  · exact TyWf.entity _
  · exact TyWf.entity _
  · exact hwf.context_tyWf

theorem typeOfUnaryApp_tyWf {op ty tx c'} (h : typeOfUnaryApp op ty = .ok (tx, c')) :
    TyWf tx.typeOf := by
  simp only [typeOfUnaryApp] at h
  split at h <;>
    simp only [ok, err, Function.comp, Except.ok.injEq, Prod.mk.injEq, reduceCtorEq] at h <;>
    obtain ⟨rfl, _⟩ := h <;>
    first | exact TyWf.bool _ | exact TyWf.int

theorem hasAttrInRecord_bool {rty x a c k bty c'}
    (h : hasAttrInRecord rty x a c k = .ok (bty, c')) : ∃ b, bty = .bool b := by
  simp only [hasAttrInRecord] at h
  split at h
  · split at h <;> exact ⟨_, (ok_inj h).1.symm⟩
  · exact ⟨_, (ok_inj h).1.symm⟩

theorem typeOfHasAttr_tyWf {ty x a c env tx c'}
    (h : typeOfHasAttr ty x a c env = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfHasAttr] at h
  repeat' first
    | (obtain ⟨_, hh, h⟩ := do_eq_ok.mp h
       obtain ⟨rfl, _⟩ := ok_inj h
       obtain ⟨b, hb⟩ := hasAttrInRecord_bool hh
       simp only [TypedExpr.typeOf, hb]
       exact TyWf.bool _)
    | (obtain ⟨rfl, _⟩ := ok_inj h; exact TyWf.bool _)
    | (simp only [err, reduceCtorEq] at h)
    | split at h

theorem typeOfConstructor_result {α} {mk : String → Option α} {xs ty rty c'}
    (h : typeOfConstructor mk xs ty = .ok (rty, c')) : rty = ty := by
  simp only [typeOfConstructor] at h
  repeat' first
    | exact (ok_inj h).1.symm
    | (simp only [err, reduceCtorEq] at h)
    | split at h

theorem IpAddrTypes.cons_all {tys : List CedarType} (h : IpAddrTypes tys) :
    ∃ t ts, tys = t :: ts ∧ (t :: ts).all (· == .ext .ipAddr) = true := by
  induction h with
  | one => exact ⟨_, _, rfl, by simp⟩
  | cons tys _ ih =>
    obtain ⟨t, ts, rfl, hall⟩ := ih
    exact ⟨_, _, rfl, by simp only [List.all_cons] at hall ⊢; simp [hall]⟩

theorem typeOfCall_tyWf {xfn tys xs tx c'}
    (h : typeOfCall xfn tys xs = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfCall, typeOfIsInRange] at h
  repeat' first
    | (obtain ⟨⟨_, _⟩, hc, h⟩ := do_eq_ok.mp h
       obtain ⟨rfl, _⟩ := ok_inj h
       obtain rfl := typeOfConstructor_result hc
       exact TyWf.ext _)
    | (obtain ⟨rfl, _⟩ := ok_inj h; first | exact TyWf.bool _ | exact TyWf.ext _ | exact TyWf.int)
    | (simp only [err, reduceCtorEq] at h)
    | split at h

theorem typeOfAnd_tyWf {r₁ r₂ tx c'} (h : typeOfAnd r₁ r₂ = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfAnd] at h
  split at h
  next heq =>
    obtain ⟨rfl, _⟩ := ok_inj h
    rw [heq]
    exact TyWf.bool _
  next =>
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    split at h <;> first
      | (simp only [err, reduceCtorEq] at h)
      | (obtain ⟨rfl, _⟩ := ok_inj h; exact TyWf.bool _)
  next => nomatch h

theorem typeOfOr_tyWf {r₁ r₂ tx c'} (h : typeOfOr r₁ r₂ = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfOr] at h
  split at h
  next heq =>
    obtain ⟨rfl, _⟩ := ok_inj h
    rw [heq]
    exact TyWf.bool _
  next =>
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    split at h
    next heq =>
      obtain ⟨rfl, _⟩ := ok_inj h
      rw [heq]
      exact TyWf.bool _
    next => nomatch h
  next =>
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    split at h <;> first
      | (simp only [err, reduceCtorEq] at h)
      | (obtain ⟨rfl, _⟩ := ok_inj h; exact TyWf.bool _)
  next => nomatch h

theorem typeOfEq_tyWf {ty₁ ty₂ x₁ x₂ tx c'}
    (h : typeOfEq ty₁ ty₂ x₁ x₂ = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfEq] at h
  repeat' first
    | (obtain ⟨rfl, _⟩ := ok_inj h; exact TyWf.bool _)
    | (simp only [err, reduceCtorEq] at h)
    | split at h

theorem typeOfHasTag_bool {ety x t c env ty c'}
    (h : typeOfHasTag ety x t c env = .ok (ty, c')) : ∃ b, ty = .bool b := by
  simp only [typeOfHasTag] at h
  repeat' first
    | exact ⟨_, (ok_inj h).1.symm⟩
    | (simp only [err, reduceCtorEq] at h)
    | split at h

theorem ifLubThenBool_bool {ty₁ ty₂ ty c'}
    (h : ifLubThenBool ty₁ ty₂ = .ok (ty, c')) : ∃ b, ty = .bool b := by
  simp only [ifLubThenBool] at h
  split at h
  · exact ⟨_, (ok_inj h).1.symm⟩
  · nomatch h

theorem typeOfGetTag_tyWf {ety x t c env ty c'} (hwf : EnvAssumptions env)
    (h : typeOfGetTag ety x t c env = .ok (ty, c')) : TyWf ty := by
  simp only [typeOfGetTag] at h
  split at h
  next => nomatch h
  next htags =>
    split at h
    · obtain ⟨rfl, _⟩ := ok_inj h
      exact hwf.tags_tyWf htags
    · nomatch h
  next => nomatch h

theorem getAttrInRecord_tyWf {ty rty x a c aty c'}
    (hrec : TyWf (.record rty)) (h : getAttrInRecord ty rty x a c = .ok (aty, c')) : TyWf aty := by
  simp only [getAttrInRecord] at h
  split at h
  next heqf =>
    obtain ⟨rfl, _⟩ := ok_inj h
    cases tyWf_record_find hrec heqf with | required _ ht => exact ht
  next heqf =>
    split at h
    · obtain ⟨rfl, _⟩ := ok_inj h
      cases tyWf_record_find hrec heqf with | optional _ ht => exact ht
    · nomatch h
  next => nomatch h

theorem typeOfGetAttr_tyWf {ty x a c env tx c'} (hwf : EnvAssumptions env)
    (hty : TyWf ty.typeOf) (h : typeOfGetAttr ty x a c env = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfGetAttr] at h
  split at h
  next heqty =>
    obtain ⟨⟨_, _⟩, hg, h⟩ := do_eq_ok.mp h
    obtain ⟨rfl, _⟩ := ok_inj h
    exact getAttrInRecord_tyWf (heqty ▸ hty) hg
  next =>
    split at h
    next hattr =>
      obtain ⟨⟨_, _⟩, hg, h⟩ := do_eq_ok.mp h
      obtain ⟨rfl, _⟩ := ok_inj h
      exact getAttrInRecord_tyWf (hwf.attrs_tyWf hattr) hg
    next => nomatch h
  next => nomatch h

theorem typeOfBinaryApp_tyWf {op ty₁ ty₂ x₁ x₂ c env tx c'} (hwf : EnvAssumptions env)
    (h : typeOfBinaryApp op ty₁ ty₂ x₁ x₂ c env = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfBinaryApp] at h
  split at h <;>
    first
    | exact typeOfEq_tyWf h
    | (obtain ⟨⟨_, _⟩, hs, h⟩ := do_eq_ok.mp h
       obtain ⟨rfl, _⟩ := ok_inj h
       first
       | exact typeOfGetTag_tyWf hwf hs
       | (obtain ⟨b, rfl⟩ := typeOfHasTag_bool hs; exact TyWf.bool _)
       | (obtain ⟨b, rfl⟩ := ifLubThenBool_bool hs; exact TyWf.bool _))
    | (obtain ⟨rfl, _⟩ := ok_inj h; first | exact TyWf.bool _ | exact TyWf.int)
    | (simp only [err, reduceCtorEq] at h)

theorem typeOfIf_tyWf {r₁ r₂ r₃ tx c'}
    (h2 : ∀ t2 cc2, r₂ = .ok (t2, cc2) → TyWf t2.typeOf)
    (h3 : ∀ t3 cc3, r₃ = .ok (t3, cc3) → TyWf t3.typeOf)
    (h : typeOfIf r₁ r₂ r₃ = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfIf] at h
  split at h
  next =>
    obtain ⟨⟨t2, cc2⟩, hr2, h⟩ := do_eq_ok.mp h
    obtain ⟨rfl, _⟩ := ok_inj h
    exact h2 t2 cc2 hr2
  next =>
    obtain ⟨⟨t3, cc3⟩, hr3, h⟩ := do_eq_ok.mp h
    obtain ⟨rfl, _⟩ := ok_inj h
    exact h3 t3 cc3 hr3
  next =>
    obtain ⟨⟨t2, cc2⟩, hr2, h⟩ := do_eq_ok.mp h
    obtain ⟨⟨t3, cc3⟩, hr3, h⟩ := do_eq_ok.mp h
    simp only at h
    split at h
    next hlub =>
      obtain ⟨rfl, _⟩ := ok_inj h
      exact lub_tyWf _ _ (h2 t2 cc2 hr2) (h3 t3 cc3 hr3) hlub
    next => nomatch h
  next => nomatch h

theorem typeOfSet_tyWf {tys tx c'} (htys : ∀ t ∈ tys, TyWf (TypedExpr.typeOf t))
    (h : typeOfSet tys = .ok (tx, c')) : TyWf tx.typeOf := by
  simp only [typeOfSet] at h
  split at h
  next => nomatch h
  next hd tl =>
    split at h
    next hfold =>
      obtain ⟨rfl, _⟩ := ok_inj h
      refine TyWf.set _ (foldlM_lub_tyWf (htys hd (by simp)) ?_ hfold)
      intro t ht
      simp only [List.mem_map] at ht
      obtain ⟨t', ht', rfl⟩ := ht
      exact htys t' (by simp [ht'])
    next => nomatch h

/-- Every element type produced by the `set` element pass (`mapM`) is `TyWf`. -/
theorem mapM_forall_tyWf {xs : List Expr} {c : Capabilities} {env tys}
    (ih : ∀ x ∈ xs, ∀ {tx cc}, typeOf x c env = .ok (tx, cc) → TyWf (TypedExpr.typeOf tx))
    (hm : xs.mapM (fun x => justType (typeOf x c env)) = .ok tys) :
    ∀ t ∈ tys, TyWf (TypedExpr.typeOf t) := by
  intro t ht
  obtain ⟨x, hx, hj⟩ := List.mapM_ok_implies_all_from_ok hm t ht
  obtain ⟨⟨t, _⟩, hx1, rfl⟩ := except_map_eq_ok.mp hj
  exact ih x hx hx1

/-- Every field type produced by the `record` element pass (`mapM₂`) is `TyWf`. -/
theorem mapM₂_record_forall_tyWf {axs : List (Attr × Expr)} {c : Capabilities} {env atys}
    (ih : ∀ p ∈ axs, ∀ {tx cc}, typeOf p.2 c env = .ok (tx, cc) → TyWf (TypedExpr.typeOf tx))
    (hm : axs.mapM (fun p => (typeOf p.2 c env).map (fun r => (p.1, r.1))) = .ok atys) :
    ∀ q ∈ atys, TyWf (TypedExpr.typeOf q.2) := by
  intro q hq
  obtain ⟨p, hp, hj⟩ := List.mapM_ok_implies_all_from_ok hm q hq
  obtain ⟨⟨t, _⟩, hx1, rfl⟩ := except_map_eq_ok.mp hj
  exact ih p hp hx1

/-- `typeOf` produces canonical (`TyWf`) types on a well-formed environment. This
    is the invariant that makes `Map.find?` on a record-typed receiver agree with
    the structural attribute witness in the `getAttr`/`hasAttr` soundness cases. -/
theorem typeOf_tyWf {env : TypeEnv} (hwf : EnvAssumptions env) :
    ∀ {x : Expr} {c : Capabilities} {tx : TypedExpr} {c' : Capabilities},
      typeOf x c env = .ok (tx, c') → TyWf tx.typeOf := by
  intro x c tx c' h
  induction x, c using typeOf.induct generalizing tx c' with
  | case1 c p =>
    simp only [typeOf] at h
    exact typeOfLit_tyWf h
  | case2 c v =>
    simp only [typeOf] at h
    exact typeOfVar_tyWf hwf h
  | case3 c x₁ x₂ x₃ ih1 ih2 ih3 =>
    simp only [typeOf] at h
    obtain ⟨⟨_, cc1⟩, _, h⟩ := do_eq_ok.mp h
    exact typeOfIf_tyWf (fun _ _ he => ih2 cc1 he) (fun _ _ he => ih3 he) h
  | case4 c x₁ x₂ ih1 ih2 =>
    simp only [typeOf] at h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    exact typeOfAnd_tyWf h
  | case5 c x₁ x₂ ih1 ih2 =>
    simp only [typeOf] at h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    exact typeOfOr_tyWf h
  | case6 c op₁ x₁ ih1 =>
    simp only [typeOf] at h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    exact typeOfUnaryApp_tyWf h
  | case7 c op₂ x₁ x₂ ih1 ih2 =>
    simp only [typeOf] at h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    exact typeOfBinaryApp_tyWf hwf h
  | case8 c x₁ a ih1 =>
    simp only [typeOf] at h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    exact typeOfHasAttr_tyWf h
  | case9 c x₁ a as ih1 =>
    simp only [typeOf] at h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    obtain ⟨rfl, _⟩ := ok_inj h
    exact TyWf.bool _
  | case10 c x₁ a ih1 =>
    simp only [typeOf] at h
    obtain ⟨⟨_, _⟩, h1, h⟩ := do_eq_ok.mp h
    exact typeOfGetAttr_tyWf hwf (ih1 h1) h
  | case11 c xs ih =>
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env))] at h
    obtain ⟨_, hm, h⟩ := do_eq_ok.mp h
    exact typeOfSet_tyWf (mapM_forall_tyWf ih hm) h
  | case12 c axs ih =>
    simp only [typeOf,
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c env).map (fun r => (p.1, r.1)))] at h
    obtain ⟨_, hm, h⟩ := do_eq_ok.mp h
    obtain ⟨rfl, _⟩ := ok_inj h
    have hfields := mapM₂_record_forall_tyWf
      (fun p hp => ih p.1 p.2 (List.sizeOf_snd_lt_sizeOf_list hp)) hm
    refine TyWf.record _ ?_ (tyWfFields_iff.mpr ?_)
    · rw [Map.toList_make_eq_canonicalize]
      exact sortedBy_map_nodup (List.canonicalize_sortedBy Prod.fst _)
    · intro q hq
      have hval := Map.mem_values_make (v := q) hq
      simp only [List.map_map, Function.comp, List.mem_map] at hval
      obtain ⟨⟨a, ty⟩, hp, rfl⟩ := hval
      exact TyWfQ.required _ (hfields (a, ty) hp)
  | case13 c xfn xs ih =>
    simp only [typeOf] at h
    obtain ⟨_, _, h⟩ := do_eq_ok.mp h
    exact typeOfCall_tyWf h

/-! ## Sorting record literals -/

/-- Inserting an attribute into a list by key, then relating elementwise, is relating
    elementwise, then inserting with `List.insertCanonical`. -/
theorem insertSortedField_forall₂ {β : Type} {R : Attr × Expr → Attr × β → Prop}
    (hR : ∀ {ax r}, R ax r → r.1 = ax.1) {ax : Attr × Expr} {axs axs' : List (Attr × Expr)}
    (h : InsertSortedField ax axs axs') :
    ∀ {rs' : List (Attr × β)}, List.Forall₂ R axs' rs' →
      ∃ r rs, R ax r ∧ List.Forall₂ R axs rs ∧ List.insertCanonical Prod.fst r rs = rs' := by
  induction h with
  | nil a x =>
    intro rs' h
    cases h with
    | cons hr hrest => cases hrest; exact ⟨_, [], hr, .nil, rfl⟩
  | here a x a' x' axs hlt =>
    intro rs' h
    cases h with
    | cons hr hrest =>
      cases hrest with
      | cons hr' hrest' =>
        refine ⟨_, _, hr, .cons hr' hrest', ?_⟩
        simp only [List.insertCanonical, hR hr, hR hr', hlt, ↓reduceIte]
  | there a x a' x' axs axs' hlt _ ih =>
    intro rs' h
    cases h with
    | cons hr' hrest =>
      obtain ⟨r, rs, hr, hrs, heq⟩ := ih hrest
      refine ⟨r, _, hr, .cons hr' hrs, ?_⟩
      simp only [List.insertCanonical, hR hr, hR hr', StrictLT.asymmetric a' a hlt, hlt,
        ↓reduceIte, heq]

/-- Typing a record literal's attribute keeps its key. -/
theorem typeOfAttr_key {c : Capabilities} {env : TypeEnv} {ax : Attr × Expr}
    {r : Attr × TypedExpr} (h : (typeOf ax.2 c env).map (fun r => (ax.1, r.1)) = .ok r) :
    r.1 = ax.1 := by
  obtain ⟨_, _, rfl⟩ := except_map_eq_ok.mp h
  rfl

/-- Sorting a record literal's attributes, then relating elementwise, is relating elementwise,
    then canonicalizing with `List.canonicalize Prod.fst`. -/
theorem sortsTo_forall₂ {β : Type} {R : Attr × Expr → Attr × β → Prop}
    (hR : ∀ {ax r}, R ax r → r.1 = ax.1) {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') :
    ∀ {rs' : List (Attr × β)}, List.Forall₂ R axs' rs' →
      ∃ rs, List.Forall₂ R axs rs ∧ List.canonicalize Prod.fst rs = rs' := by
  induction h with
  | nil => intro rs' h; cases h; exact ⟨[], .nil, rfl⟩
  | cons ax axs axs' axs'' _ hins ih =>
    intro rs'' h
    obtain ⟨r, rs', hr, hrs', heq⟩ := insertSortedField_forall₂ hR hins h
    obtain ⟨rs, hrs, heq'⟩ := ih hrs'
    exact ⟨r :: rs, .cons hr hrs, by simp only [List.canonicalize, heq', heq]⟩

/-- `InsertSortedField` computes `List.insertCanonical Prod.fst`. -/
theorem insertSortedField_insertCanonical {ax : Attr × Expr} {axs axs' : List (Attr × Expr)}
    (h : InsertSortedField ax axs axs') : List.insertCanonical Prod.fst ax axs = axs' := by
  induction h with
  | nil => simp only [List.insertCanonical]
  | here a x a' x' axs hlt => simp only [List.insertCanonical, hlt, ↓reduceIte]
  | there a x a' x' axs axs' hlt _ ih =>
    simp only [List.insertCanonical, StrictLT.asymmetric a' a hlt, hlt, ↓reduceIte, ih]

/-- `SortsTo` computes `List.canonicalize Prod.fst`. -/
theorem sortsTo_canonicalize {axs axs' : List (Attr × Expr)} (h : SortsTo axs axs') :
    List.canonicalize Prod.fst axs = axs' := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ _ hins ih =>
    simp only [List.canonicalize, ih, insertSortedField_insertCanonical hins]

/-- A list of entity-UID literals maps under `entityUID?` to `some` list. -/
theorem mapM_entityUID?_all_lits {xs : List Expr}
    (h : ∀ x ∈ xs, ∃ uid, x = .lit (.entityUID uid)) :
    ∃ uids, xs.mapM entityUID? = some uids := by
  induction xs with
  | nil => exact ⟨[], rfl⟩
  | cons hd tl ih =>
    obtain ⟨uid, rfl⟩ := h hd (by simp)
    obtain ⟨uids, huids⟩ := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    exact ⟨uid :: uids, by simp [List.mapM_cons, entityUID?, huids]⟩

/-- `ActionInSet` (some element is an action descendent) implies the functional
    `uids.any (acts.descendentOf uid₁ ·)` holds, given the elements are the UID
    literals of `uids`. -/
theorem actionInSet_any {acts : ActionSchema} {uid₁ : EntityUID} {xs : List Expr}
    {uids : List EntityUID} (h : ActionInSet acts uid₁ xs)
    (huids : xs.mapM entityUID? = some uids) (hnd : (acts.toList.map Prod.fst).Nodup) :
    uids.any (fun u => acts.descendentOf uid₁ u) = true := by
  rw [List.mapM_some_iff_forall₂] at huids
  induction h generalizing uids with
  | here uid₂ rest hdesc =>
    cases huids with
    | cons hu _ =>
      obtain rfl := Option.some.inj hu
      simp only [List.any_cons, actionDescendentOf_sound hdesc hnd, Bool.true_or]
  | there x rest hin ih =>
    cases huids with
    | cons _ hrest => simp only [List.any_cons, ih hrest, Bool.or_true]

/-- Completeness of `ActionSchema.descendentOf` into `ActionDescendentOf` (given the
    source action is present). Reverse of `actionDescendentOf_sound`. -/
theorem descendentOf_actionDescendentOf {acts : ActionSchema} {uid₁ u : EntityUID} {entry}
    (hmc : MapContains uid₁ entry acts) (hnd : (acts.toList.map Prod.fst).Nodup)
    (h : acts.descendentOf uid₁ u = true) : ActionDescendentOf acts uid₁ u := by
  simp only [ActionSchema.descendentOf] at h
  split at h
  next heq =>
    obtain rfl := beq_iff_eq.mp heq
    exact ActionDescendentOf.refl _ _ _ hmc
  · simp only [mapContains_find?_nodup hmc hnd] at h
    exact ActionDescendentOf.ancestor _ _ _ _ hmc ((setContains_iff_contains).mpr h)

/-- If some UID in `uids` (the literals of `xs`) is an action-descendent of `uid₁`,
    then `ActionInSet` holds. Reverse of `actionInSet_any`. -/
theorem actionInSet_of_mem {acts : ActionSchema} {uid₁ : EntityUID} {xs : List Expr}
    {uids : List EntityUID} {u : EntityUID}
    (huids : xs.mapM entityUID? = some uids) (hmem : u ∈ uids)
    (hdesc : ActionDescendentOf acts uid₁ u) : ActionInSet acts uid₁ xs := by
  rw [List.mapM_some_iff_forall₂] at huids
  induction huids with
  | nil => simp at hmem
  | cons hu _ ih =>
    rcases List.mem_cons.mp hmem with rfl | hmem
    · rw [entityUID?_some hu]
      exact ActionInSet.here _ _ _ _ hdesc
    · exact ActionInSet.there _ _ _ _ (ih hmem)

/-! ## The extended `has` chain

The chain's steps take the receiver's type as an input, so their soundness lemmas hold for any
receiver `tx` of that type; `tx` is not retyped. -/

private theorem tyWf_record_nodup {rty : RecordType} (h : TyWf (.record rty)) :
    (rty.toList.map Prod.fst).Nodup := by
  cases h with | record _ hn _ => exact hn

/-- `HasAttrInRecord` agrees with `hasAttrInRecord` on a record type with distinct keys. -/
private theorem hasAttrInRecord_sound {rty : RecordType} {x : Expr} {a : Attr} {c : Capabilities}
    {k : Bool} {ty : CedarType} {ci : Capabilities} (hnd : (rty.toList.map Prod.fst).Nodup)
    (h : HasAttrInRecord rty x a c k ty ci) : hasAttrInRecord rty x a c k = .ok (ty, ci) := by
  cases h with
  | foundInCaps _ qty hcap hmc =>
    simp only [id_eq] at hmc
    simp [hasAttrInRecord, mapContains_find?_nodup hmc hnd, capAttrMem_iff.mp hcap, ok]
  | foundRequiredKnown ty' hmc =>
    simp [hasAttrInRecord, mapContains_find?_nodup hmc hnd, Qualified.isRequired, ok]
  | foundNotKnown qty hmc hcap =>
    have hcapneg : (x, Key.attr a) ∉ c := fun hm => hcap (capAttrMem_iff.mpr hm)
    simp [hasAttrInRecord, mapContains_find?_nodup hmc hnd, hcapneg, ok, Capabilities.singleton]
  | foundOptionalKnown ty' hmc hcap =>
    have hcapneg : (x, Key.attr a) ∉ c := fun hm => hcap (capAttrMem_iff.mpr hm)
    simp [hasAttrInRecord, mapContains_find?_nodup hmc hnd, Qualified.isRequired, hcapneg, ok,
      Capabilities.singleton]

/-- `GetAttrInRecord` agrees with `getAttrInRecord` on a record type with distinct keys. -/
private theorem getAttrInRecord_sound {ty : CedarType} {rty : RecordType} {x : Expr} {a : Attr}
    {c : Capabilities} {aty : CedarType} (hnd : (rty.toList.map Prod.fst).Nodup)
    (h : GetAttrInRecord rty x a c aty) : getAttrInRecord ty rty x a c = .ok (aty, ∅) := by
  cases h with
  | required hmc => simp only [getAttrInRecord, mapContains_find?_nodup hmc hnd, ok]
  | optional hcap hmc =>
    simp only [id_eq] at hmc
    simp only [getAttrInRecord, mapContains_find?_nodup hmc hnd,
      ite_eq_left (capAttrMem_iff.mp hcap), ok]

/-- `HasAttrOn` agrees with `typeOfHasAttr`, capabilities included. -/
theorem hasAttrOn_sound {env : TypeEnv} {ty : CedarType} {x : Expr} {a : Attr}
    {c : Capabilities} {b : BoolType} {ci : Capabilities}
    (hwf : EnvAssumptions env) (h : HasAttrOn env ty x a c b ci)
    {tx : TypedExpr} (ht : tx.typeOf = ty) (htw : TyWf ty) :
    typeOfHasAttr tx x a c env = .ok (.hasAttr tx a (.bool b), ci) := by
  cases h with
  | record _ rty _ _ _ _ _ hin =>
    simp only [typeOfHasAttr, ht, hasAttrInRecord_sound (tyWf_record_nodup htw) hin,
      Except.bind_ok, ok]
  | recordNotFound _ rts _ _ _ hnk =>
    simp only [typeOfHasAttr, ht, hasAttrInRecord, mapNotContainsKey_find? hnk, ok]; rfl
  | entity ets acts reqty ety rty _ _ _ _ _ hma hin =>
    have hattr := mapContainsAttrs_attrs? hma hwf.ets_keys_nodup
    simp only [typeOfHasAttr, ht, hattr,
      hasAttrInRecord_sound (tyWf_record_nodup (hwf.attrs_tyWf hattr)) hin, Except.bind_ok, ok]
  | entityNotFound ets acts reqty ety rty _ _ _ hma hnk =>
    have hattr := mapContainsAttrs_attrs? hma hwf.ets_keys_nodup
    simp only [typeOfHasAttr, ht, hattr, hasAttrInRecord, mapNotContainsKey_find? hnk, ok]; rfl
  | enum ets acts reqty ety eids _ _ _ hme =>
    have hfind := mapContains_find?_nodup (mapContainsEnum_mc hme) hwf.ets_keys_nodup
    have hattr : EntitySchema.attrs? ets ety = some Map.empty := by
      simp only [EntitySchema.attrs?, hfind, Option.map_some, EntitySchemaEntry.attrs]
    simp only [typeOfHasAttr, ht, hattr, hasAttrInRecord,
      show (Map.empty : RecordType).find? a = none from rfl, ok]; rfl
  | action ets acts reqty ety eid entry _ _ _ hnc hpk =>
    simp only [typeOfHasAttr, ht, EntitySchema.attrs?, mapNotContainsKey_find? hnc, Option.map,
      mapContainsPairKey_actionType? hpk, ite_true, ok]; rfl

/-- `GetAttrOn` agrees with `typeOfGetAttr`. -/
theorem getAttrOn_sound {env : TypeEnv} {ty : CedarType} {x : Expr} {a : Attr}
    {c : Capabilities} {aty : CedarType}
    (hwf : EnvAssumptions env) (h : GetAttrOn env ty x a c aty)
    {tx : TypedExpr} (ht : tx.typeOf = ty) (htw : TyWf ty) :
    typeOfGetAttr tx x a c env = .ok (.getAttr tx a aty, ∅) := by
  cases h with
  | record _ rty _ _ _ _ hg =>
    simp only [typeOfGetAttr, ht, getAttrInRecord_sound (tyWf_record_nodup htw) hg,
      Except.bind_ok, ok]
  | entity ets acts reqty ety rty _ _ _ _ hma hg =>
    have hattr := mapContainsAttrs_attrs? hma hwf.ets_keys_nodup
    simp only [typeOfGetAttr, ht, hattr,
      getAttrInRecord_sound (tyWf_record_nodup (hwf.attrs_tyWf hattr)) hg, Except.bind_ok, ok]

/-- `ExtHasAttrChain` agrees with `typeOfExtHasAttr`, capabilities up to `CapsEquiv`. -/
theorem extHasAttrChain_sound {env : TypeEnv} (hwf : EnvAssumptions env)
    {ty : CedarType} {x : Expr} {a : Attr} {as : List Attr} {c : Capabilities}
    {b : BoolType} {cout : Capabilities} (h : ExtHasAttrChain env ty x a as c b cout) :
    ∀ {tx : TypedExpr}, tx.typeOf = ty → TyWf ty →
      ∃ c', typeOfExtHasAttr tx x (a :: as) c env = .ok (b, c') ∧ CapsEquiv cout c' := by
  induction h with
  | last _ _ _ _ _ _ hha | absent _ _ _ _ _ _ _ hha =>
    intro tx ht htw
    exact ⟨_, by simp only [typeOfExtHasAttr, hasAttrOn_sound hwf hha ht htw, Except.bind_ok,
      TypedExpr.typeOf], CapsEquiv.refl _⟩
  | restFf _ x a _ _ c _ ci cc tyNext _ hha hnf hm hga _ ih =>
    intro tx ht htw
    have hcc : CapsEquiv cc (c ∪ ci) := capMerge_capsEquiv_union hm
    have hg := getAttrOn_sound hwf hga ht htw
    rw [typeOfGetAttr_capsEquiv hcc] at hg
    have htwN : TyWf tyNext := typeOfGetAttr_tyWf hwf (ht ▸ htw) hg
    obtain ⟨_, hr, _⟩ := ih (tx := .getAttr tx a tyNext) rfl htwN
    rw [typeOfExtHasAttr_capsEquiv hcc] at hr
    refine ⟨∅, ?_, CapsEquiv.refl _⟩
    cases hnf <;> simp only [typeOfExtHasAttr, hasAttrOn_sound hwf hha ht htw, Except.bind_ok,
      TypedExpr.typeOf, hg, hr]
  | restTt _ x a _ _ c _ ci cc tyNext cr _ hha hnf hm hga _ hm2 ih
  | restAnyBool _ x a _ _ c _ ci cc tyNext cr _ hha hnf hm hga _ hm2 ih =>
    intro tx ht htw
    have hcc : CapsEquiv cc (c ∪ ci) := capMerge_capsEquiv_union hm
    have hg := getAttrOn_sound hwf hga ht htw
    rw [typeOfGetAttr_capsEquiv hcc] at hg
    have htwN : TyWf tyNext := typeOfGetAttr_tyWf hwf (ht ▸ htw) hg
    obtain ⟨cr', hr, hce⟩ := ih (tx := .getAttr tx a tyNext) rfl htwN
    rw [typeOfExtHasAttr_capsEquiv hcc] at hr
    refine ⟨ci ∪ cr', ?_, capMerge_capsEquiv hm2 (.refl ci) hce⟩
    cases hnf <;> simp only [typeOfExtHasAttr, hasAttrOn_sound hwf hha ht htw, Except.bind_ok,
      TypedExpr.typeOf, hg, hr]

/-! ## Soundness of `HasType`

Each case of `hasType_sound` reduces the `typeOf` run on the expression to its typed operands,
then evaluates the helper (`typeOfUnaryApp`, `typeOfBinaryApp`, …) on their types. -/

/-- The conclusion of `hasType_sound`: `typeOf` succeeds with type `ty`, with capabilities
    set-equal to `cout`. -/
private abbrev TypeOfSound (x : Expr) (c : Capabilities) (env : TypeEnv) (ty : CedarType)
    (cout : Capabilities) : Prop :=
  ∃ tx c', typeOf x c env = .ok (tx, c') ∧ tx.typeOf = ty ∧ CapsEquiv cout c'

/-- An operand typed under the merged capabilities `c ∪ᶜᵃᵖ c₁` is typed under `c ∪ c₁'` too. -/
private theorem typeOfSound_capMerge {x c c₁ c_c₁ c₁' env ty cout}
    (ih : TypeOfSound x c_c₁ env ty cout) (hm : CapMerge c c₁ c_c₁) (h₁ : CapsEquiv c₁ c₁') :
    TypeOfSound x (c ∪ c₁') env ty cout := by
  obtain ⟨tx, o, hx, htx, ho⟩ := ih
  obtain ⟨o', hx', ho'⟩ := typeOf_capsEquiv (capMerge_capsEquiv hm (.refl c) h₁) hx
  exact ⟨tx, o', hx', htx, ho.trans ho'⟩

private theorem typeOfSound_unaryApp {op x₁ c env ty₁ oc₁ ty}
    (ih : TypeOfSound x₁ c env ty₁ oc₁)
    (h : ∀ {t₁ : TypedExpr}, t₁.typeOf = ty₁ → typeOfUnaryApp op t₁ = .ok (.unaryApp op t₁ ty, ∅)) :
    TypeOfSound (.unaryApp op x₁) c env ty [] := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih
  exact ⟨.unaryApp op t₁ ty, ∅, by simp only [typeOf, h₁, Except.bind_ok, h ht₁], rfl, .refl _⟩

private theorem typeOfSound_binaryApp {op x₁ x₂ c env ty₁ ty₂ oc₁ oc₂ ty}
    (ih₁ : TypeOfSound x₁ c env ty₁ oc₁) (ih₂ : TypeOfSound x₂ c env ty₂ oc₂)
    (h : ∀ {t₁ t₂ : TypedExpr}, t₁.typeOf = ty₁ → t₂.typeOf = ty₂ →
      typeOfBinaryApp op t₁ t₂ x₁ x₂ c env = .ok (.binaryApp op t₁ t₂ ty, ∅)) :
    TypeOfSound (.binaryApp op x₁ x₂) c env ty [] := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih₁
  obtain ⟨t₂, _, h₂, ht₂, _⟩ := ih₂
  exact ⟨.binaryApp op t₁ t₂ ty, ∅, by simp only [typeOf, h₁, h₂, Except.bind_ok, h ht₁ ht₂], rfl,
    .refl _⟩

private theorem typeOfSound_hasAttr {env x₁ a c ty₁ oc₁ b ci} (hwf : EnvAssumptions env)
    (ih : TypeOfSound x₁ c env ty₁ oc₁) (h : HasAttrOn env ty₁ x₁ a c b ci) :
    TypeOfSound (.hasAttr x₁ a) c env (.bool b) ci := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih
  exact ⟨.hasAttr t₁ a (.bool b), ci, by simp only [typeOf, h₁, Except.bind_ok,
    hasAttrOn_sound hwf h ht₁ (ht₁ ▸ typeOf_tyWf hwf h₁)], rfl, .refl _⟩

private theorem typeOfSound_getAttr {env x₁ a c ty₁ oc₁ aty} (hwf : EnvAssumptions env)
    (ih : TypeOfSound x₁ c env ty₁ oc₁) (h : GetAttrOn env ty₁ x₁ a c aty) :
    TypeOfSound (.getAttr x₁ a) c env aty [] := by
  obtain ⟨t₁, _, h₁, ht₁, _⟩ := ih
  exact ⟨.getAttr t₁ a aty, ∅, by simp only [typeOf, h₁, Except.bind_ok,
    getAttrOn_sound hwf h ht₁ (ht₁ ▸ typeOf_tyWf hwf h₁)], rfl, .refl _⟩

private theorem hasAttrInRecord_bool_ty {rty x a c k ty ci}
    (h : HasAttrInRecord rty x a c k ty ci) : ∃ b, ty = .bool b := by
  cases h <;> exact ⟨_, rfl⟩

/-- An action type (absent from `ets`) descends from `ety₂` only through `maybeDescendentOf`. -/
private theorem descendentOf_action_false {ets acts reqty} {ety₁ ety₂ : EntityType}
    (hnc : MapNotContainsKey ety₁ ets) (hne : ety₁ ≠ ety₂)
    (hnmd : ¬ MaybeActionDescendentOf acts ety₁ ety₂) :
    TypeEnv.descendentOf ⟨ets, acts, reqty⟩ ety₁ ety₂ = false := by
  simp only [TypeEnv.descendentOf, ite_eq_right hne, mapNotContainsKey_find? hnc]
  exact Bool.eq_false_iff.mpr (fun h => hnmd (maybeActionDescendentOf_iff.mpr h))

private theorem contains_of_mapContains {acts : ActionSchema} {uid : EntityUID} {entry}
    (hmc : MapContains uid entry acts) (hnd : (acts.toList.map Prod.fst).Nodup) :
    acts.contains uid = true := by
  simp [ActionSchema.contains, mapContains_find?_nodup hmc hnd]

/-- The action literal of an `IsActionLitMemSet` is declared, and the set is of UID literals. -/
private theorem isActionLitMemSet_inv {uid₁ : EntityUID} {xs : List Expr} {acts : ActionSchema}
    (h : IsActionLitMemSet (.lit (.entityUID uid₁)) (.set xs) acts) :
    (∃ entry, MapContains uid₁ entry acts) ∧ ∃ uids, xs.mapM entityUID? = some uids := by
  cases h with
  | mk _ _ _ _ e hmc hl =>
    exact ⟨⟨e, hmc⟩, mapM_entityUID?_all_lits (entityUIDLits_iff.mp ⟨_, hl⟩)⟩

/-- Soundness of `HasType`, by mutual induction on the derivation. -/
theorem hasType_sound {decl : EntityCheck} {syn : SyntaxCheck} {x : Expr} {c : Capabilities}
    {env : TypeEnv} {ty : CedarType} {cout : Capabilities}
    (hwf : EnvAssumptions env)
    (h : HasType decl syn x c env ty cout) :
    ∃ tx c', typeOf x c env = .ok (tx, c') ∧ tx.typeOf = ty ∧ CapsEquiv cout c' := by
  revert hwf
  induction h using HasType.rec (motive_2 := fun xs c env tys _ =>
      EnvAssumptions env → ∃ txs, xs.mapM (fun x => justType (typeOf x c env)) = .ok txs ∧
        txs.map TypedExpr.typeOf = tys)
    (motive_3 := fun _ axs c env atys _ =>
      EnvAssumptions env → ∃ txs,
        axs.mapM (fun ax => (typeOf ax.2 c env).map (fun r => (ax.1, r.1))) = .ok txs ∧
        txs.map (fun p => (p.1, Qualified.required p.2.typeOf)) = atys)
    (motive_4 := fun xfn args c env ty _ =>
      EnvAssumptions env → ∃ tx c', typeOf (.call xfn args) c env = .ok (tx, c') ∧
        tx.typeOf = ty ∧ CapsEquiv [] c')
    (motive_5 := fun _ axs c env rty _ =>
      EnvAssumptions env → ∃ txs,
        axs.mapM (fun ax => (typeOf ax.2 c env).map (fun r => (ax.1, r.1))) = .ok txs ∧
        Map.make (txs.map (fun p => (p.1, Qualified.required p.2.typeOf))) = rty)
    (motive_6 := fun axs c env atys _ =>
      EnvAssumptions env → ∃ txs,
        axs.mapM (fun ax => (typeOf ax.2 c env).map (fun r => (ax.1, r.1))) = .ok txs ∧
        txs.map (fun p => (p.1, Qualified.required p.2.typeOf)) = atys) with
  -- Literals and variables → `typeOfLit`/`typeOfVar`.
  | litBoolTrue _ _ _ _ | litBoolFalse _ _ _ _ | litInt _ _ _ _ _ | litString _ _ _ _ _
  | varPrincipal _ _ _ _ _ _ _ | varAction _ _ _ _ _ _ _ _ | varResource _ _ _ _ _ _ _
  | varContext _ _ _ _ _ _ _ =>
    exact fun _ => ⟨_, [],
      by simp only [typeOf, typeOfLit, typeOfVar, ok, Function.comp_apply]; rfl, by rfl, .refl _⟩
  | litEntity ety eid c ets acts reqty a =>
    intro hwf
    have hv := validEntityUID_lit a hwf.ets_keys_nodup hwf.acts_keys_nodup
    exact ⟨.lit (.entityUID ⟨ety, eid⟩) (.entity ety), [], by simp [typeOf, typeOfLit, hv, ok], rfl,
      .refl _⟩
  -- Unary → `typeOfUnaryApp`
  | unaryAppNotTt _ _ _ _ ih | unaryAppNotFf _ _ _ _ ih | unaryAppNotAny _ _ _ _ ih
  | unaryAppNeg _ _ _ _ ih | unaryAppIsEmpty _ _ _ _ _ ih | unaryAppLike _ _ _ _ _ ih =>
    exact fun hwf => typeOfSound_unaryApp (ih hwf) fun ht => by
      simp only [typeOfUnaryApp, ht, BoolType.not, ok, Function.comp_apply]
  | unaryAppIsTrue ety x₁ c env _ _ ih =>
    exact fun hwf => typeOfSound_unaryApp (ih hwf) fun ht => by simp [typeOfUnaryApp, ht, ok]
  | unaryAppIsFalse ety₁ ety₂ x₁ c env _ _ hne _ ih =>
    exact fun hwf => typeOfSound_unaryApp (ih hwf) fun ht => by simp [typeOfUnaryApp, ht, ok, hne]
  -- Arithmetic / comparison → `typeOfBinaryApp`
  | binaryAppLessInt _ _ _ _ _ _ ih1 ih2 | binaryAppLessDatetime _ _ _ _ _ _ ih1 ih2
  | binaryAppLessDuration _ _ _ _ _ _ ih1 ih2 | binaryAppLessEqInt _ _ _ _ _ _ ih1 ih2
  | binaryAppLessEqDatetime _ _ _ _ _ _ ih1 ih2 | binaryAppLessEqDuration _ _ _ _ _ _ ih1 ih2
  | binaryAppAdd _ _ _ _ _ _ ih1 ih2 | binaryAppSub _ _ _ _ _ _ ih1 ih2
  | binaryAppMul _ _ _ _ _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, ok]
  -- contains / containsAll / containsAny → `ifLubThenBool`
  | binaryAppContains _ _ _ _ _ _ hlub _ _ ih1 ih2
  | binaryAppContainsAll _ _ _ _ _ _ hlub _ _ ih1 ih2
  | binaryAppContainsAny _ _ _ _ _ _ hlub _ _ ih1 ih2 =>
    intro hwf
    obtain ⟨_, hlt⟩ := lubCompat_lub? hlub
    exact typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, ifLubThenBool, hlt, Except.bind_ok, ok]
  -- hasTag / getTag → `typeOfHasTag` / `typeOfGetTag`
  | hasTagAnyBool x₁ x₂ c ets acts reqty ety ty htags hcap _ _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, _⟩ := ih1 hwf
    obtain ⟨t2, _, h2, ht2, _⟩ := ih2 hwf
    have hcap : (x₁, Key.tag x₂) ∉ c := fun hm => hcap (capTagMem_iff.mpr hm)
    exact ⟨.binaryApp .hasTag t1 t2 (.bool .anyBool), Capabilities.singleton x₁ (.tag x₂),
      by simp only [typeOf, h1, h2, Except.bind_ok, typeOfBinaryApp, ht1, ht2, typeOfHasTag,
        hasTagSchema_tags? htags hwf.ets_keys_nodup, ite_eq_right hcap, ok], rfl, .refl _⟩
  | hasTagTt x₁ x₂ c ets acts reqty ety ty hcap htags _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfHasTag,
        hasTagSchema_tags? htags hwf.ets_keys_nodup, ite_eq_left (capTagMem_iff.mp hcap),
        Except.bind_ok, ok]
  | hasTagFf x₁ x₂ c ets acts reqty ety hnt _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfHasTag, noTags_tags? hnt hwf.ets_keys_nodup,
        Except.bind_ok, ok]
  | hasTagActionFf x₁ x₂ c ets acts reqty ety eid entry hnc hpk _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfHasTag, EntitySchema.tags?,
        mapNotContainsKey_find? hnc, Option.map, mapContainsPairKey_actionType? hpk, ite_true,
        Except.bind_ok, ok]
  | getTag x₁ x₂ c ets acts reqty ety ty hcap htags _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfGetTag,
        hasTagSchema_tags? htags hwf.ets_keys_nodup, ite_eq_left (capTagMem_iff.mp hcap),
        Except.bind_ok, ok]
  -- and → `typeOfAnd` (the second operand is typed under `c ∪ c₁`)
  | andShort x₁ x₂ c env c₁ _ _ ih =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, _⟩ := ih hwf
    exact ⟨t1, ∅, by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, ok], ht1, .refl _⟩
  | andTtFf x₁ x₂ c env c₁ c_c₁ c₂ _ hm _ ih1 ih2
  | andAnyFf x₁ x₂ c env c₁ c_c₁ c₂ _ hm _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, hcc1⟩ := ih1 hwf
    obtain ⟨t2, _, h2, ht2, _⟩ := typeOfSound_capMerge (ih2 hwf) hm hcc1
    exact ⟨.and t1 t2 (.bool .ff), ∅,
      by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok], rfl, .refl _⟩
  | andTtTt x₁ x₂ c env c₁ c_c₁ c₂ cout _ hm _ hout ih1 ih2
  | andTtAny x₁ x₂ c env c₁ c_c₁ c₂ cout _ hm _ hout ih1 ih2
  | andAnyTt x₁ x₂ c env c₁ c_c₁ c₂ cout _ hm _ hout ih1 ih2
  | andAnyAny x₁ x₂ c env c₁ c_c₁ c₂ cout _ hm _ hout ih1 ih2 =>
    intro hwf
    obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih1 hwf
    obtain ⟨t2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge (ih2 hwf) hm hcc1
    exact ⟨.and t1 t2 _, cc1' ∪ cc2',
      by simp only [typeOf, h1, Except.bind_ok, typeOfAnd, ht1, h2, ht2, ok], rfl,
      capMerge_capsEquiv hout hcc1 hcc2⟩
  -- or → `typeOfOr` (both operands typed under `c`)
  | orShort x₁ x₂ c env c₁ _ _ ih =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, _⟩ := ih hwf
    exact ⟨t1, ∅, by simp only [typeOf, h1, Except.bind_ok, typeOfOr, ht1, ok], ht1, .refl _⟩
  | orFfThen x₁ x₂ c env c₁ b₂ c₂ _ _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, _⟩ := ih1 hwf
    obtain ⟨t2, c2', h2, ht2, hc2⟩ := ih2 hwf
    exact ⟨.or t1 t2 (.bool b₂), c2',
      by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl, hc2⟩
  | orAnyTt x₁ x₂ c env c₁ c₂ _ _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, _⟩ := ih1 hwf
    obtain ⟨t2, _, h2, ht2, _⟩ := ih2 hwf
    exact ⟨.or t1 t2 (.bool .tt), ∅,
      by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl, .refl _⟩
  | orAnyFf x₁ x₂ c env c₁ c₂ _ _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, c1', h1, ht1, hc1⟩ := ih1 hwf
    obtain ⟨t2, _, h2, ht2, _⟩ := ih2 hwf
    exact ⟨.or t1 t2 (.bool .anyBool), c1',
      by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl, hc1⟩
  | orAnyAny x₁ x₂ c env c₁ c₂ _ _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, c1', h1, ht1, hc1⟩ := ih1 hwf
    obtain ⟨t2, c2', h2, ht2, hc2⟩ := ih2 hwf
    exact ⟨.or t1 t2 (.bool .anyBool), c1' ∩ c2',
      by simp only [typeOf, h1, h2, Except.bind_ok, typeOfOr, ht1, ht2, ok], rfl,
      (capIntersect_capsEquiv_inter c₁ c₂).trans (.inter hc1 hc2)⟩
  -- ite → `typeOfIf` (the then-branch is typed under `c ∪ c₁`)
  | iteTt x₁ x₂ x₃ c env c₁ c_c₁ t₂ c₂ cout _ hm _ hout _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih1 hwf
    obtain ⟨tt2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge (ih2 hwf) hm hcc1
    exact ⟨.ite t1 tt2 tt2 tt2.typeOf, cc1' ∪ cc2',
      by simp only [typeOf, h1, Except.bind_ok, typeOfIf, ht1, h2, ok], ht2,
      capMerge_capsEquiv hout hcc1 hcc2⟩
  | iteFf x₁ x₂ x₃ c env c₁ t₃ c₃ _ _ _ ih1 ih2 =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, _⟩ := ih1 hwf
    obtain ⟨t3, c3', h3, ht3, hcc3⟩ := ih2 hwf
    exact ⟨.ite t1 t3 t3 t3.typeOf, c3',
      by simp only [typeOf, h1, Except.bind_ok, typeOfIf, ht1, h3, ok], ht3, hcc3⟩
  | iteAnyBool x₁ x₂ x₃ c env c₁ c_c₁ t₂ c₂ t₃ c₃ lubTy c₁₂ _ hm _ _ hlub hout ih1 ih2 ih3 =>
    intro hwf
    obtain ⟨t1, cc1', h1, ht1, hcc1⟩ := ih1 hwf
    obtain ⟨tt2, cc2', h2, ht2, hcc2⟩ := typeOfSound_capMerge (ih2 hwf) hm hcc1
    obtain ⟨t3, c3', h3, ht3, hcc3⟩ := ih3 hwf
    exact ⟨.ite t1 tt2 t3 lubTy, (cc1' ∪ cc2') ∩ c3',
      by simp only [typeOf, h1, Except.bind_ok, typeOfIf, ht1, h2, h3, ht2, ht3, lub_sound hlub,
        ok], rfl,
      (capIntersect_capsEquiv_inter c₁₂ c₃).trans (.inter (capMerge_capsEquiv hout hcc1 hcc2) hcc3)⟩
  -- eq → `typeOfEq`
  | binaryAppEqLitSame p c env ty _ ih =>
    exact fun hwf => typeOfSound_binaryApp (ih hwf) (ih hwf) fun _ _ => by
      simp [typeOfBinaryApp, typeOfEq, ok]
  | binaryAppEqLitDiff p₁ p₂ c env ty₁ ty₂ hne _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun _ _ => by
      simp [typeOfBinaryApp, typeOfEq, ok, beq_eq_false_iff_ne.mpr (primNeq_ne hne)]
  | binaryAppEqNonLitLub x₁ x₂ c env t₁ t₂ lubTy hlub _ _ hnl ih1 ih2 =>
    intro hwf
    refine typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => ?_
    simp only [typeOfBinaryApp]
    unfold typeOfEq
    split
    · exact absurd (BothLit.mk _ _) hnl
    · simp [ht1, ht2, lub_sound hlub, ok]
  | binaryAppEqEntityDiff x₁ x₂ c env ety₁ ety₂ _ _ hne _ _ hnl ih1 ih2 =>
    intro hwf
    refine typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => ?_
    simp only [typeOfBinaryApp]
    unfold typeOfEq
    split
    · exact absurd (BothLit.mk _ _) hnl
    · simp [ht1, ht2, lub_entity_ne hne, ok]
  -- mem (generic, non-action-literal) → `typeOfInₑ`/`typeOfInₛ` fallback + ancestry
  | binaryAppMemEntityEntity x₁ x₂ c ets acts reqty ety₁ ety₂ _ hd hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₑ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        descendentOf_sound hd hwf.ets_keys_nodup, ite_true, ok]
  | binaryAppMemEntitySame x₁ x₂ c ets acts reqty ety _ hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₑ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        descendentOf_sound (.refl ets acts ety) hwf.ets_keys_nodup, ite_true, ok]
  | binaryAppMemEntitySet x₁ x₂ c ets acts reqty ety₁ ety₂ _ hd hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₛ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        descendentOf_sound hd hwf.ets_keys_nodup, ite_true, ok]
  | binaryAppMemEntitySetSame x₁ x₂ c ets acts reqty ety _ hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₛ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        descendentOf_sound (.refl ets acts ety) hwf.ets_keys_nodup, ite_true, ok]
  | binaryAppMemEntityEntityFf x₁ x₂ c ets acts reqty ety₁ ety₂ _ _ hnd hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₑ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        notDescendentOf_sound hnd hwf.ets_keys_nodup, Bool.false_eq_true, ite_false, ok]
  | binaryAppMemEntitySetFf x₁ x₂ c ets acts reqty ety₁ ety₂ _ _ hnd hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₛ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        notDescendentOf_sound hnd hwf.ets_keys_nodup, Bool.false_eq_true, ite_false, ok]
  -- mem with an action-typed operand → `typeOfInₑ`/`typeOfInₛ` fallback, `.ff`
  | binaryAppMemActionEntityFf x₁ x₂ c ets acts reqty ety₁ ety₂ hnc hne hnmd hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₑ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        descendentOf_action_false hnc hne hnmd, Bool.false_eq_true, ite_false, ok]
  | binaryAppMemActionSetFf x₁ x₂ c ets acts reqty ety₁ ety₂ hnc hne hnmd hnal _ _ ih1 ih2 =>
    exact fun hwf => typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp only [typeOfBinaryApp, ht1, ht2, typeOfInₛ_fallback (env := ⟨ets, acts, reqty⟩) hnal,
        descendentOf_action_false hnc hne hnmd, Bool.false_eq_true, ite_false, ok]
  -- mem on action literals → the `typeOfInₑ`/`typeOfInₛ` action branch
  | binaryAppMemActionLitTt uid₁ uid₂ c ets acts reqty hdesc _ _ ih1 ih2 =>
    intro hwf
    have hnd := hwf.acts_keys_nodup
    obtain ⟨entry, hmc⟩ : ∃ e, MapContains uid₁ e acts := by
      cases hdesc <;> exact ⟨_, by assumption⟩
    exact typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp [typeOfBinaryApp, ht1, ht2, typeOfInₑ, actionUID?, entityUID?,
        contains_of_mapContains hmc hnd, actionDescendentOf_sound hdesc hnd, ok]
  | binaryAppMemActionLitFf uid₁ uid₂ c ets acts reqty hdesc _ _ ih1 ih2 =>
    intro hwf
    have hnd := hwf.acts_keys_nodup
    obtain ⟨entry, hmc⟩ : ∃ e, MapContains uid₁ e acts := by
      cases hdesc with | diff _ _ hmc _ => exact ⟨_, hmc⟩
    exact typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp [typeOfBinaryApp, ht1, ht2, typeOfInₑ, actionUID?, entityUID?,
        contains_of_mapContains hmc hnd, notActionDescendentOf_sound hdesc hnd, ok]
  | binaryAppMemActionLitSetTt uid₁ xs c ets acts reqty ety₂ hmem hin _ _ ih1 ih2 =>
    intro hwf
    have hnd := hwf.acts_keys_nodup
    obtain ⟨⟨entry, hmc⟩, uids, huids⟩ := isActionLitMemSet_inv hmem
    exact typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp [typeOfBinaryApp, ht1, ht2, typeOfInₛ, actionUID?, entityUID?, entityUIDs?,
        contains_of_mapContains hmc hnd, huids, actionInSet_any hin huids hnd, ok]
  | binaryAppMemActionLitSetFf uid₁ xs c ets acts reqty ety₂ hmem hnin _ _ ih1 ih2 =>
    intro hwf
    have hnd := hwf.acts_keys_nodup
    obtain ⟨⟨entry, hmc⟩, uids, huids⟩ := isActionLitMemSet_inv hmem
    have hany : uids.any (fun u => acts.descendentOf uid₁ u) = false := by
      by_contra hne
      simp only [Bool.not_eq_false, List.any_eq_true] at hne
      obtain ⟨u, hu, hdesc⟩ := hne
      exact hnin (actionInSet_of_mem huids hu (descendentOf_actionDescendentOf hmc hnd hdesc))
    exact typeOfSound_binaryApp (ih1 hwf) (ih2 hwf) fun ht1 ht2 => by
      simp [typeOfBinaryApp, ht1, ht2, typeOfInₛ, actionUID?, entityUID?, entityUIDs?,
        contains_of_mapContains hmc hnd, huids, hany, ok]
  -- set → `typeOfSet` (element pass via `motive_2` IH + `allLub_foldlM`)
  | set x xs c env ty tyList lubTy _ _ hlub ih_x ih_xs =>
    intro hwf
    obtain ⟨tx, cx, hx, htx, _⟩ := ih_x hwf
    obtain ⟨txs, hxs, htxs⟩ := ih_xs hwf
    have hjx : justType (typeOf x c env) = .ok tx := by rw [hx]; rfl
    refine ⟨.set (tx :: txs) (.set lubTy), ∅, ?_, rfl, .refl _⟩
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), List.mapM_cons,
      hjx, hxs, bind, Except.bind, pure, Except.pure, typeOfSet, htx, htxs,
      allLub_foldlM hlub, ok]
  -- HasTypeList (motive_2)
  | nil c env => exact ⟨[], rfl, rfl⟩
  | cons x xs c env ty tys _ _ ih_x ih_xs hwf =>
    obtain ⟨tx, cx, hx, htx, _⟩ := ih_x hwf
    obtain ⟨txs, hxs, htxs⟩ := ih_xs hwf
    have hjx : justType (typeOf x c env) = .ok tx := by rw [hx]; rfl
    exact ⟨tx :: txs, by simp only [List.mapM_cons, hjx, hxs, Except.bind_ok]; rfl,
      by simp only [List.map_cons, htx, htxs]⟩
  -- callExt delegates to the motive_4 IH
  | callExt xfn args c env ty _ ih => exact ih
  -- HasTypeExtCall (motive_4): construction via `typeOfConstructor`, methods via `typeOfCall`
  | decimal s c env a | ip s c env a | datetime s c env a | duration s c env a =>
    obtain ⟨_, hd⟩ := a
    exact ⟨_, ∅, by
      simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), List.mapM_cons,
        List.mapM_nil]
      simp only [justType, typeOfLit, Function.comp_apply, Except.map, bind, Except.bind, pure,
        Except.pure, typeOfCall, typeOfConstructor, hd, ok]
      rfl, by rfl, fun _ => Iff.rfl⟩
  | lessThan a b c env _ _ ih_a ih_b hwf | lessThanOrEqual a b c env _ _ ih_a ih_b hwf
  | greaterThan a b c env _ _ ih_a ih_b hwf | greaterThanOrEqual a b c env _ _ ih_a ih_b hwf
  | offset a b c env _ _ ih_a ih_b hwf | durationSince a b c env _ _ ih_a ih_b hwf =>
    obtain ⟨ta, _, hta, htta, _⟩ := ih_a hwf
    obtain ⟨tb, _, htb, httb, _⟩ := ih_b hwf
    exact ⟨_, ∅, by
      simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), List.mapM_cons,
        List.mapM_nil]
      simp only [justType, hta, htb, Except.map, bind, Except.bind, pure, Except.pure,
        typeOfCall, List.map_cons, List.map_nil, htta, httb, ok]
      rfl, by rfl, fun _ => Iff.rfl⟩
  | isIpv4 a c env _ ih_a hwf | isIpv6 a c env _ ih_a hwf | isLoopback a c env _ ih_a hwf
  | isMulticast a c env _ ih_a hwf | toDate a c env _ ih_a hwf | toTime a c env _ ih_a hwf
  | toMilliseconds a c env _ ih_a hwf | toSeconds a c env _ ih_a hwf
  | toMinutes a c env _ ih_a hwf | toHours a c env _ ih_a hwf | toDays a c env _ ih_a hwf =>
    obtain ⟨ta, _, hta, htta, _⟩ := ih_a hwf
    exact ⟨_, ∅, by
      simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), List.mapM_cons,
        List.mapM_nil]
      simp only [justType, hta, Except.map, bind, Except.bind, pure, Except.pure,
        typeOfCall, List.map_cons, List.map_nil, htta, ok]
      rfl, by rfl, fun _ => Iff.rfl⟩
  | isInRange a xs c env tys _ hip _ ih_a ih_xs hwf =>
    obtain ⟨ta, ca, hta, htta, _⟩ := ih_a hwf
    obtain ⟨txs, hjxs, htxs⟩ := ih_xs hwf
    have hja : justType (typeOf a c env) = .ok ta := by rw [hta]; rfl
    obtain ⟨t, ts, rfl, hall⟩ := hip.cons_all
    refine ⟨.call .isInRange (ta :: txs) (.bool .anyBool), ∅, ?_, rfl, .refl _⟩
    simp only [typeOf, List.mapM₁_eq_mapM (fun x => justType (typeOf x c env)), List.mapM_cons,
      hja, hjxs, bind, Except.bind, pure, Except.pure, typeOfCall, typeOfIsInRange,
      List.map_cons, htta, htxs, hall, ite_true, ok]
  -- getAttr / hasAttr / extHasAttr → `GetAttrOn` / `HasAttrOn` / `ExtHasAttrChain` soundness
  | getAttrRecord x₁ a c env rty ty _ hg ih =>
    exact fun hwf => typeOfSound_getAttr hwf (ih hwf) (.record _ _ _ _ _ _ hg)
  | getAttrEntity x₁ a c ets acts reqty ety ty rty hma _ hg ih =>
    exact fun hwf => typeOfSound_getAttr hwf (ih hwf) (.entity _ _ _ _ _ _ _ _ _ hma hg)
  | hasAttrRecord x₁ a c env rty ty caps _ hin ih =>
    intro hwf
    obtain ⟨b, rfl⟩ := hasAttrInRecord_bool_ty hin
    exact typeOfSound_hasAttr hwf (ih hwf) (.record _ _ _ _ _ _ _ hin)
  | hasAttrRecordNotFound x₁ a c env rty _ hnk ih =>
    exact fun hwf => typeOfSound_hasAttr hwf (ih hwf) (.recordNotFound _ _ _ _ _ hnk)
  | hasAttrEntity x₁ a c ets acts reqty ety ty caps rty hma _ hin ih =>
    intro hwf
    obtain ⟨b, rfl⟩ := hasAttrInRecord_bool_ty hin
    exact typeOfSound_hasAttr hwf (ih hwf) (.entity _ _ _ _ _ _ _ _ _ _ hma hin)
  | hasAttrEntityNotFound x₁ a c ets acts reqty ety rty hma _ hnk ih =>
    exact fun hwf => typeOfSound_hasAttr hwf (ih hwf) (.entityNotFound _ _ _ _ _ _ _ _ hma hnk)
  | hasAttrEnum x₁ a c ets acts reqty ety eids hme _ ih =>
    exact fun hwf => typeOfSound_hasAttr hwf (ih hwf) (.enum _ _ _ _ _ _ _ _ hme)
  | hasAttrActionFf x₁ a c ets acts reqty ety eid entry hnc hpk _ ih =>
    exact fun hwf => typeOfSound_hasAttr hwf (ih hwf) (.action _ _ _ _ _ _ _ _ _ hnc hpk)
  | extHasAttr x₁ a as c env ty₁ oc b cout _ hch _ ih =>
    intro hwf
    obtain ⟨t1, _, h1, ht1, _⟩ := ih hwf
    obtain ⟨c', hc, hce⟩ := extHasAttrChain_sound hwf hch ht1 (ht1 ▸ typeOf_tyWf hwf h1)
    exact ⟨.extHasAttr t1 a as (.bool b), c', by simp only [typeOf, h1, Except.bind_ok, hc, ok],
      rfl, hce⟩
  -- record literal → `typeOfRecord`.
  | record axs c env rty _ ih =>
    intro hwf
    obtain ⟨txs, hmapM, hrty⟩ := ih hwf
    refine ⟨.record txs (.record rty), ∅, ?_, rfl, .refl _⟩
    simp only [typeOf,
      List.mapM₂_eq_mapM (fun p : Attr × Expr => (typeOf p.2 c env).map (fun r => (p.1, r.1))),
      hmapM, Except.bind_ok, ok, hrty]
  -- RecordTypeOf (motive_5): `sorted` reorders the attributes, `lax` is `typeOf`'s `Map.make`.
  | sorted b axs axs' c env atyList hsort _ ih3 hwf =>
    obtain ⟨txs', hmapM', hmap⟩ := ih3 hwf
    obtain ⟨txs, hmapM, hcan⟩ :=
      sortsTo_forall₂ typeOfAttr_key hsort (List.mapM_ok_iff_forall₂.mp hmapM')
    refine ⟨txs, List.mapM_ok_iff_forall₂.mpr hmapM, ?_⟩
    show Map.make (txs.map (Prod.map id (fun t => Qualified.required t.typeOf))) = Map.mk atyList
    rw [Map.make, List.canonicalize_of_map_fst, hcan, ← hmap]
    rfl
  | lax axs c env atys _ ih hwf =>
    obtain ⟨txs, hmapM, hmap⟩ := ih hwf
    exact ⟨txs, hmapM, by rw [hmap]⟩
  -- HasTypeRecord (motive_3) and HasTypeFields (motive_6): nil / cons, handled together (they
  -- share the `nil`/`cons` recursor tags with `HasTypeList`, so cannot be named separately in
  -- `with`).
  | _ =>
    first
    | -- HasTypeRecord.nil
      (intro _; exact ⟨[], rfl, rfl⟩)
    | -- HasTypeRecord.cons
      (rename_i _ a x axs c env ty atyList _ _ _
       intro ihHT ihR hwf
       obtain ⟨tx, cx, hx, htx, _⟩ := ihHT hwf
       obtain ⟨txs, hmapM, hmap⟩ := ihR hwf
       refine ⟨(a, tx) :: txs, ?_, ?_⟩
       · simp only [List.mapM_cons, hx, hmapM, Except.bind_ok]; rfl
       · simp only [List.map_cons, htx, hmap])
    | -- HasTypeFields.nil
      (exact ⟨[], rfl, rfl⟩)
    | -- HasTypeFields.cons
      (rename_i a x axs c env ty atyList _ _ ihHT ihR
       intro hwf
       obtain ⟨tx, cx, hx, htx, _⟩ := ihHT hwf
       obtain ⟨txs, hmapM, hmap⟩ := ihR hwf
       refine ⟨(a, tx) :: txs, ?_, ?_⟩
       · simp only [List.mapM_cons, hx, hmapM, Except.bind_ok]; rfl
       · simp only [List.map_cons, htx, hmap])

end Cedar.Validation.Relational
