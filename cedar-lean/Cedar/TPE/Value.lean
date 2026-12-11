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

import Cedar.Spec.Value
import Cedar.Validation.Types
import Cedar.Data.SizeOf

/-!
This file defines partial values. These are values where the attributes of records may be only
partially known.
-/

namespace Cedar.TPE

open Cedar.Data
open Cedar.Spec
open Cedar.Validation

mutual

/--
Possibly-partial information about one record attribute (or entity tag).
-/
inductive AttrState where
  /-- The attribute exists and its value is fully known -/
  | value (v : Value)
  /-- The attribute exists and is a record, of which only part is known -/
  | partialRecord (r : PartialRecord)
  /-- The attribute exists but its value is unknown -/
  | present
  /-- The attribute is known not to exist -/
  | absent
  /-- Whether the attribute exists at all is unknown -/
  | unknown

/--
A record in which attributes may be only partially known.

An attribute that `attrs` does not list is `absent` if the record is `closed`, and `unknown`
otherwise. Records from user input are open. Records from concrete data are closed, since a concrete
record has no attributes beyond those it lists. Closing a record against the schema
(`PartialRecord.close`) lists every declared attribute, so looking up an attribute no longer needs
the declared types.
-/
structure PartialRecord where
  attrs  : Map Attr AttrState
  closed : Bool

end

deriving instance Repr for AttrState, PartialRecord
deriving instance Inhabited for AttrState
deriving instance Inhabited for PartialRecord

/--
The state of an attribute in a partial record.

Any attribute `r` does not list is `absent` if `r` is closed, and `unknown` otherwise.
-/
def PartialRecord.attr (r : PartialRecord) (a : Attr) : AttrState :=
  (r.attrs.find? a).getD (if r.closed then .absent else .unknown)

def AttrState.exists? : AttrState → Bool
  | .value _
  | .partialRecord _
  | .present => true
  | .absent
  | .unknown => false

def AttrState.isUnknown : AttrState → Bool
  | .unknown => true
  | _        => false

/--
Whether the attribute exists, if that is known.
-/
def AttrState.decideExists? : AttrState → Option Bool
  | .unknown => .none
  | s        => .some s.exists?

/--
The partial information about an attribute implied by its type.
-/
def AttrState.ofDeclared : Option QualifiedType → AttrState
  | .some (.required _) => .present
  | .some (.optional _) => .unknown
  | .none               => .absent

/--
Is `r` fully concrete at the record type `rty`.

Every declared attribute must be listed, possibly as `absent`.
-/
def PartialRecord.isConcreteAt (r : PartialRecord) (rty : RecordType) : Bool :=
  (rty.toList.all λ (k, _) => (r.attrs.find? k).isSome) &&
  (r.attrs.toList.attach₂.all λ x =>
    match hx : x.val.snd with
    | .value _ => (rty.find? x.val.fst).isSome
    | .absent  => true
    | .partialRecord r' =>
      match (rty.find? x.val.fst).map Qualified.getType with
      | .some (.record rty') =>
        have : sizeOf r' < sizeOf r := by
          have h := x.property
          rw [hx] at h
          rcases r with ⟨⟨_⟩, _⟩
          simp only [Map.toList_mk_id, Map.mk.sizeOf_spec, PartialRecord.mk.sizeOf_spec,
            AttrState.partialRecord.sizeOf_spec] at *
          omega
        PartialRecord.isConcreteAt r' rty'
      | _ => false
    | .present
    | .unknown => false)
termination_by sizeOf r

mutual

/--
The attribute as a concrete value, if it is fully known.
-/
def AttrState.asValueAt? (s : AttrState) (qty? : Option QualifiedType) : Option Value :=
  match s, qty?.map Qualified.getType with
  | .value v, _ => .some v
  | .partialRecord r, .some (.record rty) => (PartialRecord.asValues? r rty).map Value.record
  | _, _ => .none
termination_by sizeOf s

/--
Convert to a concrete record, if it is fully known given its type.
-/
def PartialRecord.asValues? (r : PartialRecord) (rty : RecordType) : Option (Map Attr Value) :=
  if r.isConcreteAt rty
  then .some (Map.make (r.attrs.toList.attach₂.filterMap
    (λ (x : { x : Attr × AttrState // sizeOf x.snd < 1 + sizeOf r.attrs.toList }) =>
      have : sizeOf x.val.snd < sizeOf r := by
        have h := x.property
        rcases r with ⟨⟨_⟩, _⟩
        simp only [Map.toList_mk_id, Map.mk.sizeOf_spec, PartialRecord.mk.sizeOf_spec] at *
        omega
      ((AttrState.asValueAt? x.val.snd (rty.find? x.val.fst)).map (Prod.mk x.val.fst)))))
  else .none
termination_by sizeOf r

end

/--
Does the concrete record `m` lack an attribute declared in `rty`, at any depth?
-/
def omitsDeclared (m : Map Attr Value) (rty : RecordType) : Bool :=
  rty.toList.any λ (k, qty) =>
    match h : m.find? k, qty.getType with
    | .none, _ => true
    | .some (.record m'), .record rty' =>
      have : sizeOf m' < sizeOf m := by
        have := Map.sizeOf_lt_of_find? h
        simp only [Value.record.sizeOf_spec] at this
        omega
      omitsDeclared m' rty'
    | .some _, _ => false
termination_by sizeOf m

mutual

/--
`AttrState.close` on a concrete value. Only a record that omits a declared attribute, at any depth,
changes: it becomes a closed partial record that lists the omission as absent.
-/
def AttrState.ofValue (v : Value) (ty : CedarType) : AttrState :=
  match v, ty with
  | .record m, .record rty =>
    if omitsDeclared m rty then .partialRecord (PartialRecord.ofConcrete m rty) else .value v
  | v, _ => .value v
termination_by sizeOf v

/--
Build a partial record from a fully concrete record given its type: the closed record of the
values, closed against the types (see `PartialRecord.close`). A declared attribute the record lacks
is absent, including in nested records.
-/
def PartialRecord.ofConcrete (m : Map Attr Value) (rty : RecordType) : PartialRecord :=
  { attrs := Map.make (
      (rty.toList.map λ (k, qty) => (k,
        match h : m.find? k with
        | .some v =>
          have : sizeOf v < sizeOf m := Map.sizeOf_lt_of_find? h
          AttrState.ofValue v qty.getType
        | .none => .absent)) ++
      (m.toList.map λ (k, v) => (k, .value v)))
  , closed := true }
termination_by sizeOf m

end

/--
Build a partial record from a fully concrete set of entity tags with the declared tag type `tty?`:
the closed record of the tag values, each closed against the tag type. A tag the entity lacks is
absent.
-/
def PartialRecord.ofConcreteTags (m : Map Tag Value) (tty? : Option CedarType) : PartialRecord :=
  { attrs := m.mapOnValues λ v => match tty? with
      | .some tty => AttrState.ofValue v tty
      | .none     => .value v
  , closed := true }

mutual

def AttrState.close (s : AttrState) (ty : CedarType) : AttrState :=
  match s, ty with
  | .partialRecord r, .record rty => .partialRecord (PartialRecord.close r rty)
  | .value v, ty => AttrState.ofValue v ty
  | s, _ => s
termination_by sizeOf s

/--
Close `r` against its declared attribute types `rty`: copy the attributes `r` lists, then
overwrite each declared one.

A declared attribute `r` lists is closed against its type, except that a listed `unknown` on a
required attribute becomes `present`. One `r` does not list is `absent` if `r` is closed, and is
filled in from its type if `r` is open: `present` if required, `unknown` if optional. The result is
closed, so undeclared attributes are `absent`.
-/
def PartialRecord.close (r : PartialRecord) (rty : RecordType) : PartialRecord :=
  { attrs := Map.make (
      (rty.toList.map λ (k, qty) => (k,
        match h : r.attrs.find? k with
        | .some s =>
          have : sizeOf s < sizeOf r := by
            have := Map.sizeOf_lt_of_find? h
            rcases r with ⟨⟨_⟩, _⟩
            simp only [PartialRecord.mk.sizeOf_spec] at *
            omega
          -- The record exists, so a required attribute does too.
          if s.isUnknown && qty.isRequired then .present else AttrState.close s qty.getType
        | .none => if r.closed then .absent else AttrState.ofDeclared (.some qty))) ++
      r.attrs.toList)
  , closed := true }
termination_by sizeOf r

end

mutual

/--
Is `s` consistent with the concrete (possibly absent) attribute value `o`?
-/
def AttrState.consistentWith (s : AttrState) (o : Option Value) : Bool :=
  match s, o with
  | .value v, .some v'                  => v == v'
  | .partialRecord r, .some (.record m) =>
    r.attrs.wellFormed && m.wellFormed && PartialRecord.consistentWith r m
  | .present, .some _                   => true
  | .absent,  .none                     => true
  | .unknown, _                         => true
  | _, _                                => false
termination_by sizeOf s

/--
Is `r` consistent with the concrete record `m`?

An attribute a closed `r` does not list is absent, so `m` must not have it.
-/
def PartialRecord.consistentWith (r : PartialRecord) (m : Map Attr Value) : Bool :=
  (r.attrs.toList.attach₂.all λ x => AttrState.consistentWith x.val.snd (m.find? x.val.fst)) &&
  (!r.closed || m.toList.all λ (k, _) => r.attrs.contains k)
termination_by sizeOf r
decreasing_by
  have h := x.property
  rcases r with ⟨⟨_⟩, _⟩
  simp only [Map.toList_mk_id, Map.mk.sizeOf_spec, PartialRecord.mk.sizeOf_spec] at *
  omega

end

end Cedar.TPE
