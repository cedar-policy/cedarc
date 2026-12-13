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

/-
  CedarxProto.Thm.Entity — the fields of the `Entity` and `Entities` messages, as
  `Cedarx.Proto.entityMsg` and `Cedarx.Proto.entitiesMsg` read them, stated as
  `Runs` facts, and `Message.interpret?` from a run over the whole input.
-/
import CedarxProto.Thm.Expr

open _root_.Proto

namespace Cedarx.Proto.Thm

open Cedar.Spec (Value EntityUID)
open private parseMessageHelper from Protobuf.Message

/-- The `Field` instance of the attribute and tag maps of `entityMsg n`. -/
abbrev MapV (n : Nat) : Type := @Proto.Map String Value _ (valueField n)

/-- The `Field` instance of `MapV n`. -/
abbrev mapVF (n : Nat) : Field (MapV n) :=
  @Map.instFieldOfInhabited String Value _ _ _ (valueField n)

/-- The `Field` instance of the entities of `entitiesMsg n`. -/
abbrev entF (n : Nat) : Field Entity := @Message.instField Entity _ (entityMsg n)


theorem runs_entity_uid {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {u : EntityUID}
    (ht : t.fieldNum = 1) (hw : t.wireType = .LEN)
    (h : Runs (Message.parseWithLen : BParsec EntityUID) d q q2 u) :
    Runs (@Message.parseField _ _ (entityMsg n) t) d q q2
      ((fun r => (fun r => { r with uid := Field.merge r.uid u }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (entityMsg n) t = parseFieldElement t Entity.uid (update uid) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (runs_guarded hw h).bind runs_pureMergeFn

theorem runs_entity_attr {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {kv : String × Value}
    (ht : t.fieldNum = 2) (hw : t.wireType = .LEN)
    (h : @Runs _ (@Field.parse (MapV n) (mapVF n)) d q q2 #[kv]) :
    Runs (@Message.parseField _ _ (entityMsg n) t) d q q2
      ((fun r => (fun r => { r with attrs := r.attrs ++ #[kv] }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (entityMsg n) t =
      @parseFieldElement _ (MapV n) (mapVF n) t Entity.attrs (update attrs) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (@runs_guarded _ (mapVF n) _ _ _ _ _ hw h).bind runs_pureMergeFn

theorem runs_entity_anc {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {u : EntityUID}
    (ht : t.fieldNum = 3) (hw : t.wireType = .LEN)
    (h : Runs (Message.parseWithLen : BParsec EntityUID) d q q2 u) :
    Runs (@Message.parseField _ _ (entityMsg n) t) d q q2
      ((fun r => (fun r => { r with ancestors := r.ancestors ++ #[u] }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (entityMsg n) t =
      parseFieldElement (β := Repeated EntityUID) t Entity.ancestors (update ancestors) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (runs_guarded (β := Repeated EntityUID) hw (h.bind Runs.pure)).bind runs_pureMergeFn

theorem runs_entity_tag {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {kv : String × Value}
    (ht : t.fieldNum = 4) (hw : t.wireType = .LEN)
    (h : @Runs _ (@Field.parse (MapV n) (mapVF n)) d q q2 #[kv]) :
    Runs (@Message.parseField _ _ (entityMsg n) t) d q q2
      ((fun r => (fun r => { r with tags := r.tags ++ #[kv] }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (entityMsg n) t =
      @parseFieldElement _ (MapV n) (mapVF n) t Entity.tags (update tags) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (@runs_guarded _ (mapVF n) _ _ _ _ _ hw h).bind runs_pureMergeFn

theorem runs_entity_skip {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag}
    (h1 : t.fieldNum ≠ 1) (h2 : t.fieldNum ≠ 2) (h3 : t.fieldNum ≠ 3) (h4 : t.fieldNum ≠ 4)
    (h : Runs t.wireType.skip d q q2 ()) :
    Runs (@Message.parseField _ _ (entityMsg n) t) d q q2 ignore := by
  rcases t with ⟨fn, wt⟩
  simp only at h1 h2 h3 h4
  rcases fn with _ | _ | _ | _ | _ | fn
  · exact h.bind Runs.pure
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact h.bind Runs.pure

theorem runs_entities_ent {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {x : Entity}
    (ht : t.fieldNum = 1) (hw : t.wireType = .LEN)
    (h : Runs (@Message.parseWithLen Entity _ (entityMsg n)) d q q2 x) :
    Runs (@Message.parseField _ _ (entitiesMsg n) t) d q q2
      ((fun r => (fun r => { r with entities := r.entities ++ #[x] }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (entitiesMsg n) t =
      @parseFieldElement _ (@Repeated Entity (entF n)) (@Repeated.instField Entity (entF n)) t Entities.entities
        (update entities) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (@runs_guarded (@Repeated Entity (entF n)) (@Repeated.instField Entity (entF n)) _ _ _ _ _ hw
    (h.bind Runs.pure)).bind runs_pureMergeFn

theorem runs_entities_skip {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag}
    (h1 : t.fieldNum ≠ 1) (h : Runs t.wireType.skip d q q2 ()) :
    Runs (@Message.parseField _ _ (entitiesMsg n) t) d q q2 ignore := by
  rcases t with ⟨fn, wt⟩
  simp only at h1
  rcases fn with _ | _ | fn
  · exact h.bind Runs.pure
  · contradiction
  · exact h.bind Runs.pure

/-- Merging a UID into the default UID gives it back. -/
theorem uid_merge_default (u : EntityUID) : Field.merge (default : EntityUID) u = u := by
  rcases u with ⟨⟨id, path⟩, eid⟩
  rfl

/-- A message read over the whole input is what `Message.interpret?` returns. -/
theorem interpret_of_runs {α} [Inhabited α] [Message α] {d : ByteArray} {x : α}
    (h : Runs (parseMessageHelper d.size default) d 0 d.size x) :
    (Message.interpret? d : Except String α) = .ok x := by
  have hr : Runs (Message.parse : BParsec α) d 0 d.size x := by
    unfold Message.parse Message.parseWithSize
    refine runs_remaining.bind ?_
    rw [Nat.sub_zero]
    refine h.bind ?_
    refine (?_ : Runs BParsec.eof d d.size d.size ()).bind Runs.pure
    unfold BParsec.eof
    refine runs_pos.bind ?_
    refine (show Runs BParsec.size d d.size d.size d.size from rfl).bind ?_
    rw [ite_eq_left_of_eq_true _ _ (eq_true (Nat.le_refl _))]
    exact Runs.pure
  unfold Runs at hr
  simp only [Message.interpret?, BParsec.run, ByteArray.byte_iter, hr]

end Cedarx.Proto.Thm
