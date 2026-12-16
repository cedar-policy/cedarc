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
  CedarxProto.Thm.Request — the fields of the `Request` message, as
  `Cedarx.Proto.requestMsg` reads them, stated as `Runs` facts.
-/
import CedarxProto.Request
import CedarxProto.Thm.Entity

open _root_.Proto

namespace Cedarx.Proto.Thm

open Cedar.Spec (Expr EntityUID)

/-- The `Field` instance of the context entries of `requestMsg n`. -/
abbrev exprF (n : Nat) : Field Expr := @Message.instField Expr _ (exprMsg (exprField n))

/-- The type of the context of `requestMsg n`. -/
abbrev MapE (n : Nat) : Type := @Proto.Map String Expr _ (exprF n)

/-- The `Field` instance of `MapE n`. -/
abbrev mapEF (n : Nat) : Field (MapE n) :=
  @Map.instFieldOfInhabited String Expr _ _ _ (exprF n)

theorem runs_request_principal {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {u : EntityUID}
    (ht : t.fieldNum = 1) (hw : t.wireType = .LEN)
    (h : Runs (Message.parseWithLen : BParsec EntityUID) d q q2 u) :
    Runs (@Message.parseField _ _ (requestMsg n) t) d q q2
      ((fun r => (fun r => { r with principal := Field.merge r.principal u }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (requestMsg n) t =
      parseFieldElement t Cedar.Spec.Proto.Request.principal (update principal) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (runs_guarded hw h).bind runs_pureMergeFn

theorem runs_request_action {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {u : EntityUID}
    (ht : t.fieldNum = 2) (hw : t.wireType = .LEN)
    (h : Runs (Message.parseWithLen : BParsec EntityUID) d q q2 u) :
    Runs (@Message.parseField _ _ (requestMsg n) t) d q q2
      ((fun r => (fun r => { r with action := Field.merge r.action u }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (requestMsg n) t =
      parseFieldElement t Cedar.Spec.Proto.Request.action (update action) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (runs_guarded hw h).bind runs_pureMergeFn

theorem runs_request_resource {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {u : EntityUID}
    (ht : t.fieldNum = 3) (hw : t.wireType = .LEN)
    (h : Runs (Message.parseWithLen : BParsec EntityUID) d q q2 u) :
    Runs (@Message.parseField _ _ (requestMsg n) t) d q q2
      ((fun r => (fun r => { r with resource := Field.merge r.resource u }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (requestMsg n) t =
      parseFieldElement t Cedar.Spec.Proto.Request.resource (update resource) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (runs_guarded hw h).bind runs_pureMergeFn

theorem runs_request_context {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {kv : String × Expr}
    (ht : t.fieldNum = 4) (hw : t.wireType = .LEN)
    (h : @Runs _ (@Field.parse (MapE n) (mapEF n)) d q q2 #[kv]) :
    Runs (@Message.parseField _ _ (requestMsg n) t) d q q2
      ((fun r => (fun (r : Request) => { r with context := Array.append (α := String × Expr) r.context #[kv] }) <$> pure r : MergeFn _)) := by
  have e : @Message.parseField _ _ (requestMsg n) t =
      @parseFieldElement _ (MapE n) (mapEF n) t Cedar.Spec.Proto.Request.context (update context) := by
    rcases t with ⟨fn, wt⟩; simp only at ht; subst ht; rfl
  rw [e]
  exact (@runs_guarded _ (mapEF n) _ _ _ _ _ hw h).bind runs_pureMergeFn

theorem runs_request_skip {n : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag}
    (h1 : t.fieldNum ≠ 1) (h2 : t.fieldNum ≠ 2) (h3 : t.fieldNum ≠ 3) (h4 : t.fieldNum ≠ 4)
    (h : Runs t.wireType.skip d q q2 ()) :
    Runs (@Message.parseField _ _ (requestMsg n) t) d q q2 ignore := by
  rcases t with ⟨fn, wt⟩
  simp only at h1 h2 h3 h4
  rcases fn with _ | _ | _ | _ | _ | fn
  · exact h.bind Runs.pure
  · contradiction
  · contradiction
  · contradiction
  · contradiction
  · exact h.bind Runs.pure

end Cedarx.Proto.Thm
