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
  CedarxProto.Thm.Expr — the fields of the `Expr` message and of the expression
  kinds that are values (`ExtensionFunctionApp`, `Set`, `Record`), as
  `Cedarx.Proto.exprField` reads them, stated as `Runs` facts.
-/
import CedarxProto.Thm.Wire

open _root_.Proto

namespace Cedarx.Proto.Thm

open Cedar.Spec (Expr Prim)
open Cedar.Spec.Proto (ExprKind)

/-- The `Message` instance of `ExtensionFunctionApp` inside `exprField (m + 1)`. -/
@[reducible] def extAppMsg (m : Nat) : Message ExprKind.ExtensionFunctionApp :=
  { parseField := extAppField (exprField m), merge := ExprKind.ExtensionFunctionApp.merge }

/-- The `Message` instance of `Set` inside `exprField (m + 1)`. -/
@[reducible] def setMsg (m : Nat) : Message ExprKind.Set :=
  { parseField := setField (exprField m), merge := ExprKind.Set.merge }

/-- The `Message` instance of `Record` inside `exprField (m + 1)`. -/
@[reducible] def recordMsg (m : Nat) : Message ExprKind.Record :=
  { parseField := recordField (exprField m), merge := ExprKind.Record.merge }

/-! ### `Expr` -/

theorem runs_expr_lit {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {p : Prim}
    (ht : t.fieldNum = 1) (hw : t.wireType = .LEN)
    (h : Runs (Message.parseWithLen : BParsec Prim) d q q2 p) :
    Runs (exprField (m + 1) t) d q q2 (fun r => (fun r => ExprKind.mergePrim r p) <$> pure r) := by
  simp only [exprField, ht]
  exact (runs_guarded hw h).bind runs_pureMergeFn

theorem runs_expr_ext {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag}
    {x : ExprKind.ExtensionFunctionApp} (ht : t.fieldNum = 9) (hw : t.wireType = .LEN)
    (h : Runs (@Message.parseWithLen _ _ (extAppMsg m)) d q q2 x) :
    Runs (exprField (m + 1) t) d q q2 (fun r => (fun r => ExprKind.mergeExtApp r x) <$> pure r) := by
  simp only [exprField, ht]
  exact (@runs_guarded _ (@Message.instField _ _ (extAppMsg m)) _ _ _ _ _ hw h).bind runs_pureMergeFn

theorem runs_expr_set {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {x : ExprKind.Set}
    (ht : t.fieldNum = 14) (hw : t.wireType = .LEN)
    (h : Runs (@Message.parseWithLen _ _ (setMsg m)) d q q2 x) :
    Runs (exprField (m + 1) t) d q q2 (fun r => (fun r => ExprKind.mergeSet r x) <$> pure r) := by
  simp only [exprField, ht]
  exact (@runs_guarded _ (@Message.instField _ _ (setMsg m)) _ _ _ _ _ hw h).bind runs_pureMergeFn

theorem runs_expr_record {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {x : ExprKind.Record}
    (ht : t.fieldNum = 15) (hw : t.wireType = .LEN)
    (h : Runs (@Message.parseWithLen _ _ (recordMsg m)) d q q2 x) :
    Runs (exprField (m + 1) t) d q q2 (fun r => (fun r => ExprKind.mergeRecord r x) <$> pure r) := by
  simp only [exprField, ht]
  exact (@runs_guarded _ (@Message.instField _ _ (recordMsg m)) _ _ _ _ _ hw h).bind runs_pureMergeFn

/-- A field of `Expr` that is not an expression kind (3, and above 16) is skipped. -/
theorem runs_expr_skip {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag}
    (ht : t.fieldNum = 0 ∨ t.fieldNum = 3 ∨ 16 < t.fieldNum)
    (h : Runs t.wireType.skip d q q2 ()) :
    Runs (exprField (m + 1) t) d q q2 ignore := by
  simp only [exprField]
  split <;> first | omega | exact h.bind Runs.pure

/-! ### `ExtensionFunctionApp` -/

theorem runs_extApp_name {pf : Tag → BParsec (MergeFn Expr)} {d : ByteArray} {q q2 : Nat} {t : Tag}
    {n : Cedar.Spec.Name} (ht : t.fieldNum = 1) (hw : t.wireType = .LEN)
    (h : Runs (Field.parse : BParsec Cedar.Spec.Name) d q q2 n) :
    Runs (extAppField pf t) d q q2 (ExprKind.ExtensionFunctionApp.mergeName · n) := by
  simp only [extAppField, ht]
  exact (runs_guarded hw h).bind Runs.pure

theorem runs_extApp_arg {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {x : Expr}
    (ht : t.fieldNum = 2) (hw : t.wireType = .LEN)
    (h : Runs (@Message.parseWithLen _ _ (exprMsg (exprField m))) d q q2 x) :
    Runs (extAppField (exprField m) t) d q q2
      (fun r => (fun r => ExprKind.ExtensionFunctionApp.mergeArgs r #[x]) <$> pure r) := by
  simp only [extAppField, ht]
  exact (runs_guarded hw (h.bind (Runs.pure (a := #[x])))).bind runs_pureMergeFn

theorem runs_extApp_skip {pf : Tag → BParsec (MergeFn Expr)} {d : ByteArray} {q q2 : Nat} {t : Tag}
    (ht : t.fieldNum ≠ 1 ∧ t.fieldNum ≠ 2) (h : Runs t.wireType.skip d q q2 ()) :
    Runs (extAppField pf t) d q q2 ignore := by
  simp only [extAppField]
  split <;> first | omega | exact h.bind Runs.pure

/-! ### `Set` -/

theorem runs_set_elem {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag} {x : Expr}
    (ht : t.fieldNum = 1) (hw : t.wireType = .LEN)
    (h : Runs (@Message.parseWithLen _ _ (exprMsg (exprField m))) d q q2 x) :
    Runs (setField (exprField m) t) d q q2
      (fun r => (fun r => ExprKind.Set.mergeElems r #[x]) <$> pure r) := by
  simp only [setField, ht]
  exact (runs_guarded hw (h.bind (Runs.pure (a := #[x])))).bind runs_pureMergeFn

theorem runs_set_skip {pf : Tag → BParsec (MergeFn Expr)} {d : ByteArray} {q q2 : Nat} {t : Tag}
    (ht : t.fieldNum ≠ 1) (h : Runs t.wireType.skip d q q2 ()) :
    Runs (setField pf t) d q q2 ignore := by
  simp only [setField]
  exact h.bind Runs.pure

/-! ### `Record` -/

theorem runs_record_item {m : Nat} {d : ByteArray} {q q2 : Nat} {t : Tag}
    {kv : String × Expr} (ht : t.fieldNum = 1) (hw : t.wireType = .LEN)
    (h : @Runs _ (@Field.parse (Proto.Map String Expr) (@Map.instFieldOfInhabited String Expr _ _ _
      (@Message.instField Expr _ (exprMsg (exprField m))))) d q q2 #[kv]) :
    Runs (recordField (exprField m) t) d q q2
      (fun r => (fun r => ExprKind.Record.mergeItems r #[kv]) <$> pure r) := by
  simp only [recordField, ht]
  exact (@runs_guarded _ (@Map.instFieldOfInhabited String Expr _ _ _
      (@Message.instField Expr _ (exprMsg (exprField m)))) _ _ _ _ _ hw h).bind runs_pureMergeFn

theorem runs_record_skip {pf : Tag → BParsec (MergeFn Expr)} {d : ByteArray} {q q2 : Nat} {t : Tag}
    (ht : t.fieldNum ≠ 1) (h : Runs t.wireType.skip d q q2 ()) :
    Runs (recordField pf t) d q q2 ignore := by
  simp only [recordField]
  exact h.bind Runs.pure

end Cedarx.Proto.Thm
