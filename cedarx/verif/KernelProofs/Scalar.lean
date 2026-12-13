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

import KernelProofs.Eq
import CedarxSpec.Semantics.InstrSem
import CedarxSpec.Thm.VM.ExtOps
import CedarxSpec.Thm.VM.SimScalar
import CedarxSpec.Thm.Semantics.AstError

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs

open Cedarx.Simulate (erase_prim erase_ext coe_datetime coe_duration apply₁_not_err)

/-! ### Aeneas `I64` and Lean `Int64` -/

theorem toInt_toI64 (x : Std.I64) : (toI64 x).toInt = x.val := rfl

theorem I64_min_eq : I64.min = Int64.MIN := by
  simp [I64.min, I64.numBits, Int64.MIN]

theorem I64_max_eq : I64.max = Int64.MAX := by
  simp [I64.max, I64.numBits, Int64.MAX]

theorem opt_rel (n : Int) (r : Option Std.I64) (hs : ∀ z, r = some z → z.val = n)
    (hn : r = none → ¬ (Int64.MIN ≤ n ∧ n ≤ Int64.MAX)) : r.map toI64 = Int64.ofInt? n := by
  cases r with
  | none =>
    simp only [Option.map_none]
    symm; apply Int64.ofInt?_none_iff.mp
    have := hn rfl
    simp only [Int64.MIN, Int64.MAX] at this ⊢; omega
  | some z =>
    simp only [Option.map_some]
    rw [← hs z rfl, ← toInt_toI64, Int64.ofInt?_toInt]

theorem checked_add_rel (x y : Std.I64) :
    (I64.checked_add x y).map toI64 = (toI64 x).add? (toI64 y) := by
  have h := I64.checked_add_bv_spec x y
  rw [I64_min_eq, I64_max_eq] at h
  apply opt_rel
  · intro z hz; rw [show I64.checked_add x y = core.num.checked_add_IScalar x y from rfl] at hz
    rw [hz] at h; rw [toInt_toI64, toInt_toI64]; exact h.2.2.1
  · intro hz; rw [show I64.checked_add x y = core.num.checked_add_IScalar x y from rfl] at hz
    rw [hz] at h; rw [toInt_toI64, toInt_toI64]; exact h

theorem checked_sub_rel (x y : Std.I64) :
    (I64.checked_sub x y).map toI64 = (toI64 x).sub? (toI64 y) := by
  have h := I64.checked_sub_bv_spec x y
  rw [I64_min_eq, I64_max_eq] at h
  apply opt_rel
  · intro z hz; rw [show I64.checked_sub x y = core.num.checked_sub_IScalar x y from rfl] at hz
    rw [hz] at h; rw [toInt_toI64, toInt_toI64]; exact h.2.2.1
  · intro hz; rw [show I64.checked_sub x y = core.num.checked_sub_IScalar x y from rfl] at hz
    rw [hz] at h; rw [toInt_toI64, toInt_toI64]; exact h

theorem checked_mul_rel (x y : Std.I64) :
    (I64.checked_mul x y).map toI64 = (toI64 x).mul? (toI64 y) := by
  have h := I64.checked_mul_bv_spec x y
  rw [I64_min_eq, I64_max_eq] at h
  apply opt_rel
  · intro z hz; rw [show I64.checked_mul x y = core.num.checked_mul_IScalar x y from rfl] at hz
    rw [hz] at h; rw [toInt_toI64, toInt_toI64]; exact h.2.2.1
  · intro hz; rw [show I64.checked_mul x y = core.num.checked_mul_IScalar x y from rfl] at hz
    rw [hz] at h; rw [toInt_toI64, toInt_toI64]; exact h

theorem lt_iff (x y : Std.I64) : x < y ↔ toI64 x < toI64 y := by
  rw [Int64.lt_iff_toInt_lt, toInt_toI64, toInt_toI64]; rfl

/-! ### Errors and results -/

/-- `prog.CedarError` is `Cedar.Spec.Error`. -/
def toCedarError : prog.CedarError → Cedar.Spec.Error
  | .EntityDoesNotExist => .entityDoesNotExist
  | .AttrDoesNotExist => .attrDoesNotExist
  | .TagDoesNotExist => .tagDoesNotExist
  | .TypeError => .typeError
  | .ArithBoundsError => .arithBoundsError
  | .ExtensionError => .extensionError

def ofCedarError : Cedar.Spec.Error → prog.CedarError
  | .entityDoesNotExist => .EntityDoesNotExist
  | .attrDoesNotExist => .AttrDoesNotExist
  | .tagDoesNotExist => .TagDoesNotExist
  | .typeError => .TypeError
  | .arithBoundsError => .ArithBoundsError
  | .extensionError => .ExtensionError
  | .cstError _ => .ExtensionError

theorem toCedarError_ofCedarError (e : Cedar.Spec.Error) (he : Cedarx.isAstError e) :
    toCedarError (ofCedarError e) = e := by
  cases e <;> first | rfl | simp [Cedarx.isAstError] at he

/-- The result of an instruction of the Rust VM, `Ok` of a cell or `Err` of a stop, and the
    result of the Cedar operation it computes correspond, as `InstrSem.finish` uses it: a value
    is pushed erased, Cedar's `typeError` is a fault (the Rust's `Fault`), any other error is
    the same error. -/
def ResR (m : Mem) : Cedar.Spec.Result Value → core.result.Result prog.Cell exec.Stop → Prop
  | .ok v, .Ok c => CellR m (Cedarx.InstrSem.erase v) c
  | .error .typeError, .Err (.Vm .Fault) => True
  | .error e, .Err (.Cedar e') => e ≠ .typeError ∧ toCedarError e' = e
  | _, _ => False

/-! ### Numbers

Integers, decimals, datetimes and durations are numbers: a cell holds one as its tag and the
bits of its `Int64` (`CellR`). `numVal t i` is the number of tag `t` and `Int64` `i`. -/

/-- The number of tag `t` (`TAG_INT`, `TAG_DEC`, `TAG_DT` or `TAG_DUR`) and `Int64` `i`. -/
def numVal (t : UInt8) (i : Int64) : Value :=
  if t = TAG_DEC then .ext (.decimal i)
  else if t = TAG_DT then .ext (.datetime ⟨i⟩)
  else if t = TAG_DUR then .ext (.duration ⟨i⟩)
  else .prim (.int i)

@[simp] theorem numVal_int (i : Int64) : numVal TAG_INT i = .prim (.int i) := by
  simp [numVal, TAG_INT, TAG_DEC, TAG_DT, TAG_DUR]
@[simp] theorem numVal_dec (i : Int64) : numVal TAG_DEC i = .ext (.decimal i) := by simp [numVal]
@[simp] theorem numVal_dt (i : Int64) : numVal TAG_DT i = .ext (.datetime ⟨i⟩) := by
  simp [numVal, TAG_DEC, TAG_DT]
@[simp] theorem numVal_dur (i : Int64) : numVal TAG_DUR i = .ext (.duration ⟨i⟩) := by
  simp [numVal, TAG_DEC, TAG_DT, TAG_DUR]

theorem isNum_cases {t : UInt8} (h : isNum t = true) :
    t = TAG_INT ∨ t = TAG_DEC ∨ t = TAG_DT ∨ t = TAG_DUR := by
  simp only [isNum, Bool.or_eq_true, beq_iff_eq] at h; tauto

theorem numOf_numVal {t : UInt8} (h : isNum t = true) (i : Int64) :
    numOf (numVal t i) = some i ∧ valTag (numVal t i) = t := by
  rcases isNum_cases h with rfl | rfl | rfl | rfl <;> simp [numOf, valTag]

/-- A number is `numVal` of its tag and its `Int64`. -/
theorem eq_numVal {v : Value} {i : Int64} (h : numOf v = some i) : v = numVal (valTag v) i := by
  rcases v with ⟨q⟩ | _ | _ | ⟨x⟩
  all_goals (try cases q) <;> (try cases x)
  all_goals simp [numOf] at h
  all_goals (subst h; simp [valTag])

theorem numVal_canonical (t : UInt8) (i : Int64) : Canonical (numVal t i) := by
  unfold numVal; split_ifs <;> simp [Canonical]

/-- The cell of a number. -/
theorem cnum_corr (m : Mem) (t : Std.U8) (x : Std.I64) (ht : isNum (toU8 t) = true) :
    exec.cnum t x ⦃ c => CellR m (numVal (toU8 t) (toI64 x)) c ⦄ := by
  unfold exec.cnum
  simp only [lift, bind_ok, WP.spec_ok]
  obtain ⟨hn, hv⟩ := numOf_numVal ht (toI64 x)
  exact cellR_num hn hv.symm (by rw [toU64_hcast])

theorem cint_corr (m : Mem) (x : Std.I64) (i : Int64) (h : toI64 x = i) :
    exec.cint x ⦃ c => CellR m (.prim (.int i)) c ⦄ := by
  unfold exec.cint
  simp only [lift, bind_ok, WP.spec_ok, CellR, mem.TAG_INT]
  refine ⟨rfl, ?_⟩
  rw [toU64_hcast, h]

/-! ### The two-operand number instructions -/

/-- The operand tags a two-operand number instruction accepts. -/
def Tags2 : prog.Op → UInt8 → UInt8 → Prop
  | .Lt, t1, t2 | .Le, t1, t2 => t1 = t2 ∧ (t1 = TAG_INT ∨ t1 = TAG_DT ∨ t1 = TAG_DUR)
  | .Add, t1, t2 | .Sub, t1, t2 | .Mul, t1, t2 => t1 = TAG_INT ∧ t2 = TAG_INT
  | .DecLt, t1, t2 | .DecLe, t1, t2 | .DecGt, t1, t2 | .DecGe, t1, t2 =>
    t1 = TAG_DEC ∧ t2 = TAG_DEC
  | .DtOffset, t1, t2 => t1 = TAG_DT ∧ t2 = TAG_DUR
  | .DtSince, t1, t2 => t1 = TAG_DT ∧ t2 = TAG_DT
  | _, _, _ => False

open Cedarx in
/-- The Cedar operation a two-operand number instruction of the Rust VM computes, on operands
    of tags `t1` and `t2` (`InstrSem.exec1` of the instruction the Rust one is compiled from). -/
def int2Sem (es : Entities) (op : prog.Op) (t1 t2 : UInt8) (i j : Int64) : Cedar.Spec.Result Value :=
  let v1 := numVal t1 i
  let v2 := numVal t2 j
  match op with
  | .Lt => apply₂ .less v1 v2 es
  | .Le => apply₂ .lessEq v1 v2 es
  | .Add => apply₂ .add v1 v2 es
  | .Sub => apply₂ .sub v1 v2 es
  | .Mul => apply₂ .mul v1 v2 es
  | .DecLt => InstrSem.extCall .decimalLt [v1, v2]
  | .DecLe => InstrSem.extCall .decimalLe [v1, v2]
  | .DecGt => InstrSem.extCall .decimalGt [v1, v2]
  | .DecGe => InstrSem.extCall .decimalGe [v1, v2]
  | .DtOffset => InstrSem.extCall .offset [v1, v2]
  | .DtSince => InstrSem.extCall .durationSince [v1, v2]
  | _ => .error .typeError

theorem cbool_corr (m : Mem) (b b' : Bool) (h : b = b') :
    exec.cbool b ⦃ c => CellR m (.prim (.bool b')) c ⦄ := by
  subst h; unfold exec.cbool; cases b <;> simp [CellR, mem.TAG_BOOL]

/-- What `exec_step` computes for a two-operand number instruction once its operands `(i, j)`
    are read: the `Ok` arm of its `match`. -/
def int2Res : prog.Op → Std.I64 → Std.I64 → Std.Result (core.result.Result prog.Cell exec.Stop)
  | .Lt, i, j => do let c ← exec.cbool (i < j); ok (.Ok c)
  | .Le, i, j => do let c ← exec.cbool (i <= j); ok (.Ok c)
  | .DecLt, i, j => do let c ← exec.cbool (i < j); ok (.Ok c)
  | .DecLe, i, j => do let c ← exec.cbool (i <= j); ok (.Ok c)
  | .DecGt, i, j => do let c ← exec.cbool (i > j); ok (.Ok c)
  | .DecGe, i, j => do let c ← exec.cbool (i >= j); ok (.Ok c)
  | .Add, i, j => exec.add_or i j mem.TAG_INT .ArithBoundsError
  | .Sub, i, j => exec.sub_or i j mem.TAG_INT .ArithBoundsError
  | .Mul, i, j => exec.mul_or i j
  | .DtOffset, i, j => exec.add_or i j mem.TAG_DT .ExtensionError
  | .DtSince, i, j => exec.sub_or i j mem.TAG_DUR .ExtensionError
  | _, _, _ => exec.fault prog.Cell

theorem add_or_corr (m : Mem) (x y : Std.I64) (t : Std.U8) (ht : isNum (toU8 t) = true)
    (e : prog.CedarError) :
    exec.add_or x y t e ⦃ r => ∀ R : Cedar.Spec.Result Value,
      R = ((toI64 x).add? (toI64 y)).elim (.error (toCedarError e))
        (fun z => .ok (numVal (toU8 t) z)) → toCedarError e ≠ .typeError → ResR m R r ⦄ := by
  have hr := checked_add_rel x y
  unfold exec.add_or
  simp only [lift, bind_ok]
  cases hc : x.checked_add y with
  | none =>
    rw [hc] at hr
    simp [← hr, ResR]
  | some z =>
    rw [hc] at hr
    simp only [Option.map_some] at hr
    refine WP.spec_bind (cnum_corr m t z ht) ?_
    intro c hc'
    simp only [WP.spec_ok, ← hr, Option.elim_some]
    rintro R rfl -
    simp only [ResR]
    unfold numVal at hc' ⊢
    split_ifs at hc' ⊢ <;> simpa [Cedarx.InstrSem.erase] using hc'

theorem sub_or_corr (m : Mem) (x y : Std.I64) (t : Std.U8) (ht : isNum (toU8 t) = true)
    (e : prog.CedarError) :
    exec.sub_or x y t e ⦃ r => ∀ R : Cedar.Spec.Result Value,
      R = ((toI64 x).sub? (toI64 y)).elim (.error (toCedarError e))
        (fun z => .ok (numVal (toU8 t) z)) → toCedarError e ≠ .typeError → ResR m R r ⦄ := by
  have hr := checked_sub_rel x y
  unfold exec.sub_or
  simp only [lift, bind_ok]
  cases hc : x.checked_sub y with
  | none =>
    rw [hc] at hr
    simp [← hr, ResR]
  | some z =>
    rw [hc] at hr
    simp only [Option.map_some] at hr
    refine WP.spec_bind (cnum_corr m t z ht) ?_
    intro c hc'
    simp only [WP.spec_ok, ← hr, Option.elim_some]
    rintro R rfl -
    simp only [ResR]
    unfold numVal at hc' ⊢
    split_ifs at hc' ⊢ <;> simpa [Cedarx.InstrSem.erase] using hc'

theorem int2Res_corr (m : Mem) (es : Entities) (op : prog.Op) (t1 t2 : UInt8)
    (ht : Tags2 op t1 t2) (x y : Std.I64) :
    int2Res op x y ⦃ r => ResR m (int2Sem es op t1 t2 (toI64 x) (toI64 y)) r ⦄ := by
  cases op <;> simp only [Tags2] at ht
  all_goals try (obtain ⟨rfl, rfl⟩ := ht)
  case Lt | Le =>
    obtain ⟨rfl, ht⟩ := ht
    simp only [int2Res, int2Sem]
    refine WP.spec_bind (cbool_corr m _ _ rfl) ?_
    intro c hc
    rcases ht with rfl | rfl | rfl
    all_goals
      simp only [WP.spec_ok, ResR, apply₂, numVal_int, numVal_dt, numVal_dur, erase_prim]
      convert hc using 4
      first
        | (simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, toInt_toI64]; done)
        | (show Ext.Datetime.lt _ _ = true ↔ _
           simp [Ext.Datetime.lt, Int64.lt_iff_toInt_lt, toInt_toI64])
        | (show Ext.Datetime.le _ _ = true ↔ _
           simp [Ext.Datetime.le, Int64.le_iff_toInt_le, toInt_toI64])
  case DecLt | DecLe | DecGt | DecGe =>
    simp only [int2Res, int2Sem, numVal_dec]
    refine WP.spec_bind (cbool_corr m _ _ rfl) ?_
    intro c hc
    simp only [WP.spec_ok, ResR, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, erase_prim]
    convert hc using 4
    simp [Int64.lt_iff_toInt_lt, Int64.le_iff_toInt_le, toInt_toI64]
  case Add =>
    simp only [int2Res, int2Sem, numVal_int]
    apply WP.spec_mono (add_or_corr m x y mem.TAG_INT (by rw [toU8_TAG_INT]; decide) _)
    intro r hr
    apply hr _ _ (by simp [toCedarError])
    simp only [apply₂, intOrErr, toU8_TAG_INT, numVal_int]
    cases (toI64 x).add? (toI64 y) <;> rfl
  case Sub =>
    simp only [int2Res, int2Sem, numVal_int]
    apply WP.spec_mono (sub_or_corr m x y mem.TAG_INT (by rw [toU8_TAG_INT]; decide) _)
    intro r hr
    apply hr _ _ (by simp [toCedarError])
    simp only [apply₂, intOrErr, toU8_TAG_INT, numVal_int]
    cases (toI64 x).sub? (toI64 y) <;> rfl
  case Mul =>
    have hr := checked_mul_rel x y
    simp only [int2Res, int2Sem, numVal_int, exec.mul_or, lift, bind_ok]
    cases hc : x.checked_mul y with
    | none =>
      rw [hc] at hr
      simp [apply₂, intOrErr, ← hr, ResR, toCedarError]
    | some z =>
      rw [hc] at hr
      simp only [Option.map_some] at hr
      refine WP.spec_bind (cint_corr m z _ rfl) ?_
      intro c hc'
      simp only [WP.spec_ok, ResR, apply₂, intOrErr, ← hr, erase_prim]
      exact hc'
  case DtOffset =>
    simp only [int2Res, int2Sem, numVal_dt, numVal_dur]
    apply WP.spec_mono (add_or_corr m x y mem.TAG_DT (by rw [toU8_TAG_DT]; decide) _)
    intro r hr
    apply hr _ _ (by simp [toCedarError])
    simp only [Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, res, Ext.Datetime.offset, toU8_TAG_DT,
      numVal_dt]
    cases (toI64 x).add? (toI64 y) <;> simp [toCedarError]
  case DtSince =>
    simp only [int2Res, int2Sem, numVal_dt]
    apply WP.spec_mono (sub_or_corr m x y mem.TAG_DUR (by rw [toU8_TAG_DUR]; decide) _)
    intro r hr
    apply hr _ _ (by simp [toCedarError])
    simp only [Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, res, Ext.Datetime.durationSince,
      toU8_TAG_DUR, numVal_dur]
    cases (toI64 x).sub? (toI64 y) <;> simp [toCedarError]

/-! ### The one-operand integer instructions -/

theorem I64_bounds (x : Std.I64) : -2^63 ≤ x.val ∧ x.val < 2^63 := by
  constructor <;> scalar_tac

theorem toI64_eq_of_toInt {x : Std.I64} {i : Int64} (h : x.val = i.toInt) : toI64 x = i :=
  Int64.toInt_inj.mp (by rw [toInt_toI64, h])

theorem toI64_eq_of_bv {x : Std.I64} {i : Int64} (h : x.bv = i.toBitVec) : toI64 x = i :=
  Int64.toBitVec_inj.mp h

theorem tmod_day (m : Int) :
    (0 ≤ m → 0 ≤ m.tmod 86400000 ∧ m.tmod 86400000 ≤ m ∧ m.tmod 86400000 < 86400000) ∧
    (m < 0 → m ≤ m.tmod 86400000 ∧ m.tmod 86400000 ≤ 0 ∧ -86400000 < m.tmod 86400000) := by
  have pos : ∀ n : Int, 0 ≤ n →
      0 ≤ n.tmod 86400000 ∧ n.tmod 86400000 ≤ n ∧ n.tmod 86400000 < 86400000 := by
    intro n hn
    rw [Int.tmod_eq_emod_of_nonneg hn]
    have h1 := Int.mul_ediv_add_emod n 86400000
    have h2 := Int.ediv_nonneg hn (show (0 : Int) ≤ 86400000 by decide)
    have h3 := Int.emod_nonneg n (show (86400000 : Int) ≠ 0 by decide)
    have h4 := Int.emod_lt_of_pos n (show (0 : Int) < 86400000 by decide)
    omega
  refine ⟨pos m, fun hm => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, m = -n := ⟨-m, by omega⟩
  rw [Int.neg_tmod]
  have := pos n (by omega)
  omega

theorem toI64_MS : toI64 ext.MS_PER_DAY = msPerDay := by
  apply toI64_eq_of_toInt; simp [ext.MS_PER_DAY, msPerDay]

theorem time_of_day_corr (v : Std.I64) :
    ext.time_of_day v ⦃ r => toI64 r = timeOfDay (toI64 v) ⦄ := by
  unfold ext.time_of_day
  have hms : ext.MS_PER_DAY.val = 86400000 := by simp [ext.MS_PER_DAY]
  step*
  · rename_i r0 _ hr0 hlt
    have e0 : toI64 r0 = toI64 v % msPerDay :=
      toI64_eq_of_toInt (by rw [Int64.toInt_mod, ← toI64_MS, toInt_toI64, toInt_toI64, hr0])
    have hlt' : toI64 r0 < 0 := by
      rw [Int64.lt_iff_toInt_lt, toInt_toI64]; exact hlt
    simp only [timeOfDay, ← e0, hlt', ↓reduceIte]
    apply toI64_eq_of_toInt
    have := I64_bounds r
    rw [Int64.toInt_add, toInt_toI64, ← toI64_MS, toInt_toI64, ← r_post, Int.bmod_eq_of_le this.1 this.2]
  · rename_i hlt
    have e0 : toI64 r = toI64 v % msPerDay :=
      toI64_eq_of_toInt (by rw [Int64.toInt_mod, ← toI64_MS, toInt_toI64, toInt_toI64, r_post])
    have hlt' : ¬ toI64 r < 0 := by
      rw [Int64.lt_iff_toInt_lt, toInt_toI64]; exact hlt
    simp only [timeOfDay, ← e0, hlt', ↓reduceIte]

theorem date_floor_corr (v : Std.I64) :
    ext.date_floor v ⦃ o => o.map toI64 = dateFloor? (toI64 v) ⦄ := by
  unfold ext.date_floor
  have hms : ext.MS_PER_DAY.val = 86400000 := by simp [ext.MS_PER_DAY]
  have hb := tmod_day v.val
  have hv := I64_bounds v
  step*
  · rw [I64_min_eq]; simp only [Int64.MIN]; rw [hms] at r_post
    rcases le_or_gt 0 v.val with h | h
    · have := hb.1 h; omega
    · have := hb.2 h; omega
  all_goals
    have e0 : toI64 r = toI64 v % msPerDay :=
      toI64_eq_of_toInt (by rw [Int64.toInt_mod, ← toI64_MS, toInt_toI64, toInt_toI64, r_post])
    have et : toI64 t = toI64 v - toI64 r := by
      apply toI64_eq_of_toInt
      have := I64_bounds t
      rw [Int64.toInt_sub, toInt_toI64, toInt_toI64, ← t_post, Int.bmod_eq_of_le this.1 this.2]
  · rename_i hlt
    have hlt' : toI64 r < 0 := by
      rw [Int64.lt_iff_toInt_lt, toInt_toI64]; exact hlt
    simp only [dateFloor?, ← e0, ← et, hlt', ↓reduceIte]
    rw [checked_sub_rel, toI64_MS]
  · rename_i hlt
    have hlt' : ¬ toI64 r < 0 := by
      rw [Int64.lt_iff_toInt_lt, toInt_toI64]; exact hlt
    simp only [dateFloor?, ← e0, ← et, hlt', ↓reduceIte, Option.map_some]

theorem div_corr (v d : Std.I64) (hd : 0 < d.val) :
    (v / d) ⦃ z => toI64 z = toI64 v / toI64 d ⦄ := by
  obtain ⟨z, hz, _, hbv⟩ := I64.div_bv_spec (x := v) (y := d) (by omega) (by omega)
  rw [hz, WP.spec_ok]
  exact toI64_eq_of_bv (hbv.trans (by rw [Int64.toBitVec_div]; rfl))

/-- The operand tag of a one-operand number instruction. -/
def tag1 : prog.Op → UInt8
  | .Neg => TAG_INT
  | .DurMs | .DurSecs | .DurMins | .DurHours | .DurDays => TAG_DUR
  | .DtTime | .DtDate => TAG_DT
  | _ => TAG_INT

open Cedarx in
/-- The Cedar operation a one-operand number instruction of the Rust VM computes, on an operand
    of tag `tag1 op`. -/
def int1Sem (op : prog.Op) (i : Int64) : Cedar.Spec.Result Value :=
  let v := numVal (tag1 op) i
  match op with
  | .Neg => apply₁ .neg v
  | .DurMs => InstrSem.extCall .toMilliseconds [v]
  | .DurSecs => InstrSem.extCall .toSeconds [v]
  | .DurMins => InstrSem.extCall .toMinutes [v]
  | .DurHours => InstrSem.extCall .toHours [v]
  | .DurDays => InstrSem.extCall .toDays [v]
  | .DtTime => InstrSem.extCall .toTime [v]
  | .DtDate => InstrSem.extCall .toDate [v]
  | _ => .error .typeError

/-- What `exec_step` computes for a one-operand number instruction once its operand `v` is
    read: the `Ok` arm of its `match`. -/
def int1Res : prog.Op → Std.I64 → Std.Result (core.result.Result prog.Cell exec.Stop)
  | .Neg, v => exec.neg_or v
  | .DurMs, v => do let c1 ← exec.cint v; ok (.Ok c1)
  | .DurSecs, v => do let i1 ← v / 1000#i64; let c1 ← exec.cint i1; ok (.Ok c1)
  | .DurMins, v => do let i1 ← v / 60000#i64; let c1 ← exec.cint i1; ok (.Ok c1)
  | .DurHours, v => do let i1 ← v / 3600000#i64; let c1 ← exec.cint i1; ok (.Ok c1)
  | .DurDays, v => do let i1 ← v / ext.MS_PER_DAY; let c1 ← exec.cint i1; ok (.Ok c1)
  | .DtTime, v => do let i1 ← ext.time_of_day v; let c1 ← exec.cnum mem.TAG_DUR i1; ok (.Ok c1)
  | .DtDate, v => exec.date_or v
  | _, _ => exec.fault prog.Cell

theorem int1Res_corr (m : Mem) (op : prog.Op) (x : Std.I64) :
    int1Res op x ⦃ r => ResR m (int1Sem op (toI64 x)) r ⦄ := by
  cases op
  all_goals simp only [int1Res, int1Sem, tag1, exec.neg_or, exec.date_or, numVal_int, numVal_dt,
    numVal_dur]
  all_goals try (simp [exec.fault, ResR]; done)
  case DurMs =>
    refine WP.spec_bind (cint_corr m x _ rfl) ?_
    intro c hc
    simp only [WP.spec_ok, ResR, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, erase_prim,
      Ext.Datetime.Duration.toMilliseconds]
    exact hc
  case DurSecs =>
    refine WP.spec_bind (div_corr x _ (by decide)) ?_
    intro z hz
    refine WP.spec_bind (cint_corr m z _ hz) ?_
    intro c hc
    simp only [WP.spec_ok, ResR, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, erase_prim]
    rw [toSeconds_eq]
    convert hc using 5
    rfl
  case DurMins =>
    refine WP.spec_bind (div_corr x _ (by decide)) ?_
    intro z hz
    refine WP.spec_bind (cint_corr m z _ hz) ?_
    intro c hc
    simp only [WP.spec_ok, ResR, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, erase_prim]
    rw [toMinutes_eq]
    convert hc using 5
    rfl
  case DurHours =>
    refine WP.spec_bind (div_corr x _ (by decide)) ?_
    intro z hz
    refine WP.spec_bind (cint_corr m z _ hz) ?_
    intro c hc
    simp only [WP.spec_ok, ResR, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, erase_prim]
    rw [toHours_eq]
    convert hc using 5
    rfl
  case DurDays =>
    refine WP.spec_bind (div_corr x _ (by simp [ext.MS_PER_DAY])) ?_
    intro z hz
    refine WP.spec_bind (cint_corr m z _ hz) ?_
    intro c hc
    simp only [WP.spec_ok, ResR, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, erase_prim]
    rw [toDays_eq]
    convert hc using 5
    rw [toI64_MS]; rfl
  case DtTime =>
    refine WP.spec_bind (time_of_day_corr x) ?_
    intro z hz
    refine WP.spec_bind (cnum_corr m mem.TAG_DUR z (by rw [toU8_TAG_DUR]; decide)) ?_
    intro c hc
    simp only [WP.spec_ok, ResR, Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, erase_ext]
    rw [toU8_TAG_DUR, numVal_dur, hz, timeOfDay_eq] at hc
    exact hc
  case DtDate =>
    refine WP.spec_bind (date_floor_corr x) ?_
    intro o ho
    rw [dateFloor?_eq] at ho
    simp only [Cedarx.InstrSem.extCall, Cedarx.ExtOp.fn, call, res]
    cases hd : Ext.Datetime.toDate ⟨toI64 x⟩ with
    | none =>
      rw [hd] at ho
      cases o with
      | none => simp [ResR, toCedarError]
      | some z => simp at ho
    | some d =>
      rw [hd] at ho
      cases o with
      | none => simp at ho
      | some z =>
        simp only [Option.map_some, Option.some.injEq] at ho
        refine WP.spec_bind (cnum_corr m mem.TAG_DT z (by rw [toU8_TAG_DT]; decide)) ?_
        intro c hc
        simp only [WP.spec_ok, ResR, coe_datetime, erase_ext]
        rw [toU8_TAG_DT, numVal_dt, ho] at hc
        exact hc
  case Neg =>
    split
    · rename_i hx
      have hv : x.val = -2^63 := by rw [hx]; rfl
      have : (toI64 x).neg? = none := by
        apply Int64.ofInt?_none_iff.mp; rw [toInt_toI64, hv]; simp [Int64.MAX]
      simp [apply₁, intOrErr, this, ResR, toCedarError]
    · rename_i hx
      step*
      · intro e; apply hx; apply (IScalar.eq_equiv _ _).mpr; rw [e]
        simp [I64.min, I64.rMin, I64.numBits]
      · have hn : (toI64 x).neg? = some (toI64 i) := by
          rw [Int64.neg?, toInt_toI64, ← i_post, ← toInt_toI64, Int64.ofInt?_toInt]
        simp only [apply₁, intOrErr, hn]
        refine WP.spec_bind (cint_corr m i _ rfl) ?_
        intro c hc
        simp only [WP.spec_ok, ResR, erase_prim]
        exact hc

/-! ### On stack cells -/

/-- `Not` on a cell holding a boolean (the `need` check passed). -/
theorem not_cell (m : Mem) (c : prog.Cell) (b : Bool) (h : CellR m (.prim (.bool b)) c) :
    exec.cbool (decide (c.pay = 0#u64)) ⦃ r => ResR m (apply₁ .not (.prim (.bool b))) (.Ok r) ⦄ := by
  simp only [CellR] at h
  refine WP.spec_mono (cbool_corr m _ (!b) ?_) ?_
  · cases b <;> simp_all [UScalar.eq_equiv]
  · intro r hr; simpa [ResR, apply₁, erase_prim] using hr

theorem CellR.tag_val {m : Mem} {v : Value} {c : prog.Cell} (h : CellR m v c) :
    c.tag.val = (valTag v).toNat := by
  rcases v with ⟨p⟩ | _ | _ | ⟨x⟩
  · cases p
    · simp only [CellR] at h; rw [h.1]; rfl
    · simp only [CellR] at h; rw [h.1]; rfl
    all_goals (simp only [CellR] at h; rw [← toU8_toNat, h.2.1])
  · simp only [CellR] at h; rw [← toU8_toNat, h.2.1]
  · simp only [CellR] at h; rw [← toU8_toNat, h.2.1]
  · cases x
    case ipaddr => simp only [CellR] at h; rw [← toU8_toNat, h.2.1]
    all_goals (simp only [CellR] at h; rw [h.1]; rfl)

/-- A cell holding a number holds `numVal` of its tag and of its payload. -/
theorem CellR.numVal {m : Mem} {v : Value} {c : prog.Cell} (h : CellR m v c)
    (hn : isNum (toU8 c.tag) = true) :
    v = numVal (toU8 c.tag) (toI64 (UScalar.hcast .I64 c.pay)) ∧ isNum (valTag v) = true := by
  have ht : toU8 c.tag = valTag v := by
    apply UInt8.toNat_inj.mp; rw [toU8_toNat, h.tag_val]
  rw [ht] at hn ⊢
  obtain ⟨i, hi⟩ := Option.isSome_iff_exists.mp (isNum_valTag.mp hn)
  obtain ⟨-, hp⟩ := h.num hi
  have : toI64 (UScalar.hcast .I64 c.pay) = i := by
    have e : (toU64 c.pay).toInt64 = i := by rw [hp]; simp
    rw [← e]; rfl
  rw [this]
  exact ⟨eq_numVal hi, hn⟩

end KernelProofs
