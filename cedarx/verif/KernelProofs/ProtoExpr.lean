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

import KernelProofs.ProtoValue
import CommonProofs
import CedarxProto.Thm.Expr

/-!
# Extension values in the protobuf loader

`ext_arg` and `ext_app` (`kernel/src/proto.rs`) against `CedarProto`'s `Expr` and
`ExtensionFunctionApp` messages and `extExprToValue` (as restated in `Cedarx.Proto`).

The loader parses the strings of `decimal`, `ip`, `datetime` and `duration` with the parsers
of `cedar-common-kernel`, which read them in place in the message. `ExtAgree` says that they
agree with Cedar's Lean parsers; `ext_agree` proves it from the theorems of `CommonProofs`
(`decimal_parse_rel`, `ip_rel` and `ip_fields_rel`, `datetime_parse_rel`, `duration_parse_rel`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Proto.Thm
open Cedar.Spec (Prim Value Expr ExtFun)
open Cedar.Spec.Proto (ExprKind)

namespace KernelProofs.ProtoExpr

open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8 KernelProofs.ProtoName KernelProofs.ProtoValue
open KernelProofs.Pack
open private parseMessageHelper from Protobuf.Message

/-- The kernel's parsers of the extension strings (`proto::parse_decimal`, `parse_ip`,
    `parse_datetime`, `parse_duration`) agree with Cedar's: when one returns a value on the
    bytes of a string, Cedar's parser returns the same value on the string. Proved by
    `ext_agree`. -/
structure ExtAgree : Prop where
  decimal : ∀ (b : Slice Std.U8) (o q : Std.Usize) (v : Std.I64) (s : String),
    proto.parse_decimal b o q = ok (some v) → s.toUTF8 = (sBytes b).extract o.val q.val →
    Cedar.Spec.Ext.Decimal.decimal s = some (toI64 v)
  ip : ∀ (b : Slice Std.U8) (o q : Std.Usize) (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64)
    (s : String), proto.parse_ip b o q = ok (some (v6, pre, hi, lo)) →
    s.toUTF8 = (sBytes b).extract o.val q.val →
    ∃ ip, Cedar.Spec.Ext.IPAddr.ip s = some ip ∧
      Cedarx.Packed.ipFields ip = (v6, toU8 pre, toU64 hi, toU64 lo)
  datetime : ∀ (b : Slice Std.U8) (o q : Std.Usize) (v : Std.I64) (s : String),
    proto.parse_datetime b o q = ok (some v) → s.toUTF8 = (sBytes b).extract o.val q.val →
    Cedar.Spec.Ext.Datetime.parse s = some ⟨toI64 v⟩
  duration : ∀ (b : Slice Std.U8) (o q : Std.Usize) (v : Std.I64) (s : String),
    proto.parse_duration b o q = ok (some v) → s.toUTF8 = (sBytes b).extract o.val q.val →
    Cedar.Spec.Ext.Datetime.Duration.parse s = some ⟨toI64 v⟩

/-- The bytes of `b[o..q]` are those of `s`, as the parsers of `CommonProofs` state it. -/
theorem slice_rel {b : Slice Std.U8} {o q : Std.Usize} {s : String}
    (hs : s.toUTF8 = (sBytes b).extract o.val q.val) :
    (b.val.slice o.val q.val).map CommonProofs.toU8 = s.toUTF8.data.toList := by
  rw [hs, ProtoName.extract_bs]; rfl

theorem toI64_toInt (v : Std.I64) : (toI64 v).toInt = v.val := by
  simp [toI64]

theorem ext_agree : ExtAgree where
  decimal := by
    intro b o q v s ho hs
    unfold proto.parse_decimal at ho
    have := CommonProofs.decimal_parse_rel (slice_rel hs) ho
    show Cedar.Spec.Ext.Decimal.parse s = _
    cases hp : Cedar.Spec.Ext.Decimal.parse s with
    | none => simp [hp] at this
    | some d =>
      simp only [hp, Option.map_some, Option.some.injEq] at this
      rw [← toI64_toInt v] at this
      exact congrArg some (Int64.toInt_inj.mp this.symm)
  ip := by
    intro b o q v6 pre hi lo s ho hs
    unfold proto.parse_ip at ho
    obtain ⟨n, hn, h3⟩ := bind_eq_ok.mp ho
    have hr := CommonProofs.ip_rel (slice_rel hs) hn
    cases n with
    | none => simp at h3
    | some n =>
      simp only at h3
      obtain ⟨r, hr', h4⟩ := bind_eq_ok.mp h3
      have h5 : r = (v6, pre, hi, lo) := by simpa using h4
      subst h5
      cases hp : Cedar.Spec.Ext.IPAddr.ip s with
      | none => simp [hp] at hr
      | some n' =>
        simp only [hp, Option.map_some, Option.some.injEq] at hr
        obtain ⟨e1, e2, e3, e4⟩ := CommonProofs.ip_fields_rel (n' := n') hr hr'
        exact ⟨n', rfl, Prod.ext e1.symm (Prod.ext e2.symm
          (Prod.ext (UInt64.toBitVec_inj.mp e3.symm) (UInt64.toBitVec_inj.mp e4.symm)))⟩
  datetime := by
    intro b o q v s ho hs
    unfold proto.parse_datetime at ho
    have := CommonProofs.datetime_parse_rel (slice_rel hs) ho
    cases hp : Cedar.Spec.Ext.Datetime.parse s with
    | none => simp [hp] at this
    | some d =>
      simp only [hp, Option.map_some, Option.some.injEq] at this
      rw [← toI64_toInt v] at this
      obtain ⟨x⟩ := d
      exact congrArg some (congrArg _ (Int64.toInt_inj.mp this.symm))
  duration := by
    intro b o q v s ho hs
    unfold proto.parse_duration at ho
    have := CommonProofs.duration_parse_rel (slice_rel hs) ho
    cases hp : Cedar.Spec.Ext.Datetime.Duration.parse s with
    | none => simp [hp] at this
    | some d =>
      simp only [hp, Option.map_some, Option.some.injEq] at this
      rw [← toI64_toInt v] at this
      obtain ⟨x⟩ := d
      exact congrArg some (congrArg _ (Int64.toInt_inj.mp this.symm))

/-- The converse of `ExtAgree`: when Cedar's parser returns a value on a string whose bytes are
`b[o..q]`, the kernel's parser returns `some` and the same value. The range `o ≤ q ≤ b.length` is
the one the parsers require. Proved by `ext_complete`. -/
structure ExtComplete : Prop where
  decimal : ∀ (b : Slice Std.U8) (o q : Std.Usize) (d : Std.I64) (s : String),
    o.val ≤ q.val → q.val ≤ b.length → s.toUTF8 = (sBytes b).extract o.val q.val →
    Cedar.Spec.Ext.Decimal.decimal s = some (toI64 d) →
    ∃ v, proto.parse_decimal b o q = ok (some v) ∧ v = d
  ip : ∀ (b : Slice Std.U8) (o q : Std.Usize) (ip : Cedar.Spec.Ext.IPAddr.IPNet) (s : String),
    o.val ≤ q.val → q.val ≤ b.length → s.toUTF8 = (sBytes b).extract o.val q.val →
    Cedar.Spec.Ext.IPAddr.ip s = some ip →
    ∃ v6 pre hi lo, proto.parse_ip b o q = ok (some (v6, pre, hi, lo)) ∧
      Cedarx.Packed.ipFields ip = (v6, toU8 pre, toU64 hi, toU64 lo)
  datetime : ∀ (b : Slice Std.U8) (o q : Std.Usize) (d : Std.I64) (s : String),
    o.val ≤ q.val → q.val ≤ b.length → s.toUTF8 = (sBytes b).extract o.val q.val →
    Cedar.Spec.Ext.Datetime.parse s = some ⟨toI64 d⟩ →
    ∃ v, proto.parse_datetime b o q = ok (some v) ∧ v = d
  duration : ∀ (b : Slice Std.U8) (o q : Std.Usize) (d : Std.I64) (s : String),
    o.val ≤ q.val → q.val ≤ b.length → s.toUTF8 = (sBytes b).extract o.val q.val →
    Cedar.Spec.Ext.Datetime.Duration.parse s = some ⟨toI64 d⟩ →
    ∃ v, proto.parse_duration b o q = ok (some v) ∧ v = d

theorem ext_complete : ExtComplete where
  decimal := by
    intro b o q d s ho hq hs hd
    unfold proto.parse_decimal
    obtain ⟨w, hw, ew⟩ := CommonProofs.decimal_parse_complete (slice_rel hs) ho hq hd
    refine ⟨w, hw, ?_⟩
    rw [toI64_toInt] at ew
    exact IScalar.eq_of_val_eq ew
  ip := by
    intro b o q n s ho hq hs hn
    obtain ⟨w, hw, ew⟩ := CommonProofs.ip_complete (slice_rel hs) ho hq hn
    obtain ⟨r, hr⟩ := CommonProofs.ok_of_total (CommonProofs.ip_fields_total w)
    obtain ⟨e1, e2, e3, e4⟩ := CommonProofs.ip_fields_rel (n' := n) ew hr
    refine ⟨r.1, r.2.1, r.2.2.1, r.2.2.2, ?_, ?_⟩
    · unfold proto.parse_ip
      rw [hw]
      simp only [Std.bind_ok, hr]
    · exact Prod.ext e1.symm (Prod.ext e2.symm
        (Prod.ext (UInt64.toBitVec_inj.mp e3.symm) (UInt64.toBitVec_inj.mp e4.symm)))
  datetime := by
    intro b o q d s ho hq hs hd
    unfold proto.parse_datetime
    obtain ⟨w, hw, ew⟩ := CommonProofs.datetime_parse_complete (slice_rel hs) ho hq hd
    refine ⟨w, hw, ?_⟩
    simp only [toI64_toInt] at ew
    exact IScalar.eq_of_val_eq ew
  duration := by
    intro b o q d s ho hq hs hd
    unfold proto.parse_duration
    obtain ⟨w, hw, ew⟩ := CommonProofs.duration_parse_complete (slice_rel hs) ho hq hd
    refine ⟨w, hw, ?_⟩
    simp only [toI64_toInt] at ew
    exact IScalar.eq_of_val_eq ew

/-- The Cedar value of a Rust extension value. -/
def ExtR : proto.Ext → Value → Prop
  | .Decimal i, v => v = .ext (.decimal (toI64 i))
  | .Ip v6 pre hi lo, v => ∃ ip, v = .ext (.ipaddr ip) ∧
      Cedarx.Packed.ipFields ip = (v6, toU8 pre, toU64 hi, toU64 lo)
  | .Datetime i, v => v = .ext (.datetime ⟨toI64 i⟩)
  | .Duration i, v => v = .ext (.duration ⟨toI64 i⟩)

/-- The Cedar expression of an argument of an extension call. -/
def ArgR (b : Slice Std.U8) : proto.Arg → Expr → Prop
  | .Str x y, ex => ∃ str : String, ex = .lit (.string str) ∧
      str.toUTF8 = (sBytes b).extract x.val y.val
  | .Ext t, ex => ∃ fn args v, ex = .call fn args ∧ Cedarx.Proto.extExprToValue fn args = .ok v ∧
      ExtR t v

theorem is_kind_eq (f : Std.U32) :
    proto.is_kind f = ok (decide (f.val = 1 ∨ f.val = 2 ∨ (4 ≤ f.val ∧ f.val ≤ 16))) := by
  unfold proto.is_kind
  by_cases h1 : f = 1#u32
  · simp [h1]
  · by_cases h2 : f = 2#u32
    · simp [h2]
    · have h1' : f.val ≠ 1 := fun e => h1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      have h2' : f.val ≠ 2 := fun e => h2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      simp only [h1, h2, ↓reduceIte, h1', h2', false_or]
      by_cases h4 : f ≥ 4#u32
      · simp only [h4, ↓reduceIte]
        congr 1
        rw [Bool.eq_iff_iff]; simp only [decide_eq_true_eq]
        constructor
        · intro h; exact ⟨by scalar_tac, by scalar_tac⟩
        · intro h; scalar_tac
      · simp only [h4, ↓reduceIte]
        congr 1
        rw [Bool.eq_iff_iff]; simp only [Bool.false_eq_true, decide_eq_true_eq, false_iff, not_and]
        intro h; scalar_tac

theorem checked_add_eq {t d v : Std.I64} (h : I64.checked_add t d = some v) :
    toI64 v = toI64 t + toI64 d := by
  have := I64.checked_add_bv_spec t d
  simp only [I64.checked_add] at h
  rw [h] at this
  obtain ⟨-, -, -, hbv⟩ := this
  apply Int64.toBitVec_inj.mp
  simp only [toI64, Int64.toBitVec_ofBitVec, Int64.toBitVec_add, hbv]

/-- What the loop of `ext_app` has read: the function, if any, and the arguments. -/
def AppInv (b : Slice Std.U8) (f : Std.U8) (nargs : Std.Usize) (a1 a2 : proto.Arg)
    (acc : ExprKind.ExtensionFunctionApp) : Prop :=
  (f.val = 0 ∨ ∃ fn, f.val = fnCode fn ∧ fnCode fn ≠ 0 ∧ acc.fn = fn) ∧
  acc.args.size = nargs.val ∧ nargs.val ≤ 2 ∧
  (∀ h : 0 < acc.args.size, ArgR b a1 acc.args[0]) ∧
  (∀ h : 1 < acc.args.size, ArgR b a2 acc.args[1])

theorem mergePrim_default (p : Prim) : ExprKind.mergePrim (default : Expr) p = .lit p := by
  show Expr.lit (Prim.merge default p) = _
  rw [prim_merge_default]

theorem not_kind {f : Std.U32} (h : ¬ (f.val = 1 ∨ f.val = 2 ∨ (4 ≤ f.val ∧ f.val ≤ 16))) :
    f.val = 0 ∨ f.val = 3 ∨ 16 < f.val := by omega

theorem max_nest_val : proto.MAX_NEST.val = 128 := by simp [proto.MAX_NEST]

/-- The `Message Expr` instance of `Cedarx.Proto.exprField n`. -/
abbrev EM (n : Nat) : _root_.Proto.Message Expr := Cedarx.Proto.exprMsg (Cedarx.Proto.exprField n)

theorem eq_val'' {x y : Std.Usize} (h : ¬(x != y) = true) : x.val = y.val := by
  simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h; rw [h]

theorem toList_two {α} (a : Array α) (h : a.size = 2) : a.toList = [a[0], a[1]] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x, y], _ => rfl

theorem toList_one {α} (a : Array α) (h : a.size = 1) : a.toList = [a[0]] := by
  obtain ⟨l⟩ := a
  match l, h with
  | [x], _ => rfl

theorem fn_of_code {fn : ExtFun} {k : Nat} (h : fnCode fn = k) (hk : k ≠ 0) :
    (k = 1 → fn = .decimal) ∧ (k = 2 → fn = .ip) ∧ (k = 3 → fn = .datetime) ∧
      (k = 4 → fn = .duration) ∧ (k = 5 → fn = .offset) := by
  cases fn <;> simp only [fnCode] at h <;> subst h <;> simp_all

section
variable (b : Slice Std.U8)

/-- The end of `ext_app`: the value of the call the loop read. -/
theorem app_end (hx : ExtAgree) (f : Std.U8) (nargs : Std.Usize) (a1 a2 : proto.Arg)
    (acc : ExprKind.ExtensionFunctionApp) (t : proto.Ext)
    (hif : f.val = 0 ∨ ∃ fn, f.val = fnCode fn ∧ fnCode fn ≠ 0 ∧ acc.fn = fn)
    (hsize : acc.args.size = nargs.val)
    (h0 : ∀ h : 0 < acc.args.size, ArgR b a1 acc.args[0])
    (h1 : ∀ h : 1 < acc.args.size, ArgR b a2 acc.args[1])
    (h : (if f = 0#u8 then ok (core.result.Result.Err (proto.ProtoError.Missing s)) else
      if f = proto.FN_OFFSET then
        if nargs != 2#usize then ok (core.result.Result.Err (proto.ProtoError.Ext s)) else
        match a1 with
        | proto.Arg.Str _ _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
        | proto.Arg.Ext e1 =>
          match a2 with
          | proto.Arg.Str _ _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
          | proto.Arg.Ext e2 =>
            match e1 with
            | proto.Ext.Decimal _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
            | proto.Ext.Ip _ _ _ _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
            | proto.Ext.Datetime t =>
              match e2 with
              | proto.Ext.Decimal _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
              | proto.Ext.Ip _ _ _ _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
              | proto.Ext.Datetime _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
              | proto.Ext.Duration d => do
                let o ← lift (I64.checked_add t d)
                match o with
                | none => ok (core.result.Result.Err (proto.ProtoError.Ext s))
                | some v => ok (core.result.Result.Ok (proto.Ext.Datetime v))
            | proto.Ext.Duration _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))
      else
        if nargs != 1#usize then ok (core.result.Result.Err (proto.ProtoError.Ext s)) else
        match a1 with
        | proto.Arg.Str x y => do
          let r ←
            if f = proto.FN_DECIMAL then do
              let o ← proto.parse_decimal b x y
              match o with
              | none => ok none
              | some v => ok (some (proto.Ext.Decimal v))
            else if f = proto.FN_IP then do
              let o ← proto.parse_ip b x y
              match o with
              | none => ok none
              | some t =>
                let (v6, pre, hi, lo) := t
                ok (some (proto.Ext.Ip v6 pre hi lo))
            else if f = proto.FN_DATETIME then do
              let o ← proto.parse_datetime b x y
              match o with
              | none => ok none
              | some v => ok (some (proto.Ext.Datetime v))
            else do
              let o ← proto.parse_duration b x y
              match o with
              | none => ok none
              | some v => ok (some (proto.Ext.Duration v))
          match r with
          | none => ok (core.result.Result.Err (proto.ProtoError.Ext x))
          | some x1 => ok (core.result.Result.Ok x1)
        | proto.Arg.Ext _ => ok (core.result.Result.Err (proto.ProtoError.Ext s))) =
      ok (core.result.Result.Ok t)) :
    ∃ v, Cedarx.Proto.extExprToValue acc.fn acc.args.toList = .ok v ∧ ExtR t v := by
  split at h
  · simp at h
  rename_i hf0
  rcases hif with hif | ⟨fn, hcode, hc, hfn⟩
  · exact absurd (UScalar.eq_of_val_eq (by rw [hif]; rfl)) hf0
  obtain ⟨c1, c2, c3, c4, c5⟩ := fn_of_code hcode.symm (by omega)
  split at h
  · -- offset
    rename_i hf5
    have hfn5 : fn = .offset := c5 (by rw [hf5]; simp [proto.FN_OFFSET])
    split at h
    · simp at h
    rename_i hn
    have hnv : nargs.val = 2 := by have := eq_val'' hn; simpa using this
    have hl := toList_two acc.args (by omega)
    have ha0 := h0 (by omega)
    have ha1 := h1 (by omega)
    split at h
    · simp at h
    rename_i e1
    split at h
    · simp at h
    rename_i e2
    split at h <;> try simp at h
    rename_i t'
    split at h <;> try simp at h
    rename_i d
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have ho' : I64.checked_add t' d = o := ok_inj ho
    split at h
    · simp at h
    rename_i v
    have := ok_inj h
    simp only [core.result.Result.Ok.injEq] at this
    subst this
    obtain ⟨fn1, args1, v1, hx1, hv1, hr1⟩ := ha0
    obtain ⟨fn2, args2, v2, hx2, hv2, hr2⟩ := ha1
    simp only [ExtR] at hr1 hr2
    subst hr1 hr2
    refine ⟨.ext (.datetime ⟨toI64 t' + toI64 d⟩), ?_, by simp only [ExtR]; rw [checked_add_eq (ho'.trans rfl)]⟩
    rw [hfn, hfn5, hl, hx1, hx2]
    simp only [Cedarx.Proto.extExprToValue, hv1, hv2]
    rfl
  · rename_i hf5
    split at h
    · simp at h
    rename_i hn
    have hnv : nargs.val = 1 := by have := eq_val'' hn; simpa using this
    have hl := toList_one acc.args (by omega)
    have ha0 := h0 (by omega)
    split at h
    · rename_i x y
      obtain ⟨str, hxe, hstr⟩ := ha0
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      split at h
      · simp at h
      rename_i x1
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      rw [hfn, hl, hxe]
      split at hr
      · rename_i hd
        have hfd : fn = .decimal := c1 (by rw [hd]; simp [proto.FN_DECIMAL])
        obtain ⟨o, ho, hr⟩ := bind_eq_ok.mp hr
        split at hr
        · simp at hr
        rename_i v
        have := ok_inj hr; simp only [Option.some.injEq] at this; subst this
        refine ⟨.ext (.decimal (toI64 v)), ?_, rfl⟩
        simp only [hfd, Cedarx.Proto.extExprToValue, hx.decimal b x y v str ho hstr]
      split at hr
      · rename_i _ hd
        have hfd : fn = .ip := c2 (by rw [hd]; simp [proto.FN_IP])
        obtain ⟨o, ho, hr⟩ := bind_eq_ok.mp hr
        split at hr
        · simp at hr
        rename_i tt
        obtain ⟨v6, pre, hi, lo⟩ := tt
        have := ok_inj hr; simp only [Option.some.injEq] at this; subst this
        obtain ⟨ip, hip, hfl⟩ := hx.ip b x y v6 pre hi lo str ho hstr
        refine ⟨.ext (.ipaddr ip), ?_, ip, rfl, hfl⟩
        simp only [hfd, Cedarx.Proto.extExprToValue, hip]
      split at hr
      · rename_i _ _ hd
        have hfd : fn = .datetime := c3 (by rw [hd]; simp [proto.FN_DATETIME])
        obtain ⟨o, ho, hr⟩ := bind_eq_ok.mp hr
        split at hr
        · simp at hr
        rename_i v
        have := ok_inj hr; simp only [Option.some.injEq] at this; subst this
        refine ⟨.ext (.datetime ⟨toI64 v⟩), ?_, rfl⟩
        simp only [hfd, Cedarx.Proto.extExprToValue, hx.datetime b x y v str ho hstr]
      · rename_i h1' h2' h3'
        have hfd : fn = .duration := by
          have hfn' := hcode
          have n1 : f.val ≠ 1 := fun e => h1' (UScalar.eq_of_val_eq (by rw [e]; simp [proto.FN_DECIMAL]))
          have n2 : f.val ≠ 2 := fun e => h2' (UScalar.eq_of_val_eq (by rw [e]; simp [proto.FN_IP]))
          have n3 : f.val ≠ 3 := fun e => h3' (UScalar.eq_of_val_eq (by rw [e]; simp [proto.FN_DATETIME]))
          have n5 : f.val ≠ 5 := fun e => hf5 (UScalar.eq_of_val_eq (by rw [e]; simp [proto.FN_OFFSET]))
          cases fn <;> simp_all [fnCode]
        obtain ⟨o, ho, hr⟩ := bind_eq_ok.mp hr
        split at hr
        · simp at hr
        rename_i v
        have := ok_inj hr; simp only [Option.some.injEq] at this; subst this
        refine ⟨.ext (.duration ⟨toI64 v⟩), ?_, rfl⟩
        simp only [hfd, Cedarx.Proto.extExprToValue, hx.duration b x y v str ho hstr]
    · simp at h

open _root_.Proto in
mutual

theorem ext_arg_loop_ok (hx : ExtAgree) (s e : Std.Usize) (he : e.val ≤ b.length) (m : Nat) (depth : Std.U32)
    (hd : depth.val < 128) :
    ∀ (a : proto.Arg) (seen : Bool) (p : Std.Usize) (acc : Expr) (a' : proto.Arg),
      p.val ≤ e.val → e.val - s.val ≤ m → s.val ≤ p.val →
      (seen = false → acc = default) → (seen = true → ArgR b a acc) →
      proto.ext_arg_loop b s e depth a seen p = ok (.Ok a') →
      ∃ x : Expr, Runs (@parseMessageHelper Expr _ (EM (m + 1))
        (e.val - p.val) acc) (sBytes b) p.val e.val x ∧ ArgR b a' x := by
  intro a seen p acc a' hpe hm hsp hf ht h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.ext_arg_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
        is_kind_eq] at h
      split at h
      · rename_i hk
        cases seen
        · have hacc := hf rfl
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            have hw : (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag).wireType = .LEN := by
              rw [hw2]; rfl
            split at h
            · -- a string literal
              rename_i hf1
              have hfv : f.val = 1 := by rw [hf1]; rfl
              obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
              rcases r2 with ⟨x, y⟩ | err
              · obtain ⟨str, hst, hxb, hxy, hy⟩ := lit_str_loop_ok b o q2 (by omega) o o false o
                  default x y hoq2 (fun _ => rfl) (fun h => by cases h) hr2
                simp only [Std.bind_ok, uncurry_apply_pair] at h
                obtain ⟨xf, hfin, hv⟩ := ext_arg_loop_ok hx s e he m depth hd (proto.Arg.Str x y) true q2
                  (ExprKind.mergePrim acc (.string str)) a' hq2e hm (by omega) (fun h => by cases h)
                  (fun _ => ⟨str, by rw [hacc, mergePrim_default], hxb⟩) h
                have hpf : Runs (Cedarx.Proto.exprField (m + 1) ⟨f.val, wireOf (UInt32.ofNat wt.val)⟩)
                    (sBytes b) q.val q2.val
                    (fun r => (fun r => ExprKind.mergePrim r (.string str)) <$> pure r) :=
                  runs_expr_lit hfv hw (runs_message hl hst)
                exact ⟨xf, @runs_helper_step Expr _ (EM (m + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
                  runs_apply_map_pure (by omega) hq2e hfin, hv⟩
              · err_close h
            · rename_i hf1
              split at h
              · -- an extension call
                rename_i hf9
                have hfv : f.val = 9 := by rw [hf9]; rfl
                obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
                have hi' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi
                have hi'' : i.val = depth.val + 1 := by scalar_tac
                obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                rcases r2 with t | err
                · obtain ⟨ea, hea, v, hev, hext⟩ := ext_app_ok hx o q2 hoq2 m i
                    (by omega) (by omega) t hr2
                  simp only [Std.bind_ok] at h
                  obtain ⟨xf, hfin, hv⟩ := ext_arg_loop_ok hx s e he m depth hd (proto.Arg.Ext t) true q2
                    (ExprKind.mergeExtApp acc ea) a' hq2e hm (by omega) (fun h => by cases h)
                    (fun _ => ⟨ea.fn, ea.args.toList, v, by rw [hacc]; rfl, hev, hext⟩) h
                  have hpf : Runs (Cedarx.Proto.exprField (m + 1) ⟨f.val, wireOf (UInt32.ofNat wt.val)⟩)
                      (sBytes b) q.val q2.val
                      (fun r => (fun r => ExprKind.mergeExtApp r ea) <$> pure r) :=
                    runs_expr_ext hfv hw (@runs_message _ _ (extAppMsg m) _ _ _ _ _ _ hl hea)
                  exact ⟨xf, @runs_helper_step Expr _ (EM (m + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
                  runs_apply_map_pure (by omega) hq2e hfin, hv⟩
                · err_close h
              · simp at h
          · err_close h
        · simp at h
      · rename_i hk
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          obtain ⟨xf, hfin, hv⟩ := ext_arg_loop_ok hx s e he m depth hd a seen q3 acc a' hq3e hm
            (by omega) hf ht h
          have hpf : Runs (Cedarx.Proto.exprField (m + 1) ⟨f.val, wireOf (UInt32.ofNat wt.val)⟩)
              (sBytes b) q.val q3.val ignore :=
            runs_expr_skip (not_kind (by simpa using hk)) hsk
          exact ⟨xf, @runs_helper_step Expr _ (EM (m + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
            runs_ignore (by omega) hq3e hfin, hv⟩
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte] at h
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      have hpe2 : p.val = e.val := by scalar_tac
      refine ⟨acc, ?_, ht rfl⟩
      rw [hpe2, Nat.sub_self]; exact @runs_helper_done Expr _ (EM (m + 1)) _ _ _
termination_by _ _ p => (128 - depth.val, 1, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

theorem ext_arg_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length) (m : Nat)
    (depth : Std.U32) (hm : e.val - s.val ≤ m) (a : proto.Arg)
    (h : proto.ext_arg b s e depth = ok (.Ok a)) :
    ∃ x : Expr, Runs (@parseMessageHelper Expr _ (EM (m + 1)) (e.val - s.val) default)
      (sBytes b) s.val e.val x ∧ ArgR b a x := by
  unfold proto.ext_arg at h
  split at h
  · simp at h
  · rename_i hd
    have hd' : depth.val < 128 := by have := max_nest_val; scalar_tac
    exact ext_arg_loop_ok hx s e he m depth hd' _ false s default a hse hm (le_refl _)
      (fun _ => rfl) (fun h => by cases h) h
termination_by (128 - depth.val, 2, 0)
decreasing_by
  all_goals simp_wf
  

theorem ext_app_loop_ok (hx : ExtAgree) (s e : Std.Usize) (he : e.val ≤ b.length) (m : Nat) (depth : Std.U32)
    (hd : depth.val < 128) :
    ∀ (f : Std.U8) (nargs : Std.Usize) (a1 a2 : proto.Arg) (p : Std.Usize)
      (acc : ExprKind.ExtensionFunctionApp) (t : proto.Ext),
      p.val ≤ e.val → e.val - s.val ≤ m → s.val ≤ p.val → AppInv b f nargs a1 a2 acc →
      proto.ext_app_loop b s e depth f nargs a1 a2 p = ok (.Ok t) →
      ∃ ea : ExprKind.ExtensionFunctionApp,
        Runs (@parseMessageHelper _ _ (extAppMsg m) (e.val - p.val) acc) (sBytes b) p.val e.val ea ∧
        ∃ v, Cedarx.Proto.extExprToValue ea.fn ea.args.toList = .ok v ∧ ExtR t v := by
  intro f nargs a1 a2 p acc t hpe hm hsp hinv h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.ext_app_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨fld, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr fld wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      obtain ⟨hif, hsize, hn2, h0, h1⟩ := hinv
      split at h
      · -- the name of the function
        rename_i hf1
        have hfv : fld.val = 1 := by rw [hf1]; rfl
        split at h
        · simp at h
        rename_i hf0
        have hf0' : f.val = 0 := by
          have := eq_val hf0; simpa using this
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with ⟨o, q2⟩ | err
        · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
          simp only [Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
          rcases r2 with code | err
          · obtain ⟨n, fn, hn, hcode, hc, hid⟩ := ext_fn_ok b o q2 hoq2 (by omega) hr2
            simp only [Std.bind_ok] at h
            obtain ⟨ea, hfin, hv⟩ := ext_app_loop_ok hx s e he m depth hd code nargs a1 a2 q2
              { acc with fn := fn } t hq2e hm (by omega)
              ⟨Or.inr ⟨fn, hcode, hc, rfl⟩, hsize, hn2, h0, h1⟩ h
            have hw : (⟨fld.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
              rw [hw2]; rfl
            have hpf := runs_extApp_name (pf := Cedarx.Proto.exprField m) (d := sBytes b) hfv hw
              (runs_name_field hl hn)
            exact ⟨ea, @runs_helper_step _ _ (extAppMsg m) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
              (by rw [mergeName_eq acc _ fn hc hid]; exact Runs.pure) (by omega) hq2e hfin, hv⟩
          · err_close h
        · err_close h
      · rename_i hf1
        split at h
        · -- an argument
          rename_i hf2
          have hfv : fld.val = 2 := by rw [hf2]; rfl
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            split at h
            · simp at h
            rename_i hn2'
            obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
            rcases r2 with a | err
            · cases m with
              | zero => omega
              | succ m' =>
              obtain ⟨x, hxx, hax⟩ := ext_arg_ok hx o q2 hoq2 (by omega) m' depth (by omega) a hr2
              simp only [Std.bind_ok] at h
              obtain ⟨⟨a11, a21⟩, ha, h⟩ := bind_eq_ok.mp h
              obtain ⟨nargs1, hn1, h⟩ := bind_eq_ok.mp h
              have hn1' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hn1
              have hw : (⟨fld.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag).wireType = .LEN := by
                rw [hw2]; rfl
              have hinv' : AppInv b f nargs1 a11 a21
                  { acc with args := acc.args ++ #[x] } := by
                refine ⟨hif, by simp [hsize]; scalar_tac, by scalar_tac, ?_, ?_⟩
                · intro hh
                  split at ha
                  · rename_i hz
                    have := ok_inj ha; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
                    have hz' : nargs.val = 0 := by rw [hz]; rfl
                    have : acc.args.size = 0 := by omega
                    simp only [Array.getElem_append, this]; simpa using hax
                  · rename_i hz
                    have := ok_inj ha; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
                    have hz' : nargs.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
                    have hlt : 0 < acc.args.size := by omega
                    rw [Array.getElem_append_left hlt]; exact h0 hlt
                · intro hh
                  split at ha
                  · rename_i hz
                    have := ok_inj ha; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
                    have hz' : nargs.val = 0 := by rw [hz]; rfl
                    simp at hh; omega
                  · rename_i hz
                    have := ok_inj ha; simp only [Prod.mk.injEq] at this; obtain ⟨rfl, rfl⟩ := this
                    have hz' : nargs.val ≠ 0 := fun e => hz (UScalar.eq_of_val_eq (by rw [e]; rfl))
                    have hn2'' : nargs.val < 2 := by
                      have : ¬ nargs.val ≥ 2 := by scalar_tac
                      omega
                    have : acc.args.size = 1 := by omega
                    simp only [Array.getElem_append, this]; simpa using hax
              obtain ⟨ea, hfin, hv⟩ := ext_app_loop_ok hx s e he (m' + 1) depth hd f nargs1 a11 a21 q2
                { acc with args := acc.args ++ #[x] } t hq2e hm (by omega) hinv' h
              have hpf := runs_extApp_arg (m := m' + 1) (d := sBytes b) hfv hw
                (@runs_message _ _ (EM (m' + 1)) _ _ _ _ _ _ hl hxx)
              exact ⟨ea, @runs_helper_step _ _ (extAppMsg (m' + 1)) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
                runs_apply_map_pure (by omega) hq2e hfin, hv⟩
            · err_close h
          · err_close h
        · -- another field: skipped
          rename_i hf2
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
            simp only [Std.bind_ok] at h
            obtain ⟨ea, hfin, hv⟩ := ext_app_loop_ok hx s e he m depth hd f nargs a1 a2 q3 acc t hq3e hm
              (by omega) ⟨hif, hsize, hn2, h0, h1⟩ h
            have hne : fld.val ≠ 1 ∧ fld.val ≠ 2 :=
              ⟨fun e => hf1 (UScalar.eq_of_val_eq (by rw [e]; rfl)),
               fun e => hf2 (UScalar.eq_of_val_eq (by rw [e]; rfl))⟩
            have hpf := runs_extApp_skip (pf := Cedarx.Proto.exprField m)
              (t := (⟨fld.val, wireOf (UInt32.ofNat wt.val)⟩ : _root_.Proto.Tag)) hne hsk
            exact ⟨ea, @runs_helper_step _ _ (extAppMsg m) _ _ _ _ _ _ _ _ _ _ _ (by omega) htg hpf
              runs_ignore (by omega) hq3e hfin, hv⟩
          · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have hpe2 : p.val = e.val := by scalar_tac
    refine ⟨acc, by rw [hpe2, Nat.sub_self]; exact @runs_helper_done _ _ (extAppMsg m) _ _ _, ?_⟩
    obtain ⟨hif, hsize, hn2, h0, h1⟩ := hinv
    exact app_end b hx f nargs a1 a2 acc t hif hsize h0 h1 h
termination_by _ _ _ _ p => (128 - depth.val, 3, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- An extension call `ext_app` decodes is the message cedar-spec's parser reads on the same
    bytes, and its value is the one `Cedarx.Proto.extExprToValue` gives (`ExtR`). -/
theorem ext_app_ok (hx : ExtAgree) (s e : Std.Usize) (hse : s.val ≤ e.val) (m : Nat) (depth : Std.U32)
    (hm : e.val - s.val ≤ m) (he : e.val ≤ b.length) (t : proto.Ext)
    (h : proto.ext_app b s e depth = ok (.Ok t)) :
    ∃ ea : ExprKind.ExtensionFunctionApp,
      Runs (@parseMessageHelper _ _ (extAppMsg m) (e.val - s.val) default) (sBytes b) s.val e.val ea ∧
      ∃ v, Cedarx.Proto.extExprToValue ea.fn ea.args.toList = .ok v ∧ ExtR t v := by
  unfold proto.ext_app at h
  split at h
  · simp at h
  · rename_i hd
    have hd' : depth.val < 128 := by have := max_nest_val; scalar_tac
    exact ext_app_loop_ok hx s e he m depth hd' 0#u8 0#usize _ _ s default t hse hm (le_refl _)
      ⟨Or.inl rfl, rfl, by simp, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩ h
termination_by (128 - depth.val, 4, 0)
decreasing_by
  all_goals simp_wf
  

end

end

end KernelProofs.ProtoExpr
