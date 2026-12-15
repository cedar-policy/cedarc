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

import KernelProofs.ProtoStrictExt
import KernelProofs.ProtoExpr

/-!
# Extension calls in the strict decoder: arguments and applications

`ext_arg` and `ext_app` (`kernel/src/proto.rs`) call each other, one level deeper at each round
(`MAX_NEST`). The strict decoder accepts an extension call whose function is `decimal`, `ip`,
`datetime` or `duration` and whose argument is a string literal that Cedar's parser of that
function accepts, and `offset` of a datetime and a duration whose sum is an `i64`. `EVal` is the
value of such a call.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open _root_.Proto

namespace KernelProofs.ProtoStrict

open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8 KernelProofs.ProtoName
open KernelProofs.ProtoExpr

/-- The value of an extension call: the code of the function (1 `decimal`, 2 `ip`, 3 `datetime`,
    4 `duration`) and, for the numeric ones, the `i64`. -/
inductive EVal where
  | dec (v : _root_.Int64)
  | ip
  | dt (v : _root_.Int64)
  | dur (v : _root_.Int64)

/-- An argument of an extension call: a string literal (its bytes are `x..y`) or a call. -/
inductive MArg where
  | str (x y : Nat)
  | ext (v : EVal)

/-- The value of the string `d[o..q]` for each of the four parsers, when it is UTF-8 and the parser
    of Cedar accepts it. -/
def pDec (d : ByteArray) (o q : Nat) : Option _root_.Int64 :=
  if h : (d.extract o q).IsValidUTF8 then Cedar.Spec.Ext.Decimal.decimal (String.fromUTF8 _ h)
  else none

def pIp (d : ByteArray) (o q : Nat) : Bool :=
  if h : (d.extract o q).IsValidUTF8 then (Cedar.Spec.Ext.IPAddr.ip (String.fromUTF8 _ h)).isSome
  else false

def pDt (d : ByteArray) (o q : Nat) : Option _root_.Int64 :=
  if h : (d.extract o q).IsValidUTF8 then
    (Cedar.Spec.Ext.Datetime.parse (String.fromUTF8 _ h)).map (·.val)
  else none

def pDur (d : ByteArray) (o q : Nat) : Option _root_.Int64 :=
  if h : (d.extract o q).IsValidUTF8 then
    (Cedar.Spec.Ext.Datetime.Duration.parse (String.fromUTF8 _ h)).map (·.val)
  else none

/-- `i64` sum, none when it overflows. -/
def addI64 (t d : _root_.Int64) : Option _root_.Int64 :=
  if -9223372036854775808 ≤ t.toInt + d.toInt ∧ t.toInt + d.toInt < 9223372036854775808 then
    some (t + d)
  else none

/-- The result of an extension call from the function code, the number of arguments and the
    arguments (`ext_app_loop` at the end of the message). -/
def extFinish (f nargs : Nat) (a1 a2 : MArg) (d : ByteArray) : Option EVal :=
  if f = 0 then none
  else if f = 5 then
    if nargs ≠ 2 then none
    else match a1, a2 with
      | .ext (.dt t), .ext (.dur u) => (addI64 t u).map EVal.dt
      | _, _ => none
  else if nargs ≠ 1 then none
  else match a1 with
    | .ext _ => none
    | .str x y =>
      if f = 1 then (pDec d x y).map EVal.dec
      else if f = 2 then (if pIp d x y then some EVal.ip else none)
      else if f = 3 then (pDt d x y).map EVal.dt
      else (pDur d x y).map EVal.dur

mutual

/-- The loop of `ext_arg`. -/
def extArgGo (d : ByteArray) (e depth : Nat) : Nat → MArg → Bool → Nat → Option MArg
  | 0, a, seen, p => if p < e then none else if seen then some a else none
  | n + 1, a, seen, p =>
    if hd : depth < 128 then
      if p < e then
        match tag d p e with
        | none => none
        | some (f, wt, q) =>
          if f = 1 ∨ f = 2 ∨ (4 ≤ f ∧ f ≤ 16) then
            if seen then none
            else match sub d q e wt with
              | none => none
              | some (o, q2) =>
                if f = 1 then
                  match litStr d o q2 with
                  | none => none
                  | some (x, y) => extArgGo d e depth n (.str x y) true q2
                else if f = 9 then
                  match extApp d o q2 (depth + 1) with
                  | none => none
                  | some v => extArgGo d e depth n (.ext v) true q2
                else none
          else
            match skip d q e wt with
            | none => none
            | some p' => extArgGo d e depth n a seen p'
      else if seen then some a else none
    else none
termination_by n _ _ _ => (128 - depth, 0, n)

/-- The loop of `ext_app`. -/
def extAppGo (d : ByteArray) (e depth : Nat) : Nat → Nat → Nat → MArg → MArg → Nat →
    Option EVal
  | 0, f, nargs, a1, a2, p =>
    if p < e then none else extFinish f nargs a1 a2 d
  | n + 1, f, nargs, a1, a2, p =>
    if hd : depth < 128 then
      if p < e then
        match tag d p e with
        | none => none
        | some (fld, wt, q) =>
          if fld = 1 then
            if f ≠ 0 then none
            else match sub d q e wt with
              | none => none
              | some (o, q2) =>
                match extFn d o q2 with
                | none => none
                | some c => extAppGo d e depth n c nargs a1 a2 q2
          else if fld = 2 then
            match sub d q e wt with
            | none => none
            | some (o, q2) =>
              if 2 ≤ nargs then none
              else
                match extArgGo d q2 depth (q2 - o) (.str o o) false o with
                | none => none
                | some v =>
                  if nargs = 0 then extAppGo d e depth n f 1 v a2 q2
                  else extAppGo d e depth n f (nargs + 1) a1 v q2
          else
            match skip d q e wt with
            | none => none
            | some p' => extAppGo d e depth n f nargs a1 a2 p'
      else extFinish f nargs a1 a2 d
    else none
termination_by n _ _ _ _ _ => (128 - depth, 2, n)

def extArg (d : ByteArray) (s e depth : Nat) : Option MArg :=
  if 128 ≤ depth then none else extArgGo d e depth (e - s) (.str s s) false s
termination_by (128 - depth, 1, 0)

def extApp (d : ByteArray) (s e depth : Nat) : Option EVal :=
  if 128 ≤ depth then none
  else extAppGo d e depth (e - s) 0 0 (.str s s) (.str s s) s
termination_by (128 - depth, 3, 0)

end

/-- The kernel's `Ext` is the value `v`. -/
def EVal.rel : EVal → proto.Ext → Prop
  | .dec v, .Decimal x => toI64 x = v
  | .ip, .Ip _ _ _ _ => True
  | .dt v, .Datetime x => toI64 x = v
  | .dur v, .Duration x => toI64 x = v
  | _, _ => False

/-- The kernel's `Arg` is the argument `a`. -/
def MArg.rel : MArg → proto.Arg → Prop
  | .str x y, .Str x' y' => x'.val = x ∧ y'.val = y
  | .ext v, .Ext e => v.rel e
  | _, _ => False

/-- `ext_app` at depth `depth` is complete on the input `b`. -/
def AppComplete (b : Slice Std.U8) (depth : Nat) : Prop :=
  ∀ (s e : Std.Usize) (dp : Std.U32) (v : EVal), dp.val = depth → e.val ≤ b.length →
    s.val ≤ e.val → extApp (sBytes b) s.val e.val depth = some v →
    proto.ext_app b s e dp ⦃ res => ∃ x, res = .Ok x ∧ v.rel x ⦄

/-- `ext_arg` at depth `depth` is complete on the input `b`. -/
def ArgComplete (b : Slice Std.U8) (depth : Nat) : Prop :=
  ∀ (s e : Std.Usize) (dp : Std.U32) (v : MArg), dp.val = depth → e.val ≤ b.length →
    s.val ≤ e.val → extArg (sBytes b) s.val e.val depth = some v →
    proto.ext_arg b s e dp ⦃ res => ∃ x, res = .Ok x ∧ v.rel x ⦄

theorem ext_arg_loop_complete (b : Slice Std.U8) (e : Std.Usize) (depth : Std.U32)
    (hdep : depth.val < 128) (he : e.val ≤ b.length)
    (hApp : AppComplete b (depth.val + 1)) :
    ∀ (n : Nat) (s : Std.Usize) (a : proto.Arg) (ma : MArg) (seen : Bool) (p : Std.Usize)
      (r : MArg), p.val ≤ e.val → ma.rel a →
      extArgGo (sBytes b) e.val depth.val n ma seen p.val = some r →
      proto.ext_arg_loop b s e depth a seen p ⦃ res => ∃ x, res = .Ok x ∧ r.rel x ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s a ma seen p r hpe hrel h
    unfold proto.ext_arg_loop
    simp only [extArgGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [hp, ↓reduceIte]
    simp only [show ¬ p.val < e.val from hp, ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte, Option.some.injEq] at h
      show (ok (core.result.Result.Ok a) : Result _) ⦃ _ ⦄
      rw [WP.spec_ok]
      exact ⟨a, rfl, h ▸ hrel⟩
  | succ n ih =>
    intro s a ma seen p r hpe hrel h
    unfold proto.ext_arg_loop
    by_cases hp : p < e
    · simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [extArgGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
      rcases htag : tag (sBytes b) p.val e.val with _ | ⟨f, wt, q⟩
      · simp [htag] at h
      · simp only [htag] at h
        apply WP.spec_bind (tag_ok b p e he htag)
        rintro (⟨f', wt', q'⟩ | err) hv
        · obtain ⟨f1, wt1, q1, heq1, hf, hwt, hq⟩ := hv
          obtain ⟨rfl, rfl, rfl⟩ : f' = f1 ∧ wt' = wt1 ∧ q' = q1 := by
            simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq1; exact heq1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          have hqp : p.val < q'.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          have hqe : q'.val ≤ e.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          rw [is_kind_eq]
          simp only [Std.bind_ok]
          by_cases hk : f = 1 ∨ f = 2 ∨ (4 ≤ f ∧ f ≤ 16)
          · have hk' : f'.val = 1 ∨ f'.val = 2 ∨ (4 ≤ f'.val ∧ f'.val ≤ 16) := by rw [hf]; exact hk
            simp only [hk', decide_true, ↓reduceIte]
            simp only [hk, ↓reduceIte] at h
            cases seen
            · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
              rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                rintro (⟨o', q2'⟩ | err) hv'
                · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                  obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                  subst ho; subst hq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                  by_cases hf1 : f = 1
                  · have hk1 : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
                    simp only [hk1, ↓reduceIte]
                    simp only [hf1, ↓reduceIte] at h
                    rcases hl : litStr (sBytes b) o' q2' with _ | ⟨x, y⟩
                    · simp [hl] at h
                    · simp only [hl] at h
                      apply WP.spec_bind (lit_str_complete b o' q2' (by omega) hb2 hl)
                      rintro (⟨x', y'⟩ | err) hv''
                      · obtain ⟨x1, y1, heq3, hx, hy⟩ := hv''
                        obtain ⟨rfl, rfl⟩ : x' = x1 ∧ y' = y1 := by
                          simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq3; exact heq3
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                          uncurry_apply_pair]
                        exact ih s _ (.str x y) true q2' r (by omega) ⟨hx, hy⟩ h
                      · exfalso; simp at hv''
                  · have hk1 : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
                    simp only [hk1, ↓reduceIte]
                    simp only [hf1, ↓reduceIte] at h
                    by_cases hf9 : f = 9
                    · have hk9 : f' = 9#u32 := UScalar.eq_of_val_eq (by rw [hf, hf9]; rfl)
                      simp only [hk9, ↓reduceIte]
                      simp only [hf9, ↓reduceIte] at h
                      rcases hx : extApp (sBytes b) o'.val q2'.val (depth.val + 1) with _ | v
                      · simp [hx] at h
                      · simp only [hx] at h
                        step as ⟨i, hi⟩
                        apply WP.spec_bind (hApp o' q2' i v (by scalar_tac) (by omega) hb2 hx)
                        rintro (x | err) hv''
                        · obtain ⟨x1, heq3, hrel3⟩ := hv''
                          obtain rfl : x = x1 := by
                            simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                          exact ih s _ (.ext v) true q2' r (by omega) hrel3 h
                        · exfalso; simp at hv''
                    · exfalso
                      simp [hf9] at h
                · exfalso; simp at hv'
            · simp at h
          · have hk' : ¬ (f'.val = 1 ∨ f'.val = 2 ∨ (4 ≤ f'.val ∧ f'.val ≤ 16)) := by rw [hf]; exact hk
            simp only [hk', decide_false, Bool.false_eq_true, ↓reduceIte]
            simp only [hk, ↓reduceIte] at h
            rcases hs : skip (sBytes b) q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
              rintro (p1 | err) hv'
              · obtain ⟨p2, heq2, hp2⟩ := hv'
                obtain rfl : p1 = p2 := by
                  simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                  uncurry_apply_pair]
                obtain ⟨hb1, hb2⟩ := skip_bound hs
                rw [← hp2] at h
                exact ih s a ma seen p1 r (by omega) hrel h
              · exfalso; simp at hv'
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [hp, ↓reduceIte]
      simp only [extArgGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
      cases seen
      · simp at h
      · simp only [↓reduceIte, Option.some.injEq] at h
        show (ok (core.result.Result.Ok a) : Result _) ⦃ _ ⦄
        rw [WP.spec_ok]
        exact ⟨a, rfl, h ▸ hrel⟩

/-- A string argument lies inside the input. -/
def MArg.wf (b : Slice Std.U8) : MArg → Prop
  | .str x y => x ≤ y ∧ y ≤ b.length
  | .ext _ => True

theorem litStrGo_bound (d : ByteArray) (q : Nat) :
    ∀ (n : Nat) (o1 o2 : Nat) (seen : Bool) (p x y : Nat), o1 ≤ o2 → o2 ≤ q →
      litStrGo d q n o1 o2 seen p = some (x, y) → x ≤ y ∧ y ≤ q := by
  intro n
  induction n with
  | zero =>
    intro o1 o2 seen p x y h1 h2 h
    simp only [litStrGo] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      · simp at h
  | succ n ih =>
    intro o1 o2 seen p x y h1 h2 h
    simp only [litStrGo] at h
    split at h
    · rcases ht : tag d p q with _ | ⟨f, wt, p1⟩
      · simp [ht] at h
      · simp only [ht] at h
        by_cases hr : 1 ≤ f ∧ f ≤ 4
        · simp only [hr, and_self, ↓reduceIte] at h
          cases seen
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            by_cases hf3 : f = 3
            · simp only [hf3, ne_eq, not_true_eq_false, ↓reduceIte] at h
              rcases hs : string d p1 q wt with _ | ⟨x1, y1⟩
              · simp [hs] at h
              · simp only [hs] at h
                have := string_bound hs
                exact ih _ _ _ _ _ _ (by omega) (by omega) h
            · simp [hf3] at h
          · simp at h
        · simp only [hr, ↓reduceIte] at h
          rcases hs : skip d p1 q wt with _ | p'
          · simp [hs] at h
          · simp only [hs] at h
            exact ih _ _ _ _ _ _ h1 h2 h
    · split at h
      · simp only [Option.some.injEq, Prod.mk.injEq] at h; omega
      · simp at h

theorem litStr_bound {d : ByteArray} {o q x y : Nat} (hoq : o ≤ q)
    (h : litStr d o q = some (x, y)) : x ≤ y ∧ y ≤ q :=
  litStrGo_bound d q (q - o) o o false o x y le_rfl hoq h

theorem extArgGo_wf (b : Slice Std.U8) (e depth : Nat) (he : e ≤ b.length) :
    ∀ (n : Nat) (ma : MArg) (seen : Bool) (p : Nat) (r : MArg), ma.wf b →
      extArgGo (sBytes b) e depth n ma seen p = some r → r.wf b := by
  intro n
  induction n with
  | zero =>
    intro ma seen p r hw h
    simp only [extArgGo] at h
    split at h
    · simp at h
    · split at h
      · simp only [Option.some.injEq] at h; exact h ▸ hw
      · simp at h
  | succ n ih =>
    intro ma seen p r hw h
    simp only [extArgGo] at h
    split at h
    · split at h
      · rcases ht : tag (sBytes b) p e with _ | ⟨f, wt, q⟩
        · simp [ht] at h
        · simp only [ht] at h
          by_cases hk : f = 1 ∨ f = 2 ∨ (4 ≤ f ∧ f ≤ 16)
          · simp only [hk, ↓reduceIte] at h
            cases seen
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                by_cases hf1 : f = 1
                · simp only [hf1, ↓reduceIte] at h
                  rcases hl : litStr (sBytes b) o q2 with _ | ⟨x, y⟩
                  · simp [hl] at h
                  · simp only [hl] at h
                    have := litStr_bound hb2 hl
                    exact ih _ _ _ _ (by simp only [MArg.wf]; omega) h
                · simp only [hf1, ↓reduceIte] at h
                  by_cases hf9 : f = 9
                  · simp only [hf9, ↓reduceIte] at h
                    rcases hx : extApp (sBytes b) o q2 (depth + 1) with _ | v
                    · simp [hx] at h
                    · simp only [hx] at h
                      exact ih _ _ _ _ (by simp only [MArg.wf]) h
                  · simp [hf9] at h
            · simp at h
          · simp only [hk, ↓reduceIte] at h
            rcases hs : skip (sBytes b) q e wt with _ | p'
            · simp [hs] at h
            · simp only [hs] at h
              exact ih _ _ _ _ hw h
      · split at h
        · simp only [Option.some.injEq] at h; exact h ▸ hw
        · simp at h
    · simp at h

theorem ext_arg_complete (b : Slice Std.U8) (depth : Nat) (hdep : depth < 128)
    (hApp : AppComplete b (depth + 1)) : ArgComplete b depth := by
  intro s e dp v hdp he hse h
  subst hdp
  unfold extArg at h
  have h128 : ¬ 128 ≤ dp.val := by omega
  simp only [h128, ↓reduceIte] at h
  unfold proto.ext_arg
  have hnd : ¬ dp ≥ proto.MAX_NEST := by
    intro hh
    have := (UScalar.le_equiv _ _).mp hh
    rw [max_nest_val] at this
    omega
  simp only [hnd, ↓reduceIte]
  have hrel : (MArg.str s.val s.val).rel (proto.Arg.Str s s) := ⟨rfl, rfl⟩
  exact ext_arg_loop_complete b e dp hdep he hApp (e.val - s.val) s _ _ false s v hse hrel h

theorem checked_add_complete {t d : Std.I64} {w : _root_.Int64}
    (h : addI64 (toI64 t) (toI64 d) = some w) :
    ∃ v, I64.checked_add t d = some v ∧ toI64 v = w := by
  unfold addI64 at h
  by_cases hr : -9223372036854775808 ≤ (toI64 t).toInt + (toI64 d).toInt ∧
      (toI64 t).toInt + (toI64 d).toInt < 9223372036854775808
  · simp only [hr, and_self, ↓reduceIte, Option.some.injEq] at h
    have hs := I64.checked_add_bv_spec t d
    rw [toI64_toInt, toI64_toInt] at hr
    have hc : I64.checked_add t d = core.num.checked_add_IScalar t d := rfl
    rcases hq : I64.checked_add t d with _ | v
    · rw [hc] at hq
      rw [hq] at hs
      exfalso; apply hs
      have hnb : I64.numBits = 64 := by simp [I64.numBits, IScalarTy.numBits]
      have hmin : I64.min = -9223372036854775808 := by simp [I64.min, hnb]
      have hmax : I64.max = 9223372036854775807 := by simp [I64.max, hnb]
      rw [hmin, hmax]
      omega
    · refine ⟨v, rfl, ?_⟩
      rw [← h]
      exact checked_add_eq hq
  · simp only [hr, ↓reduceIte] at h
    simp at h

theorem exists_i64 (v : _root_.Int64) : ∃ d : Std.I64, toI64 d = v :=
  ⟨⟨v.toBitVec⟩, by simp [toI64]⟩

theorem pdec_complete (b : Slice Std.U8) (x y : Std.Usize) (hxy : x.val ≤ y.val)
    (hy : y.val ≤ b.length) {w : _root_.Int64} (h : pDec (sBytes b) x.val y.val = some w) :
    ∃ v, proto.parse_decimal b x y = ok (some v) ∧ toI64 v = w := by
  unfold pDec at h
  split at h
  · rename_i hv
    obtain ⟨d, hd⟩ := exists_i64 w
    obtain ⟨v, hv1, hv2⟩ := ext_complete.decimal b x y d (String.fromUTF8 _ hv) hxy hy rfl
      (by rw [hd]; exact h)
    exact ⟨v, hv1, by rw [hv2]; exact hd⟩
  · simp at h

theorem pdt_complete (b : Slice Std.U8) (x y : Std.Usize) (hxy : x.val ≤ y.val)
    (hy : y.val ≤ b.length) {w : _root_.Int64} (h : pDt (sBytes b) x.val y.val = some w) :
    ∃ v, proto.parse_datetime b x y = ok (some v) ∧ toI64 v = w := by
  unfold pDt at h
  split at h
  · rename_i hv
    obtain ⟨d, hd⟩ := exists_i64 w
    obtain ⟨a, ha, hav⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, hv1, hv2⟩ := ext_complete.datetime b x y d (String.fromUTF8 _ hv) hxy hy rfl
      (by rw [hd, ← hav]; exact ha)
    exact ⟨v, hv1, by rw [hv2]; exact hd⟩
  · simp at h

theorem pdur_complete (b : Slice Std.U8) (x y : Std.Usize) (hxy : x.val ≤ y.val)
    (hy : y.val ≤ b.length) {w : _root_.Int64} (h : pDur (sBytes b) x.val y.val = some w) :
    ∃ v, proto.parse_duration b x y = ok (some v) ∧ toI64 v = w := by
  unfold pDur at h
  split at h
  · rename_i hv
    obtain ⟨d, hd⟩ := exists_i64 w
    obtain ⟨a, ha, hav⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨v, hv1, hv2⟩ := ext_complete.duration b x y d (String.fromUTF8 _ hv) hxy hy rfl
      (by rw [hd, ← hav]; exact ha)
    exact ⟨v, hv1, by rw [hv2]; exact hd⟩
  · simp at h

theorem pip_complete (b : Slice Std.U8) (x y : Std.Usize) (hxy : x.val ≤ y.val)
    (hy : y.val ≤ b.length) (h : pIp (sBytes b) x.val y.val = true) :
    ∃ v6 pre hi lo, proto.parse_ip b x y = ok (some (v6, pre, hi, lo)) := by
  unfold pIp at h
  split at h
  · rename_i hv
    obtain ⟨ip, hip⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨v6, pre, hi, lo, h1, -⟩ := ext_complete.ip b x y ip (String.fromUTF8 _ hv) hxy hy rfl hip
    exact ⟨v6, pre, hi, lo, h1⟩
  · simp at h

theorem eq_u8_of_val {f : Std.U8} {c : Std.U8} (h : f.val = c.val) : f = c := UScalar.eq_of_val_eq h

theorem app_end_complete (b : Slice Std.U8) (s e : Std.Usize) (depth : Std.U32) (f : Std.U8)
    (nargs : Std.Usize) (a1 a2 : proto.Arg) (p : Std.Usize) (ma1 ma2 : MArg) (hp : ¬ p < e)
    (hr1 : ma1.rel a1) (hr2 : ma2.rel a2) (hw1 : ma1.wf b) (hw2 : ma2.wf b) {v : EVal}
    (h : extFinish f.val nargs.val ma1 ma2 (sBytes b) = some v) :
    proto.ext_app_loop b s e depth f nargs a1 a2 p ⦃ res => ∃ x, res = .Ok x ∧ v.rel x ⦄ := by
  unfold proto.ext_app_loop
  simp only [hp, ↓reduceIte]
  unfold extFinish at h
  have e0 : (0#u8).val = 0 := rfl
  by_cases hf0 : f.val = 0
  · simp [hf0] at h
  · have hk0 : ¬ f = 0#u8 := fun hh => hf0 (by rw [hh]; rfl)
    simp only [hk0, ↓reduceIte]
    simp only [hf0, ↓reduceIte] at h
    by_cases hf5 : f.val = 5
    · have hk5 : f = proto.FN_OFFSET := UScalar.eq_of_val_eq (by simp [proto.FN_OFFSET, hf5])
      simp only [hk5, ↓reduceIte]
      simp only [hf5, ↓reduceIte] at h
      obtain ⟨u2, u6, u7, u8⟩ := usize_lits
      by_cases hn2 : nargs.val = 2
      · have e2 : nargs = 2#usize := UScalar.eq_of_val_eq (by rw [hn2]; exact u2.symm)
        have hne : ¬ (nargs != 2#usize) = true := by simp [e2]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        simp only [hn2, ne_eq, not_true_eq_false, ↓reduceIte] at h
        rcases ma1 with ⟨x, y⟩ | ev1
        · simp at h
        · rcases ma2 with ⟨x2, y2⟩ | ev2
          · cases ev1 <;> simp at h
          · rcases ev1 with _ | _ | t | _ <;> rcases ev2 with _ | _ | _ | u <;>
              first | (exfalso; simp at h; done) | skip
            -- the datetime and the duration
            rcases a1 with _ | e1
            · exact absurd hr1 id
            · rcases a2 with _ | e2'
              · exact absurd hr2 id
              · rcases e1 with _ | _ | t' | _ <;> try exact absurd hr1 id
                rcases e2' with _ | _ | _ | u' <;> try exact absurd hr2 id
                simp only [EVal.rel, MArg.rel] at hr1 hr2
                obtain ⟨w, hw, hwv⟩ : ∃ a, addI64 t u = some a ∧ EVal.dt a = v := by
                  simpa using h
                rw [← hr1, ← hr2] at hw
                obtain ⟨v', hc, hv'⟩ := checked_add_complete hw
                simp only [hc, Aeneas.Std.lift, Std.bind_ok]
                show (ok (core.result.Result.Ok (proto.Ext.Datetime v')) : Result _) ⦃ _ ⦄
                rw [WP.spec_ok]
                exact ⟨_, rfl, by rw [← hwv]; exact hv'⟩
      · have e2 : ¬ nargs = 2#usize := fun hh => hn2 (by rw [hh]; exact u2)
        have hne : (nargs != 2#usize) = true := by simpa using e2
        simp [hn2] at h
    · have hk5 : ¬ f = proto.FN_OFFSET := fun hh => hf5 (by rw [hh]; simp [proto.FN_OFFSET])
      simp only [hk5, ↓reduceIte]
      simp only [hf5, ↓reduceIte] at h
      have u1 : (1#usize : Std.Usize).val = 1 := by scalar_tac
      by_cases hn1 : nargs.val = 1
      · have e1 : nargs = 1#usize := UScalar.eq_of_val_eq (by rw [hn1, u1])
        have hne : ¬ (nargs != 1#usize) = true := by simp [e1]
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        simp only [hn1, ne_eq, not_true_eq_false, ↓reduceIte] at h
        rcases ma1 with ⟨x, y⟩ | ev1
        · rcases a1 with ⟨x', y'⟩ | e1'
          · obtain ⟨hx, hy⟩ := hr1
            obtain ⟨hxy, hyb⟩ := hw1
            simp only
            have hx'y' : x'.val ≤ y'.val := by omega
            have hy' : y'.val ≤ b.length := by omega
            rw [← hx, ← hy] at h
            by_cases hf1 : f.val = 1
            · have hk : f = proto.FN_DECIMAL := UScalar.eq_of_val_eq (by simp [proto.FN_DECIMAL, hf1])
              simp only [hk, ↓reduceIte]
              simp only [hf1, ↓reduceIte] at h
              obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.mp h
              obtain ⟨v1, hv1, hv2⟩ := pdec_complete b x' y' hx'y' hy' hw
              simp only [hv1, Std.bind_ok]
              show (ok (core.result.Result.Ok (proto.Ext.Decimal v1)) : Result _) ⦃ _ ⦄
              rw [WP.spec_ok]
              exact ⟨_, rfl, by rw [← hwv]; exact hv2⟩
            · have hk : ¬ f = proto.FN_DECIMAL := fun hh => hf1 (by rw [hh]; simp [proto.FN_DECIMAL])
              simp only [hk, ↓reduceIte]
              simp only [hf1, ↓reduceIte] at h
              by_cases hf2 : f.val = 2
              · have hk2 : f = proto.FN_IP := UScalar.eq_of_val_eq (by simp [proto.FN_IP, hf2])
                simp only [hk2, ↓reduceIte]
                simp only [hf2, ↓reduceIte] at h
                by_cases hp : pIp (sBytes b) x'.val y'.val = true
                · obtain ⟨v6, pre, hi, lo, hv1⟩ := pip_complete b x' y' hx'y' hy' hp
                  simp only [hv1, Std.bind_ok, uncurry_apply_pair]
                  show (ok (core.result.Result.Ok (proto.Ext.Ip v6 pre hi lo)) : Result _) ⦃ _ ⦄
                  rw [WP.spec_ok]
                  simp only [hp, ↓reduceIte, Option.some.injEq] at h
                  exact ⟨_, rfl, by rw [← h]; trivial⟩
                · simp [hp] at h
              · have hk2 : ¬ f = proto.FN_IP := fun hh => hf2 (by rw [hh]; simp [proto.FN_IP])
                simp only [hk2, ↓reduceIte]
                simp only [hf2, ↓reduceIte] at h
                by_cases hf3 : f.val = 3
                · have hk3 : f = proto.FN_DATETIME := UScalar.eq_of_val_eq (by simp [proto.FN_DATETIME, hf3])
                  simp only [hk3, ↓reduceIte]
                  simp only [hf3, ↓reduceIte] at h
                  obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.mp h
                  obtain ⟨v1, hv1, hv2⟩ := pdt_complete b x' y' hx'y' hy' hw
                  simp only [hv1, Std.bind_ok]
                  show (ok (core.result.Result.Ok (proto.Ext.Datetime v1)) : Result _) ⦃ _ ⦄
                  rw [WP.spec_ok]
                  exact ⟨_, rfl, by rw [← hwv]; exact hv2⟩
                · have hk3 : ¬ f = proto.FN_DATETIME := fun hh => hf3 (by rw [hh]; simp [proto.FN_DATETIME])
                  simp only [hk3, ↓reduceIte]
                  simp only [hf3, ↓reduceIte] at h
                  obtain ⟨w, hw, hwv⟩ := Option.map_eq_some_iff.mp h
                  obtain ⟨v1, hv1, hv2⟩ := pdur_complete b x' y' hx'y' hy' hw
                  simp only [hv1, Std.bind_ok]
                  show (ok (core.result.Result.Ok (proto.Ext.Duration v1)) : Result _) ⦃ _ ⦄
                  rw [WP.spec_ok]
                  exact ⟨_, rfl, by rw [← hwv]; exact hv2⟩
          · exact absurd hr1 id
        · simp at h
      · simp [hn1] at h

theorem ext_app_loop_complete (b : Slice Std.U8) (e : Std.Usize) (depth : Std.U32)
    (hdep : depth.val < 128) (he : e.val ≤ b.length) (hsz : 2 * b.length + 2 ≤ Usize.max)
    (hArg : ArgComplete b depth.val) :
    ∀ (n : Nat) (s : Std.Usize) (f : Std.U8) (nargs : Std.Usize) (a1 a2 : proto.Arg)
      (ma1 ma2 : MArg) (p : Std.Usize) (v : EVal), p.val ≤ e.val → ma1.rel a1 → ma2.rel a2 →
      ma1.wf b → ma2.wf b → nargs.val ≤ 2 →
      extAppGo (sBytes b) e.val depth.val n f.val nargs.val ma1 ma2 p.val = some v →
      proto.ext_app_loop b s e depth f nargs a1 a2 p ⦃ res => ∃ x, res = .Ok x ∧ v.rel x ⦄ := by
  intro n
  induction n with
  | zero =>
    intro s f nargs a1 a2 ma1 ma2 p v hpe hr1 hr2 hw1 hw2 hn h
    simp only [extAppGo] at h
    have hp : ¬ p < e := by
      intro hh; have : p.val < e.val := hh; simp [this] at h
    simp only [show ¬ p.val < e.val from hp, ↓reduceIte] at h
    exact app_end_complete b s e depth f nargs a1 a2 p ma1 ma2 hp hr1 hr2 hw1 hw2 h
  | succ n ih =>
    intro s f nargs a1 a2 ma1 ma2 p v hpe hr1 hr2 hw1 hw2 hn h
    by_cases hp : p < e
    · unfold proto.ext_app_loop
      simp only [hp, ↓reduceIte]
      have hpv : p.val < e.val := hp
      simp only [extAppGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
      rcases htag : tag (sBytes b) p.val e.val with _ | ⟨fld, wt, q⟩
      · simp [htag] at h
      · simp only [htag] at h
        apply WP.spec_bind (tag_ok b p e he htag)
        rintro (⟨f', wt', q'⟩ | err) hv
        · obtain ⟨f1, wt1, q1, heq1, hf, hwt, hq⟩ := hv
          obtain ⟨rfl, rfl, rfl⟩ : f' = f1 ∧ wt' = wt1 ∧ q' = q1 := by
            simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq1; exact heq1
          simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair]
          have hqp : p.val < q'.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          have hqe : q'.val ≤ e.val := by
            obtain ⟨v, hv1, -⟩ := tag_some htag
            have := varint_bound hv1
            omega
          by_cases hf1 : fld = 1
          · have hk : f' = 1#u32 := UScalar.eq_of_val_eq (by rw [hf, hf1]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            by_cases hf0 : f.val = 0
            · have hf0' : ¬ (f != 0#u8) = true := by
                have : f = 0#u8 := UScalar.eq_of_val_eq (by rw [hf0]; rfl)
                simp [this]
              simp only [hf0', Bool.false_eq_true, ↓reduceIte]
              simp only [hf0, ne_eq, not_true_eq_false, ↓reduceIte] at h
              rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                rintro (⟨o', q2'⟩ | err) hv'
                · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                  obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                  subst ho; subst hq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                  rcases hc : extFn (sBytes b) o'.val q2'.val with _ | c
                  · simp [hc] at h
                  · simp only [hc] at h
                    apply WP.spec_bind (ext_fn_complete b o' q2' (by omega) hb2 hsz hc)
                    rintro (f2 | err) hv''
                    · obtain ⟨f3, heq3, hfv⟩ := hv''
                      obtain rfl : f2 = f3 := by
                        simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                      rw [← hfv] at h
                      exact ih s f2 nargs a1 a2 ma1 ma2 q2' v (by omega) hr1 hr2 hw1 hw2 hn h
                    · exfalso; simp at hv''
                · exfalso; simp at hv'
            · have hf0' : (f != 0#u8) = true := by
                have : ¬ f = 0#u8 := fun hh => hf0 (by rw [hh]; rfl)
                simpa using this
              simp [hf0] at h
          · have hk : ¬ f' = 1#u32 := fun hh => hf1 (by rw [← hf, hh]; rfl)
            simp only [hk, ↓reduceIte]
            simp only [hf1, ↓reduceIte] at h
            by_cases hf2 : fld = 2
            · have hk2 : f' = 2#u32 := UScalar.eq_of_val_eq (by rw [hf, hf2]; rfl)
              simp only [hk2, ↓reduceIte]
              simp only [hf2, ↓reduceIte] at h
              rcases hs : sub (sBytes b) q e wt with _ | ⟨o, q2⟩
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (sub_complete b q' e wt' he (by rw [hq, hwt]; exact hs))
                rintro (⟨o', q2'⟩ | err) hv'
                · obtain ⟨o1, q1, heq2, ho, hq2⟩ := hv'
                  obtain ⟨rfl, rfl⟩ : o' = o1 ∧ q2' = q1 := by
                    simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at heq2; exact heq2
                  subst ho; subst hq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2, hb3⟩ := len_bound (sub_some hs).2
                  by_cases hn2 : 2 ≤ nargs.val
                  · simp [hn2] at h
                  · have hk2n : ¬ nargs >= 2#usize := by scalar_tac
                    simp only [hk2n, ↓reduceIte]
                    simp only [hn2, ↓reduceIte] at h
                    rcases hx : extArgGo (sBytes b) q2'.val depth.val (q2'.val - o'.val) (.str o'.val o'.val)
                      false o'.val with _ | v'
                    · simp [hx] at h
                    · simp only [hx] at h
                      have hx' : extArg (sBytes b) o'.val q2'.val depth.val = some v' := by
                        unfold extArg
                        have : ¬ 128 ≤ depth.val := by omega
                        simp only [this, ↓reduceIte]
                        exact hx
                      apply WP.spec_bind (hArg o' q2' depth v' rfl (by omega) hb2 hx')
                      rintro (x | err) hv''
                      · obtain ⟨x1, heq3, hrel3⟩ := hv''
                        obtain rfl : x = x1 := by
                          simp only [core.result.Result.Ok.injEq] at heq3; exact heq3
                        simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
                        have hwf' : v'.wf b := extArgGo_wf b q2'.val depth.val (by omega) _ _ _ _ _
                          (by simp only [MArg.wf]; omega) hx
                        by_cases hn0 : nargs.val = 0
                        · have e0 : nargs = 0#usize := UScalar.eq_of_val_eq (by rw [hn0]; rfl)
                          simp only [hn0, ↓reduceIte] at h
                          simp only [e0, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
                          step as ⟨n1, hn1⟩
                          exact ih s f n1 x a2 v' ma2 q2' v (by omega) hrel3 hr2 hwf' hw2
                            (by scalar_tac) (by rw [show n1.val = 1 by scalar_tac]; exact h)
                        · have e0 : ¬ nargs = 0#usize := fun hh => hn0 (by rw [hh]; rfl)
                          simp only [hn0, ↓reduceIte] at h
                          simp only [e0, ↓reduceIte, Std.bind_ok, uncurry_apply_pair]
                          step as ⟨n1, hn1⟩
                          exact ih s f n1 a1 x ma1 v' q2' v (by omega) hr1 hrel3 hw1 hwf'
                            (by scalar_tac) (by rw [show n1.val = nargs.val + 1 by scalar_tac]; exact h)
                      · exfalso; simp at hv''
                · exfalso; simp at hv'
            · have hk2 : ¬ f' = 2#u32 := fun hh => hf2 (by rw [← hf, hh]; rfl)
              simp only [hk2, ↓reduceIte]
              simp only [hf2, ↓reduceIte] at h
              rcases hs : skip (sBytes b) q e wt with _ | p'
              · simp [hs] at h
              · simp only [hs] at h
                apply WP.spec_bind (skip_complete b q' e wt' he hqe (by rw [hq, hwt]; exact hs))
                rintro (p1 | err) hv'
                · obtain ⟨p2, heq2, hp2⟩ := hv'
                  obtain rfl : p1 = p2 := by
                    simp only [core.result.Result.Ok.injEq] at heq2; exact heq2
                  simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok,
                    uncurry_apply_pair]
                  obtain ⟨hb1, hb2⟩ := skip_bound hs
                  rw [← hp2] at h
                  exact ih s f nargs a1 a2 ma1 ma2 p1 v (by omega) hr1 hr2 hw1 hw2 hn h
                · exfalso; simp at hv'
        · exfalso; simp at hv
    · have hpv : ¬ p.val < e.val := hp
      simp only [extAppGo, hdep, hpv, ↓reduceDIte, ↓reduceIte] at h
      exact app_end_complete b s e depth f nargs a1 a2 p ma1 ma2 hp hr1 hr2 hw1 hw2 h

theorem ext_app_complete (b : Slice Std.U8) (depth : Nat) (hdep : depth < 128)
    (hsz : 2 * b.length + 2 ≤ Usize.max) (hArg : ArgComplete b depth) : AppComplete b depth := by
  intro s e dp v hdp he hse h
  subst hdp
  unfold extApp at h
  have h128 : ¬ 128 ≤ dp.val := by omega
  simp only [h128, ↓reduceIte] at h
  unfold proto.ext_app
  have hnd : ¬ dp ≥ proto.MAX_NEST := by
    intro hh
    have := (UScalar.le_equiv _ _).mp hh
    rw [max_nest_val] at this
    omega
  simp only [hnd, ↓reduceIte]
  have hrel : (MArg.str s.val s.val).rel (proto.Arg.Str s s) := ⟨rfl, rfl⟩
  have hwf : (MArg.str s.val s.val).wf b := by simp only [MArg.wf]; omega
  exact ext_app_loop_complete b e dp hdep he hsz hArg (e.val - s.val) s 0#u8 0#usize _ _ _ _ s v
    hse hrel hrel hwf hwf (by simp) h

theorem ext_both_complete (b : Slice Std.U8) (hsz : 2 * b.length + 2 ≤ Usize.max) :
    ∀ (k depth : Nat), 128 - depth ≤ k → AppComplete b depth ∧ ArgComplete b depth := by
  intro k
  induction k with
  | zero =>
    intro depth hk
    constructor
    · intro s e dp v hdp he hse h
      unfold extApp at h
      have : 128 ≤ depth := by omega
      simp [this] at h
    · intro s e dp v hdp he hse h
      unfold extArg at h
      have : 128 ≤ depth := by omega
      simp [this] at h
  | succ k ih =>
    intro depth hk
    by_cases hd : depth < 128
    · have hApp1 := (ih (depth + 1) (by omega)).1
      have hArg := ext_arg_complete b depth hd hApp1
      exact ⟨ext_app_complete b depth hd hsz hArg, hArg⟩
    · constructor
      · intro s e dp v hdp he hse h
        unfold extApp at h
        have : 128 ≤ depth := by omega
        simp [this] at h
      · intro s e dp v hdp he hse h
        unfold extArg at h
        have : 128 ≤ depth := by omega
        simp [this] at h

end KernelProofs.ProtoStrict
