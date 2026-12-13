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

import KernelProofs.Pack
import KernelProofs.Rec

/-!
# The value packers accept every canonical value that fits

`Pack.lean` proves `pack_value_in` and its variants correct when they return `Ok`. This file
proves that they return `Ok` (no `fail`, no `Err`) on a canonical value `v` related to the packer
argument `pv` by `VR v pv`, when the limits of `pack.rs` are respected:

* `MeasP pv nest len`: `nest` is the nesting depth of sets and records (0 for a scalar) and `len`
  the bytes written, from the code of `pack.rs`: bool 2, numbers 9, string `5 + |s|`, UID
  `9 + |ty| + |eid|`, IP 19, set `5 + 4·|es| + Σ len(e)`, record
  `5 + 8·|fs| + Σ (5 + |key|) + Σ len(val)`. `dedup_sum` can drop elements, so for a set `len`
  is an upper bound. `Meas v pv nest len` is `VR v pv ∧ MeasP pv nest len`.
* `TooDeep` is excluded by `nest = 0 ∨ depth + nest ≤ 256` (`MAX_DEPTH`), `TooLarge` by
  `buf.length + len ≤ 2^30` (`SEG_MAX`), `Unsorted` by the key order of `Canonical v`
  (`Map.WellFormed`, which is `<` on strings, which is the byte order by `utf8_lt_iff`).
* `pack_value_in_complete` also returns the field stack unchanged. Its `st.length + len ≤
  Usize.max` bounds the pushes on the field stack, which Aeneas models as failing at
  `Usize.max` elements. `pack_value` and `pack_record` start from an empty stack and need no such
  hypothesis.

The proofs run the code forward (`step`) with the specs of the helpers, and take `Packed` from the
soundness theorems of `Pack.lean` applied to the run that the forward proof produces.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Packed
open Cedar.Spec
open Cedar.Data

namespace KernelProofs.Pack

/-! ### `key_lt` -/

theorem key_lt_loop_spec (a b : alloc.vec.Vec Std.U8) (n i : Std.Usize)
    (hn : n.val = min a.length b.length) (hi : i.val ≤ n.val) :
    pack.key_lt_loop a b n i ⦃ r =>
      (r = true ↔ (a.val.drop i.val).map toU8 < (b.val.drop i.val).map toU8) ⦄ := by
  rw [pack.key_lt_loop.eq_1]
  split
  · rename_i hlt
    have hia : i.val < a.val.length := by simp only [alloc.vec.Vec.length] at hn; scalar_tac
    have hib : i.val < b.val.length := by simp only [alloc.vec.Vec.length] at hn; scalar_tac
    rw [idx_some (List.getElem?_eq_getElem hia)]
    rw [idx_some (List.getElem?_eq_getElem hib)]
    simp only [bind_ok]
    rw [List.drop_eq_getElem_cons hia, List.drop_eq_getElem_cons hib, List.map_cons, List.map_cons,
      List.cons_lt_cons_iff]
    split
    · rename_i hne
      simp only [WP.spec_ok, decide_eq_true_eq]
      have : toU8 a.val[i.val] ≠ toU8 b.val[i.val] := fun h => by
        have := toU8_inj h; simp [this] at hne
      simp only [toU8_lt_iff, this, false_and, or_false]
    · rename_i heq
      have hxy : a.val[i.val] = b.val[i.val] := UScalar.eq_of_val_eq (by simpa using heq)
      step as ⟨i3, hi3⟩
      apply WP.spec_mono (key_lt_loop_spec a b n i3 hn (by scalar_tac))
      intro r hr
      rw [hr, hi3, hxy]
      simp only [lt_self_iff_false, true_and, false_or]
      rw [show i.val + 1 = i.val + 1 from rfl, ← List.drop_drop]
      simp [List.drop_drop]
  · rename_i hge
    simp only [WP.spec_ok, decide_eq_true_eq]
    simp only [alloc.vec.Vec.length] at hn
    have hin : n.val ≤ i.val := by scalar_tac
    by_cases hlt : a.val.length < b.val.length
    · have e1 : (a.val.drop i.val) = [] := List.drop_eq_nil_of_le (by omega)
      obtain ⟨x, xs, hx⟩ : ∃ x xs, b.val.drop i.val = x :: xs :=
        List.exists_cons_of_ne_nil (by
          intro h; have := List.drop_eq_nil_iff.mp h; omega)
      rw [e1, hx]
      simp only [alloc.vec.Vec.len, List.map_nil, List.map_cons, List.nil_lt_cons, iff_true]
      exact hlt
    · have e2 : (b.val.drop i.val) = [] := List.drop_eq_nil_of_le (by omega)
      rw [e2]
      simp only [List.map_nil, List.not_lt_nil, iff_false]
      simpa [alloc.vec.Vec.len] using hlt
termination_by n.val - i.val
decreasing_by scalar_decr_tac

theorem key_lt_spec (a b : alloc.vec.Vec Std.U8) :
    pack.key_lt a b ⦃ r => (r = true ↔ a.val.map toU8 < b.val.map toU8) ⦄ := by
  unfold pack.key_lt
  simp only []
  by_cases hlt : a.len < b.len
  · rw [if_pos hlt]
    simp only [bind_ok]
    apply WP.spec_mono (key_lt_loop_spec a b _ 0#usize (by simp [alloc.vec.Vec.len]; scalar_tac) (by simp))
    intro r hr; simpa using hr
  · rw [if_neg hlt]
    simp only [bind_ok]
    apply WP.spec_mono (key_lt_loop_spec a b _ 0#usize (by simp [alloc.vec.Vec.len]; scalar_tac) (by simp))
    intro r hr; simpa using hr

/-! ### Scalars, `room` and `next_addr` -/

theorem room_spec (buf : alloc.vec.Vec Std.U8) (n : Std.Usize) (h : buf.length + n.val ≤ 2^30) :
    pack.room buf n ⦃ r => r = true ⦄ := by
  unfold pack.room
  rw [seg_max_eq]
  simp only [bind_ok]
  have hl : (alloc.vec.Vec.len buf).val = buf.length := rfl
  rw [if_pos (by simp only [UScalar.le_equiv, hl, UScalar.ofNatCore_val_eq]; omega)]
  step as ⟨i3, hi3⟩
  simp only [UScalar.ofNatCore_val_eq, hl] at hi3
  simp only [WP.spec_ok, decide_eq_true_eq]
  scalar_tac

theorem next_addr_spec {buf : alloc.vec.Vec Std.U8} {seg : Std.U32} (hs : seg.val < 4)
    (hl : buf.length < 2^30) :
    pack.next_addr buf seg ⦃ a => a.val = seg.val * 2^30 + buf.length ⦄ := by
  unfold pack.next_addr
  step with shl_spec seg hs as ⟨i, hi⟩
  step*
  rw [UScalar.val_or, hi, i2_post, UScalar.cast_val_eq]
  simp only [alloc.vec.Vec.len_val, UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mul_comm, Nat.two_pow_add_eq_or_of_lt hl]

theorem pack_num_spec (hplat : System.Platform.numBits = 64) (buf : alloc.vec.Vec Std.U8)
    (seg : Std.U32) (t : Std.U8) (i : Std.I64) (hs : seg.val < 4) (hsz : buf.length + 9 ≤ 2^30) :
    pack.pack_num buf seg t i ⦃ r buf' => ∃ a, r = .Ok a ∧ buf'.length = buf.length + 9 ⦄ := by
  have hU := usize_max_ge hplat
  unfold pack.pack_num
  step with room_spec buf 9#usize (by simpa using hsz) as ⟨b, hb⟩
  subst hb
  simp only [if_true]
  step with next_addr_spec (buf := buf) hs (by omega) as ⟨a, ha⟩
  step as ⟨buf1, h1⟩
  step as ⟨i1, hi1⟩
  step with push_u64_spec buf1 i1 (by simp [alloc.vec.Vec.length, h1] at *; omega) as ⟨buf2, xs, h2, hx⟩
  have hxl : xs.length = 8 := by
    have := congrArg List.length hx; simpa [le64] using this
  refine ⟨a, rfl, ?_⟩
  simp [alloc.vec.Vec.length, h2, h1, hxl]

theorem pack_str_spec (hplat : System.Platform.numBits = 64) (buf s : alloc.vec.Vec Std.U8)
    (seg : Std.U32) (hs : seg.val < 4) (hsz : buf.length + 5 + s.length ≤ 2^30) :
    pack.pack_str buf seg s ⦃ r buf' => ∃ a, r = .Ok a ∧ buf'.length = buf.length + 5 + s.length ⦄ := by
  have hU := usize_max_ge hplat
  unfold pack.pack_str
  rw [seg_max_eq]
  simp only [bind_ok]
  have hl : (alloc.vec.Vec.len s).val = s.length := rfl
  rw [if_neg (by simp only [UScalar.lt_equiv, hl, UScalar.ofNatCore_val_eq]; omega)]
  step as ⟨i3, hi3⟩
  step with room_spec buf i3 (by simp only [UScalar.ofNatCore_val_eq, hl] at hi3; omega) as ⟨b, hb⟩
  subst hb
  simp only [if_true]
  step with next_addr_spec (buf := buf) hs (by omega) as ⟨a, ha⟩
  step as ⟨buf1, h1⟩
  step with push_lstr_spec buf1 s (by vomega) (by simp [alloc.vec.Vec.length, h1] at *; omega) as
    ⟨buf2, ys, w, h2, hy, hw⟩
  have hyl : ys.length = 4 := by
    have := congrArg List.length hy; simpa [le32] using this
  refine ⟨a, rfl, ?_⟩
  simp [alloc.vec.Vec.length, h2, h1, hyl]
  omega

theorem pack_uid_spec' (hplat : System.Platform.numBits = 64) (buf ty eid : alloc.vec.Vec Std.U8)
    (seg : Std.U32) (hs : seg.val < 4) (hsz : buf.length + 9 + ty.length + eid.length ≤ 2^30) :
    pack.pack_uid buf seg ty eid ⦃ r buf' => ∃ a, r = .Ok a ∧
      buf'.length = buf.length + 9 + ty.length + eid.length ⦄ := by
  have hU := usize_max_ge hplat
  unfold pack.pack_uid
  rw [seg_max_eq]
  simp only [bind_ok]
  have hl1 : (alloc.vec.Vec.len ty).val = ty.length := rfl
  have hl2 : (alloc.vec.Vec.len eid).val = eid.length := rfl
  rw [if_neg (by simp only [UScalar.lt_equiv, hl1, UScalar.ofNatCore_val_eq]; omega)]
  rw [if_neg (by simp only [UScalar.lt_equiv, hl2, UScalar.ofNatCore_val_eq]; omega)]
  step as ⟨i4, hi4⟩
  step as ⟨i6, hi6⟩
  step with room_spec buf i6 (by
    simp only [UScalar.ofNatCore_val_eq, hl1, hl2] at hi4 hi6; omega) as ⟨b, hb⟩
  subst hb
  simp only [if_true]
  step with next_addr_spec (buf := buf) hs (by omega) as ⟨a, ha⟩
  step as ⟨buf1, h1⟩
  step with push_lstr_spec buf1 ty (by vomega) (by simp [alloc.vec.Vec.length, h1] at *; omega) as
    ⟨buf2, ys, w, h2, hy, hw⟩
  have hyl : ys.length = 4 := by
    have := congrArg List.length hy; simpa [le32] using this
  step with push_lstr_spec buf2 eid (by vomega) (by simp [alloc.vec.Vec.length, h2, h1, hyl] at *; omega) as
    ⟨buf3, ys2, w2, h3, hy2, hw2⟩
  have hyl2 : ys2.length = 4 := by
    have := congrArg List.length hy2; simpa [le32] using this
  refine ⟨a, rfl, ?_⟩
  simp [alloc.vec.Vec.length, h3, h2, h1, hyl, hyl2]
  omega

/-! ### Measures -/

/-- The bytes `pack_value_in` writes for `pv`, and the nesting of `pv`: `MeasP pv nest len`.
    `len` counts every element of a set (all are written before `dedup_sum` drops the repeated
    addresses), so it is an upper bound on what a set writes. -/
inductive MeasP : pack.PValue → Nat → Nat → Prop
  | bool (b : Bool) : MeasP (.Bool b) 0 2
  | long (i : Std.I64) : MeasP (.Long i) 0 9
  | dec (i : Std.I64) : MeasP (.Decimal i) 0 9
  | dt (i : Std.I64) : MeasP (.Datetime i) 0 9
  | dur (i : Std.I64) : MeasP (.Duration i) 0 9
  | str (bs : alloc.vec.Vec Std.U8) : MeasP (.Str bs) 0 (5 + bs.length)
  | uid (ty eid : alloc.vec.Vec Std.U8) : MeasP (.Uid ty eid) 0 (9 + ty.length + eid.length)
  | ip (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64) : MeasP (.Ip v6 pre hi lo) 0 19
  | set (es : alloc.vec.Vec pack.PValue) (ms : List (Nat × Nat)) (hl : ms.length = es.length)
      (he : ∀ i (h1 : i < es.length) (h2 : i < ms.length), MeasP es.val[i] ms[i].1 ms[i].2) :
      MeasP (.Set es) (1 + (ms.map Prod.fst).foldr max 0)
        (5 + 4 * es.length + (ms.map Prod.snd).sum)
  | record (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)) (ms : List (Nat × Nat))
      (hl : ms.length = fs.length)
      (he : ∀ i (h1 : i < fs.length) (h2 : i < ms.length), MeasP fs.val[i].2 ms[i].1 ms[i].2) :
      MeasP (.Record fs) (1 + (ms.map Prod.fst).foldr max 0)
        (5 + 8 * fs.length + (fs.val.map (fun f => 5 + f.1.length)).sum + (ms.map Prod.snd).sum)

/-- `Meas v pv nest len`: `pv` stands for `v` (`VR`), has nesting `nest` and writes at most
    `len` bytes (`MeasP`). -/
def Meas (v : Value) (pv : pack.PValue) (nest len : Nat) : Prop := VR v pv ∧ MeasP pv nest len

theorem exists_list_of_forall {α : Type} (n : Nat) (Q : Nat → α → Prop)
    (h : ∀ i, i < n → ∃ x, Q i x) : ∃ l : List α, l.length = n ∧ ∀ i (hi : i < l.length), Q i l[i] := by
  induction n with
  | zero => exact ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | succ n ih =>
    obtain ⟨l, hl, hq⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨x, hx⟩ := h n (by omega)
    refine ⟨l ++ [x], by simp [hl], fun i hi => ?_⟩
    simp only [List.length_append, List.length_singleton] at hi
    by_cases hin : i < l.length
    · rw [List.getElem_append_left hin]; exact hq i hin
    · have : i = l.length := by omega
      subst this
      simp only [List.getElem_append_right (Nat.le_refl _), Nat.sub_self, List.getElem_cons_zero]
      rw [hl]; exact hx

theorem meas_exists {v : Value} {pv : pack.PValue} (hr : VR v pv) : ∃ nest len, Meas v pv nest len := by
  induction hr with
  | bool b => exact ⟨_, _, .bool b, .bool b⟩
  | long i => exact ⟨_, _, .long i, .long i⟩
  | dec i => exact ⟨_, _, .dec i, .dec i⟩
  | dt i => exact ⟨_, _, .dt i, .dt i⟩
  | dur i => exact ⟨_, _, .dur i, .dur i⟩
  | str s bs h => exact ⟨_, _, .str s bs h, .str bs⟩
  | uid u ty eid ht he => exact ⟨_, _, .uid u ty eid ht he, .uid ty eid⟩
  | ip ip v6 pre hi lo h => exact ⟨_, _, .ip ip v6 pre hi lo h, .ip v6 pre hi lo⟩
  | set vs ws es hl he hm ih =>
    obtain ⟨ms, hml, hmq⟩ := exists_list_of_forall es.length
      (fun i (p : Nat × Nat) => ∃ h1 : i < ws.length, ∃ h2 : i < es.length, MeasP es.val[i] p.1 p.2)
      (fun i hi => by
        obtain ⟨n, l, _, hm⟩ := ih i (by omega) hi
        exact ⟨(n, l), by omega, hi, hm⟩)
    refine ⟨_, _, .set vs ws es hl he hm, .set es ms hml fun i h1 h2 => ?_⟩
    obtain ⟨_, _, h⟩ := hmq i h2
    exact h
  | record kvs fs hl hk hv ih =>
    obtain ⟨ms, hml, hmq⟩ := exists_list_of_forall fs.length
      (fun i (p : Nat × Nat) => ∃ h1 : i < kvs.length, ∃ h2 : i < fs.length, MeasP fs.val[i].2 p.1 p.2)
      (fun i hi => by
        obtain ⟨n, l, _, hm⟩ := ih i hi (by omega)
        exact ⟨(n, l), by omega, hi, hm⟩)
    refine ⟨_, _, .record kvs fs hl hk hv, .record fs ms hml fun i h1 h2 => ?_⟩
    obtain ⟨_, _, h⟩ := hmq i h2
    exact h

/-! ### Totality of the scalar cases -/

/-- `pack_value_in` on `pv` returns `Ok` and the field stack it was given, and appends at most
    `len` bytes, when the nesting `nest` fits under `MAX_DEPTH` and `len` bytes fit in the segment. -/
def TotOK (pv : pack.PValue) (nest len : Nat) : Prop :=
  ∀ (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32) (st : alloc.vec.Vec Std.U32),
    seg.val < 4 → (nest = 0 ∨ depth.val + nest ≤ 256) → buf.length + len ≤ 2^30 →
    st.length + len ≤ Usize.max →
    pack.pack_value_in buf seg pv depth st ⦃ r =>
      ∃ a buf', r = (.Ok a, buf', st) ∧ buf'.length ≤ buf.length + len ⦄

/-- `TotOK` and the packing of `v` (`Packed`). -/
def CompOK (v : Value) (pv : pack.PValue) (nest len : Nat) : Prop :=
  ∀ (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32) (st : alloc.vec.Vec Std.U32),
    seg.val < 4 → (nest = 0 ∨ depth.val + nest ≤ 256) → buf.length + len ≤ 2^30 →
    st.length + len ≤ Usize.max →
    pack.pack_value_in buf seg pv depth st ⦃ r =>
      ∃ a buf', r = (.Ok a, buf', st) ∧ Packed seg buf buf' v a ∧ buf'.length ≤ buf.length + len ⦄

theorem compOK_of {v : Value} {pv : pack.PValue} {nest len : Nat} (hv : PackOK v pv)
    (ht : TotOK pv nest len) : CompOK v pv nest len := by
  intro buf seg depth st hs hd hsz hstm
  obtain ⟨⟨r, buf', st'⟩, hr, h⟩ := of_spec (ht buf seg depth st hs hd hsz hstm)
  obtain ⟨a, buf'', he, hl⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl, rfl⟩ := he
  have := hv buf seg depth _ a _ _ hs hr
  simp only [hr, WP.spec_ok]
  exact ⟨a, _, rfl, this.2, hl⟩

theorem tot_bool (hplat : System.Platform.numBits = 64) (b : Bool) : TotOK (.Bool b) 0 2 := by
  have hU := usize_max_ge hplat
  intro buf seg depth st hs hd hsz hstm
  rw [pack.pack_value_in]
  step with room_spec buf 2#usize (by simpa using hsz) as ⟨b1, hb1⟩
  subst hb1
  simp only [if_true]
  step with next_addr_spec (buf := buf) hs (by omega) as ⟨a, ha⟩
  step as ⟨buf1, h1⟩
  have l1 : buf1.length = buf.length + 1 := by simp [alloc.vec.Vec.length, h1]
  cases b
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨buf2, h2⟩
    refine ⟨a, buf2, rfl, ?_⟩
    simp [alloc.vec.Vec.length, h2, h1]

theorem tot_num (hplat : System.Platform.numBits = 64) (pv : pack.PValue) (t : Std.U8) (i : Std.I64)
    (hpv : ∀ buf seg st depth, pack.pack_value_in buf seg pv depth st = do
      let (r, buf1) ← pack.pack_num buf seg t i
      ok (r, buf1, st)) : TotOK pv 0 9 := by
  intro buf seg depth st hs hd hsz hstm
  rw [hpv]
  step with pack_num_spec hplat buf seg t i hs hsz as ⟨r, buf1, a, hr, hl⟩
  subst hr
  exact ⟨a, buf1, rfl, rfl, by omega⟩

theorem tot_str (hplat : System.Platform.numBits = 64) (bs : alloc.vec.Vec Std.U8) :
    TotOK (.Str bs) 0 (5 + bs.length) := by
  intro buf seg depth st hs hd hsz hstm
  rw [pack.pack_value_in]
  step with pack_str_spec hplat buf bs seg hs (by omega) as ⟨r, buf1, a, hr, hl⟩
  subst hr
  exact ⟨a, buf1, rfl, rfl, by omega⟩

theorem tot_uid (hplat : System.Platform.numBits = 64) (ty eid : alloc.vec.Vec Std.U8) :
    TotOK (.Uid ty eid) 0 (9 + ty.length + eid.length) := by
  intro buf seg depth st hs hd hsz hstm
  rw [pack.pack_value_in]
  step with pack_uid_spec' hplat buf ty eid seg hs (by omega) as ⟨r, buf1, a, hr, hl⟩
  subst hr
  exact ⟨a, buf1, rfl, rfl, by omega⟩

theorem tot_ip (hplat : System.Platform.numBits = 64) (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64) :
    TotOK (.Ip v6 pre hi lo) 0 19 := by
  have hU := usize_max_ge hplat
  intro buf seg depth st hs hd hsz hstm
  rw [pack.pack_value_in]
  step with room_spec buf 19#usize (by simpa using hsz) as ⟨b1, hb1⟩
  subst hb1
  simp only [if_true]
  step with next_addr_spec (buf := buf) hs (by omega) as ⟨a, ha⟩
  step as ⟨buf1, h1⟩
  have l1 : buf1.length = buf.length + 1 := by simp [alloc.vec.Vec.length, h1]
  cases v6
  all_goals
    simp only [Bool.false_eq_true, ↓reduceIte]
    step as ⟨buf2, h2⟩
    have l2 : buf2.length = buf.length + 2 := by simp [alloc.vec.Vec.length, h2, h1]
    step as ⟨buf3, h3⟩
    step with push_u64_spec buf3 hi (by simp [alloc.vec.Vec.length, h3, h2, h1] at *; omega) as
      ⟨buf4, xs, h4, hx⟩
    have hxl : xs.length = 8 := by
      have := congrArg List.length hx; simpa [le64] using this
    step with push_u64_spec buf4 lo (by simp [alloc.vec.Vec.length, h4, h3, h2, h1, hxl] at *; omega) as
      ⟨buf5, ys, h5, hy⟩
    have hyl : ys.length = 8 := by
      have := congrArg List.length hy; simpa [le64] using this
    refine ⟨a, buf5, rfl, ?_⟩
    simp [alloc.vec.Vec.length, h5, h4, h3, h2, h1, hxl, hyl]

/-! ### Writing the header of a set or a record -/

theorem wr_u32_len (buf : alloc.vec.Vec Std.U8) (o : Std.Usize) (x : Std.U32)
    (h : o.val + 4 ≤ buf.length) : pack.wr_u32 buf o x ⦃ buf' => buf'.length = buf.length ⦄ := by
  have hb : buf.val = buf.val.take o.val ++ (buf.val.drop o.val).take 4 ++
      (buf.val.drop o.val).drop 4 := by
    rw [List.append_assoc, List.take_append_drop, List.take_append_drop]
  apply WP.spec_mono (wr_u32_spec buf o x hb (by simp [alloc.vec.Vec.length] at h ⊢; omega)
    (by simp [alloc.vec.Vec.length] at h ⊢; omega))
  rintro buf' ⟨ys, hy, hys⟩
  have : ys.length = 4 := by have := congrArg List.length hys; simpa [le32] using this
  simp [alloc.vec.Vec.length, hy, this]
  simp [alloc.vec.Vec.length] at h ⊢
  omega

theorem wr_words_len (buf : alloc.vec.Vec Std.U8) (o : Std.Usize) (ws : alloc.vec.Vec Std.U32)
    (b n : Std.Usize) (hbn : b.val + n.val ≤ ws.length) (h : o.val + 4 * n.val ≤ buf.length) :
    pack.wr_words buf o ws b n ⦃ buf' => buf'.length = buf.length ⦄ := by
  have hb : buf.val = buf.val.take o.val ++ buf.val.drop o.val := (List.take_append_drop _ _).symm
  apply WP.spec_mono (wr_words_spec buf o ws b n hbn hb (by simp [alloc.vec.Vec.length] at h ⊢; omega)
    (by simp [alloc.vec.Vec.length] at h ⊢; omega))
  rintro buf' ⟨W, hy, hW⟩
  have hWl : W.length = 4 * n.val := by
    have := congrArg List.length hW
    simp only [List.length_map] at this
    rw [this, length_flatMap_le32]
    simp only [alloc.vec.Vec.length] at hbn
    simp [List.length_take, List.length_drop]; omega
  simp [alloc.vec.Vec.length, hy, hWl]
  simp [alloc.vec.Vec.length] at h ⊢
  omega

theorem getElem_le_sum (l : List Nat) : ∀ i (h : i < l.length), l[i] ≤ l.sum := by
  induction l with
  | nil => intro i h; simp at h
  | cons x l ih =>
    intro i h
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.getElem_cons_succ, List.sum_cons]
      omega

theorem snd_le_sum (ms : List (Nat × Nat)) (i : Nat) (h : i < ms.length) :
    ms[i].2 ≤ (ms.map Prod.snd).sum := by
  have := getElem_le_sum (ms.map Prod.snd) i (by simpa using h)
  simpa using this

/-! ### Sets -/

theorem pack_set_loop_complete (hplat : System.Platform.numBits = 64) {ws : List Value}
    {es : alloc.vec.Vec pack.PValue} (ms : List (Nat × Nat)) (hl : ws.length = es.length)
    (hml : ms.length = es.length)
    (hv : ∀ i (h1 : i < ws.length) (h2 : i < es.length) (h3 : i < ms.length),
      CompOK ws[i] es.val[i] ms[i].1 ms[i].2)
    (hcw : ∀ v ∈ ws, Canonical v) {seg : Std.U32} (depth : Std.U32) (hs : seg.val < 4)
    (hdepth : depth.val < 256)
    (hdn : ∀ i (h : i < ms.length), ms[i].1 = 0 ∨ depth.val + 1 + ms[i].1 ≤ 256)
    (st : alloc.vec.Vec Std.U32) (hstm : ∀ i (h : i < ms.length), st.length + ms[i].2 ≤ Usize.max)
    (n : Std.Usize) (hn : n.val = es.length) :
    ∀ (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (refs : alloc.vec.Vec Std.U32),
      i.val ≤ n.val → refs.length = i.val →
      ElemsAt seg.val (toBytes buf) (seg.val * 2^30 + buf.length) ws refs.val →
      buf.length + ((ms.map Prod.snd).drop i.val).sum + 5 + 4 * es.length ≤ 2^30 →
      pack.pack_set_in_loop buf seg es depth st n refs i ⦃ r =>
        ∃ a buf', r = (.Ok a, buf', st) ∧
          buf'.length ≤ buf.length + ((ms.map Prod.snd).drop i.val).sum + 5 + 4 * es.length ⦄ := by
  have hU := usize_max_ge hplat
  intro i
  induction hkk : n.val - i.val generalizing i with
  | zero =>
    intro buf refs hi hrl hf hsz
    rw [pack.pack_set_in_loop]
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false]
    have hin : i.val = n.val := by omega
    have hrw : refs.length = ws.length := by omega
    have hB : ∀ k (h1 : k < refs.length) (h2 : k < ws.length),
        OCorr (Mem.ofVecs buf buf buf buf) ws[k] (toU32 refs.val[k]) :=
      fun k h1 h2 => (hf k h1 h2).1 _ (segIs_ofVecs4 buf _)
    have hrel : HoldsAll (Mem.ofVecs buf buf buf buf) ws refs.val := by
      refine List.forall₂_iff_get.mpr ⟨by simp [alloc.vec.Vec.length] at hrw; omega, fun k h1 h2 => ?_⟩
      exact hB k h2 h1
    step with dedup_sum_spec buf buf buf buf hplat refs hrel hcw as ⟨refs1, hr1⟩
    have hr1l : refs1.length ≤ es.length := by
      have h1 := hr1.length_eq
      have h2 := length_firstOccs_le ws
      vomega
    rw [seg_max_eq]
    simp only [bind_ok]
    have hlen1 : (alloc.vec.Vec.len refs1).val = refs1.length := rfl
    step as ⟨i3, hi3⟩
    try simp only [UScalar.ofNatCore_val_eq] at hi3
    have hr1l' : refs1.length ≤ 2^28 := by omega
    rw [if_neg (by simp only [GT.gt, UScalar.lt_equiv, hlen1]; omega)]
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    try simp only [UScalar.ofNatCore_val_eq, hlen1] at hi5 hi6
    step with room_spec buf i6 (by omega) as ⟨b, hb⟩
    subst hb
    simp only [if_true]
    step with next_addr_spec (buf := buf) hs (by omega) as ⟨a, ha⟩
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    try simp only [UScalar.ofNatCore_val_eq, hlen1] at hi8 hi9
    step with grow_spec buf i9 (by omega) as ⟨o, buf1, ho, hb1⟩
    have hl1 : buf1.length = buf.length + i9.val := by simp [alloc.vec.Vec.length, hb1]
    step as ⟨y, back, hy, hback⟩
    subst hback
    have hl2 : (buf1.set o mem.TAG_SET).length = buf1.length := by
      simp [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq]
    step as ⟨i10, hi10⟩
    simp only [lift, bind_ok]
    step with wr_u32_len (buf1.set o mem.TAG_SET) i10 (UScalar.cast UScalarTy.U32 refs1.len)
      (by omega) as ⟨buf3, hb3⟩
    step as ⟨i13, hi13⟩
    have hi13' : i13.val = buf.length + 5 := by scalar_tac
    step with wr_words_len buf3 i13 refs1 0#usize refs1.len (by rw [hlen1]; simp) (by
      rw [hlen1]; omega) as ⟨buf4, hb4⟩
    refine ⟨a, buf4, rfl, rfl, ?_⟩
    omega
  | succ kk ih =>
    intro buf refs hi hrl hf hsz
    rw [pack.pack_set_in_loop]
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true]
    have hie : i.val < es.length := by omega
    have hiw : i.val < ws.length := by omega
    have him : i.val < ms.length := by omega
    rw [idx_some (List.getElem?_eq_getElem hie)]
    simp only [bind_ok]
    step as ⟨i1, hi1⟩
    have hdrop : ((ms.map Prod.snd).drop i.val).sum =
        ms[i.val].2 + ((ms.map Prod.snd).drop (i.val + 1)).sum := by
      rw [List.drop_eq_getElem_cons (by simpa using him)]
      simp
    have hsz1 : buf.length + ms[i.val].2 ≤ 2^30 := by omega
    have hd1 : ms[i.val].1 = 0 ∨ i1.val + ms[i.val].1 ≤ 256 :=
      (hdn i.val him).imp id (fun h => by scalar_tac)
    obtain ⟨y, hres, a, buf1, rfl, hpk, hlen⟩ := of_spec (hv i.val hiw hie him buf seg i1 st hs hd1 hsz1 (hstm i.val him))
    rw [hres]
    simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨refs1, hrefs1⟩
    step as ⟨i2, hi2⟩
    obtain ⟨⟨xs1, e1⟩, ⟨o1, ho1, ho1', ho1''⟩, hle1, hh1⟩ := hpk
    have hl1 := length_app e1
    have hrf : refs1.val = refs.val ++ [a] := hrefs1
    have hi2' : i2.val = i.val + 1 := by scalar_tac
    apply WP.spec_mono (ih i2 (by scalar_tac) buf1 refs1 (by scalar_tac) (by simp [alloc.vec.Vec.length, hrf]; scalar_tac) ?_ (by rw [hi2']; omega))
    · rintro r ⟨a', buf', hr, hl⟩
      rw [hi2'] at hl
      exact ⟨a', buf', hr, by omega⟩
    · intro j hj1 hj2
      simp only [hrf, List.length_append, List.length_singleton] at hj1
      by_cases hj : j < refs.length
      · simp only [hrf, List.getElem_append_left hj]
        obtain ⟨x1, x2⟩ := hf j hj hj2
        exact ⟨x1.app hs e1, by omega⟩
      · have hji : j = refs.length := by vomega
        subst hji
        simp only [hrf, List.getElem_append_right (Nat.le_refl _), Nat.sub_self,
          List.getElem_cons_zero]
        have key : ∀ j (hj : j = i.val) (h2 : j < ws.length),
            Holds seg.val (toBytes buf1) ws[j] (toU32 a) ∧ a.val < seg.val * 2^30 + buf1.length := by
          intro j hj h2; subst hj
          exact ⟨hh1, by rw [ho1]; omega⟩
        exact key _ hrl hj2

theorem le_foldr_max (l : List (Nat × Nat)) :
    ∀ i (h : i < l.length), l[i].1 ≤ (l.map Prod.fst).foldr max 0 := by
  induction l with
  | nil => intro i h; simp at h
  | cons x l ih =>
    intro i h
    cases i with
    | zero => simp
    | succ i =>
      have := ih i (by simpa using h)
      simp only [List.map_cons, List.foldr_cons, List.getElem_cons_succ]
      exact le_trans this (le_max_right _ _)

theorem max_depth_val : pack.MAX_DEPTH.val = 256 := by
  unfold pack.MAX_DEPTH; rfl

theorem tot_set (hplat : System.Platform.numBits = 64) {vs ws : List Value}
    {es : alloc.vec.Vec pack.PValue} (ms : List (Nat × Nat)) (hl : ws.length = es.length)
    (hml : ms.length = es.length)
    (hv : ∀ i (h1 : i < ws.length) (h2 : i < es.length) (h3 : i < ms.length),
      CompOK ws[i] es.val[i] ms[i].1 ms[i].2)
    (hm : ∀ x, x ∈ ws ↔ x ∈ vs) (hc : Canonical (.set (.mk vs))) :
    TotOK (.Set es) (1 + (ms.map Prod.fst).foldr max 0)
      (5 + 4 * es.length + (ms.map Prod.snd).sum) := by
  intro buf seg depth st hs hd hsz hstm
  have hcw : ∀ v ∈ ws, Canonical v := by
    intro v hv
    simp only [Canonical] at hc
    exact CanonicalList_iff.mp hc.2 v ((hm v).mp hv)
  have hd' : depth.val + 1 + (ms.map Prod.fst).foldr max 0 ≤ 256 := by omega
  rw [pack.pack_value_in, pack.pack_set_in]
  have hmd : ¬ depth >= pack.MAX_DEPTH := by
    simp only [ge_iff_le, UScalar.le_equiv, max_depth_val]; omega
  rw [if_neg hmd]
  have h0 : (0#usize).val = 0 := rfl
  apply WP.spec_mono (pack_set_loop_complete hplat ms hl hml hv hcw depth hs (by omega)
    (fun i h => Or.inr (by have := le_foldr_max ms i h; omega)) st
    (fun i h => by have := snd_le_sum ms i h; omega) _ rfl 0#usize buf
    (alloc.vec.Vec.with_capacity _ _) (by simp) (by simp [alloc.vec.Vec.with_capacity])
    (fun k h1 => by simp [alloc.vec.Vec.with_capacity] at h1) (by rw [h0, List.drop_zero]; omega))
  rintro r ⟨a, buf', hr, hl'⟩
  exact ⟨a, buf', hr, by rw [h0, List.drop_zero] at hl'; omega⟩

/-! ### Records -/

theorem drop_sum_cons {α : Type} (g : α → Nat) (l : List α) (i : Nat) (h : i < l.length) :
    ((l.map g).drop i).sum = g l[i] + ((l.map g).drop (i + 1)).sum := by
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp

theorem pack_record_loop_complete (hplat : System.Platform.numBits = 64)
    {kvs : List (Attr × Value)} {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)}
    (ms : List (Nat × Nat)) (hl : fs.length = kvs.length) (hml : ms.length = fs.length)
    (hk : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), fs.val[i].1.val.map toU8 = utf8 kvs[i].1)
    (hsort : ∀ i (h : i + 1 < kvs.length), kvs[i].1 < kvs[i + 1].1)
    (hv : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length) (h3 : i < ms.length),
      CompOK kvs[i].2 fs.val[i].2 ms[i].1 ms[i].2)
    {seg : Std.U32} (depth : Std.U32) (hs : seg.val < 4) (hdepth : depth.val < 256)
    (hdn : ∀ i (h : i < ms.length), ms[i].1 = 0 ∨ depth.val + 1 + ms[i].1 ≤ 256)
    (st0 : alloc.vec.Vec Std.U32) (hstm : st0.length + 8 * fs.length +
      (fs.val.map (fun f => 5 + f.1.length)).sum + (ms.map Prod.snd).sum ≤ Usize.max)
    (base n : Std.Usize) (hbase : base.val = st0.length)
    (hn : n.val = fs.length) :
    ∀ (i : Std.Usize) (buf : alloc.vec.Vec Std.U8) (st : alloc.vec.Vec Std.U32),
      i.val ≤ n.val → (∃ rest, st.val = st0.val ++ rest ∧ rest.length = 2 * i.val) →
      buf.length + ((fs.val.map (fun f => 5 + f.1.length)).drop i.val).sum +
        ((ms.map Prod.snd).drop i.val).sum + 5 + 8 * fs.length ≤ 2^30 →
      pack.pack_record_in_loop buf seg fs depth st base n i ⦃ r =>
        ∃ a buf', r = (.Ok a, buf', st0) ∧
          buf'.length ≤ buf.length + ((fs.val.map (fun f => 5 + f.1.length)).drop i.val).sum +
            ((ms.map Prod.snd).drop i.val).sum + 5 + 8 * fs.length ⦄ := by
  have hU := usize_max_ge hplat
  intro i
  induction hkk : n.val - i.val generalizing i with
  | zero =>
    intro buf st hi hst hsz
    obtain ⟨rest, hst, hrest⟩ := hst
    rw [pack.pack_record_in_loop]
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ite_false]
    have hin : i.val = n.val := by omega
    have hstl : st.length = base.val + 2 * n.val := by
      simp only [alloc.vec.Vec.length, hst, List.length_append, hrest, hbase]; omega
    step as ⟨m, hm⟩
    have hmv : m.val = 2 * n.val := by
      simp only [alloc.vec.Vec.len_val] at hm; omega
    have hdrop0 : ∀ {β : Type} (g : β → Nat) (l : List β), l.length ≤ i.val →
        ((l.map g).drop i.val).sum = 0 := by
      intro β g l h; rw [List.drop_eq_nil_of_le (by simpa using h)]; rfl
    have hKs : ((fs.val.map (fun f => 5 + f.1.length)).drop i.val).sum = 0 :=
      hdrop0 _ _ (by simp only [alloc.vec.Vec.length] at hn ⊢; omega)
    have hVs : ((ms.map Prod.snd).drop i.val).sum = 0 :=
      hdrop0 _ _ (by omega)
    rw [seg_max_eq]
    simp only [bind_ok]
    step as ⟨i3, hi3⟩
    try simp only [UScalar.ofNatCore_val_eq] at hi3
    rw [if_neg (by simp only [GT.gt, UScalar.lt_equiv]; omega)]
    step as ⟨i4, hi4⟩
    step as ⟨i5, hi5⟩
    try simp only [UScalar.ofNatCore_val_eq] at hi4 hi5
    step with room_spec buf i5 (by omega) as ⟨b, hb⟩
    subst hb
    simp only [if_true]
    step with next_addr_spec (buf := buf) hs (by omega) as ⟨a, ha⟩
    step as ⟨i6, hi6⟩
    step with grow_spec buf i6 (by omega) as ⟨o, buf1, ho, hb1⟩
    have hl1 : buf1.length = buf.length + i6.val := by simp [alloc.vec.Vec.length, hb1]
    step as ⟨y, back, hy, hback⟩
    subst hback
    have hl2 : (buf1.set o mem.TAG_REC).length = buf1.length := by
      simp [alloc.vec.Vec.length, alloc.vec.Vec.set_val_eq]
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    simp only [lift, bind_ok]
    step with wr_u32_len (buf1.set o mem.TAG_REC) i7 (UScalar.cast UScalarTy.U32 i8)
      (by omega) as ⟨buf3, hb3⟩
    step as ⟨i10, hi10⟩
    step with wr_words_len buf3 i10 st base m (by omega) (by omega) as ⟨buf4, hb4⟩
    step as ⟨st1, hst1⟩
    refine ⟨a, buf4, rfl, rfl, ?_, ?_⟩
    · apply alloc.vec.Vec.ext
      rw [hst1, hst, hbase]; simp [alloc.vec.Vec.length]
    · omega
  | succ kk ih =>
    intro buf st hi hst hsz
    obtain ⟨rest, hst, hrest⟩ := hst
    rw [pack.pack_record_in_loop]
    have hlt : i < n := by scalar_tac
    simp only [hlt, ite_true]
    have hif : i.val < fs.length := by omega
    have hik : i.val < kvs.length := by omega
    have him : i.val < ms.length := by omega
    have hifv : i.val < fs.val.length := hif
    rw [idx_some (List.getElem?_eq_getElem hifv)]
    simp only [bind_ok]
    obtain ⟨k, p, hkp⟩ : ∃ k p, fs.val[i.val] = (k, p) := ⟨_, _, rfl⟩
    simp only [hkp]
    have hdrK := drop_sum_cons (fun f : alloc.vec.Vec Std.U8 × pack.PValue => 5 + f.1.length)
      fs.val i.val hifv
    have hdrV := drop_sum_cons Prod.snd ms i.val him
    have hsortab : ∀ a b (ha : a < kvs.length) (hb : b < kvs.length), a + 1 = b →
        kvs[a].1 < kvs[b].1 := by
      intro a b ha hb h; subst h; exact hsort a hb
    split
    case' isTrue =>
      rename_i hgt
      have hpos : 0 < i.val := by scalar_tac
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = i.val - 1 := by scalar_tac
      have hi1l : i1.val < fs.val.length := by scalar_tac
      have hidx : fs.index_usize i1 = ok fs.val[i1.val] := by
        simp [alloc.vec.Vec.index_usize, List.getElem?_eq_getElem hi1l]
      rw [hidx]
      obtain ⟨p1, q1, hpp⟩ : ∃ p1 q1, fs.val[i1.val] = (p1, q1) := ⟨_, _, rfl⟩
      simp only [bind_ok, hpp]
      step with key_lt_spec _ _ as ⟨b, hb⟩
      have hbt : b = true := by
        rw [hb]
        have h1 := hk i1.val (by omega) (by omega)
        have h2 := hk i.val hif hik
        have e1 : p1 = fs.val[i1.val].1 := by rw [hpp]
        have e2 : k = fs.val[i.val].1 := by rw [hkp]
        rw [e1, e2, h1, h2]
        exact utf8_lt_iff.mp (hsortab i1.val i.val (by omega) hik (by omega))
      subst hbt
      simp only [if_true]
    all_goals
      have hkl : fs.val[i.val].1.length = k.length := by rw [hkp]
      have hvi := hv i.val hif hik him
      have hp : fs.val[i.val].2 = p := by rw [hkp]
      rw [hp] at hvi
      rw [hkl] at hdrK
      step with pack_str_spec hplat buf k seg hs (by omega) as ⟨r, buf1, a, hr, hl⟩
      subst hr
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      step as ⟨i2, hi2⟩
      have hd2 : ms[i.val].1 = 0 ∨ i2.val + ms[i.val].1 ≤ 256 :=
        (hdn i.val him).imp id (fun h => by scalar_tac)
      have hstl : st.length = st0.length + 2 * i.val := by
        simp only [alloc.vec.Vec.length, hst, List.length_append, hrest]
      have hVle := snd_le_sum ms i.val him
      obtain ⟨y, hres, va, buf2, rfl, hpk, hlen⟩ :=
        of_spec (hvi buf1 seg i2 st hs hd2 (by omega) (by omega))
      rw [hres]
      simp only [bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
      have hp1 : st.length + 2 ≤ Usize.max := by omega
      step as ⟨st2, h2⟩
      have l2 : st2.length = st.length + 1 := by simp [alloc.vec.Vec.length, h2]
      step as ⟨st3, h3⟩
      step as ⟨i3, hi3⟩
      have hi3' : i3.val = i.val + 1 := by scalar_tac
      apply WP.spec_mono (ih i3 (by scalar_tac) buf2 st3 (by scalar_tac)
        ⟨rest ++ [a, va], by rw [h3, h2, hst]; simp, by simp [hrest, hi3']; omega⟩ (by rw [hi3']; omega))
      rintro r ⟨a', buf', hr, hl'⟩
      rw [hi3'] at hl'
      exact ⟨a', buf', hr, by omega⟩

theorem tot_record (hplat : System.Platform.numBits = 64) {kvs : List (Attr × Value)}
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} (ms : List (Nat × Nat))
    (hl : fs.length = kvs.length) (hml : ms.length = fs.length)
    (hk : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length), fs.val[i].1.val.map toU8 = utf8 kvs[i].1)
    (hv : ∀ i (h1 : i < fs.length) (h2 : i < kvs.length) (h3 : i < ms.length),
      CompOK kvs[i].2 fs.val[i].2 ms[i].1 ms[i].2)
    (hc : Canonical (.record (.mk kvs))) :
    TotOK (.Record fs) (1 + (ms.map Prod.fst).foldr max 0)
      (5 + 8 * fs.length + (fs.val.map (fun f => 5 + f.1.length)).sum + (ms.map Prod.snd).sum) := by
  intro buf seg depth st hs hd hsz hstm
  have hd' : depth.val + 1 + (ms.map Prod.fst).foldr max 0 ≤ 256 := by omega
  have hsort : ∀ i (h : i + 1 < kvs.length), kvs[i].1 < kvs[i + 1].1 := by
    intro i h
    simp only [Canonical] at hc
    exact wf_keys_lt hc.1 i (i + 1) (by omega) h
  rw [pack.pack_value_in, pack.pack_record_in]
  have hmd : ¬ depth >= pack.MAX_DEPTH := by
    simp only [ge_iff_le, UScalar.le_equiv, max_depth_val]; omega
  rw [if_neg hmd]
  have h0 : (0#usize).val = 0 := rfl
  apply WP.spec_mono (pack_record_loop_complete hplat ms hl hml hk hsort hv depth hs (by omega)
    (fun i h => Or.inr (by have := le_foldr_max ms i h; omega)) st (by omega) _ _ rfl rfl
    0#usize buf st (by simp) ⟨[], by simp, by simp⟩ (by rw [h0, List.drop_zero, List.drop_zero]; omega))
  rintro r ⟨a, buf', hr, hl'⟩
  exact ⟨a, buf', hr, by rw [h0, List.drop_zero, List.drop_zero] at hl'; omega⟩

/-! ### Completeness of the packers -/

theorem pack_value_in_compOK (hplat : System.Platform.numBits = 64) :
    ∀ {v : Value} {pv : pack.PValue}, VR v pv → Canonical v →
      ∀ {nest len : Nat}, MeasP pv nest len → CompOK v pv nest len := by
  intro v pv h
  induction h with
  | bool b =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_bool_ok b) (tot_bool hplat b)
  | long i =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_long_ok hplat i)
      (tot_num hplat _ mem.TAG_INT i (fun _ _ _ _ => by rw [pack.pack_value_in]))
  | dec i =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_dec_ok hplat i)
      (tot_num hplat _ mem.TAG_DEC i (fun _ _ _ _ => by rw [pack.pack_value_in]))
  | dt i =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_dt_ok hplat i)
      (tot_num hplat _ mem.TAG_DT i (fun _ _ _ _ => by rw [pack.pack_value_in]))
  | dur i =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_dur_ok hplat i)
      (tot_num hplat _ mem.TAG_DUR i (fun _ _ _ _ => by rw [pack.pack_value_in]))
  | str s bs hb =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_str_val_ok hplat s bs hb) (tot_str hplat bs)
  | uid u ty eid ht he =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_uid_val_ok hplat u ty eid ht he) (tot_uid hplat ty eid)
  | ip ip v6 pre hi lo hf =>
    intro _ n l hm; cases hm
    exact compOK_of (pack_ip_ok hplat ip v6 pre hi lo hf) (tot_ip hplat v6 pre hi lo)
  | set vs ws es hl he hm ih =>
    intro hc nest len hmeas
    cases hmeas with
    | set _ ms hml hme =>
      have hcw : ∀ v ∈ ws, Canonical v := by
        intro v hv
        simp only [Canonical] at hc
        exact CanonicalList_iff.mp hc.2 v ((hm v).mp hv)
      exact compOK_of (pack_value_in_ok hplat (VR.set vs ws es hl he hm) hc)
        (tot_set hplat ms hl hml
          (fun i h1 h2 h3 => ih i h1 h2 (hcw _ (List.getElem_mem h1)) (hme i h2 h3)) hm hc)
  | record kvs fs hl hk hv ih =>
    intro hc nest len hmeas
    cases hmeas with
    | record _ ms hml hme =>
      have hcf : ∀ kv ∈ kvs, Canonical kv.2 := by
        simp only [Canonical] at hc
        exact CanonicalFields_iff.mp hc.2
      exact compOK_of (pack_value_in_ok hplat (VR.record kvs fs hl hk hv) hc)
        (tot_record hplat ms hl hml hk
          (fun i h1 h2 h3 => ih i h1 h2 (hcf _ (List.getElem_mem h2)) (hme i h1 h3)) hc)

/-- A canonical value related by `VR` to `pv`, whose nesting fits under `MAX_DEPTH` and whose
    bytes fit in `SEG_MAX`, is packed by `pack_value_in` with `Ok`. The field stack is returned
    as it was. `hst` bounds the length of `st` so that its pushes do not overflow `usize`. -/
theorem pack_value_in_complete (hplat : System.Platform.numBits = 64) {v : Value}
    {pv : pack.PValue} (hr : VR v pv) (hc : Canonical v) {nest len : Nat}
    (hm : Meas v pv nest len) (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32)
    (st : alloc.vec.Vec Std.U32) (hs : seg.val < 4)
    (hd : nest = 0 ∨ depth.val + nest ≤ 256) (hsz : buf.length + len ≤ 2^30)
    (hst : st.length + len ≤ Usize.max) :
    pack.pack_value_in buf seg pv depth st ⦃ r =>
      ∃ a buf', r = (.Ok a, buf', st) ∧ Packed seg buf buf' v a ⦄ := by
  apply WP.spec_mono (pack_value_in_compOK hplat hr hc hm.2 buf seg depth st hs hd hsz hst)
  rintro r ⟨a, buf', hr', hp, -⟩
  exact ⟨a, buf', hr', hp⟩

theorem pack_set_in_complete (hplat : System.Platform.numBits = 64) {vs : List Value}
    {es : alloc.vec.Vec pack.PValue} (hr : VR (.set (.mk vs)) (.Set es))
    (hc : Canonical (.set (.mk vs))) {nest len : Nat}
    (hm : Meas (.set (.mk vs)) (.Set es) nest len) (buf : alloc.vec.Vec Std.U8)
    (seg depth : Std.U32) (st : alloc.vec.Vec Std.U32) (hs : seg.val < 4)
    (hd : nest = 0 ∨ depth.val + nest ≤ 256) (hsz : buf.length + len ≤ 2^30)
    (hst : st.length + len ≤ Usize.max) :
    pack.pack_set_in buf seg es depth st ⦃ r =>
      ∃ a buf', r = (.Ok a, buf', st) ∧ Packed seg buf buf' (.set (.mk vs)) a ⦄ := by
  have := pack_value_in_complete hplat hr hc hm buf seg depth st hs hd hsz hst
  rwa [pack.pack_value_in] at this

theorem pack_record_in_complete (hplat : System.Platform.numBits = 64) {v : Value}
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} (hr : VR v (.Record fs))
    (hc : Canonical v) {nest len : Nat} (hm : Meas v (.Record fs) nest len)
    (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32) (st : alloc.vec.Vec Std.U32)
    (hs : seg.val < 4) (hd : nest = 0 ∨ depth.val + nest ≤ 256)
    (hsz : buf.length + len ≤ 2^30) (hst : st.length + len ≤ Usize.max) :
    pack.pack_record_in buf seg fs depth st ⦃ r =>
      ∃ a buf', r = (.Ok a, buf', st) ∧ Packed seg buf buf' v a ⦄ := by
  have := pack_value_in_complete hplat hr hc hm buf seg depth st hs hd hsz hst
  rwa [pack.pack_value_in] at this

/-- `pack_value` (a fresh field stack). -/
theorem pack_value_complete (hplat : System.Platform.numBits = 64) {v : Value}
    {pv : pack.PValue} (hr : VR v pv) (hc : Canonical v) {nest len : Nat}
    (hm : Meas v pv nest len) (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32)
    (hs : seg.val < 4) (hd : nest = 0 ∨ depth.val + nest ≤ 256)
    (hsz : buf.length + len ≤ 2^30) :
    pack.pack_value buf seg pv depth ⦃ r buf' => ∃ a, r = .Ok a ∧ Packed seg buf buf' v a ⦄ := by
  have hU := usize_max_ge hplat
  unfold pack.pack_value
  obtain ⟨y, hy, a, buf', rfl, hp⟩ := of_spec (pack_value_in_complete hplat hr hc hm buf seg depth
    (alloc.vec.Vec.new Std.U32) hs hd hsz (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length]; omega))
  rw [hy]
  simp only [bind_ok]
  change (ok (core.result.Result.Ok a, buf') : Std.Result _) ⦃ r buf' =>
    ∃ a, r = core.result.Result.Ok a ∧ Packed seg buf buf' v a ⦄
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨a, rfl, hp⟩

/-- `pack_record` (a fresh field stack). -/
theorem pack_record_complete (hplat : System.Platform.numBits = 64) {v : Value}
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)} (hr : VR v (.Record fs))
    (hc : Canonical v) {nest len : Nat} (hm : Meas v (.Record fs) nest len)
    (buf : alloc.vec.Vec Std.U8) (seg depth : Std.U32) (hs : seg.val < 4)
    (hd : nest = 0 ∨ depth.val + nest ≤ 256) (hsz : buf.length + len ≤ 2^30) :
    pack.pack_record buf seg fs depth ⦃ r buf' => ∃ a, r = .Ok a ∧ Packed seg buf buf' v a ⦄ := by
  have hU := usize_max_ge hplat
  unfold pack.pack_record
  obtain ⟨y, hy, a, buf', rfl, hp⟩ := of_spec (pack_record_in_complete hplat hr hc hm buf seg depth
    (alloc.vec.Vec.new Std.U32) hs hd hsz (by simp [alloc.vec.Vec.new, alloc.vec.Vec.length]; omega))
  rw [hy]
  simp only [bind_ok]
  change (ok (core.result.Result.Ok a, buf') : Std.Result _) ⦃ r buf' =>
    ∃ a, r = core.result.Result.Ok a ∧ Packed seg buf buf' v a ⦄
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨a, rfl, hp⟩

/-- `pack_str`: `5 + |s|` bytes fit in the segment. -/
theorem pack_str_complete (hplat : System.Platform.numBits = 64) (buf s : alloc.vec.Vec Std.U8)
    (seg : Std.U32) (hs : seg.val < 4) (hsz : buf.length + (5 + s.length) ≤ 2^30) :
    pack.pack_str buf seg s ⦃ r buf' => ∃ a, r = .Ok a ∧
      a.val = seg.val * 2^30 + buf.length ∧
      ∃ ys w, buf'.val = buf.val ++ (mem.TAG_STR :: (ys ++ s.val)) ∧ ys.map toU8 = le32 w ∧
        w.toNat = s.length ⦄ := by
  obtain ⟨⟨r, buf'⟩, hy, a, rfl, -⟩ := of_spec (pack_str_spec hplat buf s seg hs (by omega))
  rw [hy]
  obtain ⟨ha, -, h⟩ := pack_str_ok hplat hs hy
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨a, rfl, ha, h⟩

/-- `pack_uid`: `9 + |ty| + |eid|` bytes fit in the segment. -/
theorem pack_uid_complete (hplat : System.Platform.numBits = 64) (buf ty eid : alloc.vec.Vec Std.U8)
    (seg : Std.U32) (hs : seg.val < 4) (hsz : buf.length + (9 + ty.length + eid.length) ≤ 2^30) :
    pack.pack_uid buf seg ty eid ⦃ r buf' => ∃ a, r = .Ok a ∧
      a.val = seg.val * 2^30 + buf.length ∧
      ∃ ys1 w1 ys2 w2, buf'.val = buf.val ++ (mem.TAG_UID :: (ys1 ++ ty.val ++ ys2 ++ eid.val)) ∧
        ys1.map toU8 = le32 w1 ∧ w1.toNat = ty.length ∧
        ys2.map toU8 = le32 w2 ∧ w2.toNat = eid.length ⦄ := by
  obtain ⟨⟨r, buf'⟩, hy, a, rfl, -⟩ := of_spec (pack_uid_spec' hplat buf ty eid seg hs (by omega))
  rw [hy]
  obtain ⟨ha, -, h⟩ := pack_uid_ok hplat hs hy
  simp only [WP.spec_ok, WP.uncurry'_pair]
  exact ⟨a, rfl, ha, h⟩

end KernelProofs.Pack
