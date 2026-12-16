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

import KernelProofs.ProtoStrictName
import KernelProofs.ProtoValues
import KernelProofs.PackComplete

/-!
# Nesting and packed size of the values the protobuf loader decodes

When `value`, `set_value`, `record_value` and `map_entry` (`kernel/src/proto.rs`) return `Ok`,
the kernel value they return has a nesting (`MeasP`) of at most `128 - depth` and its packed
bytes (`MeasP`) are bounded by ten bytes per input byte:

* `value_size`: nesting `≤ 128 - depth`, bytes `≤ 10 * (e - s)`;
* `set_value_size`, `record_value_size`: nesting `≤ 128 - depth`, bytes `≤ 5 + 10 * (e - s)`;
* `map_entry_size`: the value nests at most `128 - depth` deep, and the key bytes plus the value
  bytes plus 20 are at most `10 * (e - s)`.

The bounds come from the wire format: every field read takes a tag byte and a length byte, a
string or UID literal packs at most three bytes per input byte (`literal_size`), and an encoded
type name has at most two bytes per input byte (`uid_parts_size`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel

namespace KernelProofs.ProtoSize

open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8 KernelProofs.ProtoName
open KernelProofs.ProtoStrict (bs_length escB_length_le)
open KernelProofs.ProtoRec (Fld insert_field_ok)
open KernelProofs.Pack (MeasP)

/-- Every measure of `pv` has nesting at most `k` and at most `l` bytes. -/
def SB (pv : pack.PValue) (k l : Nat) : Prop := ∀ n m, MeasP pv n m → n ≤ k ∧ m ≤ l

theorem sb_mono {pv : pack.PValue} {k k' l l' : Nat} (h : SB pv k l) (hk : k ≤ k') (hl : l ≤ l') :
    SB pv k' l' := fun n m hm => by have := h n m hm; omega

theorem sb_bool (x : Bool) : SB (.Bool x) 0 2 := by
  intro n m hm; cases hm; omega

theorem sb_long (x : Std.I64) : SB (.Long x) 0 9 := by
  intro n m hm; cases hm; omega

theorem sb_str (x : alloc.vec.Vec Std.U8) : SB (.Str x) 0 (5 + x.length) := by
  intro n m hm; cases hm; omega

theorem sb_uid (ty eid : alloc.vec.Vec Std.U8) : SB (.Uid ty eid) 0 (9 + ty.length + eid.length) := by
  intro n m hm; cases hm; omega

theorem sb_ext (t : proto.Ext) : SB (ProtoValues.extPV t) 0 19 := by
  intro n m hm
  cases t <;> simp only [ProtoValues.extPV] at hm <;> cases hm <;> omega

/-! ### Lists of measured values -/

theorem foldr_max_le {l : List (Nat × Nat)} {k : Nat} (h : ∀ x ∈ l, x.1 ≤ k) :
    (l.map Prod.fst).foldr max 0 ≤ k := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.map_cons, List.foldr_cons]
    have h1 := h x (by simp)
    have h2 := ih (fun y hy => h y (by simp [hy]))
    omega

/-- The measures `ms` of the values `es`, each bounded by the second component of the matching
    entry of `ws`, plus `c` per value. -/
theorem meas_list_le {α : Type} (g : α → pack.PValue) (c : α → Nat) (k : Nat) :
    ∀ (es : List α) (ws : List (α × Nat)) (ms : List (Nat × Nat)),
      ws.map Prod.fst = es → ms.length = es.length →
      (∀ i (h1 : i < es.length) (h2 : i < ms.length), MeasP (g es[i]) ms[i].1 ms[i].2) →
      (∀ w ∈ ws, ∀ n m, MeasP (g w.1) n m → n ≤ k ∧ c w.1 + m ≤ w.2) →
      (∀ x ∈ ms, x.1 ≤ k) ∧ (es.map c).sum + (ms.map Prod.snd).sum ≤ (ws.map Prod.snd).sum
  | [], ws, ms, hw, hl, _, _ => by
    have : ws = [] := List.map_eq_nil_iff.mp hw
    subst this
    have : ms = [] := List.eq_nil_of_length_eq_zero hl
    subst this
    simp
  | x :: es, ws, ms, hw, hl, hm, hb => by
    cases ws with
    | nil => simp at hw
    | cons w ws =>
      cases ms with
      | nil => simp at hl
      | cons mx ms =>
        simp only [List.map_cons, List.cons.injEq] at hw
        obtain ⟨hw1, hw2⟩ := hw
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
        have h0 := hm 0 (by simp) (by simp)
        simp only [List.getElem_cons_zero] at h0
        have hb0 := hb w (by simp) mx.1 mx.2 (by rw [hw1]; exact h0)
        obtain ⟨ih1, ih2⟩ := meas_list_le g c k es ws ms hw2 hl
          (fun i h1 h2 => by
            have := hm (i + 1) (by simp; omega) (by simp; omega)
            simpa using this)
          (fun w' hw' => hb w' (by simp [hw']))
        refine ⟨fun y hy => ?_, ?_⟩
        · simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact hb0.1
          · exact ih1 y hy
        · simp only [List.map_cons, List.sum_cons]
          rw [hw1] at hb0
          omega

theorem sb_set {es : alloc.vec.Vec pack.PValue} {ws : List (pack.PValue × Nat)} {k : Nat}
    (hw : ws.map Prod.fst = es.val) (hb : ∀ w ∈ ws, ∀ n m, MeasP w.1 n m → n ≤ k ∧ 4 + m ≤ w.2) :
    SB (.Set es) (k + 1) (5 + (ws.map Prod.snd).sum) := by
  intro n m hm
  cases hm with
  | set _ ms hl he =>
    obtain ⟨h1, h2⟩ := meas_list_le id (fun _ => 4) k es.val ws ms hw hl he hb
    have h3 := foldr_max_le h1
    have e1 : ∀ l : List pack.PValue, (l.map (fun _ => 4)).sum = 4 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [e1] at h2
    have : es.length = es.val.length := rfl
    omega

theorem sb_record {fs : alloc.vec.Vec Fld} {ws : List (Fld × Nat)} {k : Nat}
    (hw : ws.map Prod.fst = fs.val)
    (hb : ∀ w ∈ ws, ∀ n m, MeasP w.1.2 n m → n ≤ k ∧ 13 + w.1.1.length + m ≤ w.2) :
    SB (.Record fs) (k + 1) (5 + (ws.map Prod.snd).sum) := by
  intro n m hm
  cases hm with
  | record _ ms hl he =>
    obtain ⟨h1, h2⟩ := meas_list_le (fun f : Fld => f.2) (fun f => 13 + f.1.length) k fs.val ws ms
      hw hl he hb
    have h3 := foldr_max_le h1
    have e1 : ∀ l : List (alloc.vec.Vec Std.U8 × pack.PValue),
        (l.map (fun f : alloc.vec.Vec Std.U8 × pack.PValue => 13 + f.1.length)).sum =
        8 * l.length + (l.map (fun f : alloc.vec.Vec Std.U8 × pack.PValue => 5 + f.1.length)).sum := by
      intro l; induction l with
      | nil => simp
      | cons x l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
    rw [e1] at h2
    have : fs.length = fs.val.length := rfl
    simp only [alloc.vec.Vec.length] at *
    omega

theorem sum_insertIdx {α : Type} (l : List (α × Nat)) (j : Nat) (x : α × Nat) (hj : j ≤ l.length) :
    ((l.insertIdx j x).map Prod.snd).sum = x.2 + (l.map Prod.snd).sum := by
  have hp := List.perm_insertIdx x l hj
  rw [(hp.map Prod.snd).sum_eq]
  simp

/-! ### Encoded names -/

theorem push_esc_size {out out' : alloc.vec.Vec Std.U8} {b : Slice Std.U8} {o q : Std.Usize}
    (hoq : o.val ≤ q.val) (hq : q.val ≤ b.length) (h : proto.push_esc out b o q = ok out') :
    out'.length ≤ out.length + 2 * (q.val - o.val) := by
  have e := push_esc_loop_ok b q hq out out' o hoq h
  have := congrArg List.length e
  simp only [List.length_map, List.length_append] at this
  have h1 := escB_length_le (bs b o.val q.val)
  rw [bs_length b hq] at h1
  simp only [alloc.vec.Vec.length]
  omega

theorem name_into_loop_size (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (out out' : alloc.vec.Vec Std.U8) (io iq : Std.Usize) (seen : Bool) (p : Std.Usize) (M : Nat),
      p.val ≤ e.val → io.val ≤ iq.val → iq.val ≤ e.val →
      out.length + 2 * (iq.val - io.val) + 2 * (e.val - p.val) ≤ M →
      proto.name_into_loop b e out io iq seen p = ok (.Ok (), out') → out'.length ≤ M := by
  intro out out' io iq seen p M hpe hio hiq hM h
  unfold proto.name_into_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
      change (match ((f, wt, q) : Std.U32 × Std.U8 × Std.Usize) with | (f, wt, q) => _) = _ at h
      by_cases hf1 : f = 1#u32
      · simp only [hf1] at h
        cases seen
        all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h
        all_goals simp at h
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with ⟨o, q2⟩ | err
        · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := string_ok b q e wt he hr1
          simp only [Std.bind_ok, uncurry_apply_pair] at h
          exact name_into_loop_size b e he out out' o q2 true q2 M hq2e hoq2 hq2e (by omega) h
        · err_close h
      · simp only [uncurry_apply_pair, hf1, ↓reduceIte] at h
        by_cases hf2 : f = 2#u32
        · simp only [hf2, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := string_ok b q e wt he hr1
            simp only [Std.bind_ok] at h
            obtain ⟨out1, ho1, h⟩ := bind_eq_ok.mp h
            obtain ⟨out2, ho2, h⟩ := bind_eq_ok.mp h
            obtain ⟨out3, ho3, h⟩ := bind_eq_ok.mp h
            have l1 := push_esc_size hoq2 (by omega) ho1
            have l2 := push_ok ho2
            have l3 := push_ok ho3
            have e3 : out3.length = out1.length + 2 := by
              simp [alloc.vec.Vec.length, l3, l2]
            exact name_into_loop_size b e he out3 out' io iq seen q2 M hq2e hio hiq (by omega) h
          · err_close h
        · simp only [↓reduceIte, hf2] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
            simp only [Std.bind_ok] at h
            exact name_into_loop_size b e he out out' io iq seen q3 M hq3e hio hiq (by omega) h
          · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨out1, ho1, h⟩ := bind_eq_ok.mp h
    have := ok_inj h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl⟩ := this
    have := push_esc_size hio (by omega) ho1
    omega
termination_by _ _ _ _ _ p => e.val - p.val
decreasing_by all_goals scalar_tac

theorem uid_parts_loop_size (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (out out' : alloc.vec.Vec Std.U8) (eo eq : Std.Usize) (ty eid : Bool) (p : Std.Usize)
      (eo' eq' : Std.Usize) (M : Nat),
      p.val ≤ e.val → s.val ≤ p.val → s.val ≤ eo.val → eo.val ≤ eq.val → eq.val ≤ e.val →
      out.length + 2 * (e.val - p.val) ≤ M →
      proto.uid_parts_loop b s e out eo eq ty eid p = ok (.Ok (eo', eq'), out') →
      out'.length ≤ M ∧ s.val ≤ eo'.val ∧ eo'.val ≤ eq'.val ∧ eq'.val ≤ e.val := by
  intro out out' eo eq ty eid p eo' eq' M hpe hsp hse heo heq hM h
  unfold proto.uid_parts_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
      by_cases hf1 : f = 1#u32
      · simp only [uncurry_apply_pair, hf1, ↓reduceIte] at h
        cases ty
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            obtain ⟨⟨r2, out1⟩, hn, h⟩ := bind_eq_ok.mp h
            rcases r2 with ⟨⟩ | err
            · have l1 := name_into_loop_size b q2 (by omega) out out1 o o false o
                (out.length + 2 * (q2.val - o.val)) hoq2 le_rfl hoq2 (by omega) hn
              simp only [uncurry_apply_pair, Std.bind_ok] at h
              exact uid_parts_loop_size b s e he out1 out' eo eq true eid q2 eo' eq' M hq2e
                (by omega) hse heo heq (by omega) h
            · err_close h
          · err_close h
        · simp at h
      · simp only [uncurry_apply_pair, hf1, ↓reduceIte] at h
        by_cases hf2 : f = 2#u32
        · simp only [hf2, ↓reduceIte] at h
          cases eid
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨o, q2⟩ | err
            · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := string_ok b q e wt he hr1
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              exact uid_parts_loop_size b s e he out out' o q2 ty true q2 eo' eq' M hq2e
                (by omega) (by omega) hoq2 hq2e (by omega) h
            · err_close h
          · simp at h
        · simp only [hf2, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
            simp only [Std.bind_ok] at h
            exact uid_parts_loop_size b s e he out out' eo eq ty eid q3 eo' eq' M hq3e
              (by omega) hse heo heq (by omega) h
          · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases ty
    · simp at h
    · simp only [↓reduceIte] at h
      have := ok_inj h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := this
      exact ⟨by omega, hse, heo, heq⟩
termination_by _ _ _ _ _ _ p => e.val - p.val
decreasing_by all_goals scalar_tac

/-- `uid_parts` appends at most two bytes per input byte, and the id lies in the message. -/
theorem uid_parts_size (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) {out out' : alloc.vec.Vec Std.U8} {eo eq : Std.Usize}
    (h : proto.uid_parts b s e out = ok (.Ok (eo, eq), out')) :
    out'.length ≤ out.length + 2 * (e.val - s.val) ∧ s.val ≤ eo.val ∧ eo.val ≤ eq.val ∧
      eq.val ≤ e.val :=
  uid_parts_loop_size b s e he out out' s s false false s eo eq _ hse le_rfl le_rfl le_rfl hse
    le_rfl h

/-! ### Literals -/

theorem literal_loop_size (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (v : pack.PValue) (seen : Bool) (p : Std.Usize) (pv : pack.PValue),
      p.val ≤ e.val → s.val ≤ p.val → SB v 0 (9 + 3 * (e.val - s.val)) →
      proto.literal_loop b s e v seen p = ok (.Ok pv) → SB pv 0 (9 + 3 * (e.val - s.val)) := by
  intro v seen p pv hpe hsp hv h
  unfold proto.literal_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      have hskip : ∀ q3 : Std.Usize, proto.skip b q e wt = ok (.Ok q3) →
          proto.literal_loop b s e v seen q3 = ok (.Ok pv) → SB pv 0 (9 + 3 * (e.val - s.val)) := by
        intro q3 hr1 h
        obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
        exact literal_loop_size b s e he v seen q3 pv hq3e (by omega) hv h
      have hvar : ∀ (n : Std.U64) (q2 : Std.Usize), proto.varint b q e = ok (.Ok (n, q2)) →
          ∀ v', SB v' 0 9 → proto.literal_loop b s e v' true q2 = ok (.Ok pv) →
          SB pv 0 (9 + 3 * (e.val - s.val)) := by
        intro n q2 hr1 v' hv' h
        obtain ⟨hq2, hq2e, -⟩ := ok_of_spec (varint_spec b q e he) hr1 n q2 rfl
        exact literal_loop_size b s e he v' true q2 pv hq2e (by omega) (sb_mono hv' le_rfl (by omega)) h
      split at h
      · split at h
        · cases seen
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · -- 1: a bool
              split at h
              · simp at h
              obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
              rcases r1 with ⟨n, q2⟩ | err
              · simp only [Std.bind_ok, uncurry_apply_pair, lift] at h
                split at h
                · exact hvar n q2 hr1 _ (sb_mono (sb_bool true) le_rfl (by omega)) h
                · split at h
                  · exact hvar n q2 hr1 _ (sb_mono (sb_bool false) le_rfl (by omega)) h
                  · simp at h
              · err_close h
            · split at h
              · -- 2: an int64
                split at h
                · simp at h
                obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
                rcases r1 with ⟨n, q2⟩ | err
                · simp only [Std.bind_ok, uncurry_apply_pair, lift] at h
                  exact hvar n q2 hr1 _ (sb_long _) h
                · err_close h
              · split at h
                · -- 3: a string
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
                  rcases r1 with ⟨o, q2⟩ | err
                  · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := string_ok b q e wt he hr1
                    simp only [Std.bind_ok, uncurry_apply_pair] at h
                    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
                    obtain ⟨st1, hst, h⟩ := bind_eq_ok.mp h
                    have est := push_range_ok hoq2 (by omega) hst
                    rw [ProtoValue.with_capacity_val, List.map_nil, List.nil_append] at est
                    have hl : st1.length = q2.val - o.val := by
                      have := congrArg List.length est
                      rw [List.length_map, bs_length b (by omega)] at this
                      exact this
                    exact literal_loop_size b s e he _ true q2 pv hq2e (by omega)
                      (sb_mono (sb_str st1) le_rfl (by omega)) h
                  · err_close h
                · -- 4: a UID
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
                  rcases r1 with ⟨o, q2⟩ | err
                  · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
                    simp only [Std.bind_ok, uncurry_apply_pair] at h
                    obtain ⟨⟨r2, ty⟩, hu, h⟩ := bind_eq_ok.mp h
                    rcases r2 with ⟨eo, eq⟩ | err
                    · obtain ⟨l1, h1, h2, h3⟩ := uid_parts_size b o q2 hoq2 (by omega) hu
                      simp only [Std.bind_ok, uncurry_apply_pair] at h
                      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
                      obtain ⟨eid1, hei, h⟩ := bind_eq_ok.mp h
                      have est := push_range_ok h2 (by omega) hei
                      rw [ProtoValue.with_capacity_val, List.map_nil, List.nil_append] at est
                      have hl : eid1.length = eq.val - eo.val := by
                        have := congrArg List.length est
                        rw [List.length_map, bs_length b (by omega)] at this
                        exact this
                      have hl0 : (alloc.vec.Vec.new Std.U8).length = 0 := rfl
                      exact literal_loop_size b s e he _ true q2 pv hq2e (by omega)
                        (sb_mono (sb_uid ty eid1) le_rfl (by omega)) h
                    · err_close h
                  · err_close h
          · simp at h
        · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · simp only [Std.bind_ok] at h
            exact hskip q3 hr1 h
          · err_close h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · simp only [Std.bind_ok] at h
          exact hskip q3 hr1 h
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte] at h
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      exact hv
termination_by _ _ p => e.val - p.val
decreasing_by all_goals scalar_tac

/-- A literal packs at most `9 + 3 * (e - s)` bytes and does not nest. -/
theorem literal_size (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) {pv : pack.PValue} (h : proto.literal b s e = ok (.Ok pv)) :
    SB pv 0 (9 + 3 * (e.val - s.val)) :=
  literal_loop_size b s e he _ false s pv hse le_rfl (sb_mono (sb_bool false) le_rfl (by omega)) h

theorem map_insertIdx' {α β : Type} (f : α → β) :
    ∀ (l : List α) (j : Nat) (x : α), (l.insertIdx j x).map f = (l.map f).insertIdx j (f x)
  | [], 0, _ => by simp
  | [], _ + 1, _ => by simp
  | _ :: _, 0, _ => by simp
  | a :: l, j + 1, x => by
    simp only [List.insertIdx_succ_cons, List.map_cons, map_insertIdx' f l j x]

/-- Every measure of the value of the field `kv` nests at most `k` deep, and its bytes plus the
    key bytes plus 20 are at most `l`. -/
def MB (kv : Fld) (k l : Nat) : Prop := ∀ n m, MeasP kv.2 n m → n ≤ k ∧ kv.1.length + m + 20 ≤ l

/-! ### Values -/

set_option maxHeartbeats 1600000 in
mutual

theorem value_loop_size (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (depth : Std.U32) (hd : depth.val < 128) :
    ∀ (v : pack.PValue) (seen : Bool) (p : Std.Usize) (pv : pack.PValue),
      p.val ≤ e.val → s.val ≤ p.val →
      (seen = true → SB v (128 - depth.val) (10 * (e.val - s.val))) →
      proto.value_loop b s e depth v seen p = ok (.Ok pv) →
      SB pv (128 - depth.val) (10 * (e.val - s.val)) := by
  intro v seen p pv hpe hsp ht h
  unfold proto.value_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair,
        ProtoExpr.is_kind_eq] at h
      split at h
      · cases seen
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
          split at h
          · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨o, q2⟩ | err
            · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              have rest : ∀ pv', SB pv' (128 - depth.val) (10 * (q2.val - o.val) + 20) →
                  proto.value_loop b s e depth pv' true q2 = ok (.Ok pv) →
                  SB pv (128 - depth.val) (10 * (e.val - s.val)) := by
                intro pv' hv' h
                exact value_loop_size b s e he depth hd pv' true q2 pv hq2e (by omega)
                  (fun _ => sb_mono hv' le_rfl (by omega)) h
              split at h
              · -- a literal
                obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                rcases r2 with pv' | err
                · have := literal_size b o q2 hoq2 (by omega) hr2
                  simp only [Std.bind_ok] at h
                  exact rest pv' (sb_mono this (by omega) (by omega)) h
                · err_close h
              · split at h
                · -- an extension call
                  obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                  rcases r2 with t | err
                  · simp only [Std.bind_ok] at h
                    have hx := sb_mono (sb_ext t) (Nat.zero_le (128 - depth.val))
                      (show 19 ≤ 10 * (q2.val - o.val) + 20 by omega)
                    cases t <;> exact rest _ hx h
                  · err_close h
                · split at h
                  · -- a set
                    obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                    rcases r2 with pv' | err
                    · have := set_value_size b o q2 hoq2 (by omega) depth hd pv' hr2
                      simp only [Std.bind_ok] at h
                      exact rest pv' (sb_mono this le_rfl (by omega)) h
                    · err_close h
                  · -- a record
                    obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
                    rcases r2 with pv' | err
                    · have := record_value_size b o q2 hoq2 (by omega) depth hd pv' hr2
                      simp only [Std.bind_ok] at h
                      exact rest pv' (sb_mono this le_rfl (by omega)) h
                    · err_close h
            · err_close h
          · simp at h
        · simp at h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          exact value_loop_size b s e he depth hd v seen q3 pv hq3e (by omega) ht h
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte] at h
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      exact ht rfl
termination_by _ _ p => (129 - depth.val, 3, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A value that `value` decodes from `b[s..e]` at depth `depth` nests at most `128 - depth`
    deep and packs at most ten bytes per input byte. -/
theorem value_size (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (depth : Std.U32) (pv : pack.PValue)
    (h : proto.value b s e depth = ok (.Ok pv)) :
    depth.val < 128 ∧ SB pv (128 - depth.val) (10 * (e.val - s.val)) := by
  unfold proto.value at h
  split at h
  · simp at h
  · rename_i hd'
    have hd'' : depth.val < 128 := by have := ProtoExpr.max_nest_val; scalar_tac
    exact ⟨hd'', value_loop_size b s e he depth hd'' _ false s pv hse le_rfl
      (fun h => by cases h) h⟩
termination_by (129 - depth.val, 4, 0)
decreasing_by
  simp_wf

theorem set_value_loop_size (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length)
    (depth : Std.U32) (hd : depth.val < 128) :
    ∀ (vs : alloc.vec.Vec pack.PValue) (p : Std.Usize) (pv : pack.PValue)
      (ws : List (pack.PValue × Nat)) (M : Nat),
      p.val ≤ e.val → ws.map Prod.fst = vs.val →
      (∀ w ∈ ws, ∀ n m, MeasP w.1 n m → n ≤ 127 - depth.val ∧ 4 + m ≤ w.2) →
      (ws.map Prod.snd).sum + 10 * (e.val - p.val) ≤ M →
      proto.set_value_loop b e depth vs p = ok (.Ok pv) → SB pv (128 - depth.val) (5 + M) := by
  intro vs p pv ws M hpe hw hb hM h
  unfold proto.set_value_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      split at h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with ⟨x, y⟩ | err
        · obtain ⟨-, hqx, hxy, hye, -⟩ := ok_of_spec (sub_spec b q e wt he) hr1 x y rfl
          simp only [Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
          have hi' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi
          have hi'' : i.val = depth.val + 1 := by scalar_tac
          obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
          rcases r2 with pv' | err
          · obtain ⟨-, hv'⟩ := value_size b x y hxy (by omega) i pv' hr2
            simp only [Std.bind_ok] at h
            obtain ⟨vs1, hvs1, h⟩ := bind_eq_ok.mp h
            have hvs1' := push_ok hvs1
            refine set_value_loop_size b e he depth hd vs1 y pv (ws ++ [(pv', 4 + 10 * (y.val - x.val))])
              M hye (by rw [hvs1', List.map_append, hw]; rfl) ?_ ?_ h
            · intro w hw' n m hm
              simp only [List.mem_append, List.mem_singleton] at hw'
              rcases hw' with hw' | rfl
              · exact hb w hw' n m hm
              · have := hv' n m hm
                rw [hi''] at this
                dsimp only
                omega
            · simp only [List.map_append, List.map_cons, List.map_nil, List.sum_append,
                List.sum_cons, List.sum_nil]
              omega
          · err_close h
        · err_close h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          exact set_value_loop_size b e he depth hd vs q3 pv ws M hq3e hw hb (by omega) h
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have := ok_inj h
    simp only [core.result.Result.Ok.injEq] at this
    subst this
    have := sb_set hw hb
    exact sb_mono this (by omega) (by omega)
termination_by _ p => (129 - depth.val, 1, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A set that `set_value` decodes from `b[s..e]` at depth `depth`. -/
theorem set_value_size (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (depth : Std.U32) (hd : depth.val < 128) (pv : pack.PValue)
    (h : proto.set_value b s e depth = ok (.Ok pv)) :
    SB pv (128 - depth.val) (5 + 10 * (e.val - s.val)) := by
  unfold proto.set_value at h
  exact set_value_loop_size b e he depth hd _ s pv [] _ hse (by simp [alloc.vec.Vec.new])
    (fun w hw => by cases hw) (by simp) h
termination_by (129 - depth.val, 2, 0)
decreasing_by
  simp_wf

theorem record_value_loop_size (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length)
    (depth : Std.U32) (hd : depth.val < 128) :
    ∀ (fs : alloc.vec.Vec Fld) (p : Std.Usize) (pv : pack.PValue) (ws : List (Fld × Nat)) (M : Nat),
      p.val ≤ e.val → ws.map Prod.fst = fs.val →
      (∀ w ∈ ws, ∀ n m, MeasP w.1.2 n m → n ≤ 127 - depth.val ∧ 13 + w.1.1.length + m ≤ w.2) →
      (ws.map Prod.snd).sum + 10 * (e.val - p.val) ≤ M →
      proto.record_value_loop b e depth fs p = ok (.Ok pv) → SB pv (128 - depth.val) (5 + M) := by
  intro fs p pv ws M hpe hw hb hM h
  unfold proto.record_value_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      split at h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with ⟨x, y⟩ | err
        · obtain ⟨-, hqx, hxy, hye, -⟩ := ok_of_spec (sub_spec b q e wt he) hr1 x y rfl
          simp only [Std.bind_ok, uncurry_apply_pair] at h
          obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
          have hi' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi
          have hi'' : i.val = depth.val + 1 := by scalar_tac
          obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
          rcases r2 with kv | err
          · have hkv := map_entry_size b x y hxy (by omega) i (by omega) kv hr2
            simp only [Std.bind_ok] at h
            obtain ⟨⟨ok1, fs1⟩, hins, h⟩ := bind_eq_ok.mp h
            simp only [uncurry_apply_pair] at h
            split at h
            · rename_i hok
              subst hok
              obtain ⟨j, hj, hfs1, -, -⟩ := insert_field_ok hins
              have hwl : ws.length = fs.val.length := by rw [← hw, List.length_map]
              have hp := List.perm_insertIdx (kv, 10 * (y.val - x.val)) ws (i := j) (by omega)
              refine record_value_loop_size b e he depth hd fs1 y pv
                (ws.insertIdx j (kv, 10 * (y.val - x.val))) M hye
                (by rw [map_insertIdx', hw, hfs1]) ?_ ?_ h
              · intro w hw' n m hm
                rcases List.mem_cons.mp (hp.mem_iff.mp hw') with rfl | hw'
                · have := hkv n m hm
                  rw [hi''] at this
                  dsimp only
                  omega
                · exact hb w hw' n m hm
              · rw [sum_insertIdx ws j _ (by omega)]
                dsimp only
                omega
            · simp at h
          · err_close h
        · err_close h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · obtain ⟨hq3, hq3e, -⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
          simp only [Std.bind_ok] at h
          exact record_value_loop_size b e he depth hd fs q3 pv ws M hq3e hw hb (by omega) h
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    have := ok_inj h
    simp only [core.result.Result.Ok.injEq] at this
    subst this
    have := sb_record hw hb
    exact sb_mono this (by omega) (by omega)
termination_by _ p => (129 - depth.val, 1, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A record that `record_value` decodes from `b[s..e]` at depth `depth`. -/
theorem record_value_size (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (depth : Std.U32) (hd : depth.val < 128) (pv : pack.PValue)
    (h : proto.record_value b s e depth = ok (.Ok pv)) :
    SB pv (128 - depth.val) (5 + 10 * (e.val - s.val)) := by
  unfold proto.record_value at h
  exact record_value_loop_size b e he depth hd _ s pv [] _ hse (by simp [alloc.vec.Vec.new])
    (fun w hw => by cases hw) (by simp) h
termination_by (129 - depth.val, 2, 0)
decreasing_by
  simp_wf

theorem map_entry_loop_size (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (depth : Std.U32) (hd : depth.val ≤ 128) :
    ∀ (s1 s2 : Std.Usize) (kseen : Bool) (v : pack.PValue) (vseen : Bool) (p : Std.Usize)
      (kv : Fld) (Lv : Nat),
      p.val ≤ e.val → s.val ≤ p.val → s1.val ≤ s2.val → s2.val ≤ e.val →
      (kseen = false → s1 = s2) →
      (vseen = true → SB v (128 - depth.val) Lv ∧
        (s2.val - s1.val) + Lv + 20 + 10 * (e.val - p.val) ≤ 10 * (e.val - s.val)) →
      (vseen = false → (s2.val - s1.val) + 10 * (e.val - p.val) ≤ 10 * (e.val - s.val)) →
      proto.map_entry_loop b s e depth s1 s2 kseen v vseen p = ok (.Ok kv) →
      MB kv (128 - depth.val) (10 * (e.val - s.val)) := by
  intro s1 s2 kseen v vseen p kv Lv hpe hsp h12 h2e hk hvt hvf h
  unfold proto.map_entry_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, -, -⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      split at h
      · -- the key
        cases kseen
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          have h12' : s1.val = s2.val := by rw [hk rfl]
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨i, p1⟩ | err
          · obtain ⟨-, hqi, hip1, hp1e, -⟩ := string_ok b q e wt he hr1
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            refine map_entry_loop_size b s e he depth hd i p1 true v vseen p1 kv Lv hp1e (by omega)
              hip1 hp1e (fun h => by cases h) (fun h1 => ?_) (fun h1 => ?_) h
            · obtain ⟨x1, x2⟩ := hvt h1
              exact ⟨x1, by omega⟩
            · have := hvf h1
              omega
          · err_close h
        · simp at h
      · split at h
        · -- the value
          cases vseen
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨o, q2⟩ | err
            · obtain ⟨-, hqo, hoq2, hq2e, -⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              obtain ⟨r2, hr2, h⟩ := bind_eq_ok.mp h
              rcases r2 with pv' | err
              · obtain ⟨hd', hv'⟩ := value_size b o q2 hoq2 (by omega) depth pv' hr2
                simp only [Std.bind_ok] at h
                have := hvf rfl
                exact map_entry_loop_size b s e he depth hd s1 s2 kseen pv' true q2 kv
                  (10 * (q2.val - o.val)) hq2e (by omega) h12 h2e hk
                  (fun _ => ⟨hv', by omega⟩) (fun h => by cases h) h
              · err_close h
            · err_close h
          · simp at h
        · simp at h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases vseen
    · simp at h
    · simp only [↓reduceIte] at h
      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
      obtain ⟨key1, hk1, h⟩ := bind_eq_ok.mp h
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq] at this
      subst this
      have ek := push_range_ok h12 (by omega) hk1
      rw [ProtoValue.with_capacity_val, List.map_nil, List.nil_append] at ek
      have hl : key1.length = s2.val - s1.val := by
        have := congrArg List.length ek
        rw [List.length_map, bs_length b (by omega)] at this
        exact this
      obtain ⟨hv, hb⟩ := hvt rfl
      intro n m hm
      have := hv n m hm
      dsimp only at hm ⊢
      omega
termination_by _ _ _ _ _ p => (129 - depth.val, 5, e.val - p.val)
decreasing_by
  all_goals simp_wf
  all_goals omega

/-- A map entry that `map_entry` decodes from `b[s..e]` at depth `depth`: its value nests at
    most `128 - depth` deep, and its key bytes plus its value bytes plus 20 are at most
    `10 * (e - s)`. -/
theorem map_entry_size (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (depth : Std.U32) (hd : depth.val ≤ 128) (kv : Fld)
    (h : proto.map_entry b s e depth = ok (.Ok kv)) :
    MB kv (128 - depth.val) (10 * (e.val - s.val)) := by
  unfold proto.map_entry at h
  exact map_entry_loop_size b s e he depth hd s s false _ false s kv 0 hse le_rfl le_rfl hse
    (fun _ => rfl) (fun h => by cases h) (fun _ => by omega) h
termination_by (129 - depth.val, 6, 0)
decreasing_by
  simp_wf

end

end KernelProofs.ProtoSize
