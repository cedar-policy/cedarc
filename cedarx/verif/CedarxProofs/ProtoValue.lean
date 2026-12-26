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

import CedarxProofs.ProtoName
import CedarxProofs.Pack

/-!
# Values in the protobuf loader

`literal`, `expr_kind`, the extension calls and `value` (`kernel/src/proto.rs`) against
`CedarProto`'s `Prim` and `Expr` messages and `Cedar.Spec.Value.exprToValue` (restated in
`Cedarx.Proto`): the kernel value the loader returns stands for the erased Cedar value
(`Pack.VR`).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Proto.Thm
open Cedar.Spec (Prim)

namespace CedarxProofs.ProtoValue

open CedarxProofs.ProtoWire CedarxProofs.Utf8 CedarxProofs.ProtoUtf8 CedarxProofs.ProtoName CedarxProofs.Pack
open private parseMessageHelper from Protobuf.Message

/-- The literal the Rust `i64` of a varint stands for. -/
theorem int_of_varint (n : Std.U64) (h) :
    Int64.ofIntChecked ((toU64 n).toBitVec.toInt) h = toI64 (UScalar.hcast .I64 n) := by
  apply Int64.toBitVec_inj.mp
  simp only [Int64.ofIntChecked, toI64, Int64.toBitVec_ofInt, Int64.toBitVec_ofBitVec, UScalar.hcast]
  rw [BitVec.ofInt_toInt]
  rfl

theorem merge_int_eq (p : Prim) (n : Std.U64) :
    Prim.merge_int p ((toU64 n).toBitVec.toInt : Int) = .int (toI64 (UScalar.hcast .I64 n)) := by
  have h1 := BitVec.le_toInt (toU64 n).toBitVec
  have h2 := BitVec.toInt_lt (x := (toU64 n).toBitVec)
  unfold Prim.merge_int
  have c1 : ¬ ((toU64 n).toBitVec.toInt : Int) < _root_.Int64.MIN := by
    simp [_root_.Int64.MIN] at *; omega
  have c2 : ¬ ((toU64 n).toBitVec.toInt : Int) > _root_.Int64.MAX := by
    simp [_root_.Int64.MAX] at *; omega
  simp only [c1, c2, ↓reduceDIte]
  rw [int_of_varint]

theorem toU32_cast_one {n : Std.U64} {w : Std.U32} (hw : w = UScalar.cast .U32 n) (h1 : w = 1#u32) :
    (toU64 n).toUInt32 = 1 := by
  rw [toU32_cast, ← hw, h1]; rfl

theorem toU32_cast_zero {n : Std.U64} {w : Std.U32} (hw : w = UScalar.cast .U32 n) (h1 : w = 0#u32) :
    (toU64 n).toUInt32 = 0 := by
  rw [toU32_cast, ← hw, h1]; rfl

theorem wireOf_zero {wt : Std.U8} (h : wt.val = 0) : wireOf (UInt32.ofNat wt.val) = .VARINT := by
  rw [h]; rfl

theorem with_capacity_val (n : Std.Usize) : (alloc.vec.Vec.with_capacity Std.U8 n).val = [] := rfl

open _root_.Proto in
/-- The loop of `literal`: the fields of the `Literal` message from `p`. -/
theorem literal_loop_ok (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (v : pack.PValue) (seen : Bool) (p : Std.Usize) (acc : Prim) (pv : pack.PValue),
      p.val ≤ e.val → (seen = false → acc = default) → (seen = true → VR (.prim acc) v) →
      proto.literal_loop b s e v seen p = ok (.Ok pv) →
      ∃ fin : Prim, Runs (parseMessageHelper (e.val - p.val) acc) (sBytes b) p.val e.val fin ∧
        VR (.prim fin) pv := by
  intro v seen p acc pv hpe hf ht h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.literal_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      -- the skipped fields
      have hskip : ∀ q3 : Std.Usize, (f.val < 1 ∨ 4 < f.val) →
          proto.skip b q e wt = ok (.Ok q3) →
          proto.literal_loop b s e v seen q3 = ok (.Ok pv) →
          ∃ fin : Prim, Runs (parseMessageHelper (e.val - p.val) acc) (sBytes b) p.val e.val fin ∧
            VR (.prim fin) pv := by
        intro q3 hfr hr1 h
        obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
        obtain ⟨fin, hfin, hv⟩ := literal_loop_ok b s e he v seen q3 acc pv (by omega) hf ht h
        have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
            BParsec (MergeFn Prim)) (sBytes b) q.val q3.val ignore := by
          simp only [parseField, Prim.parseField]
          split
          · omega
          · omega
          · omega
          · omega
          · exact hsk.bind Runs.pure
        exact ⟨fin, runs_helper_step (by omega) htg hpf runs_ignore (by omega) hq3e hfin, hv⟩
      split at h
      · split at h
        · rename_i hge hle
          cases seen
          · have hacc := hf rfl
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            -- a varint field: 1 (bool) or 2 (int64)
            have hvar : ∀ (x : Prim → Prim) (pv' : pack.PValue) (n : Std.U64) (q2 : Std.Usize),
                (f.val = 1 ∨ f.val = 2) → wt.val = 0 → q.val < q2.val → q2.val ≤ e.val →
                Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                  BParsec (MergeFn Prim)) (sBytes b) q.val q2.val (fun r => x <$> pure r) →
                VR (.prim (x acc)) pv' →
                proto.literal_loop b s e pv' true q2 = ok (.Ok pv) →
                ∃ fin : Prim, Runs (parseMessageHelper (e.val - p.val) acc) (sBytes b) p.val e.val fin ∧
                  VR (.prim fin) pv := by
              intro x pv' n q2 _ _ hq2 hq2e hpf hvr h
              obtain ⟨fin, hfin, hv⟩ := literal_loop_ok b s e he pv' true q2 (x acc) pv (by omega)
                (fun h => by cases h) (fun _ => hvr) h
              exact ⟨fin, runs_helper_step (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, hv⟩
            split at h
            · -- 1: a bool
              rename_i hf1
              have hfv : f.val = 1 := by rw [hf1]; rfl
              split at h
              · simp at h
              rename_i hw0
              have hwv : wt.val = 0 := by have := eq_val hw0; simpa [proto.VARINT] using this
              obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
              rcases r1 with ⟨n, q2⟩ | err
              · obtain ⟨hq2, hq2e, h3⟩ := ok_of_spec (varint_spec b q e he) hr1 n q2 rfl
                simp only [Std.bind_ok, uncurry_apply_pair,
                  lift] at h
                split at h
                · rename_i hw1
                  refine hvar (fun r => Prim.merge_bool r true) _ n q2 (Or.inl hfv) hwv hq2 hq2e ?_ ?_ h
                  · simp only [parseField, Prim.parseField, hfv]
                    exact (runs_guarded (wireOf_zero hwv) (runs_bool_true h3 (toU32_cast_one rfl hw1))).bind
                      runs_pureMergeFn
                  · rw [hacc]; exact VR.bool true
                · split at h
                  · rename_i _ hw0'
                    refine hvar (fun r => Prim.merge_bool r false) _ n q2 (Or.inl hfv) hwv hq2 hq2e ?_ ?_ h
                    · simp only [parseField, Prim.parseField, hfv]
                      exact (runs_guarded (wireOf_zero hwv) (runs_bool_false h3 (toU32_cast_zero rfl hw0'))).bind
                        runs_pureMergeFn
                    · rw [hacc]; exact VR.bool false
                  · simp at h
              · err_close h
            · rename_i hf1
              split at h
              · -- 2: an int64
                rename_i hf2
                have hfv : f.val = 2 := by rw [hf2]; rfl
                split at h
                · simp at h
                rename_i hw0
                have hwv : wt.val = 0 := by have := eq_val hw0; simpa [proto.VARINT] using this
                obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
                rcases r1 with ⟨n, q2⟩ | err
                · obtain ⟨hq2, hq2e, h3⟩ := ok_of_spec (varint_spec b q e he) hr1 n q2 rfl
                  simp only [Std.bind_ok, uncurry_apply_pair,
                    lift] at h
                  refine hvar (fun r => Prim.merge_int r ((toU64 n).toBitVec.toInt : Int)) _ n q2
                    (Or.inr hfv) hwv hq2 hq2e ?_ ?_ h
                  · simp only [parseField, Prim.parseField, hfv]
                    exact (runs_guarded (wireOf_zero hwv) (runs_int64 h3)).bind runs_pureMergeFn
                  · simp only [merge_int_eq]; exact VR.long _
                · err_close h
              · rename_i hf2
                split at h
                · -- 3: a string
                  rename_i hf3
                  have hfv : f.val = 3 := by rw [hf3]; rfl
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
                  rcases r1 with ⟨o, q2⟩ | err
                  · obtain ⟨hw2, hqo, hoq2, hq2e, x, hx, hxb⟩ := string_ok b q e wt he hr1
                    simp only [Std.bind_ok,
                      uncurry_apply_pair] at h
                    obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
                    obtain ⟨st1, hst, h⟩ := bind_eq_ok.mp h
                    have est := push_range_ok hoq2 (by omega) hst
                    rw [with_capacity_val, List.map_nil, List.nil_append] at est
                    obtain ⟨fin, hfin, hv⟩ := literal_loop_ok b s e he _ true q2
                      (Prim.merge_string acc x) pv (by omega) (fun h => by cases h)
                      (fun _ => by rw [hacc]; exact VR.str x st1 (by rw [est, utf8_of_toUTF8 hxb])) h
                    have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                        BParsec (MergeFn Prim)) (sBytes b) q.val q2.val
                        (fun r => (fun r => Prim.merge_string r x) <$> pure r) := by
                      simp only [parseField, Prim.parseField, hfv]
                      exact (runs_guarded (wireOf_two hw2) hx).bind runs_pureMergeFn
                    exact ⟨fin, runs_helper_step (by omega) htg hpf runs_apply_map_pure (by omega) hq2e
                      hfin, hv⟩
                  · err_close h
                · -- 4: a UID
                  rename_i hf3
                  have hfv : f.val = 4 := by
                    have h1 : f.val ≠ 1 := fun e => hf1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
                    have h2 : f.val ≠ 2 := fun e => hf2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
                    have h3 : f.val ≠ 3 := fun e => hf3 (UScalar.eq_of_val_eq (by rw [e]; rfl))
                    scalar_tac
                  obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
                  rcases r1 with ⟨o, q2⟩ | err
                  · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
                    simp only [Std.bind_ok,
                      uncurry_apply_pair] at h
                    obtain ⟨⟨r2, ty⟩, hr2, h⟩ := bind_eq_ok.mp h
                    rcases r2 with ⟨eo, eq⟩ | err
                    · obtain ⟨u, hu, hty, hid, heo, heq⟩ := uid_parts_ok b o q2 hoq2 (by omega) _ ty eo eq hr2
                      simp only [uncurry_apply_pair, 
                        Std.bind_ok] at h
                      obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
                      obtain ⟨eid1, he1, h⟩ := bind_eq_ok.mp h
                      have ee := push_range_ok heo (by omega) he1
                      rw [with_capacity_val, List.map_nil, List.nil_append] at ee
                      obtain ⟨fin, hfin, hv⟩ := literal_loop_ok b s e he _ true q2
                        (Prim.merge_euid acc u) pv (by omega) (fun h => by cases h)
                        (fun _ => by
                          rw [hacc]
                          exact VR.uid u ty eid1 (by simpa using hty) (by rw [ee, hid])) h
                      have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                          BParsec (MergeFn Prim)) (sBytes b) q.val q2.val
                          (fun r => (fun r => Prim.merge_euid r u) <$> pure r) := by
                        simp only [parseField, Prim.parseField, hfv]
                        exact (runs_guarded (wireOf_two hw2) (runs_message hl hu)).bind runs_pureMergeFn
                      exact ⟨fin, runs_helper_step (by omega) htg hpf runs_apply_map_pure (by omega) hq2e
                        hfin, hv⟩
                    · err_close h
                  · err_close h
          · simp at h
        · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · simp only [Std.bind_ok] at h
            exact hskip q3 (by right; scalar_tac) hr1 h
          · err_close h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · simp only [Std.bind_ok] at h
          exact hskip q3 (by left; scalar_tac) hr1 h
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
      rw [hpe2, Nat.sub_self]; exact runs_helper_done
termination_by _ _ p => e.val - p.val
decreasing_by all_goals scalar_tac

theorem int64_ofIntChecked_toInt (i : Int64) (h) : Int64.ofIntChecked i.toInt h = i := by
  simp [Int64.ofIntChecked]

/-- Merging into the default literal gives the literal. -/
theorem prim_merge_default (p : Prim) : Prim.merge default p = p := by
  cases p with
  | bool b => rfl
  | int i =>
    show Prim.merge_int default (i.toInt : Int) = _
    unfold Prim.merge_int
    have h1 := Int64.le_toInt i; have h2 := Int64.toInt_lt i
    have c1 : ¬ (i.toInt : Int) < _root_.Int64.MIN := by
      simp [_root_.Int64.MIN] at *; omega
    have c2 : ¬ (i.toInt : Int) > _root_.Int64.MAX := by
      simp [_root_.Int64.MAX] at *; omega
    simp only [c1, c2, ↓reduceDIte, int64_ofIntChecked_toInt]
  | string s => rfl
  | entityUID u => rfl

open _root_.Proto in
/-- The loop of `lit_str`: a `Literal` message whose one value is a string. -/
theorem lit_str_loop_ok (b : Slice Std.U8) (o e : Std.Usize) (he : e.val ≤ b.length) :
    ∀ (o1 o2 : Std.Usize) (seen : Bool) (p : Std.Usize) (acc : Prim) (x y : Std.Usize),
      p.val ≤ e.val → (seen = false → acc = default) →
      (seen = true → ∃ str : String, acc = .string str ∧
        str.toUTF8 = (sBytes b).extract o1.val o2.val ∧ o1.val ≤ o2.val ∧ o2.val ≤ e.val) →
      proto.lit_str_loop b o e o1 o2 seen p = ok (.Ok (x, y)) →
      ∃ str : String, Runs (parseMessageHelper (e.val - p.val) acc) (sBytes b) p.val e.val
        (.string str) ∧ str.toUTF8 = (sBytes b).extract x.val y.val ∧ x.val ≤ y.val ∧ y.val ≤ e.val := by
  intro o1 o2 seen p acc x y hpe hf ht h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.lit_str_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
      have hskip : ∀ q3 : Std.Usize, (f.val < 1 ∨ 4 < f.val) →
          proto.skip b q e wt = ok (.Ok q3) →
          proto.lit_str_loop b o e o1 o2 seen q3 = ok (.Ok (x, y)) →
          ∃ str : String, Runs (parseMessageHelper (e.val - p.val) acc) (sBytes b) p.val e.val
            (.string str) ∧ str.toUTF8 = (sBytes b).extract x.val y.val ∧ x.val ≤ y.val ∧
            y.val ≤ e.val := by
        intro q3 hfr hr1 h
        obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
        obtain ⟨str, hfin, hv⟩ := lit_str_loop_ok b o e he o1 o2 seen q3 acc x y (by omega) hf ht h
        have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
            BParsec (MergeFn Prim)) (sBytes b) q.val q3.val ignore := by
          simp only [parseField, Prim.parseField]
          split
          · omega
          · omega
          · omega
          · omega
          · exact hsk.bind Runs.pure
        exact ⟨str, runs_helper_step (by omega) htg hpf runs_ignore (by omega) hq3e hfin, hv⟩
      split at h
      · split at h
        · cases seen
          · have hacc := hf rfl
            simp only [Bool.false_eq_true, ↓reduceIte] at h
            split at h
            · simp at h
            rename_i _ _ hf3
            have hfv : f.val = 3 := by
              have := eq_val' hf3; scalar_tac
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨x', y'⟩ | err
            · obtain ⟨hw2, hqo, hoq2, hq2e, str, hx, hxb⟩ := string_ok b q e wt he hr1
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              obtain ⟨str', hfin, hv⟩ := lit_str_loop_ok b o e he x' y' true y' (Prim.merge_string acc str)
                x y (by omega) (fun h => by cases h) (fun _ => ⟨str, by rw [hacc]; rfl, hxb, hoq2, hq2e⟩) h
              have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                  BParsec (MergeFn Prim)) (sBytes b) q.val y'.val
                  (fun r => (fun r => Prim.merge_string r str) <$> pure r) := by
                simp only [parseField, Prim.parseField, hfv]
                exact (runs_guarded (wireOf_two hw2) hx).bind runs_pureMergeFn
              exact ⟨str', runs_helper_step (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin, hv⟩
            · err_close h
          · simp at h
        · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · simp only [Std.bind_ok] at h
            exact hskip q3 (by right; scalar_tac) hr1 h
          · err_close h
      · obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with q3 | err
        · simp only [Std.bind_ok] at h
          exact hskip q3 (by left; scalar_tac) hr1 h
        · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases seen
    · simp at h
    · simp only [↓reduceIte] at h
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      obtain ⟨str, hacc, hb, h1, h2⟩ := ht rfl
      have hpe2 : p.val = e.val := by scalar_tac
      refine ⟨str, ?_, hb, h1, h2⟩
      rw [hpe2, Nat.sub_self, ← hacc]; exact runs_helper_done
termination_by _ _ _ p => e.val - p.val
decreasing_by all_goals scalar_tac

/-! ### Extension calls -/

theorem mem_escB {l : List UInt8} (h : 58 ∈ l) : 58 ∈ escB l := by
  induction l with
  | nil => cases h
  | cons x xs ih =>
    simp only [escB]
    split
    · simp
    · rename_i hx
      simp only [List.mem_cons] at h ⊢
      rcases h with h | h
      · exact absurd h.symm hx
      · exact Or.inr (ih h)

/-- A name whose encoding is a word without `:` is that word, with no path. -/
theorem name_of_enc {n : Cedar.Spec.Name} {w : String} (hw : 58 ∉ utf8 w)
    (h : utf8 (Cedarx.Packed.encName n) = utf8 w) : n.id = w ∧ n.path = [] := by
  rw [Cedarx.Packed.encName, utf8_encComps] at h
  cases hp : n.path with
  | cons c cs =>
    rw [hp] at h
    exfalso; apply hw; rw [← h]
    simp [encB]
  | nil =>
    rw [hp] at h
    simp only [encB, List.flatMap_nil, List.nil_append] at h
    refine ⟨?_, rfl⟩
    by_cases hm : 58 ∈ utf8 n.id
    · exact absurd (h ▸ mem_escB hm) hw
    · rw [escB_of_not_mem hm] at h; exact utf8_inj h

theorem is_word_loop_ok (b : Slice Std.U8) (o n : Std.Usize) (a : Array Std.U8 8#usize)
    (hn : n.val ≤ 8) (hb : o.val + n.val ≤ b.length) :
    ∀ i : Std.Usize, i.val ≤ n.val → proto.is_word_loop b o n a i = ok true →
      ∀ j, j < n.val → i.val ≤ j → b.val[o.val + j]! = a.val[j]! := by
  intro i hi h j hj hij
  have hbl : b.length = b.val.length := rfl
  have hal : a.val.length = 8 := a.property
  unfold proto.is_word_loop at h
  split at h
  · obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    have hi1' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi1
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    have hi2' := ok_of_spec (Slice.index_usize_spec b i1 (by scalar_tac)) hi2
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    have hi3' := ok_of_spec (Array.index_usize_spec a i (by scalar_tac)) hi3
    split at h
    · simp at h
    · rename_i heq
      obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
      have hi4' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi4
      by_cases e : j = i.val
      · subst e
        have : i2 = i3 := by simp only [bne_iff_ne, ne_eq, Decidable.not_not] at heq; exact heq
        have e1 : o.val + i.val = i1.val := by scalar_tac
        rw [e1, getElem!_pos b.val i1.val (by scalar_tac), getElem!_pos a.val i.val (by scalar_tac),
          ← hi2', this, hi3']
      · exact is_word_loop_ok b o n a hn hb i4 (by scalar_tac) h j hj (by scalar_tac)
  · scalar_tac
termination_by i => n.val - i.val
decreasing_by scalar_tac

theorem is_word_ok {b : Slice Std.U8} {o n k : Std.Usize} {a : Array Std.U8 8#usize}
    (hb : o.val + n.val ≤ b.length) (h : proto.is_word b o n (k, a) = ok true) :
    n.val = k.val ∧ n.val ≤ 8 ∧ ∀ j, j < n.val → b.val[o.val + j]! = a.val[j]! := by
  unfold proto.is_word at h
  simp only [uncurry_apply_pair] at h
  by_cases h1 : (n != k) = true
  · simp [h1] at h
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at h
    by_cases h2 : n > 8#usize
    · simp [h2] at h
    · simp only [h2, ↓reduceIte] at h
      have e : n.val = k.val := by
        simp only [bne_iff_ne, ne_eq, Decidable.not_not] at h1; rw [h1]
      exact ⟨e, by scalar_tac, fun j hj => is_word_loop_ok b o n a (by scalar_tac) hb 0#usize
        (by simp) h j hj (by simp)⟩

/-- `b` (from 0) is the first `n` bytes of `a`. -/
theorem word_bytes {v : alloc.vec.Vec Std.U8} {k : Std.Usize} {a : Array Std.U8 8#usize}
    (h : proto.is_word (alloc.vec.Vec.deref v) 0#usize (alloc.vec.Vec.len v) (k, a) = ok true) :
    v.val.map toU8 = (a.val.take k.val).map toU8 := by
  have hb : (0#usize : Std.Usize).val + (alloc.vec.Vec.len v).val ≤ (alloc.vec.Vec.deref v).length := by
    simp [alloc.vec.Vec.deref, Slice.length]
  obtain ⟨hk, h8, hj⟩ := is_word_ok hb h
  have hdv : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
  have hl : v.val.length = k.val := by rw [← hk]; simp
  have hal : a.val.length = 8 := a.property
  congr 1
  apply List.ext_getElem
  · simp [hl]; omega
  · intro j h1 h2
    have := hj j (by simp; omega)
    rw [hdv] at this
    simp only [show (0#usize : Std.Usize).val = 0 from rfl, Nat.zero_add] at this
    rw [getElem!_pos v.val j h1, getElem!_pos a.val j (by omega)] at this
    rw [this, List.getElem_take]

open Cedar.Spec (ExtFun) in
/-- The code `ext_fn` returns for an extension function that makes a value. -/
def fnCode : ExtFun → Nat
  | .decimal => 1 | .ip => 2 | .datetime => 3 | .duration => 4 | .offset => 5 | _ => 0

open Cedar.Spec (ExtFun) in
def fnStr : ExtFun → String
  | .decimal => "decimal" | .ip => "ip" | .datetime => "datetime" | .duration => "duration"
  | .offset => "offset" | _ => ""

open Cedar.Spec (ExtFun) in
theorem mergeName_eq (acc : Cedar.Spec.Proto.ExprKind.ExtensionFunctionApp) (x : Cedar.Spec.Name)
    (fn : ExtFun) (hc : fnCode fn ≠ 0) (h : x.id = fnStr fn) :
    Cedar.Spec.Proto.ExprKind.ExtensionFunctionApp.mergeName acc x = pure { acc with fn := fn } := by
  cases fn <;> simp only [fnCode, ne_eq, not_true_eq_false] at hc <;> simp only [fnStr] at h <;>
    simp only [Cedar.Spec.Proto.ExprKind.ExtensionFunctionApp.mergeName, h]

open Cedar.Spec (ExtFun) in
theorem fn_of_word {nm : alloc.vec.Vec Std.U8} {n : Cedar.Spec.Name} (fn : ExtFun) (hc : fnCode fn ≠ 0)
    (hn : nm.val.map toU8 = utf8 (Cedarx.Packed.encName n)) (hw : nm.val.map toU8 = utf8 (fnStr fn)) :
    n.id = fnStr fn := by
  have h58 : 58 ∉ utf8 (fnStr fn) := by
    cases fn <;> simp only [fnCode, ne_eq, not_true_eq_false] at hc <;> decide
  exact (name_of_enc h58 (hn.symm.trans hw)).1

open _root_.Proto in
open Cedar.Spec (ExtFun) in
theorem ext_fn_ok (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length)
    {code : Std.U8} (h : proto.ext_fn b s e = ok (.Ok code)) :
    ∃ (n : Cedar.Spec.Proto.Name) (fn : ExtFun),
      Runs (parseMessageHelper (e.val - s.val) default) (sBytes b) s.val e.val n ∧
      code.val = fnCode fn ∧ fnCode fn ≠ 0 ∧ (Cedar.Spec.Proto.Name.toName n).id = fnStr fn := by
  unfold proto.ext_fn at h
  obtain ⟨⟨r, nm⟩, hr, h⟩ := bind_eq_ok.mp h
  rcases r with ⟨⟩ | err
  · obtain ⟨n, hn, hnm⟩ := name_into_ok b s e hse he _ nm hr
    simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.map_nil, List.nil_append] at hnm
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
    split at h
    · simp at h
    have go : ∀ (fn : ExtFun), fnCode fn ≠ 0 → nm.val.map toU8 = utf8 (fnStr fn) →
        code.val = fnCode fn →
        ∃ (n : Cedar.Spec.Proto.Name) (fn : ExtFun),
          Runs (parseMessageHelper (e.val - s.val) default) (sBytes b) s.val e.val n ∧
          code.val = fnCode fn ∧ fnCode fn ≠ 0 ∧ (Cedar.Spec.Proto.Name.toName n).id = fnStr fn :=
      fun fn hc hw hcode => ⟨n, fn, hn, hcode, hc, fn_of_word fn hc hnm hw⟩
    obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
    split at h
    · have := ok_inj h; simp only [core.result.Result.Ok.injEq] at this; subst this
      refine go .decimal (by decide) ?_ (by simp [proto.FN_DECIMAL, fnCode])
      rw [word_bytes (by rw [hb1]; simp_all)]; decide
    obtain ⟨b2, hb2, h⟩ := bind_eq_ok.mp h
    split at h
    · have := ok_inj h; simp only [core.result.Result.Ok.injEq] at this; subst this
      refine go .ip (by decide) ?_ (by simp [proto.FN_IP, fnCode])
      rw [word_bytes (by rw [hb2]; simp_all)]; decide
    obtain ⟨b3, hb3, h⟩ := bind_eq_ok.mp h
    split at h
    · have := ok_inj h; simp only [core.result.Result.Ok.injEq] at this; subst this
      refine go .datetime (by decide) ?_ (by simp [proto.FN_DATETIME, fnCode])
      rw [word_bytes (by rw [hb3]; simp_all)]; decide
    obtain ⟨b4, hb4, h⟩ := bind_eq_ok.mp h
    split at h
    · have := ok_inj h; simp only [core.result.Result.Ok.injEq] at this; subst this
      refine go .duration (by decide) ?_ (by simp [proto.FN_DURATION, fnCode])
      rw [word_bytes (by rw [hb4]; simp_all)]; decide
    obtain ⟨b5, hb5, h⟩ := bind_eq_ok.mp h
    split at h
    · have := ok_inj h; simp only [core.result.Result.Ok.injEq] at this; subst this
      refine go .offset (by decide) ?_ (by simp [proto.FN_OFFSET, fnCode])
      rw [word_bytes (by rw [hb5]; simp_all)]; decide
    simp at h
  · err_close h

end CedarxProofs.ProtoValue
