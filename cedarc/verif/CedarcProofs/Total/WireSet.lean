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
import CedarcProofs.Total.Wire
import CedarcProofs.WireLinks

/-!
# Totality of the policy and template writers

`encode_policies`, `encode_template` and `encode_templates` (`wire.rs`), on top of
`Total/Wire.lean`: when the Lean writer returns bytes of at most `Usize.max` bytes, the Rust
writer on related operands returns `ok (.Ok _)`.
-/
open Aeneas Aeneas.Std Result
open Cedarx Cedarx.Packed
open Cedar.Spec (PolicyID Effect)
namespace CedarcProofs

theorem effect_code_total (e : cedarc_kernel.types.Effect) :
    ∃ c, cedarc_kernel.wire.effect_code e = ok c := by
  unfold cedarc_kernel.wire.effect_code; cases e <;> exact ⟨_, rfl⟩

theorem slot_test_code_total (t : cedarc_kernel.bytecode.SlotTest) :
    ∃ c, cedarc_kernel.wire.slot_test_code t = ok c := by
  unfold cedarc_kernel.wire.slot_test_code; cases t <;> exact ⟨_, rfl⟩

theorem polStep_grows_art : Grows polStep := by
  intro b x y h
  simp only [polStep] at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have := wire_str_grows _ _ _ hv
  rw [size_pushU8]; omega

theorem encode_policies_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {ps' : List (PolicyID × Effect)} (hp : List.Forall₂ RHeader ps.val ps') {y : ByteArray}
    (h : foldE polStep b' ps' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_policies b ps = ok (.Ok r) := by
  have := loop_total hp polStep polStep_grows_art core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.encode_policies_loop ps b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.encode_policies_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ps; omega)
      generalize ps.val[i.val] = x at hy ⊢
      obtain ⟨v, e⟩ := x
      obtain ⟨hy1, hy2⟩ := hy
      simp only [polStep] at hz
      obtain ⟨z1, hz1, hz'⟩ := bind_ok_ex hz
      simp only [Except.ok.injEq] at hz'; subst hz'
      rw [size_pushU8] at hzs
      have hz1s := wire_str_grows _ _ _ hz1
      obtain ⟨r1, hr1⟩ := wire_str_total hb hy1 hz1 (by omega)
      obtain ⟨_, he1, hr1'⟩ := str_wrel hb hy1 hr1
      rw [hz1] at he1
      simp only [Except.ok.injEq] at he1; subst he1
      obtain ⟨c, hc⟩ := effect_code_total e
      obtain ⟨r2, hr2, -⟩ := spec_ok_exists (push_u8_spec r1 c (by
        have := rbytes_size hr1'; omega))
      refine ⟨r2, i1, ?_, ei1, ?_⟩
      · rw [← hy2]
        exact push_u8_lit hr1' hr2 _ (effect_code_rel hc)
      · change (do let r ← cedarc_kernel.wire.str b v; _) = _
        simp [hr1, hc, hr2, hi1])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.encode_policies_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ps := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) b 0#usize b' y hb (by simp) (by simpa using h) hy
  obtain ⟨r, hr, -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.encode_policies; exact hr⟩

theorem encode_template_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {t : cedarc_kernel.bytecode.PTemplate} {t' : PTemplate} (ht : RPTemplate t t') {y : ByteArray}
    (h : tplStep b' t' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_template b t = ok (.Ok r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ht
  simp only [tplStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨pb, hpb, h⟩ := bind_ok_ex h
  obtain ⟨y4, hy4, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have g4 := (wire_u32_size hy4)
  rw [size_pushBytes] at hy
  have hy4s : y4.size = y1.size + 3 + 4 := by
    rw [g4.2, size_pushU32, size_pushU8, size_pushU8, size_pushU8]
  have g1 := wire_str_grows _ _ _ hy1
  have hbs := rbytes_size hb
  obtain ⟨r1, hr1⟩ := wire_str_total hb h1 hy1 (by omega)
  obtain ⟨_, he1, hr1'⟩ := str_wrel hb h1 hr1
  rw [hy1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  have hbs1 := rbytes_size hr1'
  obtain ⟨c1, hc1⟩ := effect_code_total t.effect
  obtain ⟨c2, hc2⟩ := slot_test_code_total t.ptest
  obtain ⟨c3, hc3⟩ := slot_test_code_total t.rtest
  obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec r1 c1 (by omega))
  obtain ⟨v2, hv2, e2⟩ := spec_ok_exists (push_u8_spec v1 c2 (by omega))
  obtain ⟨v3, hv3, e3⟩ := spec_ok_exists (push_u8_spec v2 c3 (by omega))
  have rb1 := push_u8_lit hr1' hv1 _ (effect_code_rel hc1)
  have rb2 := push_u8_lit rb1 hv2 _ (slot_test_code_rel hc2)
  have rb3 := push_u8_lit rb2 hv3 _ (slot_test_code_rel hc3)
  have hpb' : Wire.encodeProg ByteArray.empty t'.prog = .ok pb := hpb
  have hpbs : pb.size ≤ Usize.max := by omega
  obtain ⟨r4, hr4⟩ := encode_prog_total (b := alloc.vec.Vec.new Std.U8) (b' := ByteArray.empty)
    (by simp [RBytes, alloc.vec.Vec.new]) h5 hpb' hpbs
  obtain ⟨_, he4, hr4'⟩ := encode_prog_wrel (b' := ByteArray.empty)
    (by simp [RBytes, alloc.vec.Vec.new]) h5 hr4
  rw [hpb] at he4
  simp only [Except.ok.injEq] at he4; subst he4
  have hl : (alloc.vec.Vec.len r4).val = pb.size := by
    rw [rbytes_size hr4']; simp [alloc.vec.Vec.len]
  rw [← h2, ← h3, ← h4] at hy4
  obtain ⟨r5, hr5⟩ := wire_u32_total rb3 (n := alloc.vec.Vec.len r4) (by rw [hl]; exact hy4) (by omega)
  obtain ⟨_, he5, hr5'⟩ := u32_wrel rb3 hl hr5
  rw [hy4] at he5
  simp only [Except.ok.injEq] at he5; subst he5
  have hbs5 := rbytes_size hr5'
  obtain ⟨r6, hr6, -⟩ := spec_ok_exists (push_bytes_spec r5 r4 (by
    have := rbytes_size hr4'; omega))
  refine ⟨r6, ?_⟩
  unfold cedarc_kernel.wire.encode_template
  simp only [hr1, hc1, hv1, hc2, hv2, hc3, hv3, hr4, hr5, hr6, Std.bind_ok]

theorem tplStep_grows : Grows tplStep := by
  intro b t y h
  simp only [tplStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨pb, hpb, h⟩ := bind_ok_ex h
  obtain ⟨y4, hy4, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have := wire_str_grows _ _ _ hy1
  have := wire_u32_size hy4
  rw [size_pushBytes]
  have h4 := (wire_u32_size hy4).2
  have : y4.size = y1.size + 3 + 4 := by
    rw [h4, size_pushU32, size_pushU8, size_pushU8, size_pushU8]
  omega

theorem encode_templates_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.bytecode.PTemplate} {ts' : List PTemplate}
    (ht : List.Forall₂ RPTemplate ts.val ts') {y : ByteArray}
    (h : foldE tplStep b' ts' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_templates b ts = ok (.Ok r) := by
  have := loop_total ht tplStep tplStep_grows core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.encode_templates_loop ts b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.encode_templates_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨r1, hr1⟩ := encode_template_total hb hy hz hzs
      obtain ⟨_, he, hr⟩ := encode_template_wrel hb hy hr1
      rw [hz] at he
      simp only [Except.ok.injEq] at he; subst he
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ts; omega)
      refine ⟨r1, i1, hr, ei1, ?_⟩
      simp only [hr1, hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.encode_templates_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ts := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) b 0#usize b' y hb (by simp) (by simpa using h) hy
  obtain ⟨r, hr, -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.encode_templates; exact hr⟩

end CedarcProofs
