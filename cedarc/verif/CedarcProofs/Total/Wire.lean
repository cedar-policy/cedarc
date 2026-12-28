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
import CedarcProofs.Total.SchemaWrite
import CommonProofs.IpTotal
import CedarcProofs.Wire

/-!
# Totality of the arena appenders and of the program writers

The first section proves that the appenders of `arena.rs` return `ok` when the buffer stays
within `Usize.max` bytes. The second section proves the totality of the writers of `wire.rs` on
the bytes that the Lean writer returns.
-/

/-!
## Totality of the arena appenders

`push_u64`, `push_str`, `push_uid`, `push_ip` and `push_ip_net` (`arena.rs`) return `ok` when the
buffer they extend stays within `Usize.max` bytes. The casts to `u32` are `as u32` in Rust and
cannot fail.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

@[step] theorem push_u64_spec (b : alloc.vec.Vec Std.U8) (v : Std.U64)
    (h : b.val.length + 8 ≤ Usize.max) :
    arena.push_u64 b v ⦃ r => r.val.length = b.val.length + 8 ⦄ := by
  unfold arena.push_u64; tot

theorem push_str_total (a : bytecode.Arena) (s : alloc.vec.Vec Std.U8)
    (h : a.data.val.length + 5 + s.val.length ≤ Usize.max) :
    arena.push_str a s ⦃ r => r.1.data.val.length = a.data.val.length + 5 + s.val.length ⦄ := by
  unfold arena.push_str; tot

theorem push_uid_total (a : bytecode.Arena) (t e : alloc.vec.Vec Std.U8)
    (h : a.data.val.length + 9 + t.val.length + e.val.length ≤ Usize.max) :
    arena.push_uid a t e ⦃ r => r.1.data.val.length = a.data.val.length + 9 + t.val.length + e.val.length ⦄ := by
  unfold arena.push_uid; tot

theorem push_ip_total (a : bytecode.Arena) (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64)
    (h : a.data.val.length + 19 ≤ Usize.max) :
    arena.push_ip a v6 pre hi lo ⦃ r => r.1.data.val.length = a.data.val.length + 19 ⦄ := by
  unfold arena.push_ip arena.bool_byte; tot2

theorem push_ip_net_total (a : bytecode.Arena) (n : cedar_common_kernel.ext.ipaddr.IpNet)
    (h : a.data.val.length + 19 ≤ Usize.max) :
    arena.push_ip_net a n ⦃ r => r.1.data.val.length = a.data.val.length + 19 ⦄ := by
  unfold arena.push_ip_net
  obtain ⟨⟨v6, pre, hi, lo⟩, hf, -⟩ := spec_ok_exists (CommonProofs.ip_fields_total n)
  rw [hf, Std.bind_ok]
  exact push_ip_total a v6 pre hi lo h

end CedarcProofs

/-!
## Totality of the instruction writers

The converse of the writer lemmas of `Wire.lean`: when the Lean writer returns bytes of at most
`Usize.max` bytes, the Rust writer on related operands returns `ok (.Ok _)`. `Grows` (from
`Total/SchemaWrite.lean`) says that a Lean writer only appends, so every intermediate buffer is
no longer than the result. The relation between the bytes is `*_wrel` of `Wire.lean`.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec (Pattern PatElem)
open Cedarx Cedarx.Packed
namespace CedarcProofs

theorem wire_u32_size {b : ByteArray} {n : Nat} {y : ByteArray} (h : (wire% u32) b n = .ok y) :
    n < 4294967296 ∧ y = pushU32 b n.toUInt32 := by
  revert h; wire_delta u32; intro h
  split at h
  · rename_i hn; simp only [Except.ok.injEq] at h; exact ⟨hn, h.symm⟩
  · simp at h

theorem wire_u32_grows : Grows (wire% u32) := by
  intro b n y h
  obtain ⟨-, rfl⟩ := wire_u32_size h
  simp [size_pushU32]

theorem wire_u32_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {n : Usize}
    {y : ByteArray} (h : (wire% u32) b' n.val = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.u32 b n = ok (.Ok r) := by
  obtain ⟨hn, rfl⟩ := wire_u32_size h
  rw [size_pushU32, rbytes_size hb] at hy
  unfold cedarc_kernel.wire.u32
  have hle : n ≤ 4294967295#usize := by
    rw [UScalar.le_equiv]; simp; omega
  simp only [hle, ↓reduceIte, lift, Std.bind_ok]
  obtain ⟨v, hv, -⟩ := spec_ok_exists (push_u32_spec b (UScalar.cast .U32 n) hy)
  exact ⟨v, by rw [hv, Std.bind_ok]⟩

theorem wire_str_size {b : ByteArray} {s : String} {y : ByteArray} (h : (wire% str) b s = .ok y) :
    y.size = b.size + 4 + s.toUTF8.size := by
  revert h; wire_delta str; intro h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  rw [size_pushBytes, (wire_u32_size hv).2, size_pushU32]

theorem wire_str_grows : Grows (wire% str) := by
  intro b s y h
  rw [wire_str_size h]; omega

theorem wire_str_total {b s : alloc.vec.Vec Std.U8} {b' : ByteArray} {s' : String}
    (hb : RBytes b b') (hs : RStr s s') {y : ByteArray} (h : (wire% str) b' s' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, cedarc_kernel.wire.str b s = ok (.Ok r) := by
  have hsz := wire_str_size h
  revert h; wire_delta str; intro h
  obtain ⟨v, hv, -⟩ := bind_ok_ex h
  have hl : (alloc.vec.Vec.len s).val = s'.toUTF8.size := by
    rw [size_of_rstr hs]; simp [alloc.vec.Vec.len]
  rw [hl.symm] at hv
  have hl' : s.val.length = s'.toUTF8.size := by rw [← hl]; simp [alloc.vec.Vec.len]
  obtain ⟨r1, hr1⟩ := wire_u32_total hb hv (by have := (wire_u32_size hv).2; rw [this, size_pushU32]; omega)
  obtain ⟨_, he, hr⟩ := u32_wrel hb rfl hr1
  rw [hv] at he
  simp only [Except.ok.injEq] at he; subst he
  have h1 := rbytes_size hr
  have h2 : v.size = b'.size + 4 := by rw [(wire_u32_size hv).2, size_pushU32]
  obtain ⟨v1, hv1, -⟩ := spec_ok_exists (push_bytes_spec r1 s (by omega))
  unfold cedarc_kernel.wire.str
  exact ⟨v1, by simp [hr1, hv1]⟩

theorem foldE_grows_art {β : Type} {f : ByteArray → β → Except String ByteArray} (hg : Grows f) :
    ∀ (l : List β) b y, foldE f b l = .ok y → b.size ≤ y.size
  | [], b, y, h => by simp only [foldE, Except.ok.injEq] at h; rw [h]
  | x :: l, b, y, h => by
    simp only [foldE, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      exact Nat.le_trans (hg _ _ _ hv) (foldE_grows_art hg l v y h)

/-- Totality of a Rust loop over `xs` that extends a buffer, against `foldE f` over the related
`ys`: `hstep` runs one step on index `i`, `hend` is the loop past the end. -/
theorem loop_total {α β γ : Type} {xs : alloc.vec.Vec α} {ys : List β} {R : α → β → Prop}
    (hR : List.Forall₂ R xs.val ys) (f : ByteArray → β → Except String ByteArray) (hg : Grows f)
    (Okc : alloc.vec.Vec Std.U8 → γ) (loop : alloc.vec.Vec Std.U8 → Usize → Std.Result γ)
    (hstep : ∀ b i b' (hi : i.val < xs.val.length) y z, RBytes b b' → R xs.val[i.val] y →
      f b' y = .ok z → z.size ≤ Usize.max →
      ∃ b1 i1, RBytes b1 z ∧ i1.val = i.val + 1 ∧ loop b i = loop b1 i1)
    (hend : ∀ b i, xs.val.length ≤ i.val → loop b i = ok (Okc b)) :
    ∀ b i b' y, RBytes b b' → i.val ≤ xs.val.length → foldE f b' (ys.drop i.val) = .ok y →
      y.size ≤ Usize.max → ∃ r, loop b i = ok (Okc r) ∧ RBytes r y := by
  have hlen := hR.length_eq
  have : ∀ n b i b' y, xs.val.length - i.val = n → RBytes b b' → i.val ≤ xs.val.length →
      foldE f b' (ys.drop i.val) = .ok y → y.size ≤ Usize.max →
      ∃ r, loop b i = ok (Okc r) ∧ RBytes r y := by
    intro n
    induction n with
    | zero =>
      intro b i b' y hn hb hi h hy
      rw [List.drop_eq_nil_of_le (by omega)] at h
      simp only [foldE, Except.ok.injEq] at h; subst h
      exact ⟨b, hend b i (by omega), hb⟩
    | succ n ih =>
      intro b i b' y hn hb hi h hy
      have hi' : i.val < xs.val.length := by omega
      have hy' : i.val < ys.length := by omega
      rw [List.drop_eq_getElem_cons hy'] at h
      simp only [foldE, Except.bind] at h
      split at h
      · simp at h
      · rename_i z hz
        have hr := hR.get hi' hy'
        simp only [List.get_eq_getElem] at hr
        have hzy := foldE_grows_art hg _ _ _ h
        obtain ⟨b1, i1, hb1, hi1, hl⟩ := hstep b i b' hi' _ z hb hr hz (by omega)
        obtain ⟨r, hr1, hr2⟩ := ih b1 i1 z y (by omega) hb1 (by omega)
          (by rw [hi1]; exact h) hy
        exact ⟨r, by rw [hl]; exact hr1, hr2⟩
  intro b i b' y hb hi h hy
  exact this _ b i b' y rfl hb hi h hy

theorem strs_body_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray}
    (hb : RBytes b b') {ss : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {ss' : List String}
    (hs : List.Forall₂ RStr ss.val ss') {y : ByteArray} (h : foldE (wire% str) b' ss' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, cedarc_kernel.wire.strs_body b ss = ok (.Ok r) := by
  have := loop_total hs (wire% str) wire_str_grows core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.strs_body_loop ss b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.strs_body_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨r1, hr1⟩ := wire_str_total hb hy hz hzs
      obtain ⟨_, he, hr⟩ := str_wrel hb hy hr1
      rw [hz] at he
      simp only [Except.ok.injEq] at he; subst he
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ss; omega)
      refine ⟨r1, i1, hr, ei1, ?_⟩
      rw [hr1, Std.bind_ok]
      simp only [hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.strs_body_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) b 0#usize b' y hb (by simp) (by simpa using h) hy
  obtain ⟨r, hr, -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.strs_body; exact hr⟩

theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

theorem foldE_str_cons_size {b : ByteArray} {a : String} {ss : List String} {y : ByteArray}
    (h : (wire% strs) b (a :: ss) = .ok y) :
    ∃ v, (wire% u32) b (a :: ss).length = .ok v ∧ foldE (wire% str) v (a :: ss) = .ok y := by
  rw [strs_eq] at h
  simp only [Except.bind] at h
  split at h
  · simp at h
  · rename_i v hv; exact ⟨v, hv, h⟩

theorem strs_cons_total {b a : alloc.vec.Vec Std.U8} {b' : ByteArray} {a' : String}
    (hb : RBytes b b') (ha : RStr a a') {ss : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {ss' : List String} (hs : List.Forall₂ RStr ss.val ss') {y : ByteArray}
    (h : (wire% strs) b' (a' :: ss') = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.strs_cons b a ss = ok (.Ok r) := by
  obtain ⟨v, hv, hf⟩ := foldE_str_cons_size h
  have hvs := (wire_u32_size hv)
  have hgy := foldE_grows_art wire_str_grows _ _ _ hf
  have hlen : (a' :: ss').length = ss.val.length + 1 := by simp [hs.length_eq]
  have hlt : ss.val.length + 1 < 4294967296 := by have := hvs.1; omega
  unfold cedarc_kernel.wire.strs_cons
  dsimp only
  have hc := Usize.checked_add_bv_spec (alloc.vec.Vec.len ss) 1#usize
  have hl : (alloc.vec.Vec.len ss).val = ss.val.length := by simp [alloc.vec.Vec.len]
  simp only [lift, Std.bind_ok]
  cases hco : Usize.checked_add (alloc.vec.Vec.len ss) 1#usize with
  | none =>
    rw [hco] at hc
    simp only at hc
    have := usize_max_ge
    have h1 : (1#usize).val = 1 := rfl
    omega
  | some n =>
    rw [hco] at hc
    simp only at hc
    have h1 : (1#usize).val = 1 := rfl
    have hn : n.val = ss.val.length + 1 := by rw [hc.2.1, h1, hl]
    have hn' : n.val = (a' :: ss').length := by rw [hn, hlen]
    obtain ⟨r1, hr1⟩ := wire_u32_total hb (n := n) (by rw [hn']; exact hv) (by omega)
    obtain ⟨_, he, hr⟩ := u32_wrel hb hn' hr1
    rw [hv] at he
    simp only [Except.ok.injEq] at he; subst he
    obtain ⟨z, hz⟩ : ∃ z, (wire% str) v a' = .ok z := by
      simp only [foldE, Except.bind] at hf
      split at hf
      · simp at hf
      · rename_i z hz; exact ⟨z, hz⟩
    obtain ⟨r2, hr2⟩ := wire_str_total hr ha hz (by
      have := foldE_grows_art wire_str_grows ss' z y (by simpa [foldE, hz, Except.bind] using hf); 
      have := wire_str_grows _ _ _ hz
      omega)
    obtain ⟨_, he2, hr2'⟩ := str_wrel hr ha hr2
    rw [hz] at he2
    simp only [Except.ok.injEq] at he2; subst he2
    obtain ⟨r3, hr3⟩ := strs_body_total hr2' hs (by simpa [foldE, hz, Except.bind] using hf) hy
    refine ⟨r3, ?_⟩
    simp only [hr1, hr2, hr3, Std.bind_ok]

theorem patStep_grows : Grows patStep := by
  intro b e y h
  cases e with
  | star => simp only [patStep, Except.ok.injEq] at h; subst h; simp [size_pushU8]
  | justChar c =>
    simp only [patStep] at h
    have := wire_u32_grows _ _ _ h
    rw [size_pushU8] at this; omega

theorem pattern_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {p : alloc.vec.Vec cedarc_kernel.types.LikePatElem} {p' : Pattern} (hp : RPattern p p')
    {y : ByteArray} (h : (wire% pattern) b' p' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.pattern b p = ok (.Ok r) := by
  rw [pattern_eq] at h
  obtain ⟨v, hv, hf⟩ := bind_ok_ex h
  have hlen : p'.length = (alloc.vec.Vec.len p).val := by
    simp [alloc.vec.Vec.len, hp.length_eq]
  have hgy := foldE_grows_art patStep_grows _ _ _ hf
  rw [hlen] at hv
  obtain ⟨r0, hr0⟩ := wire_u32_total hb hv (by omega)
  obtain ⟨_, he, hr⟩ := u32_wrel hb rfl hr0
  rw [hv] at he
  simp only [Except.ok.injEq] at he; subst he
  have := loop_total hp patStep patStep_grows id
    (fun b i => cedarc_kernel.wire.pattern_loop p b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.pattern_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len p := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le p; omega)
      have hbs := rbytes_size hb
      generalize p.val[i.val] = e at hy ⊢
      cases e <;> cases y <;> simp only [RPatElem] at hy
      · simp only [patStep, Except.ok.injEq] at hz; subst hz
        rw [size_pushU8] at hzs
        obtain ⟨b1, hb1, -⟩ := spec_ok_exists (push_u8_spec b 0#u8 (by omega))
        refine ⟨b1, i1, rbytes_push_u8 hb hb1, ei1, ?_⟩
        simp only [hb1, hi1, Std.bind_ok]
      · rename_i c c'
        simp only [patStep] at hz
        obtain ⟨hlt32, hzv⟩ := wire_u32_size hz
        subst hzv
        rw [size_pushU32, size_pushU8] at hzs
        obtain ⟨b1, hb1, e1⟩ := spec_ok_exists (push_u8_spec b 1#u8 (by omega))
        obtain ⟨b2, hb2, -⟩ := spec_ok_exists (push_u32_spec b1 c (by omega))
        refine ⟨b2, i1, ?_, ei1, ?_⟩
        · refine rbytes_push_u32 (rbytes_push_u8 hb hb1) hb2 _ ?_
          rw [hy]; apply BitVec.eq_of_toNat_eq; simp
        · simp only [hb1, hb2, hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.pattern_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len p := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]; rfl) r0 0#usize v y hr (by simp) (by simpa using hf) hy
  obtain ⟨r, hr', -⟩ := this
  refine ⟨r, ?_⟩
  unfold cedarc_kernel.wire.pattern
  simp only [hr0, hr', Std.bind_ok]
  rfl

theorem optStep_grows : Grows optStep := by
  intro b k y h
  cases k with
  | none => simp only [optStep, Except.ok.injEq] at h; subst h; simp [size_pushU8]
  | some s =>
    simp only [optStep] at h
    have := wire_str_grows _ _ _ h
    rw [size_pushU8] at this; omega

theorem opt_strs_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ks : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))} {ks' : List (Option String)}
    (hk : List.Forall₂ (ROpt RStr) ks.val ks') {y : ByteArray}
    (h : (wire% optStrs) b' ks' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.opt_strs b ks = ok (.Ok r) := by
  rw [optStrs_eq] at h
  obtain ⟨v, hv, hf⟩ := bind_ok_ex h
  have hlen : ks'.length = (alloc.vec.Vec.len ks).val := by
    simp [alloc.vec.Vec.len, hk.length_eq]
  have hgy := foldE_grows_art optStep_grows _ _ _ hf
  rw [hlen] at hv
  obtain ⟨r0, hr0⟩ := wire_u32_total hb hv (by omega)
  obtain ⟨_, he, hr⟩ := u32_wrel hb rfl hr0
  rw [hv] at he
  simp only [Except.ok.injEq] at he; subst he
  have := loop_total hk optStep optStep_grows core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.opt_strs_body_loop ks b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.opt_strs_body_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len ks := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ks; omega)
      have hbs := rbytes_size hb
      generalize ks.val[i.val] = o at hy ⊢
      cases o <;> cases y <;> simp only [ROpt] at hy
      · simp only [optStep, Except.ok.injEq] at hz; subst hz
        rw [size_pushU8] at hzs
        obtain ⟨b1, hb1, -⟩ := spec_ok_exists (push_u8_spec b 0#u8 (by omega))
        refine ⟨b1, i1, rbytes_push_u8 hb hb1, ei1, ?_⟩
        simp only [cedarc_kernel.wire.opt_str, hb1, hi1, Std.bind_ok]
      · rename_i s s'
        simp only [optStep] at hz
        have hsz := wire_str_size hz
        rw [size_pushU8] at hsz
        obtain ⟨b1, hb1, -⟩ := spec_ok_exists (push_u8_spec b 1#u8 (by omega))
        have hb1' := push_u8_lit hb hb1 1 rfl
        obtain ⟨r2, hr2⟩ := wire_str_total hb1' hy hz hzs
        obtain ⟨_, he2, hr2'⟩ := str_wrel hb1' hy hr2
        rw [hz] at he2
        simp only [Except.ok.injEq] at he2; subst he2
        refine ⟨r2, i1, hr2', ei1, ?_⟩
        simp only [cedarc_kernel.wire.opt_str, hb1, hr2, hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.opt_strs_body_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ks := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) r0 0#usize v y hr (by simp) (by simpa using hf) hy
  obtain ⟨r, hr', -⟩ := this
  refine ⟨r, ?_⟩
  unfold cedarc_kernel.wire.opt_strs cedarc_kernel.wire.opt_strs_body
  simp only [hr0, hr', Std.bind_ok]

theorem entStep_grows : Grows entStep := by
  intro b e y h
  simp only [entStep] at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [size_pushU32]; omega
  · simp at h

theorem entries_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {tbl : alloc.vec.Vec (Std.U32 × Std.Usize)} {tbl' : List (Ref × Nat)}
    (ht : List.Forall₂ RRefPair tbl.val tbl') {y : ByteArray}
    (h : Wire.entries b' tbl' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.entries b tbl = ok (.Ok r) := by
  rw [entries_eq] at h
  have := loop_total ht entStep entStep_grows core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.entries_loop tbl b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.entries_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len tbl := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le tbl; omega)
      have hbs := rbytes_size hb
      generalize tbl.val[i.val] = x at hy ⊢
      obtain ⟨i2, t⟩ := x
      obtain ⟨hy1, hy2⟩ := hy
      simp only [entStep] at hz
      split at hz
      · rename_i ht32
        simp only [Except.ok.injEq] at hz; subst hz
        rw [size_pushU32, size_pushU32] at hzs
        have hle : t ≤ 4294967295#usize := by
          rw [UScalar.le_equiv]; simp only [] at hy2; simp; omega
        obtain ⟨b1, hb1, e1⟩ := spec_ok_exists (push_u32_spec b i2 (by omega))
        obtain ⟨b2, hb2, -⟩ := spec_ok_exists (push_u32_spec b1 (UScalar.cast .U32 t) (by omega))
        refine ⟨b2, i1, ?_, ei1, ?_⟩
        · exact rbytes_push_u32 (rbytes_push_u32 hb hb1 _ hy1.symm) hb2 _
            (cast32_toBitVec t _ (by simp only [] at hy2; omega))
        · change (if t ≤ 4294967295#usize then _ else _) = _
          simp only [hle, ↓reduceIte, lift, hb1, hb2, hi1, Std.bind_ok]
      · simp at hz)
    (by
      intro b i hi
      rw [cedarc_kernel.wire.entries_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len tbl := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) b 0#usize b' y hb (by simp) (by simpa using h) hy
  obtain ⟨r, hr', -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.entries; exact hr'⟩

theorem jmpact_ops_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {tbl : alloc.vec.Vec (Std.U32 × Std.Usize)} {tbl' : List (Ref × Nat)}
    (ht : List.Forall₂ RRefPair tbl.val tbl') {d : Usize} {d' : Nat} (hd : d.val = d') {y : ByteArray}
    (h : (do (wire% u32) (← Wire.entries (← (wire% u32) b' tbl'.length) tbl') d') = .ok y)
    (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.jmpact_ops b tbl d = ok (.Ok r) := by
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  have g3 := (wire_u32_size h).2
  have g1 := (wire_u32_size hv1)
  have g2 := entries_eq v1 tbl'
  have hs3 : v2.size ≤ y.size := by rw [g3, size_pushU32]; omega
  have hlen : tbl'.length = (alloc.vec.Vec.len tbl).val := by
    simp [alloc.vec.Vec.len, ht.length_eq]
  rw [hlen] at hv1
  have hs2 : v1.size ≤ v2.size := by
    have := foldE_grows_art entStep_grows _ _ _ (g2 ▸ hv2); exact this
  obtain ⟨r1, hr1⟩ := wire_u32_total hb hv1 (by omega)
  obtain ⟨_, he1, hr1'⟩ := u32_wrel hb rfl hr1
  rw [hv1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  obtain ⟨r2, hr2⟩ := entries_total hr1' ht hv2 (by omega)
  obtain ⟨_, he2, hr2'⟩ := entries_wrel hr1' ht hr2
  rw [hv2] at he2
  simp only [Except.ok.injEq] at he2; subst he2
  obtain ⟨r3, hr3⟩ := wire_u32_total hr2' (n := d) (by rw [hd]; exact h) hy
  refine ⟨r3, ?_⟩
  unfold cedarc_kernel.wire.jmpact_ops
  simp only [hr1, hr2, hr3, Std.bind_ok]

theorem getatr_ops_total {b a : alloc.vec.Vec Std.U8} {b' : ByteArray} {a' : String}
    (hb : RBytes b b') (ha : RStr a a') {g : Usize} {g' : Nat} (hg : g.val = g') {y : ByteArray}
    (h : (do (wire% u32) (← (wire% str) b' a') g') = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.getatr_ops b a g = ok (.Ok r) := by
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  have g2 := (wire_u32_size h).2
  have hs : v1.size ≤ y.size := by rw [g2, size_pushU32]; omega
  obtain ⟨r1, hr1⟩ := wire_str_total hb ha hv1 (by omega)
  obtain ⟨_, he1, hr1'⟩ := str_wrel hb ha hr1
  rw [hv1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  obtain ⟨r2, hr2⟩ := wire_u32_total hr1' (n := g) (by rw [hg]; exact h) hy
  refine ⟨r2, ?_⟩
  unfold cedarc_kernel.wire.getatr_ops
  simp only [hr1, hr2, Std.bind_ok]

theorem jmpact_ops_size {b' : ByteArray} {tbl' : List (Ref × Nat)} {d' : Nat} {y : ByteArray}
    (h : (do (wire% u32) (← Wire.entries (← (wire% u32) b' tbl'.length) tbl') d') = .ok y) :
    b'.size + 4 ≤ y.size := by
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  have g3 := (wire_u32_size h).2
  have g1 := (wire_u32_size hv1)
  have hs2 : v1.size ≤ v2.size := by
    have := foldE_grows_art entStep_grows _ _ _ ((entries_eq v1 tbl') ▸ hv2); exact this
  rw [g3, size_pushU32]
  have := (wire_u32_size hv1).2
  rw [this, size_pushU32] at hs2
  omega

theorem var_code_total (v : cedarc_kernel.types.RequestVar) : ∃ c, cedarc_kernel.wire.var_code v = ok c := by
  unfold cedarc_kernel.wire.var_code; cases v <;> exact ⟨_, rfl⟩

theorem encode_jmpact_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {v : cedarc_kernel.types.RequestVar}
    {tbl : alloc.vec.Vec (Std.U32 × Std.Usize)} {tbl' : List (Ref × Nat)}
    (ht : List.Forall₂ RRefPair tbl.val tbl') {d : Usize} {d' : Nat} (hd : d.val = d') {y : ByteArray}
    (h : Wire.encodeInstr b' (.jmpact (absVar v) tbl' d') = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_jmpact b v tbl d = ok (.Ok r) := by
  unfold cedarc_kernel.wire.encode_jmpact
  have hbs := rbytes_size hb
  cases v
  case Context => simp only [absVar, Wire.encodeInstr] at h; simp at h
  case Action =>
    simp only [absVar, Wire.encodeInstr] at h
    have hs := jmpact_ops_size h
    rw [size_pushU8] at hs
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (push_u8_spec b 56#u8 (by omega))
    obtain ⟨r, hr⟩ := jmpact_ops_total (push_u8_lit hb hv1 56 rfl) ht hd h hy
    exact ⟨r, by simp only [hv1, hr, Std.bind_ok]⟩
  case Principal =>
    simp only [absVar, Wire.encodeInstr] at h
    have hs := jmpact_ops_size h
    rw [size_pushU8, size_pushU8] at hs
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 61#u8 (by omega))
    obtain ⟨c, hc⟩ := var_code_total .Principal
    obtain ⟨v2, hv2, e2⟩ := spec_ok_exists (push_u8_spec v1 c (by omega))
    obtain ⟨r, hr⟩ := jmpact_ops_total (push_u8_lit (push_u8_lit hb hv1 61 rfl) hv2 _ (var_code_rel hc)) ht hd h hy
    exact ⟨r, by simp only [hv1, hc, hv2, hr, Std.bind_ok]⟩
  case Resource =>
    simp only [absVar, Wire.encodeInstr] at h
    have hs := jmpact_ops_size h
    rw [size_pushU8, size_pushU8] at hs
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 61#u8 (by omega))
    obtain ⟨c, hc⟩ := var_code_total .Resource
    obtain ⟨v2, hv2, e2⟩ := spec_ok_exists (push_u8_spec v1 c (by omega))
    obtain ⟨r, hr⟩ := jmpact_ops_total (push_u8_lit (push_u8_lit hb hv1 61 rfl) hv2 _ (var_code_rel hc)) ht hd h hy
    exact ⟨r, by simp only [hv1, hc, hv2, hr, Std.bind_ok]⟩

theorem wire_pattern_grows : Grows (wire% pattern) := by
  intro b p y h
  rw [pattern_eq] at h
  obtain ⟨v, hv, hf⟩ := bind_ok_ex h
  have := wire_u32_grows _ _ _ hv
  have := foldE_grows_art patStep_grows _ _ _ hf
  omega

theorem wire_strs_grows : Grows (wire% strs) := by
  intro b p y h
  rw [strs_eq] at h
  obtain ⟨v, hv, hf⟩ := bind_ok_ex h
  have := wire_u32_grows _ _ _ hv
  have := foldE_grows_art wire_str_grows _ _ _ hf
  omega

theorem wire_optStrs_grows : Grows (wire% optStrs) := by
  intro b p y h
  rw [optStrs_eq] at h
  obtain ⟨v, hv, hf⟩ := bind_ok_ex h
  have := wire_u32_grows _ _ _ hv
  have := foldE_grows_art optStep_grows _ _ _ hf
  omega

theorem size_pushU64 (b : ByteArray) (v : UInt64) : (pushU64 b v).size = b.size + 8 := by
  rw [size_eq_length, size_eq_length, pushU64_toList]; simp [le64]

theorem size_pushI64 (b : ByteArray) (v : Int64) : (pushI64 b v).size = b.size + 8 := by
  simp [pushI64, size_pushU64]

theorem encodeInstr_size {b : ByteArray} {i : PInstr} {y : ByteArray}
    (h : Wire.encodeInstr b i = .ok y) : b.size + 1 ≤ y.size := by
  cases i with
  | getatr a g =>
    simp only [Wire.encodeInstr] at h
    obtain ⟨v, hv, h⟩ := bind_ok_ex h
    have := wire_str_grows _ _ _ hv
    have := wire_u32_grows _ _ _ h
    rw [size_pushU8] at *; omega
  | errhlt e =>
    simp only [Wire.encodeInstr] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp [size_pushU8]
    · simp at h
  | jmpact v tbl d =>
    cases v <;> simp only [Wire.encodeInstr] at h <;> first
      | (simp at h)
      | (have := jmpact_ops_size h; simp only [size_pushU8] at this ⊢; omega)
  | _ =>
    simp only [Wire.encodeInstr] at h;
    first
    | (simp only [Except.ok.injEq] at h; subst h; simp [size_pushU8, size_pushI64, size_pushU32])
    | (have := wire_u32_grows _ _ _ h; rw [size_pushU8] at this; omega)
    | (have := wire_str_grows _ _ _ h; rw [size_pushU8] at this; omega)
    | (have := wire_pattern_grows _ _ _ h; rw [size_pushU8] at this; omega)
    | (have := wire_strs_grows _ _ _ h; rw [size_pushU8] at this; omega)
    | (have := wire_optStrs_grows _ _ _ h; rw [size_pushU8] at this; omega)

theorem tot_push_then (b : alloc.vec.Vec Std.U8) (h : b.val.length < Usize.max) (k : Std.U8)
    (f : alloc.vec.Vec Std.U8 → Std.Result (core.result.Result (alloc.vec.Vec Std.U8) cedarc_kernel.err.WireErr))
    (hf : ∀ v, cedarc_kernel.arena.push_u8 b k = ok v → ∃ r, f v = ok (.Ok r)) :
    ∃ r, (do let v ← cedarc_kernel.arena.push_u8 b k; f v) = ok (.Ok r) := by
  obtain ⟨v, hv, -⟩ := spec_ok_exists (push_u8_spec b k h)
  obtain ⟨r, hr⟩ := hf v hv
  exact ⟨r, by rw [hv, Std.bind_ok]; exact hr⟩

theorem bool_code_total (v : Bool) : ∃ c, cedarc_kernel.wire.bool_code v = ok c := by
  unfold cedarc_kernel.wire.bool_code; cases v <;> exact ⟨_, rfl⟩

theorem err_code_total (e : cedarc_kernel.bytecode.Error) :
    ∃ c, cedarc_kernel.wire.err_code e = ok c := by
  unfold cedarc_kernel.wire.err_code; cases e <;> exact ⟨_, rfl⟩

theorem encode_instr_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {i : cedarc_kernel.bytecode.PInstr} {i' : PInstr} (hi : RPInstr i i') {y : ByteArray}
    (h : Wire.encodeInstr b' i' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_instr b i = ok (.Ok r) := by
  have hbs := rbytes_size hb
  have hsz := encodeInstr_size h
  have hlt : b.val.length < Usize.max := by omega
  unfold cedarc_kernel.wire.encode_instr
  cases i <;> cases i' <;> simp only [RPInstr] at hi
  all_goals try (refine tot_push_then b hlt _ _ (fun v hv => ⟨v, rfl⟩))
  all_goals try (
    refine tot_push_then b hlt _ _ (fun v hv => ?_)
    simp only [Wire.encodeInstr] at h
    first
    | (subst hi; exact wire_u32_total (push_u8_lit hb hv _ rfl) h hy)
    | exact wire_str_total (push_u8_lit hb hv _ rfl) hi h hy
    | exact pattern_total (push_u8_lit hb hv _ rfl) hi h hy
    | exact getatr_ops_total (push_u8_lit hb hv _ rfl) hi.1 hi.2 h hy
    | exact strs_cons_total (push_u8_lit hb hv _ rfl) hi.1 hi.2 h hy
    | exact opt_strs_total (push_u8_lit hb hv _ rfl) hi h hy
)
  case Pshbol.pshbol v v' =>
    subst hi
    simp only [Wire.encodeInstr, Except.ok.injEq] at h; subst h
    rw [size_pushU8, size_pushU8] at hy
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 0#u8 (by omega))
    obtain ⟨c, hc⟩ := bool_code_total v
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (push_u8_spec v1 c (by omega))
    exact ⟨v2, by simp only [hv1, hc, hv2, Std.bind_ok]⟩
  case Pshint.pshint n n' =>
    simp only [Wire.encodeInstr, Except.ok.injEq] at h; subst h
    rw [size_pushI64, size_pushU8] at hy
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 1#u8 (by omega))
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (push_u64_spec v1 (IScalar.hcast .U64 n) (by omega))
    exact ⟨v2, by simp only [lift, hv1, hv2, Std.bind_ok]⟩
  case Pshnum.pshnum t n t' n' =>
    simp only [Wire.encodeInstr, Except.ok.injEq] at h; subst h
    rw [size_pushI64, size_pushU8, size_pushU8] at hy
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 57#u8 (by omega))
    obtain ⟨v2, hv2, e2⟩ := spec_ok_exists (push_u8_spec v1 t (by omega))
    obtain ⟨v3, hv3, -⟩ := spec_ok_exists (push_u64_spec v2 (IScalar.hcast .U64 n) (by omega))
    exact ⟨v3, by simp only [lift, hv1, hv2, hv3, Std.bind_ok]⟩
  case Pshref.pshref t r t' r' =>
    simp only [Wire.encodeInstr, Except.ok.injEq] at h; subst h
    rw [size_pushU32, size_pushU8, size_pushU8] at hy
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 2#u8 (by omega))
    obtain ⟨v2, hv2, e2⟩ := spec_ok_exists (push_u8_spec v1 t (by omega))
    obtain ⟨v3, hv3, -⟩ := spec_ok_exists (push_u32_spec v2 r (by omega))
    exact ⟨v3, by simp only [hv1, hv2, hv3, Std.bind_ok]⟩
  case Ldvar.ldvar_ v v' =>
    simp only [Wire.encodeInstr, Except.ok.injEq] at h; subst h
    rw [size_pushU8, size_pushU8] at hy
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 3#u8 (by omega))
    obtain ⟨c, hc⟩ := var_code_total v
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (push_u8_spec v1 c (by omega))
    exact ⟨v2, by simp only [hv1, hc, hv2, Std.bind_ok]⟩
  case Errhlt.errhlt e e' =>
    subst hi
    have hast : Cedarx.isAstError (absError e) = true := by cases e <;> rfl
    simp only [Wire.encodeInstr, hast, ite_true, Except.ok.injEq] at h; subst h
    rw [size_pushU8, size_pushU8] at hy
    obtain ⟨v1, hv1, e1⟩ := spec_ok_exists (push_u8_spec b 47#u8 (by omega))
    obtain ⟨c, hc⟩ := err_code_total e
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (push_u8_spec v1 c (by omega))
    exact ⟨v2, by simp only [hv1, hc, hv2, Std.bind_ok]⟩
  case Jmpact.jmpact v tbl d v' tbl' d' =>
    obtain ⟨rfl, ht, hd⟩ := hi
    exact encode_jmpact_total hb ht hd h hy

theorem encodeInstr_grows : Grows Wire.encodeInstr := by
  intro b i y h
  have := encodeInstr_size h; omega

theorem encode_instrs_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {prog : alloc.vec.Vec cedarc_kernel.bytecode.PInstr} {prog' : List PInstr}
    (hp : List.Forall₂ RPInstr prog.val prog') {y : ByteArray}
    (h : foldE Wire.encodeInstr b' prog' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_instrs b prog = ok (.Ok r) := by
  have := loop_total hp Wire.encodeInstr encodeInstr_grows core.result.Result.Ok
    (fun b i => cedarc_kernel.wire.encode_instrs_loop prog b i) (by
      intro b i b' hi y z hb hy hz hzs
      rw [cedarc_kernel.wire.encode_instrs_loop.eq_1]
      have hlt : i < alloc.vec.Vec.len prog := by rw [usize_lt_len]; exact hi
      rw [ite_eq_left hlt, index_ok _ _ hi, Std.bind_ok]
      obtain ⟨r1, hr1⟩ := encode_instr_total hb hy hz hzs
      obtain ⟨_, he, hr⟩ := encode_instr_wrel hb hy hr1
      rw [hz] at he
      simp only [Except.ok.injEq] at he; subst he
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le prog; omega)
      refine ⟨r1, i1, hr, ei1, ?_⟩
      simp only [hr1, hi1, Std.bind_ok])
    (by
      intro b i hi
      rw [cedarc_kernel.wire.encode_instrs_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len prog := by rw [usize_lt_len]; omega
      simp only [this, ↓reduceIte]) b 0#usize b' y hb (by simp) (by simpa using h) hy
  obtain ⟨r, hr, -⟩ := this
  exact ⟨r, by unfold cedarc_kernel.wire.encode_instrs; exact hr⟩

theorem encode_program_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {prog : alloc.vec.Vec cedarc_kernel.bytecode.PInstr} {prog' : PProgram}
    (hp : List.Forall₂ RPInstr prog.val prog'.toList) {a : cedarc_kernel.bytecode.Arena}
    {a' : Arena} (ha : RArena a a') {y : ByteArray}
    (h : Wire.encodeProgram b' prog' a' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_program b prog a = ok (.Ok r) := by
  rw [encodeProgram_eq] at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, hf⟩ := bind_ok_ex h
  have g1 := wire_u32_size hv1
  have g2 := wire_u32_size hv2
  have g3 := foldE_grows_art encodeInstr_grows _ _ _ hf
  have hal : a'.data.size = (alloc.vec.Vec.len a.data).val := by
    rw [rarena_size ha]; simp [alloc.vec.Vec.len]
  have hl2 : prog'.size = (alloc.vec.Vec.len prog).val := by
    simp [alloc.vec.Vec.len, hp.length_eq]
  rw [hal] at hv1
  rw [hl2] at hv2
  have s1 : v1.size = b'.size + 4 := by rw [g1.2, size_pushU32]
  have s2 : v2.size = v1.size + a'.data.size + 4 := by
    rw [g2.2, size_pushU32, size_pushBytes]
  have hbs := rbytes_size hb
  have hdat := rarena_size ha
  obtain ⟨r1, hr1⟩ := wire_u32_total hb hv1 (by omega)
  obtain ⟨_, he1, hr1'⟩ := u32_wrel hb rfl hr1
  rw [hv1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  have hbs1 := rbytes_size hr1'
  obtain ⟨r2, hr2, e2⟩ := spec_ok_exists (push_bytes_spec r1 a.data (by omega))
  have hr2' := rbytes_push_bytes hr1' ha hr2
  obtain ⟨r3, hr3⟩ := wire_u32_total hr2' (n := alloc.vec.Vec.len prog) hv2 (by omega)
  obtain ⟨_, he3, hr3'⟩ := u32_wrel hr2' rfl hr3
  rw [hv2] at he3
  simp only [Except.ok.injEq] at he3; subst he3
  obtain ⟨r4, hr4⟩ := encode_instrs_total hr3' hp hf hy
  refine ⟨r4, ?_⟩
  unfold cedarc_kernel.wire.encode_program
  simp only [hr1, hr2, hr3, hr4, Std.bind_ok]

theorem encodeProgram_grows (b : ByteArray) (prog : PProgram) (a : Arena) (y : ByteArray)
    (h : Wire.encodeProgram b prog a = .ok y) : b.size ≤ y.size := by
  rw [encodeProgram_eq] at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, hf⟩ := bind_ok_ex h
  have g1 := wire_u32_grows _ _ _ hv1
  have g2 := wire_u32_grows _ _ _ hv2
  have g3 := foldE_grows_art encodeInstr_grows _ _ _ hf
  rw [size_pushBytes] at g2
  omega

theorem encode_prog_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {p : cedarc_kernel.bytecode.PProg} {p' : PProg} (hp : RPProg p p') {y : ByteArray}
    (h : Wire.encodeProg b' p' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_prog b p = ok (.Ok r) := by
  unfold Wire.encodeProg at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  have hgr : v1.size ≤ y.size := encodeProgram_grows _ _ _ _ h
  obtain ⟨r1, hr1⟩ := wire_u32_total hb (n := p.nres) (by rw [hp.2.2]; exact hv1) (by omega)
  obtain ⟨_, he1, hr1'⟩ := u32_wrel hb hp.2.2 hr1
  rw [hv1] at he1
  simp only [Except.ok.injEq] at he1; subst he1
  obtain ⟨r2, hr2⟩ := encode_program_total hr1' hp.1 hp.2.1 h hy
  refine ⟨r2, ?_⟩
  unfold cedarc_kernel.wire.encode_prog
  simp only [hr1, hr2, Std.bind_ok]

end CedarcProofs
