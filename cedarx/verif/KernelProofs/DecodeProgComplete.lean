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
import KernelProofs.Decode
import KernelProofs.DecodeComplete
import KernelProofs.HeightsVerify

/-!
# `decode_program` returns `Ok` on the encoded program

`decode_program_complete`: on the bytes of `encodeProgram` of a compiled program `c`, whose
instructions have heights (`Closed`, `Hw`, `HeightsFinal.lean`), `decode_program` returns `Ok`.
It combines the readers of `DecodeComplete.lean` with `HVerify.verify_accepts`.

Hypotheses: `hv : v.length ≤ 2^30` (the kernel rejects an arena above `SEG_MAX` bytes, and the
arena and the instructions are bytes of the input); `hk` (`LitKind`: each literal instruction
names a literal of its kind, `Decode.compile_litKind`); `hsorted` (the keys of every `jmpact`
table are in range and strictly increasing in the key order of the index).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs.DecodeProgComplete

open KernelProofs KernelProofs.DecodeInstr KernelProofs.DecodeComplete KernelProofs.HBlk

open KernelProofs.DecodeLits (litBytes)

/-- The first byte of the bytes of a literal is its tag. -/
def litTag : Cedarx.Lit → UInt8
  | .str _ => TAG_STR
  | .uid _ => TAG_UID
  | .ip _ => TAG_IP

theorem litBytes_head (lit : Cedarx.Lit) : ∃ r, litBytes lit = litTag lit :: r := by
  cases lit <;> exact ⟨_, rfl⟩

theorem list_split {α : Type} {ls : List α} {l : Nat} {a : α} (hl : ls[l]? = some a) :
    ls = ls.take l ++ a :: ls.drop (l + 1) := by
  have hlt := (List.getElem?_eq_some_iff.1 hl).1
  have := List.getElem?_eq_getElem hlt
  have e : ls[l] = a := by rw [this] at hl; exact Option.some.inj hl
  conv_lhs => rw [← List.take_append_drop l ls]
  rw [List.drop_eq_getElem_cons hlt, e]

/-- In the arena of `ls`, the byte at the start of the `l`-th literal is its tag. -/
theorem tag_at {lits : alloc.vec.Vec Std.U8} {ls : List Cedarx.Lit}
    (hb : lits.val.map toU8 = ls.flatMap litBytes) {l : Nat} {lit : Cedarx.Lit}
    (hl : ls[l]? = some lit) :
    ∃ y, lits.val[((ls.take l).flatMap litBytes).length]? = some y ∧ toU8 y = litTag lit := by
  have hls := list_split hl
  obtain ⟨r, hr⟩ := litBytes_head lit
  have hb' : lits.val.map toU8 = (ls.take l).flatMap litBytes ++ (litTag lit :: r ++
      (ls.drop (l + 1)).flatMap litBytes) := by
    rw [hb]; conv_lhs => rw [hls]
    simp [List.flatMap_append, hr, List.append_assoc]
  have h1 : (lits.val.map toU8)[((ls.take l).flatMap litBytes).length]? = some (litTag lit) := by
    rw [hb', List.getElem?_append_right (Nat.le_refl _)]
    simp
  rw [List.getElem?_map] at h1
  cases hy : lits.val[((ls.take l).flatMap litBytes).length]? with
  | none => rw [hy] at h1; simp at h1
  | some y => rw [hy] at h1; exact ⟨y, rfl, Option.some.inj h1⟩

/-- The offset `refs[l]` of the `l`-th literal is the number of bytes before it. -/
theorem refs_toNat (lits : Array Cedarx.Lit) (hsz : (lits.toList.flatMap litBytes).length ≤ 2^30)
    {l : Nat} (hl : l < lits.size) :
    ((seedLits lits).2[l]!).toNat = ((lits.toList.take l).flatMap litBytes).length := by
  have h2 := (DecodeLits.seedLits_toList lits (arena := (seedLits lits).1) (refs := (seedLits lits).2) rfl).2
  have hr : (seedLits lits).2.size = lits.size := DecodeLits.seedLits_size lits rfl
  have hl' : l < (DecodeLits.offs 0 lits.toList).length := by
    rw [DecodeLits.length_offs]; simpa using hl
  have e : (seedLits lits).2[l]! = (DecodeLits.offs 0 lits.toList)[l] := by
    rw [getElem!_pos _ _ (by omega)]
    have := congrArg (fun x => x[l]?) h2
    simp only [Array.getElem?_toList] at this
    rw [Array.getElem?_eq_getElem (by omega)] at this
    simp only [List.getElem?_eq_getElem hl'] at this
    exact Option.some.inj this
  rw [e, DecodeLits.getElem_offs _ _ _ hl']
  have hle : ((lits.toList.take l).flatMap litBytes).length ≤ (lits.toList.flatMap litBytes).length := by
    have : lits.toList.flatMap litBytes = (lits.toList.take l).flatMap litBytes ++
        (lits.toList.drop l).flatMap litBytes := by
      rw [← List.flatMap_append, List.take_append_drop]
    rw [this, List.length_append]; omega
  simp only [Nat.zero_add]
  exact DecodeLits.toUInt32_toNat_of_lt (by omega)

/-- The tags `scan_lits` returns for the arena of `ls`: the start of every literal has its byte. -/
def ScanTags (lits tags : alloc.vec.Vec Std.U8) (ls : List Cedarx.Lit) : Prop :=
  ∀ ls₁ l ls₂, ls = ls₁ ++ l :: ls₂ →
    tags.val[(ls₁.flatMap litBytes).length]? = lits.val[(ls₁.flatMap litBytes).length]?

theorem scan_tag_at {lits tags : alloc.vec.Vec Std.U8} {ls : List Cedarx.Lit}
    (hb : lits.val.map toU8 = ls.flatMap litBytes) (hS : ScanTags lits tags ls) {l : Nat}
    {lit : Cedarx.Lit} (hl : ls[l]? = some lit) :
    ∃ t', tags.val[((ls.take l).flatMap litBytes).length]? = some t' ∧ toU8 t' = litTag lit := by
  obtain ⟨y, hy, hty⟩ := tag_at hb hl
  exact ⟨y, by rw [hS _ _ _ (list_split hl)]; exact hy, hty⟩

theorem lit_get {c : Compiled} {l : Nat} {lit : Cedarx.Lit} (h : c.lits[l]? = some lit) :
    c.lits.toList[l]? = some lit := by
  rw [Array.getElem?_toList]; exact h

theorem lits_flat_le {c : Compiled} {l : Nat} :
    ((c.lits.toList.take l).flatMap litBytes).length ≤ (c.lits.toList.flatMap litBytes).length := by
  have : c.lits.toList.flatMap litBytes = (c.lits.toList.take l).flatMap litBytes ++
      (c.lits.toList.drop l).flatMap litBytes := by
    rw [← List.flatMap_append, List.take_append_drop]
  rw [this, List.length_append]; omega

theorem lits_start_lt {c : Compiled} {l : Nat} {lit : Cedarx.Lit} (h : c.lits[l]? = some lit) :
    ((c.lits.toList.take l).flatMap litBytes).length < (c.lits.toList.flatMap litBytes).length := by
  have hls := list_split (lit_get h)
  obtain ⟨r, hr⟩ := litBytes_head lit
  have : (c.lits.toList.flatMap litBytes).length =
      ((c.lits.toList.take l).flatMap litBytes).length + (litBytes lit).length +
        ((c.lits.toList.drop (l + 1)).flatMap litBytes).length := by
    conv_lhs => rw [hls]
    simp [List.flatMap_append]; omega
  rw [this, hr, List.length_cons]; omega

theorem tagOk_of {c : Compiled} {lits tags : alloc.vec.Vec Std.U8}
    (hb : lits.val.map toU8 = c.lits.toList.flatMap litBytes) (hS : ScanTags lits tags c.lits.toList)
    (hsz : (c.lits.toList.flatMap litBytes).length ≤ 2^30) {i : Instr}
    (hk : Decode.LitKind c.lits i) :
    TagOk (seedLits c.lits).2 tags i := by
  have key : ∀ {l : Nat} {lit : Cedarx.Lit}, c.lits[l]? = some lit →
      ∃ t', tags.val[((seedLits c.lits).2[l]!).toNat]? = some t' ∧ toU8 t' = litTag lit := by
    intro l lit hl
    have hlt := (Array.getElem?_eq_some_iff.mp hl).1
    rw [refs_toNat c.lits hsz hlt]
    exact scan_tag_at hb hS (lit_get hl)
  cases i with
  | pushStr l => obtain ⟨s, hs⟩ := hk; exact key hs
  | pushUid l => obtain ⟨u, hs⟩ := hk; exact key hs
  | pushIp l => obtain ⟨n, hs⟩ := hk; exact key hs
  | _ => trivial

theorem jmp_hE_of {c : Compiled} {lits tags : alloc.vec.Vec Std.U8}
    (hb : lits.val.map toU8 = c.lits.toList.flatMap litBytes) (hS : ScanTags lits tags c.lits.toList)
    (hsz : (c.lits.toList.flatMap litBytes).length ≤ 2^30) {vv : Var} {tbl : List (Nat × Nat)} {d : Nat}
    (hk : Decode.LitKind c.lits (.jmpAct vv tbl d)) :
    ∀ e ∈ tbl, ((seedLits c.lits).2[e.1]!).toNat < 2^30 ∧
      ∃ t', tags.val[((seedLits c.lits).2[e.1]!).toNat]? = some t' ∧ toU8 t' = TAG_UID := by
  intro e he
  obtain ⟨u, hu⟩ := hk e he
  have hlt := (Array.getElem?_eq_some_iff.mp hu).1
  rw [refs_toNat c.lits hsz hlt]
  refine ⟨by have := lits_start_lt hu; omega, ?_⟩
  exact scan_tag_at hb hS (lit_get hu)

open KernelProofs.JmpAct KernelProofs.Index in
/-- The keys of every `jmpact` table are in range and strictly increasing, in every arena that
    extends the seeded one. -/
def SortOK (refs : Array Ref) (arena : List UInt8) : Instr → Prop
  | .jmpAct _ tbl _ => ∀ l : alloc.vec.Vec Std.U8, arena <+: l.val.map toU8 →
    ∀ ys : List (Std.U32 × Std.U32 × Std.U32),
      List.Forall₂ (fun e y => toU32 y.1 = ((2 : UInt32) <<< 30) ||| e.1 ∧ y.2.1.val = e.2)
        (tbl.map fun (l, t) => (refs[l]!, t)) ys →
      (∀ y ∈ ys, FpAt l y) →
      ∃ ks, List.Forall₂ (fun r k => KeyIn l r.1 k) ys ks ∧
        ∀ j (h : j + 1 < ks.length), kview ks[j] < kview ks[j + 1]
  | _ => True

set_option maxHeartbeats 0 in
theorem decode_program_complete (hplat : System.Platform.numBits = 64) {c : Compiled}
    (hk : ∀ i ∈ c.instrs.toList, Decode.LitKind c.lits i)
    (hsorted : (c.lits.toList.flatMap litBytes).length ≤ 2^30 → ∀ i ∈ c.instrs.toList,
      SortOK (seedLits c.lits).2 (seedLits c.lits).1.data.data.toList i)
    (hheights : Closed 0 c.instrs.toList (0 + c.instrs.size) (fun _ => False) ∧
      Hw 0 c.instrs.toList (some 0) none)
    {b b' : ByteArray}
    (henc : Wire.encodeProgram b (toPacked c).1 (toPacked c).2 = .ok b')
    {v : alloc.vec.Vec Std.U8} (h : Pre b' v) (hv : v.val.length ≤ 2^30) (pos : Std.Usize)
    (hp : pos.val = b.size) :
    decode.decode_program v pos ⦃ r => ∃ rp q, r = .Ok (rp, q) ∧ q.val = b'.size ⦄ := by
  have HK : DecodeInstr.MkRecHyp := Decode.mkRecHyp
  have hrefs := Decode.refOk_of_litKind hk
  rw [encodeProgram_eq] at henc
  obtain ⟨b1, hb1, henc⟩ := except_bind_ok henc
  obtain ⟨hlt1, rfl⟩ := u32_ok hb1
  obtain ⟨b2, hb2, hr⟩ := except_bind_ok henc
  obtain ⟨hlt2, rfl⟩ := u32_ok hb2
  rw [toPacked_prog] at hr
  rw [toPacked_prog_size] at hlt2 hr
  set A := (toPacked c).2.data
  have h2 : Pre (pushU32 (pushBytes (pushU32 b A.size.toUInt32) A) c.instrs.size.toUInt32) v :=
    h.of_ext (instrsL_ext hr)
  have hA : Pre (pushBytes (pushU32 b A.size.toUInt32) A) v := h2.of_ext (BExt.pushU32 _ _)
  have hlA := hA.size_le
  rw [size_pushBytes, size_pushU32] at hlA
  have hbA := hA.bytes_append
  unfold decode.decode_program
  simp only [with_capacity_eq_new]
  apply WP.spec_bind (rd_word_enc (hA.of_ext (BExt.pushBytes _ _)) pos hp)
  rintro r ⟨alen, p, rfl, halen, hp1⟩
  have halv : alen.val = A.size := by
    rw [toU32_val halen]; exact UInt32.toNat_ofNat_of_lt' hlt1
  rsimp
  step as ⟨alen1, halen1⟩
  have ha1 : alen1.val = A.size := by rw [halen1, U32.cast_Usize_val_eq, halv]
  step as ⟨i1, hi1, hi1'⟩
  ite_else
  step as ⟨p1, hp1'⟩
  apply WP.spec_bind seg_max_spec
  intro smax hsmax
  have hvl : v.length = v.val.length := rfl
  have hAs : A.size ≤ 2^30 := by omega
  ite_else
  have hkr : decode.KEYS_ROOM.val = 64 := by unfold decode.KEYS_ROOM; rfl
  step as ⟨cap, hcap⟩
  apply WP.spec_bind (push_bytes_spec (alloc.vec.Vec.new Std.U8) v p alen1
    (by scalar_tac) (by simp [alloc.vec.Vec.length]; scalar_tac))
  intro lits hlits
  have hlitsA : lits.val.map toU8 = A.data.toList := by
    rw [hlits]; simp only [alloc.vec.Vec.new]
    rw [ha1, hp1]
    have := hbA
    rw [size_pushU32] at this
    simpa using this
  have hll : lits.length ≤ 2^30 := by
    have := congrArg List.length hlitsA
    simp [ByteArray.size_data] at this
    simp only [alloc.vec.Vec.length]; omega
  have harena : lits.val.map toU8 = c.lits.toList.flatMap litBytes := by
    rw [hlitsA]; exact (DecodeLits.seedLits_toList c.lits rfl).1
  have hsz : (c.lits.toList.flatMap litBytes).length ≤ 2^30 := by
    have := congrArg List.length harena
    simp only [List.length_map] at this
    have h3 : lits.length = lits.val.length := rfl
    omega
  apply WP.spec_bind (scan_lits_complete hplat lits c.lits.toList harena hll)
  rintro r ⟨tags, rfl, htl, hS⟩
  rsimp
  have hsz1 := instrsL_size hr
  simp only [List.length_map, Array.length_toList, size_pushU32] at hsz1
  have hle := h.size_le
  have hinstr : c.instrs.size ≤ 2^30 := by
    simp only [size_pushBytes, size_pushU32] at hsz1
    omega
  apply WP.spec_bind (rd_count_complete h2 p1 (by rw [hp1', hp1, ha1, size_pushBytes, size_pushU32])
    (by rw [UInt32.toNat_ofNat_of_lt' hlt2]; simp only [size_pushBytes, size_pushU32] at hsz1 ⊢; omega))
  rintro r ⟨n, p2, rfl, hn, hp2⟩
  rsimp
  have hn' : n.val = c.instrs.size := by rw [hn]; exact UInt32.toNat_ofNat_of_lt' hlt2
  rw [decode_instrs_eq _ _ _ _ _ (by
    have := h2.size_le; rw [hp2]; simp only [size_pushU32] at this ⊢; omega)]
  have htagAll : ∀ x ∈ c.instrs.toList, TagOk (seedLits c.lits).2 tags x :=
    fun x hx => tagOk_of harena hS hsz (hk x hx)
  have hjmpAll : ∀ x ∈ c.instrs.toList, ∀ l : alloc.vec.Vec Std.U8, lits.val <+: l.val →
      JmpOK (seedLits c.lits).2 tags l x := by
    intro x hx l hl
    cases x with
    | jmpAct vv tbl d =>
      refine ⟨jmp_hE_of harena hS hsz (hk _ hx), ?_⟩
      have := hsorted hsz _ hx
      simp only [SortOK] at this
      have hl' := hl.map toU8
      rw [hlitsA] at hl'
      exact this l hl'

    | _ => trivial
  apply WP.spec_bind (decode_instrs_loop_complete hplat HK (seedLits c.lits).2 v tags hv
    c.instrs.toList [] _ b' _ lits p2 0#usize n (by simpa [toPacked_prog] using hr) h
    (by rw [hp2, size_pushU32]) (by rw [hn']; simp) (by simp [alloc.vec.Vec.length]) hrefs
    (by
      have := congrArg List.length hlitsA
      simp only [List.length_map, Array.length_toList, ByteArray.size_data] at this
      rw [this]; simp only [hp2, size_pushBytes, size_pushU32]; omega)
    (by simp) htagAll hjmpAll)
  rintro ⟨r, lits1⟩ ⟨ops, p3, rfl, hp3, hpre, hlen1, hrel⟩
  rsimp
  simp only [size_pushU32, size_pushBytes] at hlen1
  have hlA' : lits.val.length = A.size := by
    have := congrArg List.length hlitsA
    simpa [ByteArray.size_data] using this
  have hl1' : lits1.length ≤ 2^30 := by
    have : lits1.length = lits1.val.length := rfl
    simp only [size_pushBytes, size_pushU32] at hsz1
    omega
  have hnot : ¬ lits1.len > smax := by
    intro hgt
    have h1 : smax.val < (alloc.vec.Vec.len lits1).val := hgt
    have h2 : (alloc.vec.Vec.len lits1).val = lits1.val.length := by simp [alloc.vec.Vec.len]
    have h3 : lits1.length = lits1.val.length := rfl
    omega
  simp only [hnot, ↓reduceIte]
  have hrel : List.Forall₂ (OpR (litAddrs (seedLits c.lits).2) lits1) c.instrs.toList ops.val := hrel
  have hlen : c.instrs.toList.length = ops.val.length := hrel.length_eq
  have hsim : ∀ (pc : Nat) (i : Instr) (op : prog.Op), c.instrs.toList[pc]? = some i →
      ops.val[pc]? = some op → OpRel lits1 (litAddrs (seedLits c.lits).2) i op := by
    intro pc i op hi hop
    obtain ⟨hpc, rfl⟩ := List.getElem?_eq_some_iff.mp hi
    obtain ⟨hpc', rfl⟩ := List.getElem?_eq_some_iff.mp hop
    exact (List.forall₂_iff_get.mp hrel).2 pc hpc hpc' lits1 (List.prefix_refl _) hl1'
  have hn : ops.val.length < Heights.NOH := by
    unfold Heights.NOH
    simp only [Array.length_toList] at hlen
    omega
  have hpos : 0 < c.instrs.toList.length := by
    by_contra hz
    have h0 : c.instrs.toList.length = 0 := by omega
    obtain ⟨H, h0', hend, -⟩ := hheights.2
    simp only [h0, Nat.add_zero] at hend
    rw [h0'] at hend
    cases hend
  obtain ⟨hcl, hhw⟩ := hheights
  apply WP.spec_bind (HVerify.verify_accepts lits1 hsim hlen hn hpos (by simpa using hcl)
    (by simpa using hhw))
  rintro r ⟨prog, rfl⟩
  rsimp
  exact ⟨_, _, rfl, hp3⟩

end KernelProofs.DecodeProgComplete
