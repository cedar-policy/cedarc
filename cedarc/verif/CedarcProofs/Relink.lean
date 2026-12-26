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

import CedarcProofs.SchemaDecode
import CedarcSpec.Exec.Relink

/-!
# Relink: reading the compiled policy set

Refinement of the readers of `kernel/src/relink.rs` against `CedarcSpec/Exec/Relink.lean:97-237`:
`rd_effect`, `rd_test`, `rd_kind`, `rd_policy`, `rd_sections` (a loop against the recursion
`rdSections`), `rd_template`, `rd_row`, `rd_rows`, `rd_links`, `header_links_ok`, `rd_split`,
`split_policy_set`, `extract_range`, `rd_sigs` (a loop against `rdSigs`), `rd_types_entry`,
`rd_types_entries` (against `mapM` in `R`) and `decode_link_types`.

The readers of `Relink.lean` are private; `rl% f` names `f` and `rl_unfold f` unfolds it.
-/

open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedar.Spec
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace CedarcProofs

open Lean Elab Meta in
private def rlN (i : Lean.Name) : Lean.Name :=
  (Lean.Name.mkNum `_private.CedarcSpec.Exec.Relink 0) ++ `Cedarc ++ i

open Lean Elab Meta in
elab "rl%" i:ident : term => return mkConst (rlN i.getId)

open Lean Elab Tactic in
elab "rl_unfold" i:ident : tactic => do
  evalTactic (← `(tactic| unfold $(mkIdent (rlN i.getId)):ident))

open Lean Elab Tactic in
elab "rl_rw" i:ident : tactic => do
  evalTactic (← `(tactic| rw [$(mkIdent (rlN i.getId ++ `eq_def)):ident]))

/-! ### Relations -/

def RRawTemplate (t : cedarc_kernel.relink.RawTemplate) (t' : RawTemplate) : Prop :=
  RStr t.id t'.id ∧ absEffect t.effect = t'.effect ∧ absSlotTest t.ptest = t'.ptest ∧
    absSlotTest t.rtest = t'.rtest ∧ RBytes t.block t'.block

def RRawLinks (l : cedarc_kernel.relink.RawLinks) (l' : RawLinks) : Prop :=
  RBytes l.digest l'.digest ∧ List.Forall₂ RRawTemplate l.templates.val l'.templates ∧
    List.Forall₂ RPLink l.rows.val l'.rows ∧ RBytes l.forbids l'.forbids

def RSplit (s : cedarc_kernel.relink.Split) (s' : Split) : Prop :=
  RMetadata s.md s'.md ∧ List.Forall₂ RHeader s.policies.val s'.policies ∧
    absProgKind s.kind = s'.kind ∧ RBytes s.prog s'.prog ∧ RRawLinks s.links s'.links

/-- A signature: its entity types. -/
def RSig (s : alloc.vec.Vec cedarc_kernel.types.Name) (s' : List EntityType) : Prop :=
  List.Forall₂ RName s.val s'

/-- An entry of the link types section: the slot ids and the signatures of a template. -/
def RTypesEntry (e : alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name))
    (e' : List SlotID × List (List EntityType)) : Prop :=
  List.Forall₂ RStr e.1.val e'.1 ∧ List.Forall₂ RSig e.2.val e'.2

/-! ### Codes -/

theorem rd_effect_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.rd_effect b) ((rl% rdEffect) b') (fun x y => absEffect x = y) := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_effect at h
  rok h c q1 hc
  obtain ⟨y, hy, rfl⟩ := read_u8_rel hb p c q1 hc
  split at h
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.permit, ?_, rfl⟩
    rl_unfold rdEffect
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.forbid, ?_, rfl⟩
    rl_unfold rdEffect
    rw [run_bind_ok hy]
    rfl
  · simp at h

theorem rd_test_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.rd_test b) ((rl% rdTest) b') (fun x y => absSlotTest x = y) := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_test at h
  rok h c q1 hc
  obtain ⟨y, hy, rfl⟩ := read_u8_rel hb p c q1 hc
  split at h
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.none, ?_, rfl⟩
    rl_unfold rdTest
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.eq, ?_, rfl⟩
    rl_unfold rdTest
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.mem, ?_, rfl⟩
    rl_unfold rdTest
    rw [run_bind_ok hy]
    rfl
  · simp at h

theorem rd_kind_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.rd_kind b) ((rl% rdKind) b') (fun x y => absProgKind x = y) := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_kind at h
  rok h c q1 hc
  obtain ⟨y, hy, rfl⟩ := read_u8_rel hb p c q1 hc
  split at h
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.full, ?_, rfl⟩
    rl_unfold rdKind
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.decision, ?_, rfl⟩
    rl_unfold rdKind
    rw [run_bind_ok hy]
    rfl
  · simp at h

theorem test_count_ok {t : cedarc_kernel.bytecode.SlotTest} {n : Usize}
    (h : cedarc_kernel.relink.test_count t = ok n) : n.val = (rl% testCount) (absSlotTest t) := by
  unfold cedarc_kernel.relink.test_count at h
  cases t <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem slot_count_ok {t u : cedarc_kernel.bytecode.SlotTest} {n : Usize}
    (h : cedarc_kernel.relink.slot_count t u = ok n) :
    n.val = (rl% testCount) (absSlotTest t) + (rl% testCount) (absSlotTest u) := by
  unfold cedarc_kernel.relink.slot_count at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨j, hj, h⟩ := bind_eq_ok h
  rw [uadd_ok h, test_count_ok hi, test_count_ok hj]

theorem rd_policy_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.rd_policy b) ((rl% rdPolicy) b') RHeader := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_policy at h
  rok h id q1 h1
  obtain ⟨id', h1', r1⟩ := read_str_rel hb p id q1 h1
  rok h e q2 h2
  obtain ⟨e', h2', r2⟩ := rd_effect_rel hb q1 e q2 h2
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨(id', e'), ?_, r1, r2⟩
  rl_unfold rdPolicy
  rw [run_bind_ok h1', run_bind_ok h2']
  rfl

theorem rd_policy_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.RdPolicy.Insts.Cedarc_kernelReadRdPairVecU8Effect.rd () b)
      ((rl% rdPolicy) b') RHeader :=
  rd_policy_rel hb

/-! ### Sections -/

theorem u32_run_lt {b : ByteArray} {p q y : Nat} (h : (u32 b).run p = .ok (y, q)) : y < 2 ^ 32 := by
  simp only [StateT.run, u32] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rw [← h.1]; exact UInt32.toNat_lt _
  · simp at h

/-- A `u32` of the Rust code against a `UInt32` of the Lean code, by their bit vectors. -/
theorem u32_eq_iff {x c : Std.U32} {w c' : UInt32} (hx : x.bv = w.toBitVec) (hc : c.bv = c'.toBitVec) :
    (x = c) ↔ (w = c') := by
  constructor
  · intro e; subst e; exact UInt32.toBitVec_inj.mp (hx.symm.trans hc)
  · intro e; subst e; exact UScalar.eq_of_val_eq (by
      have := congrArg BitVec.toNat (hx.trans hc.symm); simpa using this)

theorem cast_u32_bv {id : Usize} {y : Nat} (hy : id.val = y) (_hlt : y < 2 ^ 32) :
    (UScalar.cast .U32 id).bv = y.toUInt32.toBitVec := by
  apply BitVec.eq_of_toNat_eq
  have e1 : (UScalar.cast .U32 id).bv.toNat = (UScalar.cast .U32 id).val := rfl
  rw [e1, UScalar.cast_val_eq]
  simp only [UInt32.toNat_toBitVec, Nat.toUInt32_eq, UInt32.toNat_ofNat', hy]
  simp [UScalarTy.numBits]

theorem rd_sections_loop_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') (n : Usize) :
    ∀ (k : Nat) (ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)) lsec (last q i : Usize) ss' ls' q',
      n.val - i.val = k →
      cedarc_kernel.relink.rd_sections_loop b n ss lsec last q i = ok (.Ok ((ss', ls'), q')) →
      ∃ ys l zs, ((rl% rdSections) b' k last.val).run q.val = .ok ((ys, l), q'.val) ∧
        ss'.val = ss.val ++ zs ∧ List.Forall₂ RSection zs ys ∧
        (lsec = none → ROpt RBytes ls' l) ∧ (∀ l0, lsec = some l0 → ls' = some l0) := by
  intro k
  induction k with
  | zero =>
    intro ss lsec last q i ss' ls' q' hk h
    rw [cedarc_kernel.relink.rd_sections_loop.eq_1] at h
    split at h
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := h
      refine ⟨[], none, [], ?_, by simp, .nil, fun e => ?_, fun _ e => e⟩
      · rl_unfold rdSections; rfl
      · subst e; trivial
  | succ k ih =>
    intro ss lsec last q i ss' ls' q' hk h
    rw [cedarc_kernel.relink.rd_sections_loop.eq_1] at h
    split at h
    swap
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega
    rok h id q1 h1
    obtain ⟨id', h1', r1⟩ := read_u32_rel hb q id q1 h1
    rok h len q2 h2
    obtain ⟨len', h2', r2⟩ := read_u32_rel hb q1 len q2 h2
    rok h s q3 h3
    obtain ⟨s', h3', r3⟩ := read_bytes_rel hb len q2 s q3 h3
    split at h
    · simp at h
    rename_i hle
    have hle' : ¬ id' ≤ last.val := by
      intro e; apply hle; rw [UScalar.le_equiv]; omega
    have hlt := u32_run_lt h1'
    obtain ⟨id32, hid, h⟩ := bind_eq_ok h
    simp only [lift, Result.ok.injEq] at hid
    subst hid
    have hbv := cast_u32_bv r1 hlt
    have hpre : ((rl% rdSections) b' (k + 1) last.val).run q.val =
        (if id'.toUInt32 == Wire.sectionLinks then do
          let (ss, _) ← (rl% rdSections) b' k id'
          pure (ss, some s')
        else if id'.toUInt32 &&& Wire.sectionCritical != 0 then
          throw s!"unknown critical section {id'} at byte {q.val}"
        else do
          let (ss, l) ← (rl% rdSections) b' k id'
          pure ((id'.toUInt32, s') :: ss, l)).run q3.val := by
      rl_rw rdSections
      dsimp only
      rw [r2] at h3'
      rw [run_bind_ok (run_get _), run_bind_ok h1', run_bind_ok h2', run_bind_ok h3']
      simp only [hle', ↓reduceIte]
    split at h
    · rename_i hsl
      have hsl' : id'.toUInt32 = Wire.sectionLinks :=
        (u32_eq_iff hbv (by simp [cedarc_kernel.wire.SECTION_LINKS, Wire.sectionLinks])).mp hsl
      obtain ⟨v, hv, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have ei := add1_eq_ok hi1
      obtain ⟨ys, l, zs, hr, hss, hf, hn, hs⟩ := ih ss (some v) id q3 i1 ss' ls' q' (by omega) h
      refine ⟨ys, some s', zs, ?_, hss, hf, fun e => ?_, fun l0 e => ?_⟩
      · rw [hpre]
        simp only [hsl', beq_self_eq_true, ↓reduceIte]
        rw [r1] at hr
        rw [run_bind_ok hr]
        rfl
      · subst e
        simp only [Result.ok.injEq] at hv; subst hv
        rw [hs s rfl]; exact r3
      · subst e
        simp only [Result.ok.injEq] at hv; subst hv
        exact hs _ rfl
    · rename_i hsl
      have hsl' : ¬ id'.toUInt32 = Wire.sectionLinks := fun e =>
        hsl ((u32_eq_iff hbv (by simp [cedarc_kernel.wire.SECTION_LINKS, Wire.sectionLinks])).mpr e)
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      simp only [lift, Result.ok.injEq] at hi1
      subst hi1
      split at h
      · simp at h
      rename_i hc
      have hc' : ¬ (id'.toUInt32 &&& Wire.sectionCritical != 0) = true := by
        intro e
        apply hc
        have e' : id'.toUInt32 &&& Wire.sectionCritical ≠ 0 := by simpa using e
        simp only [bne_iff_ne, ne_eq]
        intro e2
        apply e'
        apply UInt32.toBitVec_inj.mp
        have := congrArg UScalar.bv e2
        simp only [UScalar.bv_and, hbv] at this
        rw [UInt32.toBitVec_and]
        simpa [cedarc_kernel.wire.SECTION_CRITICAL, Wire.sectionCritical] using this
      obtain ⟨ss1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
      have ei := add1_eq_ok hi2
      obtain ⟨ys, l, zs, hr, hss, hf, hn, hs⟩ := ih ss1 lsec id q3 i2 ss' ls' q' (by omega) h
      refine ⟨(id'.toUInt32, s') :: ys, l, (UScalar.cast .U32 id, s) :: zs, ?_, ?_, .cons ⟨hbv, r3⟩ hf, hn, hs⟩
      · rw [hpre]
        simp only [hsl', beq_iff_eq, ↓reduceIte, hc', Bool.false_eq_true]
        rw [r1] at hr
        rw [run_bind_ok hr]
        rfl
      · rw [hss, push_eq_ok hs1]; simp

/-! ### Templates, rows, the links section -/

theorem rd_template_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.rd_template b) ((rl% rdTemplate) b') RRawTemplate := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_template at h
  rok h id q1 h1
  obtain ⟨id', h1', r1⟩ := read_str_rel hb p id q1 h1
  rok h e q2 h2
  obtain ⟨e', h2', r2⟩ := rd_effect_rel hb q1 e q2 h2
  rok h pt q3 h3
  obtain ⟨pt', h3', r3⟩ := rd_test_rel hb q2 pt q3 h3
  rok h rt q4 h4
  obtain ⟨rt', h4', r4⟩ := rd_test_rel hb q3 rt q4 h4
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  have ek := slot_count_ok hk
  split at h
  · simp at h
  rename_i hk0
  have hk0' : ¬ (rl% testCount) pt' + (rl% testCount) rt' = 0 := by
    rw [← r3, ← r4, ← ek]; intro e0; exact hk0 (UScalar.eq_of_val_eq (by simpa using e0))
  rok h n q5 h5
  obtain ⟨n', h5', r5⟩ := read_u32_rel hb q4 n q5 h5
  rok h blk q6 h6
  obtain ⟨blk', h6', r6⟩ := read_bytes_rel hb n q5 blk q6 h6
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨{ id := id', effect := e', ptest := pt', rtest := rt', block := blk' }, ?_,
    r1, r2, r3, r4, r6⟩
  rw [r5] at h6'
  rl_unfold rdTemplate
  rw [run_bind_ok h1', run_bind_ok h2', run_bind_ok h3', run_bind_ok h4']
  simp only [hk0', ↓reduceIte]
  rw [run_bind_ok h5', run_bind_ok h6']
  rfl

theorem rd_template_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.RdTemplate.Insts.Cedarc_kernelReadRdRawTemplate.rd () b)
      ((rl% rdTemplate) b') RRawTemplate :=
  rd_template_rel hb

theorem rd_row_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') :
    RdOk (cedarc_kernel.relink.rd_row b ts) ((rl% rdRow) b' ts') RPLink := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_row at h
  rok h id q1 h1
  obtain ⟨id', h1', r1⟩ := read_str_rel hb p id q1 h1
  rok h i q2 h2
  obtain ⟨i', h2', r2⟩ := read_u32_rel hb q1 i q2 h2
  subst r2
  split at h
  swap
  · simp at h
  rename_i hi
  rw [usize_lt_len] at hi
  obtain ⟨t, ht1, h⟩ := bind_eq_ok h
  obtain ⟨_, rfl⟩ := index_eq_ok ht1
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  have ek := slot_count_ok hk
  rok h uids q3 h3
  obtain ⟨uids', h3', r3⟩ := read_items_rel _ () b _ _ (rd_uid_inst_rel hb) k q2 uids q3 h3
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hlen := ht.length_eq
  have hi' : i.val < ts'.length := by omega
  have hrt := ht.get hi (by omega)
  simp only [List.get_eq_getElem] at hrt
  obtain ⟨-, -, hp, hr, -⟩ := hrt
  refine ⟨{ id := id', tpl := i.val, uids := uids' }, ?_, r1, rfl, r3⟩
  rw [ek] at h3'
  rl_unfold rdRow
  rw [run_bind_ok h1', run_bind_ok h2']
  simp only [List.getElem?_eq_getElem hi']
  rw [← hp, ← hr]
  rw [run_bind_ok h3']
  rfl

theorem rd_rows_loop_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') (n : Usize) :
    ∀ (k : Nat) (out : alloc.vec.Vec cedarc_kernel.bytecode.PLink) (q0 i : Usize) v q,
      n.val - i.val = k →
      cedarc_kernel.relink.rd_rows_loop b ts n out q0 i = ok (.Ok (v, q)) →
      ∃ ys zs, (items ((rl% rdRow) b' ts') k).run q0.val = .ok (zs, q.val) ∧ v.val = out.val ++ ys ∧
        List.Forall₂ RPLink ys zs := by
  intro k
  induction k with
  | zero =>
    intro out q0 i v q hk h
    rw [cedarc_kernel.relink.rd_rows_loop.eq_1] at h
    split at h
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], [], rfl, by simp, .nil⟩
  | succ k ih =>
    intro out q0 i v q hk h
    rw [cedarc_kernel.relink.rd_rows_loop.eq_1] at h
    split at h
    · rok h x r1 ha
      obtain ⟨out1, ho, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      have e1 := add1_eq_ok hi1
      obtain ⟨y, hy, hxy⟩ := rd_row_rel hb ht q0 x r1 ha
      obtain ⟨ys, zs, hz, hv, hf2⟩ := ih out1 r1 i1 v q (by omega) h
      refine ⟨x :: ys, y :: zs, ?_, ?_, .cons hxy hf2⟩
      · simp only [items]
        rw [run_bind_ok hy, run_bind_ok hz]
        rfl
      · rw [hv, push_eq_ok ho]; simp
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega

theorem rd_rows_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') (n : Usize) :
    RdOk (cedarc_kernel.relink.rd_rows b ts n) (items ((rl% rdRow) b' ts') n.val)
      (fun v l => List.Forall₂ RPLink v.val l) := by
  intro p v q h
  obtain ⟨ys, zs, hz, hv, hf⟩ := rd_rows_loop_rel hb ht n n.val _ p 0#usize v q (by simp) h
  exact ⟨zs, hz, by simpa using hv ▸ hf⟩

theorem rest_len_ok {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {p n : Usize}
    (h : cedarc_kernel.relink.rest_len b p = ok n) : n.val = b'.size - p.val := by
  unfold cedarc_kernel.relink.rest_len at h
  dsimp only at h
  have hsz := rbytes_size hb
  split at h
  · rename_i hp
    have := usub_ok h
    simp only [len_val] at this
    omega
  · rename_i hp
    simp only [Result.ok.injEq] at h; subst h
    have hp' : ¬ p.val ≤ b.val.length := by
      intro e; apply hp; rw [UScalar.le_equiv]; simpa using e
    simp; omega

theorem rbytes_empty : RBytes (alloc.vec.Vec.new Std.U8) ByteArray.empty := rfl

theorem rd_links_rel {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    (kind : cedarc_kernel.bytecode.Kind) (np : Usize) :
    RdOk (cedarc_kernel.relink.rd_links s kind np) ((rl% rdLinks) s' (absProgKind kind) np.val)
      RRawLinks := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_links at h
  rok h d q1 h1
  obtain ⟨d', h1', r1⟩ := read_bytes_rel hs _ p d q1 h1
  rok h nt q2 h2
  obtain ⟨nt', h2', r2⟩ := read_u32_rel hs q1 nt q2 h2
  subst r2
  split at h
  · simp at h
  rename_i hnt
  have hnt' : ¬ nt.val = 0 := by
    intro e; apply hnt; apply UScalar.eq_of_val_eq; simpa using e
  rok h ts q3 h3
  obtain ⟨ts', h3', r3⟩ := read_items_rel _ () s _ _ (rd_template_inst_rel hs) nt q2 ts q3 h3
  rok h nl q4 h4
  obtain ⟨nl', h4', r4⟩ := read_u32_rel hs q3 nl q4 h4
  subst r4
  split at h
  · simp at h
  rename_i hnl
  have hnl' : ¬ nl.val > np.val := by
    intro e; apply hnl; rw [GT.gt, UScalar.lt_equiv]; omega
  rok h rows q5 h5
  obtain ⟨rows', h5', r5⟩ := rd_rows_rel hs r3 nl q4 rows q5 h5
  rok h fb q6 h6
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  have hd : cedarc_kernel.wire.HASH_SIZE.val = Wire.hashSize := by
    simp [cedarc_kernel.wire.HASH_SIZE, Wire.hashSize]
  rw [hd] at h1'
  have pre : ((rl% rdLinks) s' (absProgKind kind) np.val).run p.val =
      ((match absProgKind kind with
        | .full => do
          atEnd s'
          let forbids ← pure ByteArray.empty
          pure ({ digest := d', templates := ts', rows := rows', forbids } : RawLinks)
        | .decision => do
          let p ← get
          let forbids ← bytes s' (s'.size - p)
          pure ({ digest := d', templates := ts', rows := rows', forbids } : RawLinks)) : R RawLinks).run q5.val := by
    rl_unfold rdLinks
    rw [run_bind_ok h1', run_bind_ok h2']
    simp only [hnt', ↓reduceIte]
    rw [run_bind_ok h3', run_bind_ok h4']
    simp only [hnl', ↓reduceIte]
    rw [run_bind_ok h5']
    rfl
  unfold cedarc_kernel.relink.rd_forbids at h6
  cases kind with
  | Full =>
    dsimp only at h6
    rok h6 u q7 h7
    obtain ⟨u', h7', -⟩ := read_at_end_rel hs q5 u q7 h7
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h6
    obtain ⟨rfl, rfl⟩ := h6
    refine ⟨{ digest := d', templates := ts', rows := rows', forbids := ByteArray.empty }, ?_,
      r1, r3, r5, rbytes_empty⟩
    rw [pre]
    simp only [absProgKind]
    rw [run_bind_ok h7']
    rfl
  | Decision =>
    dsimp only at h6
    obtain ⟨n, hn, h6⟩ := bind_eq_ok h6
    have en := rest_len_ok hs hn
    obtain ⟨fb', h6', r6⟩ := read_bytes_rel hs n q5 fb q6 h6
    refine ⟨{ digest := d', templates := ts', rows := rows', forbids := fb' }, ?_, r1, r3, r5, r6⟩
    rw [pre]
    simp only [absProgKind]
    rw [run_bind_ok (run_get _)]
    rw [en] at h6'
    rw [run_bind_ok h6']
    rfl

/-! ### The header test and the split -/

theorem row_effect_ok {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') {r : cedarc_kernel.bytecode.PLink} {r' : PLink}
    (hr : RPLink r r') {e : cedarc_kernel.types.Effect}
    (h : cedarc_kernel.relink.row_effect ts r = ok e) : absEffect e = (rl% rowEffect) ts' r' := by
  unfold cedarc_kernel.relink.row_effect at h
  dsimp only at h
  have hlen := ht.length_eq
  obtain ⟨-, htpl, -⟩ := hr
  rl_unfold rowEffect
  split at h
  · rename_i hi
    rw [usize_lt_len] at hi
    obtain ⟨t, ht1, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok ht1
    rw [clone_effect_ok _ _ h]
    have hrt := ht.get hi (by omega)
    simp only [List.get_eq_getElem] at hrt
    rw [← htpl, List.getElem?_eq_getElem (by omega)]
    exact hrt.2.1
  · rename_i hi
    rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h; subst h
    rw [← htpl, List.getElem?_eq_none (by omega)]
    rfl

theorem effect_eq_ok {a c : cedarc_kernel.types.Effect} {r : Bool}
    (h : cedarc_kernel.relink.effect_eq a c = ok r) : r = true → a = c := by
  unfold cedarc_kernel.relink.effect_eq at h
  cases a <;> cases c <;> simp at h <;> simp [← h]

theorem nat_sub_ok {a c r : Usize} (h : cedarc_kernel.relink.nat_sub a c = ok r) : r.val = a.val - c.val := by
  unfold cedarc_kernel.relink.nat_sub at h
  split at h
  · have := usub_ok h
    rename_i hle
    rw [UScalar.le_equiv] at hle
    omega
  · rename_i hle
    rw [UScalar.le_equiv] at hle
    simp only [Result.ok.injEq] at h; subst h
    simp; omega

theorem header_links_ok_loop_ok
    {P : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {v : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate v.val ts')
    {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') (ns : Usize) :
    ∀ (k : Nat) (ok0 : Bool) (j : Usize), rows.val.length - j.val = k →
      cedarc_kernel.relink.header_links_ok_loop P v rows ns ok0 j = ok true →
      ok0 = true ∧ ∀ m, j.val ≤ m → ∀ (hm : m < rows.val.length) (hp : ns.val + m < P.val.length),
        P.val[ns.val + m].1.val = rows.val[m].id.val ∧
        absEffect P.val[ns.val + m].2 = (rl% rowEffect) ts' (rows'[m]'(hr.length_eq ▸ hm)) := by
  intro k
  induction k with
  | zero =>
    intro ok0 j hk h
    rw [cedarc_kernel.relink.header_links_ok_loop.eq_1] at h
    split at h
    · rename_i hok
      dsimp only at h
      split at h
      · rename_i hj; rw [usize_lt_len] at hj; omega
      · simp only [Result.ok.injEq] at h
        exact ⟨hok, fun m hm hm' => by omega⟩
    · simp only [Result.ok.injEq] at h; subst h; simp_all
  | succ k ih =>
    intro ok0 j hk h
    rw [cedarc_kernel.relink.header_links_ok_loop.eq_1] at h
    split at h
    swap
    · simp only [Result.ok.injEq] at h; subst h; simp_all
    rename_i hok
    dsimp only at h
    split at h
    swap
    · rename_i hj; rw [usize_lt_len] at hj; omega
    rename_i hj
    rw [usize_lt_len] at hj
    obtain ⟨pr, hpr, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hpr
    obtain ⟨e, he, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have ei1 := uadd_ok hi1
    obtain ⟨⟨v2, e2⟩, hv2, h⟩ := bind_eq_ok h
    obtain ⟨hi1', hv2'⟩ := index_eq_ok hv2
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    obtain ⟨ok2, hok2, h⟩ := bind_eq_ok h
    obtain ⟨j1, hj1, h⟩ := bind_eq_ok h
    have ej1 := add1_eq_ok hj1
    obtain ⟨hok2', hall⟩ := ih ok2 j1 (by omega) h
    subst hok2'
    refine ⟨hok, fun m hm hm' hp => ?_⟩
    rcases Nat.eq_or_lt_of_le hm with e0 | e0
    · subst e0
      have hP : P.val[ns.val + j.val] = (v2, e2) := by
        rw [hv2']; simp only [ei1]
      split at hok2
      · rename_i hc'
        obtain ⟨⟨v3, e3⟩, hv3, hok2⟩ := bind_eq_ok hok2
        obtain ⟨_, hv3'⟩ := index_eq_ok hv3
        have hee := effect_eq_ok hok2 rfl
        have hP3 : P.val[ns.val + j.val] = (v3, e3) := by
          rw [hv3']; simp only [ei1]
        refine ⟨?_, ?_⟩
        · rw [hP]; exact (bytes_eq_ok _ _ _ hc).mp hc'
        · rw [hP3]
          simp only
          rw [hee]
          exact row_effect_ok ht (hr.get hj (by rw [← hr.length_eq]; exact hj)) he
      · simp at hok2
    · exact hall m (by omega) hm' hp

theorem header_links_ok_ok
    {P : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)} {P' : List (PolicyID × Effect)}
    (hP : List.Forall₂ RHeader P.val P') {ls : cedarc_kernel.relink.RawLinks} {ls' : RawLinks}
    (hl : RRawLinks ls ls') (h : cedarc_kernel.relink.header_links_ok P ls = ok true) :
    (P'.drop (P'.length - ls'.rows.length) ==
      ls'.rows.map (fun r => (r.id, (rl% rowEffect) ls'.templates r))) = true := by
  obtain ⟨-, ht, hr, -⟩ := hl
  unfold cedarc_kernel.relink.header_links_ok at h
  obtain ⟨ns, hns, h⟩ := bind_eq_ok h
  have ens := nat_sub_ok hns
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  have ei3 := usub_ok hi3
  simp only [len_val] at ens ei3
  dsimp only at h
  split at h
  · simp at h
  rename_i hne
  have hne' : i3.val = ls.rows.val.length := by
    simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hne
    have := congrArg UScalar.val hne; simpa using this
  obtain ⟨-, hall⟩ := header_links_ok_loop_ok ht hr ns _ true 0#usize rfl h
  have hPl := hP.length_eq
  have hRl := hr.length_eq
  rw [beq_iff_eq]
  apply List.ext_getElem
  · simp; omega
  · intro m h1 h2
    simp only [List.length_map] at h2
    have hm : m < ls.rows.val.length := by omega
    have hp : ns.val + m < P.val.length := by omega
    obtain ⟨e1, e2⟩ := hall m (by simp) hm hp
    have hh := hP.get hp (by omega)
    simp only [List.get_eq_getElem] at hh
    obtain ⟨hs1, hs2⟩ := hh
    have hrr := hr.get hm (by omega)
    simp only [List.get_eq_getElem] at hrr
    have hidx : P'.length - ls'.rows.length + m = ns.val + m := by omega
    simp only [List.getElem_drop, List.getElem_map, hidx]
    rw [Prod.ext_iff]
    refine ⟨(RStr_eq hs1 hrr.1).mp (by rw [e1]), ?_⟩
    rw [← hs2]
    exact e2

theorem cepa_magic_ok {m : alloc.vec.Vec Std.U8} (h : cedarc_kernel.relink.cepa_magic = ok m) :
    m.val.map toU8 = "CEPA".toUTF8.data.toList := by
  unfold cedarc_kernel.relink.cepa_magic at h
  obtain ⟨m1, h1, h⟩ := bind_eq_ok h
  obtain ⟨m2, h2, h⟩ := bind_eq_ok h
  obtain ⟨m3, h3, h⟩ := bind_eq_ok h
  rw [push_eq_ok h, push_eq_ok h3, push_eq_ok h2, push_eq_ok h1]
  decide

theorem lift_run'_ok {α : Type} {x : R α} {a : α} {q : Nat} (h : x.run 0 = .ok (a, q)) (p : Nat) :
    (StateT.lift (x.run' 0) : R α).run p = .ok (a, p) := by
  simp only [StateT.run'] at *
  simp only [StateT.run, StateT.lift] at *
  rw [h]
  rfl

theorem rd_split_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.rd_split b) ((rl% rdSplit) b') RSplit := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_split at h
  rok h m q1 hm
  obtain ⟨m', hm', rm⟩ := read_bytes_rel hb 4#usize p m q1 hm
  obtain ⟨cm, hcm, h⟩ := bind_eq_ok h
  obtain ⟨bm, hbm, h⟩ := bind_eq_ok h
  split at h
  swap
  · simp at h
  rename_i hbm'
  subst hbm'
  have e1 := (bytes_eq_ok _ _ _ hbm).mp rfl
  have hmagic : (m'.data == "CEPA".toUTF8.data) = true := by
    have : m'.data = "CEPA".toUTF8.data := by
      apply Array.ext'
      have rm' : m.val.map toU8 = m'.data.toList := rm
      rw [← rm', e1, cepa_magic_ok hcm]
    simp [this]
  rok h v q2 hv
  obtain ⟨v', hv', rv⟩ := read_u32_rel hb q1 v q2 hv
  obtain ⟨iv, hiv, h⟩ := bind_eq_ok h
  simp only [lift, Result.ok.injEq] at hiv
  subst hiv
  split at h
  swap
  · simp at h
  rename_i hver
  have hver' : (v' == Wire.version.toNat) = true := by
    rw [← rv, hver]; simp [cedarc_kernel.wire.VERSION, Wire.version]
  rok h hash q3 hh
  obtain ⟨hash', hh', rh⟩ := read_bytes_rel hb _ q2 hash q3 hh
  rok h sid q4 hs
  obtain ⟨sid', hs', rs⟩ := read_bytes_rel hb _ q3 sid q4 hs
  have hd : cedarc_kernel.wire.HASH_SIZE.val = Wire.hashSize := by
    simp [cedarc_kernel.wire.HASH_SIZE, Wire.hashSize]
  rw [hd] at hh' hs'
  have h4 : (4#usize : Usize).val = 4 := by simp
  rw [h4] at hm'
  -- the body, from the payload
  unfold cedarc_kernel.relink.rd_split_body at h
  rok h pl q5 hp
  obtain ⟨pl', hp', rp⟩ := read_str_rel hb q4 pl q5 hp
  rok h n q6 hn
  obtain ⟨n', hn', rn⟩ := read_u32_rel hb q5 n q6 hn
  subst rn
  obtain ⟨g, hsec, h⟩ := bind_eq_ok h
  rcases g with ⟨⟨⟨ss, lsec⟩, q7⟩⟩ | g
  rotate_left
  · simp at h
  obtain ⟨ys, l, zs, hsec', hss, hf, hln, -⟩ :=
    rd_sections_loop_rel hb n n.val _ none 0#usize q6 0#usize ss lsec q7 (by simp) hsec
  simp only [show (0#usize : Usize).val = 0 from rfl] at hsec' hss
  dsimp only at h
  cases lsec with
  | none => simp at h
  | some ls =>
  have hl := hln rfl
  cases l with
  | none => exact absurd hl id
  | some ls' =>
  simp only [ROpt] at hl
  rok h np q8 hnp
  obtain ⟨np', hnp', rnp⟩ := read_u32_rel hb q7 np q8 hnp
  subst rnp
  rok h pol q9 hpol
  obtain ⟨pol', hpol', rpol⟩ := read_items_rel _ () b _ _ (rd_policy_inst_rel hb) np q8 pol q9 hpol
  rok h kind q10 hk
  obtain ⟨kind', hk', rk⟩ := rd_kind_rel hb q9 kind q10 hk
  obtain ⟨rl, hrl, h⟩ := bind_eq_ok h
  have erl := rest_len_ok hb hrl
  rok h prog q11 hpr
  obtain ⟨prog', hpr', rpr⟩ := read_bytes_rel hb rl q10 prog q11 hpr
  rw [erl] at hpr'
  rok h links q12 hlk
  obtain ⟨links', hlk', rlk⟩ := rd_links_rel hl kind _ 0#usize links q12 hlk
  simp only [show (0#usize : Usize).val = 0 from rfl, len_val, rpol.length_eq] at hlk'
  obtain ⟨hb1, hb1e, h⟩ := bind_eq_ok h
  split at h
  swap
  · simp at h
  rename_i hb1'
  subst hb1'
  have hhead := header_links_ok_ok rpol rlk hb1e
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨⟨{ hash := hash', schemaId := sid', payload := pl', sections := ys }, pol', kind', prog',
    links'⟩, ?_, ⟨rh, rs, rp, ?_⟩, rpol, rk, rpr, rlk⟩
  · rl_unfold rdSplit
    rw [run_bind_ok hm']
    simp only [hmagic, ↓reduceIte]
    rw [run_bind_ok hv']
    simp only [hver', ↓reduceIte]
    rw [run_bind_ok hh', run_bind_ok hs', run_bind_ok hp', run_bind_ok hn', run_bind_ok hsec']
    rw [run_bind_ok hnp', run_bind_ok hpol', run_bind_ok hk', run_bind_ok (run_get _),
      run_bind_ok hpr', ← rk, run_bind_ok (lift_run'_ok hlk' _)]
    simp only [hhead, ↓reduceIte]
    rfl
  · rw [hss]; simpa using hf

theorem split_policy_set_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {sp : cedarc_kernel.relink.Split} (h : cedarc_kernel.relink.split_policy_set b = ok (.Ok sp)) :
    ∃ sp', splitPolicySet b' = .ok sp' ∧ RSplit sp sp' := by
  unfold cedarc_kernel.relink.split_policy_set at h
  rok h r q hr
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
  subst h
  obtain ⟨y, hy, ry⟩ := rd_split_rel hb 0#usize _ q hr
  refine ⟨y, ?_, ry⟩
  have hy' : ((rl% rdSplit) b').run 0 = .ok (y, q.val) := by simpa using hy
  show (fun x => x.1) <$> ((rl% rdSplit) b').run 0 = _
  rw [hy']
  rfl

/-! ### The link types section -/

theorem extract_range_ok {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s') {p q : Usize}
    {r : alloc.vec.Vec Std.U8} (h : cedarc_kernel.relink.extract_range s p q = ok r) :
    RBL r (s'.extract p.val q.val).data.toList := by
  unfold cedarc_kernel.relink.extract_range at h
  dsimp only at h
  have hsz := rbytes_size hs
  have e : s'.data.toList = s.val.map toU8 := hs.symm
  have hl : (s'.extract p.val q.val).data.toList = ((s.val.drop p.val).take (q.val - p.val)).map toU8 := by
    simp [ByteArray.data_extract, Array.toList_extract, e, List.extract, List.map_drop, List.map_take]
  rw [hl]
  unfold RBL
  obtain ⟨stop, hstop, h⟩ := bind_eq_ok h
  have es : stop.val = min q.val s.val.length := by
    split at hstop
    · rename_i hq; rw [UScalar.le_equiv] at hq
      simp only [Result.ok.injEq] at hstop; subst hstop; simp at hq; omega
    · rename_i hq; rw [UScalar.le_equiv] at hq
      simp only [Result.ok.injEq] at hstop; subst hstop; simp at hq ⊢; omega
  split at h
  · rename_i hp; rw [UScalar.lt_equiv] at hp
    obtain ⟨n, hn, h⟩ := bind_eq_ok h
    have en := usub_ok hn
    unfold cedarc_kernel.read.extract at h
    rw [extract_loop_ok s p n (by omega) _ 0#usize r h (by simp)]
    have key : (s.val.drop p.val).take n.val = (s.val.drop p.val).take (q.val - p.val) := by
      rw [List.take_eq_take_iff]; simp; omega
    have e0 : (0#usize : Usize).val = 0 := rfl
    rw [e0, Nat.add_zero, Nat.sub_zero, key]
    rfl
  · rename_i hp; rw [UScalar.lt_equiv] at hp
    simp only [Result.ok.injEq] at h; subst h
    have key : (s.val.drop p.val).take (q.val - p.val) = [] := by
      rw [List.take_eq_nil_iff]
      rcases Nat.lt_or_ge q.val s.val.length with h1 | h1
      · left; omega
      · right; rw [List.drop_eq_nil_iff]; omega
    rw [key]
    rfl

theorem rd_name_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.relink.RdName.Insts.Cedarc_kernelReadRdName.rd () b) ((sd% rdName) b') RName :=
  rd_name_rel hb

theorem rd_sigs_loop_rel {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s') (k n : Usize) :
    ∀ (m : Nat) (sigs : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name)) prev prev' (q i : Usize) v q',
      n.val - i.val = m → ROpt RBL prev prev' →
      cedarc_kernel.relink.rd_sigs_loop s k n sigs prev q i = ok (.Ok (v, q')) →
      ∃ ys zs, ((rl% rdSigs) s' k.val m prev').run q.val = .ok (zs, q'.val) ∧ v.val = sigs.val ++ ys ∧
        List.Forall₂ RSig ys zs := by
  intro m
  induction m with
  | zero =>
    intro sigs prev prev' q i v q' hm _ h
    rw [cedarc_kernel.relink.rd_sigs_loop.eq_1] at h
    split at h
    · rename_i hlt; have : i.val < n.val := hlt; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], [], ?_, by simp, .nil⟩
      rl_unfold rdSigs; rfl
  | succ m ih =>
    intro sigs prev prev' q i v q' hm hp h
    rw [cedarc_kernel.relink.rd_sigs_loop.eq_1] at h
    split at h
    swap
    · rename_i hlt; have : ¬ i.val < n.val := hlt; omega
    rok h sig q1 h1
    obtain ⟨sig', h1', r1⟩ := read_items_rel _ () s _ _ (rd_name_inst_rel hs) k q sig q1 h1
    obtain ⟨cur, hcur, h⟩ := bind_eq_ok h
    have rc := extract_range_ok hs hcur
    have step : ∀ (sigs1 : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Name)) (i1 : Usize),
        sigs.push sig = ok sigs1 → (i + 1#usize : Aeneas.Std.Result Usize) = ok i1 →
        cedarc_kernel.relink.rd_sigs_loop s k n sigs1 (some cur) q1 i1 = ok (.Ok (v, q')) →
        ∃ ys zs, ((rl% rdSigs) s' k.val m (some (s'.extract q.val q1.val).data.toList)).run q1.val =
          .ok (zs, q'.val) ∧ v.val = sigs.val ++ sig :: ys ∧ List.Forall₂ RSig (sig :: ys) (sig' :: zs) := by
      intro sigs1 i1 hs1 hi1 h
      obtain ⟨ys, zs, hz, hv, hf⟩ := ih sigs1 (some cur) (some _) q1 i1 v q'
        (by have := add1_eq_ok hi1; omega) (show ROpt RBL (some cur) (some _) from rc) h
      refine ⟨ys, zs, hz, ?_, .cons r1 hf⟩
      rw [hv, push_eq_ok hs1]; simp
    cases prev with
    | none =>
      cases prev' with
      | some _ => exact absurd hp id
      | none =>
      dsimp only at h
      obtain ⟨sigs1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨ys, zs, hz, hv, hf⟩ := step sigs1 i1 hs1 hi1 h
      refine ⟨sig :: ys, sig' :: zs, ?_, hv, hf⟩
      rl_rw rdSigs
      dsimp only
      rw [run_bind_ok (run_get _), run_bind_ok h1', run_bind_ok (run_get _)]
      rw [run_bind_ok hz]
      rfl
    | some pr =>
      cases prev' with
      | none => exact absurd hp id
      | some pr' =>
      simp only [ROpt] at hp
      dsimp only at h
      obtain ⟨c, hc, h⟩ := bind_eq_ok h
      simp only [cedarc_kernel.wire.bytes_le] at hc
      have ec := bytes_le_loop_ok cur pr 0#usize c hc
      simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at ec
      rw [rc, hp] at ec
      split at h
      · simp at h
      rename_i hc'
      have hle : Wire.bytesLe (s'.extract q.val q1.val).data.toList pr' = false := by
        rw [← ec]; simpa using hc'
      obtain ⟨sigs1, hs1, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      obtain ⟨ys, zs, hz, hv, hf⟩ := step sigs1 i1 hs1 hi1 h
      refine ⟨sig :: ys, sig' :: zs, ?_, hv, hf⟩
      rl_rw rdSigs
      dsimp only
      rw [run_bind_ok (run_get _), run_bind_ok h1', run_bind_ok (run_get _)]
      simp only [hle, Bool.false_eq_true, ↓reduceIte]
      rw [run_bind_ok hz]
      rfl

theorem rd_types_entry_rel {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    {t : cedarc_kernel.relink.RawTemplate} {t' : RawTemplate} (ht : RRawTemplate t t') :
    RdOk (cedarc_kernel.relink.rd_types_entry s t) ((rl% rdTypesEntry) s' t') RTypesEntry := by
  intro p x q h
  unfold cedarc_kernel.relink.rd_types_entry at h
  obtain ⟨-, -, hp, hr, -⟩ := ht
  obtain ⟨k, hk, h⟩ := bind_eq_ok h
  have ek := slot_count_ok hk
  rw [hp, hr] at ek
  rok h slots q1 h1
  obtain ⟨slots', h1', r1⟩ := read_items_rel _ () s _ _ (rd_str_inst_rel hs) k p slots q1 h1
  rok h m q2 h2
  obtain ⟨m', h2', r2⟩ := read_u32_rel hs q1 m q2 h2
  subst r2
  rok h sigs q3 h3
  obtain ⟨ys, zs, hz, hv, hf⟩ := rd_sigs_loop_rel hs k m m.val _ none none q2 0#usize sigs q3 (by simp)
    trivial h3
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨(slots', zs), ?_, r1, by simpa [hv] using hf⟩
  rw [ek] at h1' hz
  rl_unfold rdTypesEntry
  rw [run_bind_ok h1', run_bind_ok h2', run_bind_ok hz]
  rfl

theorem rd_types_entries_loop_rel {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') :
    ∀ (m : Nat) es (q i : Usize) v q', ts.val.length - i.val = m →
      cedarc_kernel.relink.rd_types_entries_loop s ts es q i = ok (.Ok (v, q')) →
      ∃ ys zs, ((ts'.drop i.val).mapM ((rl% rdTypesEntry) s')).run q.val = .ok (zs, q'.val) ∧
        v.val = es.val ++ ys ∧ List.Forall₂ RTypesEntry ys zs := by
  have hlen := ht.length_eq
  intro m
  induction m with
  | zero =>
    intro es q i v q' hm h
    rw [cedarc_kernel.relink.rd_types_entries_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [usize_lt_len] at hlt; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨[], [], ?_, by simp, .nil⟩
      rw [List.drop_eq_nil_of_le (by omega)]
      rfl
  | succ m ih =>
    intro es q i v q' hm h
    rw [cedarc_kernel.relink.rd_types_entries_loop.eq_1] at h
    split at h
    swap
    · rename_i hlt; rw [usize_lt_len] at hlt; omega
    rename_i hlt
    rw [usize_lt_len] at hlt
    obtain ⟨t, htt, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok htt
    rok h e q1 h1
    have hrt := ht.get hlt (by omega)
    simp only [List.get_eq_getElem] at hrt
    obtain ⟨e', h1', r1⟩ := rd_types_entry_rel hs hrt q e q1 h1
    obtain ⟨es1, hes1, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    have ei1 := add1_eq_ok hi1
    obtain ⟨ys, zs, hz, hv, hf⟩ := ih es1 q1 i1 v q' (by omega) h
    refine ⟨e :: ys, e' :: zs, ?_, ?_, .cons r1 hf⟩
    · rw [List.drop_eq_getElem_cons (by omega), List.mapM_cons]
      rw [ei1] at hz
      rw [run_bind_ok h1', run_bind_ok hz]
      rfl
    · rw [hv, push_eq_ok hes1]; simp

/-- `decode_link_types` returns the entries of `decodeLinkTypes`. -/
theorem decode_link_types_rel {s : alloc.vec.Vec Std.U8} {s' : ByteArray} (hs : RBytes s s')
    {ts : alloc.vec.Vec cedarc_kernel.relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts') {es}
    (h : cedarc_kernel.relink.decode_link_types s ts = ok (.Ok es)) :
    ∃ es', decodeLinkTypes s' ts' = .ok es' ∧ List.Forall₂ RTypesEntry es.val es' := by
  unfold cedarc_kernel.relink.decode_link_types at h
  rok h nt q1 h1
  obtain ⟨nt', h1', r1⟩ := read_u32_rel hs 0#usize nt q1 h1
  subst r1
  split at h
  swap
  · simp at h
  rename_i hnt
  have hnt' : (nt.val == ts'.length) = true := by
    rw [hnt, ← ht.length_eq]; simp
  rok h es1 q2 h2
  obtain ⟨ys, zs, hz, hv, hf⟩ := rd_types_entries_loop_rel hs ht _ _ q1 0#usize es1 q2 rfl h2
  rok h u q3 h3
  obtain ⟨u', h3', -⟩ := read_at_end_rel hs q2 u q3 h3
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
  subst h
  refine ⟨zs, ?_, by simpa [hv] using hf⟩
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at hz h1'
  unfold decodeLinkTypes
  show (fun x => x.1) <$> StateT.run _ 0 = _
  rw [run_bind_ok h1']
  simp only [hnt', ↓reduceIte]
  rw [run_bind_ok hz, run_bind_ok h3']
  rfl

end CedarcProofs
