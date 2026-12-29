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
import CedarcProofs.Complete.Defs
import CedarcProofs.Total.RelinkStage2
import CedarcProofs.Total.RelinkLinks
import CedarcProofs.Total.RelinkRows
import CedarcProofs.Total.WireLinks
import CedarcProofs.WireLinks

/-!
# Completeness of the policy set writer

`encode_policy_set` and `links_digest_input` (`wire.rs`): when the Lean `encodePolicySet`
(resp. `linksDigestInput`) returns bytes of at most `Usize.max` bytes, the Rust function on
related operands returns `ok (.Ok r)` with `r` related to these bytes. The `WireErr` sites are
all shared with the Lean writer: `CriticalSection` (the `any` test of `encodePolicySet`),
`HashSize` (`encodeMetadata`), `DigestSize` and `NoForbids` (`encodeLinks`), `TplRange`
(`linksDigestInput`), and the `u32` limits `NotU32` and `SectionTooLarge`. The only Rust-only
limit is the length of a `Vec`, which the size of the Lean bytes bounds.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed
open cedarc_kernel

namespace CedarcProofs

/-- Returns the size of the bytes that the Lean `encodePolicySet md cps` returns, and 0 when it
    returns an error. -/
def encodeMeas (md : Wire.Metadata) (cps : PCompiledPolicySet) : Nat :=
  match Wire.encodePolicySet md cps with
  | .ok b => b.size
  | .error _ => 0

/-- Returns the size of the bytes that the Lean `linksDigestInput cps` returns, and 0 when it
    returns an error. -/
def digestMeas (cps : PCompiledPolicySet) : Nat :=
  match Wire.linksDigestInput cps with
  | .ok b => b.size
  | .error _ => 0

theorem magic_ex : ∃ m, wire.magic = ok m := by
  unfold wire.magic
  have hm : 10 < Usize.max := by scalar_tac
  obtain ⟨m1, h1, e1⟩ := push_ok (alloc.vec.Vec.new Std.U8) 67#u8 (by simp; omega)
  obtain ⟨m2, h2, e2⟩ := push_ok m1 69#u8 (by simp [e1]; omega)
  obtain ⟨m3, h3, e3⟩ := push_ok m2 80#u8 (by simp [e1, e2]; omega)
  obtain ⟨m4, h4, -⟩ := push_ok m3 65#u8 (by simp [e1, e2, e3]; omega)
  exact ⟨m4, by simp only [h1, h2, h3, h4, Std.bind_ok]⟩

/-- `any_critical ss` returns `false` when no section related to `ss` has the critical bit. -/
theorem any_critical_complete {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)}
    {ss' : List (UInt32 × ByteArray)} (hs : List.Forall₂ RSection ss.val ss')
    (h : ss'.any (fun s => decide (Wire.sectionCritical ≤ s.1)) = false) :
    wire.any_critical ss = ok false := by
  have hlen := hs.length_eq
  have hk : ∀ k (hk : k < ss.val.length), ¬ wire.SECTION_CRITICAL ≤ (ss.val[k]).1 := by
    intro k hk hle
    have hr := hs.get hk (by omega)
    simp only [List.get_eq_getElem] at hr
    have hmem : ss'[k]'(by omega) ∈ ss' := List.getElem_mem _
    have := List.any_eq_false.mp h _ hmem
    apply this
    have e1 : (ss.val[k]).1.bv = (ss'[k]'(by omega)).1.toBitVec := hr.1
    simp only [decide_eq_true_eq]
    rw [UScalar.le_equiv] at hle
    have : (ss.val[k]).1.val = (ss'[k]'(by omega)).1.toNat := by
      have := congrArg BitVec.toNat e1
      simpa using this
    rw [UInt32.le_iff_toNat_le]
    simp only [wire.SECTION_CRITICAL] at hle
    simp only [Wire.sectionCritical]
    simp at hle
    have : (2147483648 : UInt32).toNat = 2147483648 := rfl
    omega
  unfold wire.any_critical
  have : ∀ n (i : Usize), ss.val.length - i.val = n → wire.any_critical_loop ss i = ok false := by
    intro n
    induction n with
    | zero =>
      intro i hn
      rw [wire.any_critical_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
      simp [this]
    | succ n ih =>
      intro i hn
      rw [wire.any_critical_loop.eq_1]
      have hi : i < alloc.vec.Vec.len ss := by rw [usize_lt_len]; omega
      have hi' : i.val < ss.val.length := by omega
      have := hk i.val hi'
      obtain ⟨⟨x1, v⟩, hxe⟩ : ∃ x, ss.val[i.val] = x := ⟨_, rfl⟩
      rw [hxe] at this
      simp only [hi, ↓reduceIte, index_ok ss i hi', Std.bind_ok, hxe]
      change (if wire.SECTION_CRITICAL ≤ x1 then _ else _) = _
      simp only [this, ↓reduceIte]
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by have := vec_len_le ss; omega)
      rw [hi1, Std.bind_ok]
      exact ih i1 (by omega)
  exact this _ 0#usize rfl

theorem setBody_grows_meta {md : Wire.Metadata} {cps : PCompiledPolicySet} {y : ByteArray}
    (h : setBody md cps = .ok y) :
    ∃ v, Wire.encodeMetadata "CEPA".toUTF8 md = .ok v ∧ v.size ≤ y.size := by
  unfold setBody at h
  cases h0 : Wire.encodeMetadata "CEPA".toUTF8 md with
  | error e => rw [h0] at h; simp [Except.bind] at h
  | ok v =>
    rw [h0] at h
    simp only [Except.bind] at h
    refine ⟨v, rfl, ?_⟩
    cases h1 : (wire% u32) v cps.policies.length with
    | error e => rw [h1] at h; simp at h
    | ok v1 =>
      rw [h1] at h
      simp only at h
      cases h2 : foldE polStep v1 cps.policies with
      | error e => rw [h2] at h; simp at h
      | ok v2 =>
        rw [h2] at h
        simp only at h
        have g1 := u32_grows _ _ _ h1
        have g2 := foldE_grows polStep polStep_grows _ _ _ h2
        have g3 := encodeProg_grows _ _ _ h
        rw [size_pushU8] at g3
        omega

/-- `encode_set_body md cps` succeeds when the Lean `setBody` returns bytes that fit. -/
theorem encode_set_body_complete {md : bytecode.Metadata} {md' : Wire.Metadata}
    (hm : RMetadata md md') {cps : bytecode.PCompiledPolicySet} {cps' : PCompiledPolicySet}
    (hc : RPCompiledPolicySet cps cps') {y : ByteArray} (h : setBody md' cps' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, wire.encode_set_body md cps = ok (.Ok r) := by
  obtain ⟨hk, hp, hps, -, -, -, -⟩ := hc
  unfold setBody at h
  cases h0 : Wire.encodeMetadata "CEPA".toUTF8 md' with
  | error e => rw [h0] at h; simp [Except.bind] at h
  | ok v =>
    rw [h0] at h
    simp only [Except.bind] at h
    cases h1 : (wire% u32) v cps'.policies.length with
    | error e => rw [h1] at h; simp at h
    | ok v1 =>
      rw [h1] at h
      simp only at h
      cases h2 : foldE polStep v1 cps'.policies with
      | error e => rw [h2] at h; simp at h
      | ok v2 =>
        rw [h2] at h
        simp only at h
        have g1 := u32_grows _ _ _ h1
        have g2 := foldE_grows polStep polStep_grows _ _ _ h2
        have g3 := encodeProg_grows _ _ _ h
        rw [size_pushU8] at g3
        obtain ⟨m, hmg⟩ := magic_ex
        obtain ⟨r0, hr0, e0⟩ := encode_metadata_total_w (magic_rel hmg) hm h0 (by omega)
        have hl : (alloc.vec.Vec.len cps.policies).val = cps'.policies.length := by
          simp [alloc.vec.Vec.len, hps.length_eq]
        obtain ⟨r1, hr1, e1⟩ := u32_total_w e0 hl h1 (by omega)
        obtain ⟨r2, hr2, e2⟩ := encode_policies_total_w e1 hps h2 (by omega)
        obtain ⟨c, hcd⟩ := kind_code_ex cps.kind
        have hlen2 := rbytes_size e2
        obtain ⟨r3, hr3, -⟩ := spec_ok_exists (push_u8_spec r2 c (by omega))
        have e3 := push_u8_lit e2 hr3 _ (kind_code_rel hcd)
        rw [hk] at e3
        obtain ⟨r4, hr4⟩ := encode_prog_total e3 hp h hy
        refine ⟨r4, ?_⟩
        unfold wire.encode_set_body
        simp only [hmg, hr0, hr1, hr2, hcd, hr3, hr4, Std.bind_ok]

/-- **Completeness of `encode_policy_set`.** For every Rust metadata `md` and compiled policy
    set `cps` related to the Lean `md'` and `cps'`: if the Lean `encodePolicySet md' cps'`
    returns the bytes `b` and `b` has at most `Usize.max` bytes, then `encode_policy_set md cps`
    returns `Ok r` and `r` holds the bytes of `b`. -/
theorem encode_policy_set_complete {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {b : ByteArray}
    (hb : Wire.encodePolicySet md' cps' = .ok b) (hfit : encodeMeas md' cps' ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.encode_policy_set md cps = ok (.Ok r) ∧ RBytes r b := by
  have hfit' : b.size ≤ Usize.max := by simpa [encodeMeas, hb] using hfit
  suffices hs : ∃ r, cedarc_kernel.wire.encode_policy_set md cps = ok (.Ok r) by
    obtain ⟨r, hr⟩ := hs
    obtain ⟨y, hy, e⟩ := encode_policy_set_t_rel hmd hc hr
    rw [hb] at hy
    simp only [Except.ok.injEq] at hy
    exact ⟨r, hr, hy ▸ e⟩
  have ht := hc.2.2.2.1
  have hnc : md'.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) = false := by
    cases hany : md'.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) with
    | false => rfl
    | true =>
      unfold Wire.encodePolicySet at hb
      simp [hany, throw, throwThe, MonadExceptOf.throw, Bind.bind, Except.bind] at hb
  have hcr := any_critical_complete hmd.2.2.2 hnc
  rw [encodePolicySet_eq md' cps' hnc] at hb
  obtain ⟨hb, hbmax⟩ := checkPolicySetSize_bind hb
  have hck : ∀ {m : cedarc_kernel.bytecode.Metadata} {md'' : Wire.Metadata} {r2 : alloc.vec.Vec Std.U8},
      RMetadata m md'' → setBody md'' cps' = .ok b →
      cedarc_kernel.wire.encode_set_body m cps = ok (.Ok r2) →
      cedarc_kernel.wire.check_policy_set_size r2 = ok (.Ok r2) := by
    intro m md'' r2 hm hs hr2
    obtain ⟨y, hy, ey⟩ := encode_set_body_wrel hm hc hr2
    rw [hs] at hy; simp only [Except.ok.injEq] at hy; subst hy
    exact check_policy_set_size_ok (by rw [← rbytes_size ey]; exact hbmax)
  unfold cedarc_kernel.wire.encode_policy_set
  rw [hcr, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte]
  by_cases hlen : alloc.vec.Vec.len cps.templates != 0#usize
  · simp only [hlen, ↓reduceIte]
    have hne : cps'.templates.isEmpty = false := by
      cases hT : cps'.templates with
      | nil =>
        rw [hT] at ht
        have := List.forall₂_nil_right_iff.mp ht
        simp [alloc.vec.Vec.len, this] at hlen
      | cons _ _ => rfl
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at hb
    cases hl : Wire.encodeLinks cps' with
    | error e => rw [hl] at hb; simp [Except.bind] at hb
    | ok lb =>
      rw [hl] at hb
      simp only [Except.bind] at hb
      obtain ⟨v, hv, hvs⟩ := setBody_grows_meta hb
      obtain ⟨hsl, hsm⟩ := encodeMetadata_sections_le hv
      have hlbs : lb.size ≤ b.size := by
        have := hsm (Wire.sectionLinks, lb) (by simp)
        simp only at this; omega
      obtain ⟨r1, hr1⟩ := encode_links_wtot hc hl (by omega)
      obtain ⟨y1, hy1, e1⟩ := encode_links_wrel hc hr1
      rw [hl] at hy1
      simp only [Except.ok.injEq] at hy1; subst hy1
      have hsl' : md.sections.val.length + 1 ≤ Usize.max := by
        have := hmd.2.2.2.length_eq
        simp only [List.length_append, List.length_singleton] at hsl
        omega
      obtain ⟨m, hm⟩ := with_section_ex md wire.SECTION_LINKS r1 hsl'
      have hmr := with_section_rel hmd (id' := Wire.sectionLinks) (by
        simp [cedarc_kernel.wire.SECTION_LINKS, Wire.sectionLinks]) e1 hm
      obtain ⟨r2, hr2⟩ := encode_set_body_complete hmr hc hb hfit'
      exact ⟨r2, by simp only [hr1, hm, hr2, Std.bind_ok, hck hmr hb hr2]⟩
  · simp only [hlen, Bool.false_eq_true, ↓reduceIte]
    have hT : cps'.templates = [] := by
      simp only [bne_iff_ne, ne_eq, Decidable.not_not] at hlen
      have := congrArg (·.val) hlen
      simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq] at this
      have hl := ht.length_eq
      simp at this
      rw [this] at hl
      exact List.eq_nil_of_length_eq_zero hl.symm
    simp only [hT, List.isEmpty_nil, ↓reduceIte] at hb
    obtain ⟨r2, hr2⟩ := encode_set_body_complete hmd hc hb hfit'
    exact ⟨r2, by simp only [hr2, Std.bind_ok, hck hmd hb hr2]⟩

theorem push_bind_ex {α β γ : Type} (out : alloc.vec.Vec α) (x : α) (h : out.val.length < Usize.max)
    {f : γ → β} {k : alloc.vec.Vec α → Std.Result β}
    (hk : ∀ o : alloc.vec.Vec α, o.val.length = out.val.length + 1 → ∃ r, k o = ok (f r)) :
    ∃ r, (do let o ← alloc.vec.Vec.push out x; k o) = ok (f r) := by
  obtain ⟨o, ho, eo⟩ := push_ok out x h
  rw [ho, Std.bind_ok]
  exact hk o (by rw [eo]; simp)

/-- `digest_rows cps` succeeds when every link of the related Lean `cps'` names a template of
    `cps'`. -/
theorem digest_rows_complete {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps')
    (hin : ∀ l ∈ cps'.links, l.tpl < cps'.templates.length) :
    ∃ r, cedarc_kernel.wire.digest_rows cps = ok (.Ok r) := by
  obtain ⟨-, -, -, ht, hl, -, -⟩ := hc
  have htl := ht.length_eq
  have hll := hl.length_eq
  unfold wire.digest_rows
  have : ∀ n (out : alloc.vec.Vec _) (i : Usize), cps.links.val.length - i.val = n →
      out.val.length ≤ i.val → ∃ r, wire.digest_rows_loop cps out i = ok (.Ok r) := by
    intro n
    induction n with
    | zero =>
      intro out i hn ho
      rw [wire.digest_rows_loop.eq_1]
      have : ¬ i < alloc.vec.Vec.len cps.links := by rw [usize_lt_len]; omega
      simp [this]
    | succ n ih =>
      intro out i hn ho
      rw [wire.digest_rows_loop.eq_1]
      have hi : i < alloc.vec.Vec.len cps.links := by rw [usize_lt_len]; omega
      have hi' : i.val < cps.links.val.length := by omega
      simp only [hi, ↓reduceIte, index_ok _ i hi', Std.bind_ok]
      have hli := hl.get hi' (by omega)
      simp only [List.get_eq_getElem] at hli
      have hmem : cps'.links[i.val]'(by omega) ∈ cps'.links := List.getElem_mem _
      have htp := hin _ hmem
      have htp' : (cps.links.val[i.val]).tpl.val < cps.templates.val.length := by
        rw [hli.2.1]; omega
      have htp'' : (cps.links.val[i.val]).tpl < alloc.vec.Vec.len cps.templates := by
        rw [usize_lt_len]; exact htp'
      simp only [htp'', ↓reduceIte]
      simp only [clone_bytes_total, Std.bind_ok, index_ok _ _ htp', clone_uids_total]
      have := vec_len_le cps.links
      apply push_bind_ex out _ (by omega)
      intro o1 eo1
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [hi1, Std.bind_ok]
      exact ih o1 i1 (by omega) (by rw [eo1]; omega)
  exact this _ _ 0#usize rfl (by simp)

/-- **Completeness of `links_digest_input`.** For every Rust compiled policy set `cps` related
    to the Lean `cps'`: if the Lean `linksDigestInput cps'` returns the bytes `y` and `y` has at
    most `Usize.max` bytes, then `links_digest_input cps` returns `Ok r` and `r` holds the bytes
    of `y`. -/
theorem links_digest_input_complete {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') {y : ByteArray}
    (hy : Wire.linksDigestInput cps' = .ok y) (hfit : digestMeas cps' ≤ Usize.max) :
    ∃ r, cedarc_kernel.wire.links_digest_input cps = ok (.Ok r) ∧ RBytes r y := by
  have hfit' : y.size ≤ Usize.max := by simpa [digestMeas, hy] using hfit
  have e : Wire.linksDigestInput cps' =
      (cps'.links.mapM (digestRowOf cps')).bind Wire.linksDigestInputRows := rfl
  rw [e] at hy
  cases hm : cps'.links.mapM (digestRowOf cps') with
  | error err => rw [hm] at hy; simp [Except.bind] at hy
  | ok rows' =>
    rw [hm] at hy
    simp only [Except.bind] at hy
    have hin : ∀ l ∈ cps'.links, l.tpl < cps'.templates.length := by
      intro l hl
      obtain ⟨x, hx⟩ := mapM_ok_mem _ _ _ hm l hl
      simp only [digestRowOf] at hx
      split at hx
      · rename_i t ht
        exact (List.getElem?_eq_some_iff.mp ht).1
      · simp at hx
    obtain ⟨rows, hrows⟩ := digest_rows_complete hc hin
    obtain ⟨rows2, hm2, hrr⟩ := digest_rows_rel hc hrows
    rw [hm] at hm2
    simp only [Except.ok.injEq] at hm2; subst hm2
    obtain ⟨r, hr, er⟩ := links_digest_input_rows_total_w hrr hy hfit'
    refine ⟨r, ?_, er⟩
    unfold wire.links_digest_input
    simp only [hrows, Std.bind_ok, hr]

end CedarcProofs
