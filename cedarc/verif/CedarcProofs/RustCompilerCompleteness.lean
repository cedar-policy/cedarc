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
import CedarcProofs.Complete.PolicySet
import CedarcProofs.Complete.Encoder.LeanLower
import CedarcProofs.Size.CompileN
import CedarcProofs.Total.SchemaArtifact

/-!
# Completeness of the Rust `cedarc --full` and `--decision`

`rust_cedarc_policy_set_encoded` (`RustCompilerSoundness.lean`) shows that, when the Rust compiler
returns bytes, they are the bytes of the Lean `compilePolicySetEncodedH`. This file proves the
converse on a 64-bit platform, with no hypothesis on the size of the input
(`rust_cedarc_policy_set_encoded_complete`): when the Lean `compilePolicySetEncodedH` returns bytes,
the Rust compiler returns the same bytes, provided that the hash `H` returns 32 bytes
(`HashOut32`). `rust_cedarc_accepted_complete` composes it with `acceptedT_compiles`: on every
policy set that the Cedar validator accepts for a well-formed, non-vacuous schema, within the
limits of `cedarc --policies` and whose compiled policy set fits the format (`CompileFits`), both
compilers return bytes, and they are the same bytes. `rust_cedarc_policy_set_encoded_c_complete`
and `rust_cedarc_accepted_c_complete` are the same two theorems for `--trusted-cesc`.

The Rust compiler holds every count, size and offset in a `usize`. The proof bounds each of them
by two numbers that the success of the Lean compiler bounds: the size of the input, at most `2^30`
(`Cedarc.Limits.inputSize`, which `compilePolicySetEncodedH` checks, with the number of request
environments at most `2^20`), and the size of the output `b`, at most `2^30` (`policySetMax`). The
measure of the compilation stages `cedarcCompileMeas` (`Complete/PolicySet.lean`) is below `2^63`
(`cedarcCompileMeas_le_written`): its parts that count bytes of the output, the arenas of the
compiled programs and the bytes of the link types section, are at most `b.size`
(`encodePolicySet_lower`, `encodeLinks_lower`, `arenaMax_le`), and the other parts are below `2^63`
within the limits (`cedarcCompileMeasN_le`, `Size/CompileN.lean`). The links digest input has at
most `2 * b.size + b.size * b.size` bytes (`digestMeas_le_written`). On a 64-bit platform,
`Usize.max` is `2^64 - 1` (`usize_max_of_64`).

The theorems on accepted policy sets keep the hypothesis that the format measure
`cedarcFormatMeas` is at most `2^30` (`CompileFits`). It bounds the numbers that the Lean writer
stores as `u32` fields and the size of the output, so it is the condition under which the Lean
compiler returns bytes (`compilePolicySetEncodedH_ok`); it is not a condition on the arithmetic of
the Rust compiler.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

/-! ### The parts of the compiled policy set that bound the measures -/

/-- For every set `cps` that `compileSetT inp s kind` returns, `inp` and `cps` have the same
    number of links. -/
theorem compileSetT_links_length {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {mode : FullPath.Mode} {cps : PCompiledPolicySet} (h : compileSetT inp s kind mode = .ok cps) :
    inp.links.length = cps.links.length := by
  obtain ⟨-, -, -, -, -, -, hlinks, -⟩ := compileSetT_inv h
  unfold compileSetT at h
  obtain ⟨ms, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cps0, hc0, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨-, -, hl0⟩ := compileTyped_shape hc0
  dsimp only at h
  obtain ⟨u1, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨lk, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨u2, -, h⟩ := except_bind_ok_iff.1 h
  split at h
  · rename_i h0
    have h' : (Except.ok cps0 : Except String PCompiledPolicySet) = .ok cps := h
    cases h'
    rw [hl0]
    cases hL : inp.links with
    | nil => rfl
    | cons l ls =>
      obtain ⟨x, hx, -⟩ := hlinks l (by rw [hL]; exact List.mem_cons_self ..)
      rw [List.isEmpty_iff.mp h0] at hx
      simp at hx
  · obtain ⟨templates, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨links, hlk, h⟩ := except_bind_ok_iff.1 h
    have := mapM_length_ok hlk
    split at h
    all_goals
      obtain ⟨f, -, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      exact this.symm

/-- **The measure of the compilation stages within the limits.** For every input `inp` within
    the limits of `cedarc --policies` (`Cedarc.Limits.withinLimits`) for the schema `s`, kind
    `kind`, metadata `md`, links digest `ld` and bytes `b`: if `compileSetT inp s kind` returns
    the set `cps`, `linkTypesSection inp s` returns the sections `lt`, and `encodePolicySet`
    returns `b` on the metadata `md` with the sections `lt` inserted (`withLinkTypes`) and on
    `cps` with the links digest `ld`, then the measure of the compilation stages
    `cedarcCompileMeas inp s kind` is below `2^63`. -/
theorem cedarcCompileMeas_le_written {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} {cps : PCompiledPolicySet} {lt : List (UInt32 × ByteArray)}
    {ld b : ByteArray} (hlim : Cedarc.Limits.withinLimits inp s = true)
    (hc : compileSetT inp s kind = .ok cps) (hlt : linkTypesSection inp s = .ok lt)
    (hE : Wire.encodePolicySet { md with sections := withLinkTypes md.sections lt }
      { cps with linksDigest := ld } = .ok b) :
    cedarcCompileMeas inp s kind ≤ 9223372036854775807 := by
  simp only [Cedarc.Limits.withinLimits, Bool.and_eq_true, decide_eq_true_eq] at hlim
  obtain ⟨hS, hEn⟩ := hlim
  rw [Cedarc.Proof.environmentCount_eq] at hEn
  obtain ⟨hbs, -, hsec, hprog, hlinks⟩ := encodePolicySet_lower hE
  have hbs' : b.size ≤ 1073741824 := hbs
  simp only at hsec hprog hlinks
  -- The arenas and the links.
  have hT : cps.templates ≠ [] → (∀ t ∈ cps.templates, t.prog.arena.data.size ≤ b.size) ∧
      cps.links.length ≤ b.size ∧
      (cps.kind = .decision → ∀ f, cps.forbids = some f → f.arena.data.size ≤ b.size) := by
    intro hne
    obtain ⟨L, hL, hLb⟩ := hlinks hne
    obtain ⟨h1, h2, -, h4⟩ := encodeLinks_lower hL
    simp only at h1 h2 h4
    exact ⟨fun t ht => le_trans (h1 t ht).2 hLb, le_trans h2 hLb,
      fun hk f hf => le_trans (h4 hk f hf) hLb⟩
  have hnl : inp.links.length ≤ 1073741824 := by
    rw [compileSetT_links_length hc]
    by_cases hne : cps.templates = []
    · have : cps.links = [] := by
        cases hl : cps.links with
        | nil => rfl
        | cons l _ =>
          have := (compileSetT_shape hc).2.2 l (by rw [hl]; exact List.mem_cons_self ..)
          rw [hne] at this; simp at this
      rw [this]; simp
    · have := (hT hne).2.1; omega
  have hA := arenaMax_le hc hlt hprog
    (fun t ht => by
      have hne : cps.templates ≠ [] := by intro e; rw [e] at ht; cases ht
      exact (hT hne).1 t ht)
    (fun hne hk f hf => (hT hne).2.2 hk f hf)
    (fun x hx => hsec x (Cedarc.Proof.withLinkTypes_mem.2 (List.mem_append_right _ hx)))
  have hN := cedarcCompileMeasN_le kind hS hEn hnl
  have h1 := cedarcCompileMeas_le_cedarcCompileMeasS inp s kind
  have h2 := cedarcCompileMeasS_le_N inp s kind
  omega

/-- **The links digest input within the size of the output.** For every set `cps` that
    `compileSetT inp s kind` returns with templates, metadata `md`, links digest `ld` and bytes
    `b`: if `encodePolicySet` returns `b` on `md` and on `cps` with the links digest `ld`, then
    the size of the links digest input of `cps` (`digestMeas`) is at most
    `2 * b.size + b.size * b.size`. -/
theorem digestMeas_le_written {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} {cps : PCompiledPolicySet} {ld b : ByteArray}
    (hc : compileSetT inp s kind = .ok cps) (hne : cps.templates ≠ [])
    (hE : Wire.encodePolicySet md { cps with linksDigest := ld } = .ok b) :
    digestMeas cps ≤ 2 * b.size + b.size * b.size := by
  obtain ⟨-, -, -, -, hlinks⟩ := encodePolicySet_lower hE
  obtain ⟨L, hL, hLb⟩ := hlinks hne
  obtain ⟨h1, h2, h3, -⟩ := encodeLinks_lower hL
  simp only at h1 h2 h3
  have hin := (compileSetT_shape hc).2.2
  have hw := wDigest_le_links (L := L.size) (T := L.size) hin (fun t ht => (h1 t ht).1) h3
  have hm : cps.links.length * L.size ≤ b.size * b.size :=
    Nat.mul_le_mul (le_trans h2 hLb) hLb
  unfold digestMeas
  split
  · rename_i y hy
    have := linksDigestInput_size_le hin hy
    generalize cps.links.length * L.size = x at hw hm
    generalize b.size * b.size = z at hm ⊢
    omega
  · exact Nat.zero_le _

/-! ### The converse of `rust_cedarc_policy_set_encoded` -/

/-- **Completeness of the Rust `cedarc --full` and `--decision`.** Assume a 64-bit platform
    (`hplat`). Let the Rust input `inp`, schema `s` and metadata `md` be related to the Lean
    `inp'`, `s'` and `md'`, and let the hash `H` return 32 bytes on every input. If
    `compilePolicySetEncodedH inp' s' kind md' H` returns the bytes `b`, then the Rust compiler
    returns bytes `r` on `inp`, `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of
    `b`:

        compilePolicySetEncodedH inp' s' kind md' H = .ok b  →
          ∃ r, RustCompilePolicySet inp s kind md H r ∧ RBytes r b

    With `rust_cedarc_policy_set_encoded`, the Rust compiler returns bytes exactly when the Lean
    compiler does. There is no hypothesis on the size of the input: `compilePolicySetEncodedH`
    returns bytes only on an input within the limits of `cedarc --policies`
    (`Cedarc.Limits.withinLimits`, `Cedarc.Proof.compilePolicySetEncodedH_limits`), and the bytes
    `b` have at most `2^30` bytes. Under these two bounds every value that the Rust compiler holds
    in a `usize` is below `2^63` (`cedarcCompileMeas_le_written`, `digestMeas_le_written`), and
    `hplat` gives `Usize.max = 2^64 - 1`. The hash `H` is used to build the digest of the links,
    which the Rust compiler holds in a vector. -/
theorem rust_cedarc_policy_set_encoded_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray} (hb : compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b) :
    ∃ r, RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  have hU : Usize.max = 18446744073709551615 := by rw [usize_max_of_64 hplat]; norm_num
  obtain ⟨hinc, hno⟩ := Cedarc.Proof.compilePolicySetEncodedH_sections hb
  have hlim := Cedarc.Proof.compilePolicySetEncodedH_limits hb
  have hlim0 := hlim
  have hb := Cedarc.Proof.compilePolicySetEncodedH_body hb
  -- The limits on the input.
  simp only [Cedarc.Limits.withinLimits, Bool.and_eq_true, decide_eq_true_eq] at hlim
  obtain ⟨ni, hni, -⟩ := spec_ok_exists (input_size_spec hi hs)
  have gi : ¬ ni > cedarc_kernel.limits.INPUT_SIZE_MAX := fun h => by
    have := (input_size_gt_iff hi hs hni).1 h; omega
  obtain ⟨ne, hne, -⟩ := spec_ok_exists (env_count_spec hs)
  have ge : ¬ ne > cedarc_kernel.limits.ENVIRONMENTS_MAX := fun h => by
    have := (env_count_gt_iff hs hne).1 h; omega
  -- The checks of the sections of the metadata.
  obtain ⟨bi, hbi⟩ := sections_increasing_total md.sections
  have ebi : bi = true := by rw [sections_increasing_ok hmd.2.2.2 hbi, hinc]
  subst ebi
  obtain ⟨bl, hbl⟩ := has_link_types_section_total md.sections
  have ebl : bl = false := by
    rw [has_link_types_section_ok hmd.2.2.2 hbl, List.any_eq_false]
    intro x hx; simpa using hno x hx
  subst ebl
  cases hcq : compileSetT inp' s' (absProgKind kind) with
  | error _ => simp [hcq, Bind.bind, Except.bind] at hb
  | ok cps' =>
  cases hlq : linkTypesSection inp' s' with
  | error _ => simp [hcq, hlq, Bind.bind, Except.bind] at hb
  | ok lt' =>
  simp only [hcq, hlq, Bind.bind, Except.bind] at hb
  -- The call of `encodePolicySet` that returns `b`.
  have hE : ∃ ld, Wire.encodePolicySet { md' with sections := withLinkTypes md'.sections lt' }
      { cps' with linksDigest := ld } = .ok b := by
    by_cases hT : cps'.templates = []
    · simp only [hT, List.isEmpty_nil, ↓reduceIte] at hb
      exact ⟨cps'.linksDigest, hb⟩
    · have hT' : cps'.templates.isEmpty = false := by
        cases e : cps'.templates with
        | nil => exact absurd e hT
        | cons _ _ => rfl
      simp only [hT', Bool.false_eq_true, ↓reduceIte] at hb
      cases hdq : Wire.linksDigestInput cps' with
      | error _ => simp [hdq] at hb
      | ok y => simp only [hdq] at hb; exact ⟨H y, hb⟩
  obtain ⟨ld, hE⟩ := hE
  have hfit := cedarcCompileMeas_le_written hlim0 hcq hlq hE
  obtain ⟨hbs, hsl, -, -, -⟩ := encodePolicySet_lower hE
  have hbs' : b.size ≤ 1073741824 := hbs
  simp only [Cedarc.Proof.withLinkTypes_length] at hsl
  have hfit1 : setTMeas stageMeas inp' s' (absProgKind kind) .dispatch ≤ Usize.max := by
    unfold cedarcCompileMeas at hfit; omega
  have hfit2 : linkTypesMeas inp' s' ≤ Usize.max := by
    unfold cedarcCompileMeas at hfit; omega
  -- The first stage.
  obtain ⟨⟨c, infos⟩, hr0⟩ := compile_set_t_i_complete stageMeas stage_complete hi hs kind
    .Dispatch ⟨cps', hcq⟩ (by simp only [absMode]; exact hfit1)
  obtain ⟨q, hq, hc, einf⟩ := compile_set_t_i_rel hi hs kind .Dispatch hr0
  simp only [absMode, hcq, Except.ok.injEq] at hq
  subst hq
  dsimp only at hc einf
  obtain ⟨ltr, hltr⟩ := link_types_section_with_complete hi hs einf ⟨lt', hlq⟩
    (Cedarc.Proof.compileSetT_slotCandidatesFit hcq) hfit2
  obtain ⟨lt'', hlt'', elt⟩ := link_types_section_with_rel hi hs einf hltr
  rw [hlq, Except.ok.injEq] at hlt''
  subst hlt''
  obtain ⟨v, hv⟩ := insert_sections_total md.sections ltr (by
    rw [hmd.2.2.2.length_eq, elt.length_eq]; omega)
  have hmd2 : RMetadata { md with sections := v }
      { md' with sections := withLinkTypes md'.sections lt' } :=
    ⟨hmd.1, hmd.2.1, hmd.2.2.1, insert_sections_ok hmd.2.2.2 elt hv⟩
  have hlen := hc.2.2.2.1.length_eq
  have hH' : ∀ x, (H x).size ≤ Usize.max := fun x => by rw [hH x]; have := usize_max_ge_u32; omega
  by_cases hT : cps'.templates = []
  · -- Without templates: the digest input is empty and the set keeps its links digest.
    simp only [hT, List.isEmpty_nil, ↓reduceIte] at hb
    have h0 : alloc.vec.Vec.len c.templates = 0#usize := by
      apply (UScalar.eq_equiv _ _).mpr; simp [alloc.vec.Vec.len, hlen, hT]
    obtain ⟨r, hr, er⟩ := encode_policy_set_complete hmd2 hc hb (by
      simp only [encodeMeas, hb]
      omega)
    obtain ⟨d, hd⟩ := rbytes_exists (H ByteArray.empty) (hH' _)
    refine ⟨r, ⟨c, { md with sections := v }, alloc.vec.Vec.new Std.U8, d, ?_, ?_, ?_⟩, er⟩
    · unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_1
      rw [hni, Std.bind_ok]
      simp only [gi, ↓reduceIte]
      rw [hne, Std.bind_ok]
      simp only [ge, ↓reduceIte]
      rw [hbi, Std.bind_ok]
      simp only [↓reduceIte]
      rw [hbl, Std.bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hr0, Std.bind_ok]
      simp only [Std.uncurry_apply_pair, hltr, hv, h0, Std.bind_ok, ↓reduceIte]
    · intro y hy
      have e : y = ByteArray.empty := rbytes_inj hy (by simp [RBytes, alloc.vec.Vec.new])
      subst e; exact hd
    · unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_2
      have hne : ¬ (alloc.vec.Vec.len c.templates != 0#usize) = true := by simp [h0]
      simp only [hne, Bool.false_eq_true, ↓reduceIte, Std.bind_ok]
      rw [show ({ c with links_digest := c.links_digest } : cedarc_kernel.bytecode.PCompiledPolicySet)
        = c from rfl, hr]
      simp only [Std.bind_ok]
  · -- With templates: the digest input of the set, and its hash as links digest.
    have hT' : cps'.templates.isEmpty = false := by
      cases e : cps'.templates with
      | nil => exact absurd e hT
      | cons _ _ => rfl
    simp only [hT', Bool.false_eq_true, ↓reduceIte] at hb
    cases hdq : Wire.linksDigestInput cps' with
    | error _ => simp [hdq] at hb
    | ok y =>
    simp only [hdq] at hb
    have hdm := digestMeas_le_written hcq hT hb
    have hbb : b.size * b.size ≤ 1152921504606846976 := Nat.mul_le_mul hbs' hbs'
    have h0 : ¬ alloc.vec.Vec.len c.templates = 0#usize := by
      intro e
      apply hT
      rw [← List.length_eq_zero_iff, ← hlen]
      have := congrArg UScalar.val e
      simpa [alloc.vec.Vec.len] using this
    obtain ⟨di, hdi, edi⟩ := links_digest_input_complete hc hdq (by
      generalize b.size * b.size = z at hdm hbb; omega)
    obtain ⟨d, hd⟩ := rbytes_exists (H y) (hH' _)
    obtain ⟨hk, hp, hps, ht', hl, hf, -⟩ := hc
    have hc' : RPCompiledPolicySet { c with links_digest := d } { cps' with linksDigest := H y } :=
      ⟨hk, hp, hps, ht', hl, hf, hd⟩
    obtain ⟨r, hr, er⟩ := encode_policy_set_complete hmd2 hc' hb (by
      simp only [encodeMeas, hb]
      omega)
    refine ⟨r, ⟨c, { md with sections := v }, di, d, ?_, ?_, ?_⟩, er⟩
    · unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_1
      rw [hni, Std.bind_ok]
      simp only [gi, ↓reduceIte]
      rw [hne, Std.bind_ok]
      simp only [ge, ↓reduceIte]
      rw [hbi, Std.bind_ok]
      simp only [↓reduceIte]
      rw [hbl, Std.bind_ok]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [hr0, Std.bind_ok]
      simp only [Std.uncurry_apply_pair, hltr, hv, h0, Std.bind_ok, ↓reduceIte, hdi]
    · intro y' hy'
      rw [← rbytes_inj edi hy']; exact hd
    · unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_2
      have hne : (alloc.vec.Vec.len c.templates != 0#usize) = true := by simpa using h0
      simp only [hne, ↓reduceIte, clone_bytes_total, Std.bind_ok, hr]

/-! ### Accepted policy sets -/

/-- **Success of the Lean `compilePolicySetEncodedH` on a compiled set.** For every set `cps`
    that `compileSetT inp s kind` returns, every metadata `md` with no critical section, with
    section ids strictly increasing from 1 and different from the id 2 of the link types section,
    and with a hash and a schema id of 32 bytes, and every hash `H` that returns 32 bytes: if the
    input is within the limits of `cedarc --policies` (`Cedarc.Limits.withinLimits`) and
    `cedarcFormatMeas inp s kind md` is at most `2^30` (`policySetMax`), then
    `compilePolicySetEncodedH inp s kind md H` returns bytes. -/
theorem compilePolicySetEncodedH_ok {inp : TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} (hH : HashOut32 H)
    {cps : PCompiledPolicySet} (hc : compileSetT inp s kind = .ok cps)
    (hlim : Cedarc.Limits.withinLimits inp s = true)
    (hcrit : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical)
    (hinc : sectionsIncreasing md.sections = true)
    (hno : ∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes)
    (hmd32 : md.hash.size = 32 ∧ md.schemaId.size = 32)
    (hfit : cedarcFormatMeas inp s kind md ≤ 2^30) :
    ∃ b, compilePolicySetEncodedH inp s kind md H = .ok b := by
  obtain ⟨lt, hlt, -⟩ := linkTypesSection_ok inp s (by simp only [cedarcFormatMeas] at hfit; omega)
  simp only [cedarcFormatMeas, hc, hlt] at hfit
  rw [Cedarc.Proof.compilePolicySetEncodedH_eq_of hlim hinc hno]
  simp only [hc, hlt, Bind.bind, Except.bind]
  by_cases hT : cps.templates = []
  · simp only [hT, List.isEmpty_nil, ↓reduceIte]
    obtain ⟨b, hb⟩ := encodePolicySet_ok hc hlt hcrit hmd32.1 hmd32.2 cps.linksDigest
      (fun h => absurd hT h) (by unfold policySetMax; omega)
    exact ⟨b, hb⟩
  · have hT' : cps.templates.isEmpty = false := by
      cases e : cps.templates with
      | nil => exact absurd e hT
      | cons _ _ => rfl
    simp only [hT', Bool.false_eq_true, ↓reduceIte]
    obtain ⟨y, hy⟩ := linksDigestInput_ok hc (by omega)
    simp only [hy]
    obtain ⟨b, hb⟩ := encodePolicySet_ok hc hlt hcrit hmd32.1 hmd32.2 (H y) (fun _ => hH y)
      (by unfold policySetMax; omega)
    exact ⟨b, hb⟩

/-- We say that the metadata `md` is *well formed* if no section of `md` is critical (every
    section id is below `Wire.sectionCritical`), the section ids are strictly increasing from 1
    (`sectionsIncreasing`, the order that the decoder accepts), no section has the id 2 of the
    link types section (`Wire.sectionLinkTypes`, which `cedarc` writes itself), and the hash and
    the schema id of `md` have 32 bytes each. On metadata whose sections are not increasing or
    contain the id 2, `compilePolicySetEncodedH` returns an error. -/
abbrev MetadataOk (md : Wire.Metadata) : Prop :=
  (∀ x ∈ md.sections, x.1 < Wire.sectionCritical) ∧ sectionsIncreasing md.sections = true ∧
    (∀ x ∈ md.sections, x.1 ≠ Wire.sectionLinkTypes) ∧ md.hash.size = 32 ∧ md.schemaId.size = 32

/-- We say that the compilation of the Lean input `inp` for the schema `s`, the kind `kind` and
    the metadata `md` *fits* if the input is within the limits of `cedarc --policies`
    (`Cedarc.Limits.withinLimits`, which `compilePolicySetEncodedH` checks) and the format
    measure `cedarcFormatMeas inp s kind md` is at most `2^30`. The format measure bounds every
    number that the Lean writer stores as a `u32` field and the size of the compiled policy set,
    which `encodePolicySet` limits to `2^30` bytes (`policySetMax`). It is a condition on the
    output of the Lean compiler: under it, `compilePolicySetEncodedH` returns bytes
    (`compilePolicySetEncodedH_ok`). -/
abbrev CompileFits (inp : Cedarc.TInput) (s : Schema) (kind : Kind) (md : Wire.Metadata) : Prop :=
  Cedarc.Limits.withinLimits inp s = true ∧ cedarcFormatMeas inp s kind md ≤ 2^30

/-- **The Rust `cedarc --full` and `--decision` return bytes on every accepted policy set.** Assume
    a 64-bit platform (`hplat`). Let the Rust input `inp`, schema `s` and metadata `md` be related
    to the Lean `inp'`, `s'` and `md'`, and let the hash `H` return 32 bytes on every input. Assume
    that `inp'` is accepted for `s'` (`Cedarc.Thm.AcceptedInput`), that `md'` is well formed
    (`MetadataOk`) and that the compilation of `inp'` for `s'`, the kind and `md'` fits
    (`CompileFits`). Then the Lean `compilePolicySetEncodedH` returns bytes `b`, the Rust compiler
    returns bytes `r` on `inp`, `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of
    `b`.

    In the Lean spec, the success of `compileSetT` is `acceptedT_compiles`
    (`spec/CedarcSpec/Thm/Compilation.lean`); the Rust side is
    `rust_cedarc_policy_set_encoded_complete`. -/
theorem rust_cedarc_accepted_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    (hacc : Cedarc.Thm.AcceptedInput inp' s') (hmdok : MetadataOk md')
    (hfits : CompileFits inp' s' (absProgKind kind) md') :
    ∃ b r, compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  obtain ⟨hw, hnv, hst, htc, lps, hl, hv⟩ := hacc
  obtain ⟨hcrit, hinc, hno, hmd32⟩ := hmdok
  obtain ⟨hlim, hfmt⟩ := hfits
  obtain ⟨cps, hc⟩ := Thm.acceptedT_compiles (kind := absProgKind kind) (mode := .dispatch)
    hw hnv hst (fun x hx => ⟨(htc x hx).1, (htc x hx).2.1⟩) (fun x hx => (htc x hx).2.2) hl hv
  obtain ⟨b, hb⟩ := compilePolicySetEncodedH_ok hH hc hlim hcrit hinc hno hmd32 hfmt
  obtain ⟨r, hr, er⟩ := rust_cedarc_policy_set_encoded_complete hplat hi hs kind hmd H hH hb
  exact ⟨b, r, hb, hr, er⟩

/-! ### `--trusted-cesc` -/

/-- **Completeness of the Rust `cedarc --trusted-cesc`.** Assume a 64-bit platform (`hplat`). Let
    the Rust input `inp`, compiled schema `cs` and metadata `md` be related to the Lean `inp'`,
    `cs'` and `md'`, and let the hash `H` return 32 bytes on every input. If
    `compilePolicySetEncodedHC inp' cs' kind md' H` returns the bytes `b`, then
    `decompile_schema cs` returns a schema `s`, the Rust compiler returns bytes `r` on `inp`, `s`,
    `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`.

    This is the converse of `rust_cedarc_policy_set_encoded_c`. It composes
    `rust_cedarc_decompile_complete` (`CompleteDecompile.lean`), which has no size hypothesis,
    with `rust_cedarc_policy_set_encoded_complete` on the decompiled schema. -/
theorem rust_cedarc_policy_set_encoded_c_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray}
    (hb : Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b) :
    ∃ s r, cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  unfold Cedarc.Schema.compilePolicySetEncodedHC at hb
  obtain ⟨s', hs', hb'⟩ := except_bind_ok_iff.1 hb
  obtain ⟨s, hd, hrs⟩ := rust_cedarc_decompile_complete hcs hs'
  obtain ⟨r, hr, er⟩ := rust_cedarc_policy_set_encoded_complete hplat hi hrs kind hmd H hH hb'
  exact ⟨s, r, hd, hr, er⟩

/-- **The Rust `cedarc --trusted-cesc` returns bytes on every accepted policy set.** Assume a
    64-bit platform (`hplat`). Let the Rust compiled schema `cs` be related to the tables `cs'`
    that `compileSchema s'` returns
    (`cedarc --schema` wrote them), and let the other hypotheses of
    `rust_cedarc_accepted_complete` (`AcceptedInput`, `MetadataOk` and `CompileFits`) hold on
    `s'`. Then the Lean `compilePolicySetEncodedHC`
    returns bytes `b`, `decompile_schema cs` returns a schema `s`, the Rust compiler returns bytes
    `r` on `inp`, `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`.

    In the Lean spec, `decompileSchema_compileSchema` (`spec/CedarcSpec/Thm/SchemaDecompile.lean`)
    states that `decompileSchema` returns `s'` on the tables of `compileSchema s'`. -/
theorem rust_cedarc_accepted_c_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs') {s' : Schema}
    (hsc : Cedarc.Schema.compileSchema s' = .ok cs')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    (hacc : Cedarc.Thm.AcceptedInput inp' s') (hmdok : MetadataOk md')
    (hfits : CompileFits inp' s' (absProgKind kind) md') :
    ∃ b s r, Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b ∧
      cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  obtain ⟨hw, hnv, hst, htc, lps, hl, hv⟩ := hacc
  obtain ⟨hcrit, hinc, hno, hmd32⟩ := hmdok
  obtain ⟨hlim, hfmt⟩ := hfits
  obtain ⟨cps, hc⟩ := Thm.acceptedT_compiles (kind := absProgKind kind) (mode := .dispatch)
    hw hnv hst (fun x hx => ⟨(htc x hx).1, (htc x hx).2.1⟩) (fun x hx => (htc x hx).2.2) hl hv
  obtain ⟨b, hb⟩ := compilePolicySetEncodedH_ok hH hc hlim hcrit hinc hno hmd32 hfmt
  have hbC : Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b := by
    rw [Cedarc.Thm.compilePolicySetEncodedHC_eq inp' _ md' H hsc]; exact hb
  obtain ⟨s, r, hd, hr, er⟩ :=
    rust_cedarc_policy_set_encoded_c_complete hplat hi hcs kind hmd H hH hbC
  exact ⟨b, s, r, hbC, hd, hr, er⟩

end CedarcProofs
