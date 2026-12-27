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
import CedarcProofs.CompleteFull
import CedarcProofs.CompleteDecision
import CedarcProofs.CompleteTemplates
import CedarcProofs.CompleteEncoder
import CedarcProofs.CompleteEncoderLeanSize
import CedarcProofs.CompleteStage
import CedarcProofs.EndToEnd
import CedarcProofs.CompleteDecompile
import CedarcProofs.CompleteTypingSize
import CedarcSpec.Thm.SchemaDecompile

/-!
# Completeness of the Rust `cedarc --full` and `--decision`

`rust_cedarc_policy_set_encoded` (`EndToEnd.lean`) shows that, when the Rust compiler returns
bytes, they are the bytes of the Lean `compilePolicySetEncodedH`. This file proves the converse
(`rust_cedarc_policy_set_encoded_complete`): when the Lean `compilePolicySetEncodedH` returns
bytes, the Rust compiler returns the same bytes, provided that the hash `H` returns 32 bytes
(`HashOut32`) and that the combined measure `cedarcMeas` of the Lean inputs is at most
`Usize.max`. `rust_cedarc_accepted_complete` composes it with `acceptedT_compiles`: on every
policy set that the Cedar validator accepts for a well-formed, non-vacuous schema, both compilers
return bytes, and they are the same bytes. `rust_cedarc_policy_set_encoded_c_complete` and
`rust_cedarc_accepted_c_complete` are the same two theorems for `--trusted-cesc`.

We define the combined measure, `cedarcMeas inp s kind md`, as the maximum of the following
numbers, each computed from the Lean inputs by the Lean compiler:
- `setTMeas stageMeas inp s kind .dispatch`, the measure of `compile_set_t_i`
  (`CompleteTemplatesSet.lean`), with the measures of the stages that it calls (`stageMeas`):
  the typing pass, the full and decision paths, normalisation and the program compiler;
- `linkTypesMeas inp s`, the measure of `link_types_section_with`
  (`CompleteTemplatesLinkTypes.lean`);
- `linkTypesFitMeas inp s`, the largest number that the Lean writer of the link types section
  writes as a `u32` (`CompleteEncoderLinkTypes.lean`);
- on the set `cps` that `compileSetT` returns: the size of the links digest input
  (`digestMeas`), its wire measure (`wDigest`), and the wire measure of the encoded set
  (`wireMeasL`, on the sections that `linkTypesSection` returns).

Each number is `0` where the Lean function that computes it fails. The size of the bytes that
`compilePolicySetEncodedH` returns is not a component: it is at most `wireMeasL`
(`encodePolicySet_size_le_wireMeasL`, `CompleteEncoderLeanSize.lean`).

We define the format measure, `cedarcFormatMeas inp s kind md`, as the maximum of the three
numbers above that the Lean writer stores as a `u32`: `linkTypesFitMeas inp s`, `wDigest cps` and
`wireMeasL`. We define the measure of the
compilation stages, `cedarcCompileMeas inp s kind`, as the maximum of the first two numbers above,
`setTMeas stageMeas inp s kind .dispatch` and `linkTypesMeas inp s`. The other components of
`cedarcMeas` are at most the format measure (the size of the links digest input is at most its
wire measure, `digestMeas_le_wDigest`), so `cedarcCompileMeas` at most `Usize.max` and
`cedarcFormatMeas` at most `2^32 - 1` give `cedarcMeas` at most `Usize.max`
(`cedarcMeas_le_usize`). The theorems on accepted policy sets take these two bounds:
`cedarcCompileMeas` for the Rust compiler and `cedarcFormatMeas` for the Lean writer.

We define a second measure of the compilation stages, `cedarcCompileMeasS`, as `cedarcCompileMeas`
with `setTMeas stageMeasS` in place of `setTMeas stageMeas`. In `stageMeasS`, the components of
normalisation that `stageMeas` states on the typings (the width `andW` and the count `andN`) are
replaced by `12 * exprMeas p.toExpr + 4` on the policy `p`, which bounds them on the typings of the
typing pass (`CompleteTypingSize.lean`). For every input, `cedarcCompileMeas` is at most
`cedarcCompileMeasS` (`cedarcCompileMeas_le_cedarcCompileMeasS`); the input measures of
`CompletenessInput.lean` and `SizeCompileU.lean` bound `cedarcCompileMeasS`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

/-! ### The measures of the stages -/

/-- The measures of the functions of the generic tree engine, of `norm_step` and of the
    assembler. -/
noncomputable def irMeas : IRMeas :=
  ⟨indexMeas, indexTreeMeas, lowerTreeMeas, splitTreeMeas, normStepMeas, asmMeas⟩

/-- Returns the measure of `authorizer.compile_typed ps ms s kind mode` on the Lean policies
    `ps`, typings `ms` and schema `s`: the number of environments of `s` and, on `.full`, the
    measures of `steps.full_code` (`fullMeas`) and of `compile_prog` on the full code with one
    result slot per policy; on `.decision`, the measures of `steps.decision_code`
    (`decisionMeas`) and of `compile_prog` on the decision code with one result slot. -/
noncomputable def typedMeas (ps : List Policy) (ms : List Merged.MTypedExpr) (s : Schema)
    (kind : Kind) (mode : FullPath.Mode) : Nat :=
  max s.environments.length
    (match kind with
     | .full => max (fullMeas s.environments mode ps ms)
         (progMeas s.ets ps.length (Steps.fullCode s.environments mode ps ms))
     | .decision => max (decisionMeas irMeas Dec.dedupMeas s.environments ps ms)
         (progMeas s.ets 1 (Steps.decisionCode s.environments ps ms)))

/-- **Completeness of `authorizer.compile_typed`.** On Rust policies, typings and schema related
    to Lean ones, where the typings are those of `mergedIn` over the environments of the schema:
    if `compileTyped` returns a set and `typedMeas` fits in a `usize`, then `compile_typed`
    returns `Ok`. -/
theorem compile_typed_complete : CompileTypedComplete' typedMeas := by
  intro ps ps' hp ms ms' hm s s' hs hT kind mode hL hfit
  unfold typedMeas at hfit
  have he : envCount s.acts.val ≤ Usize.max := by rw [envCount_eq hs]; omega
  obtain ⟨v, hv, -⟩ := spec_ok_exists (environments_total s he)
  have ee := environments_rel hs hv
  obtain ⟨q, hq⟩ := hL
  obtain ⟨hd, hhd⟩ := policy_heads_total ps
  unfold cedarc_kernel.authorizer.compile_typed cedarc_kernel.authorizer.kind_prog
  cases kind with
  | Full =>
    simp only [compileTyped, absProgKind] at hq hfit
    obtain ⟨prog', hprog', -⟩ := bind_ok_ex hq
    have hsa : SharedActs (some s.acts) s'.environments := fun A hA => by
      simp only [Option.some.injEq] at hA; subst hA
      exact ⟨s'.acts, hs.2, fun e he => (environments_schema s' he).2⟩
    obtain ⟨c, hc⟩ := full_code_complete dec_total ee hsa mode hp hm (by omega)
    have ec := full_code_rel_steps ee hsa mode hp hm hc
    have hlen : (alloc.vec.Vec.len ps).val = ps'.length := by
      simp [alloc.vec.Vec.len, hp.length_eq]
    obtain ⟨pr, hpr⟩ := compile_prog_complete hs.1 ec (alloc.vec.Vec.len ps)
      (by rw [hlen]; exact ⟨_, hprog'⟩) (by rw [hlen]; omega)
    simp only [cedarc_kernel.authorizer.full_prog, hv, Std.bind_ok, hc, hpr, hhd]
    exact ⟨_, rfl⟩
  | Decision =>
    simp only [compileTyped, absProgKind] at hq hfit
    obtain ⟨prog', hprog', -⟩ := bind_ok_ex hq
    obtain ⟨c, hc⟩ := decision_code_complete_dedup irMeas asm_complete norm_step_complete
      ee hp hm hT (by omega)
    have ec := decision_code_rel_steps ee hp hm hc
    obtain ⟨pr, hpr⟩ := compile_prog_complete hs.1 ec 1#usize ⟨_, hprog'⟩ (by simpa using
      (show progMeas s'.ets 1 (Steps.decisionCode s'.environments ps' ms') ≤ Usize.max by omega))
    simp only [cedarc_kernel.authorizer.decision_prog, hv, Std.bind_ok, hc, hpr, hhd]
    exact ⟨_, rfl⟩

/-- The measures of the stages that `compile_set_t_i` calls. -/
noncomputable def stageMeas : StageMeas :=
  ⟨typedMeas, fullCodeOfMeas, decisionCodeOfMeas irMeas, normMergedMeas, progMeas⟩

/-- The stages that `compile_set_t_i` calls are complete for the measures `stageMeas`. -/
theorem stage_complete : StageComplete' stageMeas :=
  ⟨compile_typed_complete, full_path_code_of_complete dec_total,
    decision_path_code_of_complete irMeas asm_complete, norm_merged_complete,
    compile_prog_complete⟩

/-- Returns the measure of `authorizer.compile_typed` without the components that `typedMeas`
    takes on the typings: `typedMeas` with `fullMeasS` in place of `fullMeas` and
    `decisionMeasS` in place of `decisionMeas`. -/
noncomputable def typedMeasS (ps : List Policy) (ms : List Merged.MTypedExpr) (s : Schema)
    (kind : Kind) (mode : FullPath.Mode) : Nat :=
  max s.environments.length
    (match kind with
     | .full => max (fullMeasS s.environments mode ps ms)
         (progMeas s.ets ps.length (Steps.fullCode s.environments mode ps ms))
     | .decision => max (decisionMeasS irMeas s.environments ps ms)
         (progMeas s.ets 1 (Steps.decisionCode s.environments ps ms)))

/-- On typings that `mergedIn` computes over the environments of the schema, `typedMeas` is at
    most `typedMeasS`. -/
theorem typedMeas_le_typedMeasS {ps : List Policy} {ms : List Merged.MTypedExpr} {s : Schema}
    (hT : List.Forall₂ (fun p m => mergedIn p s.environments = .ok m) ps ms) (kind : Kind)
    (mode : FullPath.Mode) : typedMeas ps ms s kind mode ≤ typedMeasS ps ms s kind mode := by
  unfold typedMeas typedMeasS
  cases kind
  · have := fullMeas_le_fullMeasS mode hT
    dsimp only
    omega
  · have := decisionMeas_le_decisionMeasS irMeas rfl hT
    dsimp only
    omega

/-- The measures of the stages that `compile_set_t_i` calls, with the measures of the typing pass
    and of normalisation stated on the policies only: `typedMeasS`, and
    `12 * exprMeas p.toExpr + 4` for `norm_merged` on the policy `p`. It is a measure only:
    `norm_merged` is complete for `normMergedMeas`, which this measure bounds on the typings that
    `mergedIn` computes (`normMergedBound_mergedIn`). -/
noncomputable def stageMeasS : StageMeas :=
  { stageMeas with typed := typedMeasS, normMerged := fun p _ => 12 * exprMeas p.toExpr + 4 }

/-- For every input, schema, kind and mode, the measure `setTMeas stageMeas` of
    `compile_set_t_i` is at most `setTMeas stageMeasS`. -/
theorem setTMeas_le_stageMeasS (inp : Cedarc.TInput) (s : Schema) (kind : Kind)
    (mode : FullPath.Mode) : setTMeas stageMeas inp s kind mode ≤ setTMeas stageMeasS inp s kind mode :=
  setTMeas_mono stageMeas typedMeasS (fun p _ => 12 * exprMeas p.toExpr + 4) inp s kind mode
    (fun _ h => typedMeas_le_typedMeasS (Cedarc.Proof.typePolicies_inv h).2.2 kind mode)
    (fun _ _ _ h => CF.normMergedBound_mergedIn h)

/-! ### The combined measure -/

/-- Returns the combined measure of the Rust `cedarc --full` and `--decision` on the Lean input
    `inp`, schema `s`, kind `kind` and metadata `md`: the maximum of the measures
    listed in the module docstring. -/
noncomputable def cedarcMeas (inp : Cedarc.TInput) (s : Schema) (kind : Kind) (md : Wire.Metadata) :
    Nat :=
  max (setTMeas stageMeas inp s kind .dispatch)
  (max (linkTypesMeas inp s)
  (max (linkTypesFitMeas inp s)
  (match compileSetT inp s kind with
   | .ok cps => max (digestMeas cps) (max (wDigest cps)
       (match linkTypesSection inp s with
        | .ok lt => wireMeasL md cps lt
        | .error _ => 0))
   | .error _ => 0)))

/-- Returns the format measure of the Lean `compilePolicySetEncodedH` on the input `inp`,
    schema `s`, kind `kind` and metadata `md`: the maximum of the numbers that the Lean writer
    stores as a `u32`, which are `linkTypesFitMeas inp s` and, on the set `cps` that
    `compileSetT` returns, `wDigest cps` and `wireMeasL` on the sections that
    `linkTypesSection` returns. Each number is `0` where the Lean function that computes it
    fails. -/
noncomputable def cedarcFormatMeas (inp : Cedarc.TInput) (s : Schema) (kind : Kind)
    (md : Wire.Metadata) : Nat :=
  max (linkTypesFitMeas inp s)
  (match compileSetT inp s kind with
   | .ok cps => max (wDigest cps)
       (match linkTypesSection inp s with
        | .ok lt => wireMeasL md cps lt
        | .error _ => 0)
   | .error _ => 0)

/-! ### Helpers -/

/-- `Usize.max` is at least `2^32 - 1`. -/
theorem usize_max_ge_u32 : 4294967295 ≤ Usize.max := by
  rcases Usize.bounds_eq with h | h <;> rw [h] <;> simp [U32.max, U64.max, U32.numBits, U64.numBits]

/-- Every byte array of at most `Usize.max` bytes is held by a Rust vector. -/
theorem rbytes_exists (b : ByteArray) (h : b.size ≤ Usize.max) :
    ∃ v : alloc.vec.Vec Std.U8, RBytes v b := by
  refine ⟨alloc.vec.Vec.from (b.data.toList.map fun x => (⟨x.toBitVec⟩ : Std.U8))
    (by rw [List.length_map, Array.length_toList]; exact h), ?_⟩
  unfold RBytes
  rw [alloc.vec.Vec.from_val, List.map_map]
  conv => rhs; rw [← List.map_id b.data.toList]
  rfl

/-- A Rust vector holds the bytes of at most one byte array. -/
theorem rbytes_inj {v : alloc.vec.Vec Std.U8} {b b' : ByteArray} (h : RBytes v b)
    (h' : RBytes v b') : b = b' := by
  unfold RBytes at h h'
  rcases b with ⟨a⟩; rcases b' with ⟨a'⟩
  simp only at h h'
  rw [Array.toList_inj.mp (h.symm.trans h')]

/-! ### The measure of the compilation stages -/

/-- Returns the measure of the stages of the Rust `cedarc --full` and `--decision` before the
    encoding, on the Lean input `inp`, schema `s` and kind `kind`: the maximum of the measure of
    `compile_set_t_i` (`setTMeas stageMeas`) and of `link_types_section_with`
    (`linkTypesMeas`). It is `cedarcMeas` without the components of the encoded set; with the
    format measure below `2^32`, it bounds `cedarcMeas` (`cedarcMeas_le_usize`). -/
noncomputable def cedarcCompileMeas (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  max (setTMeas stageMeas inp s kind .dispatch) (linkTypesMeas inp s)

/-- For every set `cps` that `compileSetT` returns, if the wire measure of its links digest
    input is below `2^32`, the size of the links digest input is at most that wire measure. -/
theorem digestMeas_le_wDigest {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {cps : PCompiledPolicySet} (hc : compileSetT inp s kind = .ok cps)
    (h : wDigest cps ≤ 2^32 - 1) : digestMeas cps ≤ wDigest cps := by
  obtain ⟨y, hy, hs⟩ := linksDigestInput_fit cps (compileSetT_shape hc).2.2 (by omega)
  simp only [digestMeas, hy]; exact hs

/-- For every input, schema, kind and metadata: if the measure of the compilation stages is at
    most `Usize.max` and the format measure is below `2^32`, the combined measure is at most
    `Usize.max`. -/
theorem cedarcMeas_le_usize {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {md : Wire.Metadata}
    (h1 : cedarcCompileMeas inp s kind ≤ Usize.max) (h2 : cedarcFormatMeas inp s kind md ≤ 2^32 - 1) :
    cedarcMeas inp s kind md ≤ Usize.max := by
  have hu := usize_max_ge_u32
  unfold cedarcCompileMeas at h1
  unfold cedarcFormatMeas at h2
  unfold cedarcMeas
  split
  · rename_i cps hc
    simp only [hc] at h2
    have := digestMeas_le_wDigest hc (by omega)
    split at h2 <;> omega
  · omega

/-- Returns `cedarcCompileMeas inp s kind` with `setTMeas stageMeasS` in place of
    `setTMeas stageMeas`. -/
noncomputable def cedarcCompileMeasS (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  max (setTMeas stageMeasS inp s kind .dispatch) (linkTypesMeas inp s)

/-- For every input, schema and kind, `cedarcCompileMeas` is at most `cedarcCompileMeasS`. -/
theorem cedarcCompileMeas_le_cedarcCompileMeasS (inp : Cedarc.TInput) (s : Schema) (kind : Kind) :
    cedarcCompileMeas inp s kind ≤ cedarcCompileMeasS inp s kind := by
  have := setTMeas_le_stageMeasS inp s kind .dispatch
  unfold cedarcCompileMeas cedarcCompileMeasS
  omega

/-- The sections of the metadata `md` and the sections `lt` number at most `wireMeasL md cps lt`. -/
theorem sections_le_wireMeasL (md : Wire.Metadata) (cps : PCompiledPolicySet)
    (lt : List (UInt32 × ByteArray)) : md.sections.length + lt.length ≤ wireMeasL md cps lt := by
  unfold wireMeasL wSet wBody wMeta
  simp only [List.length_append]
  omega

/-! ### The converse of `rust_cedarc_policy_set_encoded` -/

/-- **Completeness of the Rust `cedarc --full` and `--decision`.** Let the Rust input `inp`,
    schema `s` and metadata `md` be related to the Lean `inp'`, `s'` and `md'`, and let the hash
    `H` return 32 bytes on every input. If `compilePolicySetEncodedH inp' s' kind md' H` returns
    the bytes `b` and the combined measure `cedarcMeas` of the Lean inputs is at most
    `Usize.max`, then the Rust compiler returns bytes `r` on `inp`, `s`, `kind` and `md` with the
    hash `H`, and `r` holds the bytes of `b`:

        compilePolicySetEncodedH inp' s' kind md' H = .ok b  →
          ∃ r, RustCompilePolicySet inp s kind md H r ∧ RBytes r b

    With `rust_cedarc_policy_set_encoded`, the Rust compiler returns bytes exactly when the Lean
    compiler does, under these hypotheses. `cedarcMeas` is a maximum of sizes and counts of
    values that the Lean compiler computes (module docstring). The hash `H` is used to build the
    digest of the links, which the Rust compiler holds in a vector. -/
theorem rust_cedarc_policy_set_encoded_complete {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray} (hb : compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b)
    (hfit : cedarcMeas inp' s' (absProgKind kind) md' ≤ Usize.max) :
    ∃ r, RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  unfold compilePolicySetEncodedH at hb
  cases hcq : compileSetT inp' s' (absProgKind kind) with
  | error _ => simp [hcq, Bind.bind, Except.bind] at hb
  | ok cps' =>
  cases hlq : linkTypesSection inp' s' with
  | error _ => simp [hcq, hlq, Bind.bind, Except.bind] at hb
  | ok lt' =>
  simp only [hcq, hlq, Bind.bind, Except.bind] at hb
  simp only [cedarcMeas, hcq, hlq] at hfit
  -- The first stage.
  obtain ⟨⟨c, infos⟩, hr0⟩ := compile_set_t_i_complete stageMeas stage_complete hi hs kind
    .Dispatch ⟨cps', hcq⟩ (by simp only [absMode]; omega)
  obtain ⟨q, hq, hc, einf⟩ := compile_set_t_i_rel hi hs kind .Dispatch hr0
  simp only [absMode, hcq, Except.ok.injEq] at hq
  subst hq
  dsimp only at hc einf
  obtain ⟨ltr, hltr⟩ := link_types_section_with_complete hi hs einf ⟨lt', hlq⟩
    (Cedarc.Proof.compileSetT_slotCandidatesFit hcq) (by omega)
  obtain ⟨lt'', hlt'', elt⟩ := link_types_section_with_rel hi hs einf hltr
  rw [hlq, Except.ok.injEq] at hlt''
  subst hlt''
  have hl1 := sections_le_wireMeasL md' cps' lt'
  obtain ⟨v, hv⟩ := append_sections_total md.sections ltr (by
    rw [hmd.2.2.2.length_eq, elt.length_eq]; omega)
  have hmd2 : RMetadata { md with sections := v } { md' with sections := md'.sections ++ lt' } := by
    refine ⟨hmd.1, hmd.2.1, hmd.2.2.1, ?_⟩
    dsimp only
    rw [append_sections_ok hv]
    exact List.rel_append hmd.2.2.2 elt
  have hlen := hc.2.2.2.1.length_eq
  have hH' : ∀ x, (H x).size ≤ Usize.max := fun x => by rw [hH x]; have := usize_max_ge_u32; omega
  by_cases hT : cps'.templates = []
  · -- Without templates: the digest input is empty and the set keeps its links digest.
    simp only [hT, List.isEmpty_nil, ↓reduceIte] at hb
    have h0 : alloc.vec.Vec.len c.templates = 0#usize := by
      apply (UScalar.eq_equiv _ _).mpr; simp [alloc.vec.Vec.len, hlen, hT]
    obtain ⟨r, hr, er⟩ := encode_policy_set_complete hmd2 hc hb (by
      simp only [encodeMeas, hb]
      have := encodePolicySet_size_le_wireMeasL (ld := cps'.linksDigest) hb; omega)
    obtain ⟨d, hd⟩ := rbytes_exists (H ByteArray.empty) (hH' _)
    refine ⟨r, ⟨c, { md with sections := v }, alloc.vec.Vec.new Std.U8, d, ?_, ?_, ?_⟩, er⟩
    · unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_1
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
    simp only [hdq] at hb hfit
    have h0 : ¬ alloc.vec.Vec.len c.templates = 0#usize := by
      intro e
      apply hT
      rw [← List.length_eq_zero_iff, ← hlen]
      have := congrArg UScalar.val e
      simpa [alloc.vec.Vec.len] using this
    obtain ⟨di, hdi, edi⟩ := links_digest_input_complete hc hdq (by omega)
    obtain ⟨d, hd⟩ := rbytes_exists (H y) (hH' _)
    obtain ⟨hk, hp, hps, ht', hl, hf, -⟩ := hc
    have hc' : RPCompiledPolicySet { c with links_digest := d } { cps' with linksDigest := H y } :=
      ⟨hk, hp, hps, ht', hl, hf, hd⟩
    obtain ⟨r, hr, er⟩ := encode_policy_set_complete hmd2 hc' hb (by
      simp only [encodeMeas, hb]
      have := encodePolicySet_size_le_wireMeasL hb; omega)
    refine ⟨r, ⟨c, { md with sections := v }, di, d, ?_, ?_, ?_⟩, er⟩
    · unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_1
      rw [hr0, Std.bind_ok]
      simp only [Std.uncurry_apply_pair, hltr, hv, h0, Std.bind_ok, ↓reduceIte, hdi]
    · intro y' hy'
      rw [← rbytes_inj edi hy']; exact hd
    · unfold cedarc_kernel.authorizer.compile_policy_set_encoded_h_2
      have hne : (alloc.vec.Vec.len c.templates != 0#usize) = true := by simpa using h0
      simp only [hne, ↓reduceIte, clone_bytes_total, Std.bind_ok, hr]

/-! ### Accepted policy sets -/

/-- **Success of the Lean `compilePolicySetEncodedH` on a compiled set.** For every set `cps`
    that `compileSetT inp s kind` returns, every metadata `md` with no critical section and a
    hash and a schema id of 32 bytes, and every hash `H` that returns 32 bytes: if
    `cedarcFormatMeas inp s kind md` is at most `2^30` (`policySetMax`), then
    `compilePolicySetEncodedH inp s kind md H` returns bytes. -/
theorem compilePolicySetEncodedH_ok {inp : TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} (hH : HashOut32 H)
    {cps : PCompiledPolicySet} (hc : compileSetT inp s kind = .ok cps)
    (hcrit : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical)
    (hmd32 : md.hash.size = 32 ∧ md.schemaId.size = 32)
    (hfit : cedarcFormatMeas inp s kind md ≤ 2^30) :
    ∃ b, compilePolicySetEncodedH inp s kind md H = .ok b := by
  obtain ⟨lt, hlt, -⟩ := linkTypesSection_ok inp s (by simp only [cedarcFormatMeas] at hfit; omega)
  simp only [cedarcFormatMeas, hc, hlt] at hfit
  unfold compilePolicySetEncodedH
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

/-- **The Rust `cedarc --full` and `--decision` return bytes on every accepted policy set.** Let
    the Rust input `inp`, schema `s` and metadata `md` be related to the Lean `inp'`, `s'` and
    `md'`, and let the hash `H` return 32 bytes on every input. Assume that the schema `s'` is
    well formed and non-vacuous (it has a request environment), that the Cedar validator accepts
    the static policies of `inp'`, that every template has a slot and a valid link, that every
    template with two slots has a schema with at most `slotCandidatesMax` slot candidates
    (`hcand`, the limit that `compileSetT` checks), and that the links of `inp'` give policies
    that the validator accepts. Assume that the metadata `md'` has
    no critical section and a hash and a schema id of 32 bytes, that the measure of the
    compilation stages `cedarcCompileMeas` of the Lean inputs is at most `Usize.max`, and that
    their format measure `cedarcFormatMeas` is at most `2^30`. The format measure bounds every
    `u32` field and the size of the compiled policy set, which `encodePolicySet` limits to
    `2^30` bytes (`policySetMax`). Then the Lean `compilePolicySetEncodedH`
    returns bytes `b`, the Rust compiler returns bytes `r` on `inp`, `s`, `kind` and `md` with
    the hash `H`, and `r` holds the bytes of `b`.

    In the Lean spec, the success of `compileSetT` is `acceptedT_compiles`
    (`spec/CedarcSpec/Thm/Compilation.lean`); the Rust side is
    `rust_cedarc_policy_set_encoded_complete`. -/
theorem rust_cedarc_accepted_complete {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    (hw : s'.validateWellFormed = .ok ()) (hnv : Cedarc.Schema.NonVacuous s')
    (hst : validatePolicies inp'.statics s' = .ok ())
    (ht : ∀ x ∈ inp'.templates, hasSlot x.2 = true ∧ hasValidLink x.2 s' = true)
    (hcand : ∀ x ∈ inp'.templates, slotCandidatesFit x.2 s' = true)
    {lps : Policies} (hl : inp'.linked = .ok lps) (hv : ∀ p ∈ lps, validatePolicy p s' = .ok ())
    (hcrit : ∀ x ∈ md'.sections, x.1 < Wire.sectionCritical)
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hfit : cedarcCompileMeas inp' s' (absProgKind kind) ≤ Usize.max)
    (hfmt : cedarcFormatMeas inp' s' (absProgKind kind) md' ≤ 2^30) :
    ∃ b r, compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  obtain ⟨cps, hc⟩ := Thm.acceptedT_compiles (kind := absProgKind kind) (mode := .dispatch)
    hw hnv hst ht hcand hl hv
  obtain ⟨b, hb⟩ := compilePolicySetEncodedH_ok hH hc hcrit hmd32 hfmt
  obtain ⟨r, hr, er⟩ := rust_cedarc_policy_set_encoded_complete hi hs kind hmd H hH hb
    (cedarcMeas_le_usize hfit (le_trans hfmt (by decide)))
  exact ⟨b, r, hb, hr, er⟩

/-! ### `--trusted-cesc` -/

/-- Returns the combined measure of `cedarc --trusted-cesc` on the Lean input `inp`, compiled
    schema `cs`, kind and metadata: `cedarcMeas` on the schema that `decompileSchema cs`
    returns, and `0` when it fails. -/
noncomputable def cedarcMeasC (inp : Cedarc.TInput) (cs : Cedarc.Schema.CompiledSchema)
    (kind : Kind) (md : Wire.Metadata) : Nat :=
  match Cedarc.Schema.decompileSchema cs with
  | .ok s => cedarcMeas inp s kind md
  | .error _ => 0

/-- **Completeness of the Rust `cedarc --trusted-cesc`.** Let the Rust input `inp`, compiled
    schema `cs` and metadata `md` be related to the Lean `inp'`, `cs'` and `md'`, and let the hash
    `H` return 32 bytes on every input. If `compilePolicySetEncodedHC inp' cs' kind md' H` returns
    the bytes `b` and `cedarcMeasC` of the Lean inputs is at most `Usize.max`, then
    `decompile_schema cs` returns a schema `s`, the Rust compiler returns bytes `r` on `inp`, `s`,
    `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`.

    This is the converse of `rust_cedarc_policy_set_encoded_c`. It composes
    `rust_cedarc_decompile_complete` (`CompleteDecompile.lean`), which has no size hypothesis,
    with `rust_cedarc_policy_set_encoded_complete` on the decompiled schema. -/
theorem rust_cedarc_policy_set_encoded_c_complete {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray}
    (hb : Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b)
    (hfit : cedarcMeasC inp' cs' (absProgKind kind) md' ≤ Usize.max) :
    ∃ s r, cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  unfold Cedarc.Schema.compilePolicySetEncodedHC at hb
  obtain ⟨s', hs', hb'⟩ := except_bind_ok_iff.1 hb
  obtain ⟨s, hd, hrs⟩ := rust_cedarc_decompile_complete hcs hs'
  simp only [cedarcMeasC, hs'] at hfit
  obtain ⟨r, hr, er⟩ := rust_cedarc_policy_set_encoded_complete hi hrs kind hmd H hH hb' hfit
  exact ⟨s, r, hd, hr, er⟩

/-- **The Rust `cedarc --trusted-cesc` returns bytes on every accepted policy set.** Let the
    Rust compiled schema `cs` be related to the tables `cs'` that `compileSchema s'` returns
    (`cedarc --schema` wrote them), and let the other hypotheses of
    `rust_cedarc_accepted_complete` hold on `s'`. Then the Lean `compilePolicySetEncodedHC`
    returns bytes `b`, `decompile_schema cs` returns a schema `s`, the Rust compiler returns bytes
    `r` on `inp`, `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`.

    In the Lean spec, `decompileSchema_compileSchema` (`spec/CedarcSpec/Thm/SchemaDecompile.lean`)
    states that `decompileSchema` returns `s'` on the tables of `compileSchema s'`. -/
theorem rust_cedarc_accepted_c_complete {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs') {s' : Schema}
    (hsc : Cedarc.Schema.compileSchema s' = .ok cs')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    (hw : s'.validateWellFormed = .ok ()) (hnv : Cedarc.Schema.NonVacuous s')
    (hst : validatePolicies inp'.statics s' = .ok ())
    (ht : ∀ x ∈ inp'.templates, hasSlot x.2 = true ∧ hasValidLink x.2 s' = true)
    (hcand : ∀ x ∈ inp'.templates, slotCandidatesFit x.2 s' = true)
    {lps : Policies} (hl : inp'.linked = .ok lps) (hv : ∀ p ∈ lps, validatePolicy p s' = .ok ())
    (hcrit : ∀ x ∈ md'.sections, x.1 < Wire.sectionCritical)
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hfit : cedarcCompileMeas inp' s' (absProgKind kind) ≤ Usize.max)
    (hfmt : cedarcFormatMeas inp' s' (absProgKind kind) md' ≤ 2^30) :
    ∃ b s r, Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b ∧
      cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  obtain ⟨cps, hc⟩ := Thm.acceptedT_compiles (kind := absProgKind kind) (mode := .dispatch)
    hw hnv hst ht hcand hl hv
  obtain ⟨b, hb⟩ := compilePolicySetEncodedH_ok hH hc hcrit hmd32 hfmt
  have hbC : Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b := by
    rw [Cedarc.Thm.compilePolicySetEncodedHC_eq inp' _ md' H hsc]; exact hb
  obtain ⟨s, r, hd, hr, er⟩ := rust_cedarc_policy_set_encoded_c_complete hi hcs kind hmd H hH hbC
    (by simp only [cedarcMeasC, Cedarc.Thm.decompileSchema_compileSchema hsc]
        exact cedarcMeas_le_usize hfit (le_trans hfmt (by decide)))
  exact ⟨b, s, r, hbC, hd, hr, er⟩

end CedarcProofs
