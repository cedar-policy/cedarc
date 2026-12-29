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
import CedarcProofs.Complete.Full
import CedarcProofs.Complete.Decision
import CedarcProofs.Complete.Templates
import CedarcProofs.Complete.Encoder
import CedarcProofs.Complete.Encoder.LeanSize
import CedarcProofs.Complete.Stage
import CedarcProofs.RustCompilerSoundness
import CedarcProofs.CompleteDecompile
import CedarcProofs.Complete.TypingSize
import CedarcSpec.Thm.SchemaDecompile

/-!
# The measures of the Rust `cedarc --full` and `--decision`

This file defines the measures of the stages of the Rust `cedarc --full` and `--decision`, proves
that the stages that `compile_set_t_i` calls are complete for them (`compile_typed_complete`,
`stage_complete`), and defines the measures that the completeness theorems of
`RustCompilerCompleteness.lean` bound.

We define the measure of the compilation stages, `cedarcCompileMeas inp s kind`, as the maximum
of two numbers, each computed from the Lean inputs by the Lean compiler and `0` where the Lean
function that computes it fails:
- `setTMeas stageMeas inp s kind .dispatch`, the measure of `compile_set_t_i`
  (`Complete/Templates/Set.lean`), with the measures of the stages that it calls (`stageMeas`):
  the typing pass, the full and decision paths, normalisation and the program compiler;
- `linkTypesMeas inp s`, the measure of `link_types_section_with`
  (`Complete/Templates/LinkTypes.lean`).

We define a second measure of the compilation stages, `cedarcCompileMeasS`, as `cedarcCompileMeas`
with `setTMeas stageMeasS` in place of `setTMeas stageMeas`. In `stageMeasS`, the components of
normalisation that `stageMeas` states on the typings (the width `andW` and the count `andN`) are
replaced by `12 * exprMeas p.toExpr + 4` on the policy `p`, which bounds them on the typings of the
typing pass (`Complete/TypingSize.lean`). For every input, `cedarcCompileMeas` is at most
`cedarcCompileMeasS` (`cedarcCompileMeas_le_cedarcCompileMeasS`); the input measures of
`CompletenessInput.lean`, `Size/CompileU.lean` and `Size/CompileN.lean` bound
`cedarcCompileMeasS`.

We define the format measure, `cedarcFormatMeas inp s kind md`, as the maximum of the numbers that
the Lean writer stores as a `u32`: `linkTypesFitMeas inp s`, the largest number that the writer
of the link types section stores (`Complete/Encoder/LinkTypes.lean`), and, on the set `cps` that
`compileSetT` returns, the wire measure of the links digest input (`wDigest cps`) and of the
encoded set (`wireMeasL`, on the sections that `linkTypesSection` returns). The encoded set has at
most `wireMeasL` bytes (`encodePolicySet_size_le_wireMeasL`, `Complete/Encoder/LeanSize.lean`).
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

/-! ### The format measure -/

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
    (`linkTypesMeas`). -/
noncomputable def cedarcCompileMeas (inp : Cedarc.TInput) (s : Schema) (kind : Kind) : Nat :=
  max (setTMeas stageMeas inp s kind .dispatch) (linkTypesMeas inp s)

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

end CedarcProofs
