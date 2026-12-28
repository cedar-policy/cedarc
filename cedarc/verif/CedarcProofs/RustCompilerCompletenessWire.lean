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
import CedarcProofs.Size.CompileU
import CedarcProofs.Size.Wire.Pay

/-!
# Completeness of the Rust `cedarc` under bounds on the input measures

The completeness theorems of `RustCompilerCompleteness.lean` take size hypotheses on values that the
Lean compiler computes: the measure of the compilation stages `cedarcCompileMeas`, the format
measure `cedarcFormatMeas`, and the combined measures `cedarcMeas` and `cedarcMeasC`. This module
states them with the hypotheses on two measures of the input:

* `cedarcCompileMeasB inp s kind`, the minimum of `cedarcCompileMeasI` (`CompletenessInput.lean`)
  and `cedarcCompileMeasU` (`Size/CompileU.lean`), which bounds `cedarcCompileMeas`
  (`cedarcCompileMeas_le_B`);
* `cedarcWireMeasP inp s kind md` (`Size/Wire/Pay.lean`), which bounds `cedarcFormatMeas`
  (`cedarcFormatMeas_le_P`), and so every `u32` field and the size of the compiled policy set.

Both are explicit functions of the sizes of the input listed in the docstring of
`CompletenessInput.lean`, with in addition the payload `polPay` of the static policies and
`templatePay` of each template (`Size/Pay.lean`) and the literal sums of `Size/LitInput.lean`. The
attribute hint words of the generated programs are not terms of either measure.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff exprNodes mnodes)

namespace CedarcProofs

/-- Returns `cedarcCompileMeasB` on the schema that `decompileSchema cs` returns, and `0` when
    it fails. -/
def cedarcCompileMeasBC (inp : Cedarc.TInput) (cs : Cedarc.Schema.CompiledSchema)
    (kind : Kind) : Nat :=
  match Cedarc.Schema.decompileSchema cs with
  | .ok s => cedarcCompileMeasB inp s kind
  | .error _ => 0

/-- Returns `cedarcWireMeasP` on the schema that `decompileSchema cs` returns, and `0` when it
    fails. -/
def cedarcWireMeasPC (inp : Cedarc.TInput) (cs : Cedarc.Schema.CompiledSchema)
    (kind : Kind) (md : Wire.Metadata) : Nat :=
  match Cedarc.Schema.decompileSchema cs with
  | .ok s => cedarcWireMeasP inp s kind md
  | .error _ => 0

/-- For every input `inp`, schema `s` and kind `kind`: if `cedarcCompileMeasB inp s kind` is at
    most `n`, then the measure of the compilation stages `cedarcCompileMeas inp s kind` is at most
    `n`. -/
theorem cedarcCompileMeas_le_B {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {n : Nat}
    (h : cedarcCompileMeasB inp s kind ≤ n) : cedarcCompileMeas inp s kind ≤ n :=
  le_trans (cedarcCompileMeas_le_cedarcCompileMeasS _ _ _)
    (le_trans (cedarcCompileMeasS_le_B _ _ _) h)

/-- For every input `inp`, schema `s`, kind `kind` and metadata `md`: if
    `cedarcCompileMeasB inp s kind ≤ Usize.max` and `cedarcWireMeasP inp s kind md ≤ 2^32 - 1`,
    then the combined measure `cedarcMeas inp s kind md` is at most `Usize.max`. -/
theorem cedarcMeas_le_usize_P {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} (hfit : cedarcCompileMeasB inp s kind ≤ Usize.max)
    (hfmt : cedarcWireMeasP inp s kind md ≤ 2^32 - 1) : cedarcMeas inp s kind md ≤ Usize.max :=
  cedarcMeas_le_usize (cedarcCompileMeas_le_B hfit) (le_trans (cedarcFormatMeas_le_P _ _ _ _) hfmt)

/-! ### The converse of `rust_cedarc_policy_set_encoded` on the input measures -/

/-- **Completeness of the Rust `cedarc --full` and `--decision`, on the input measures.** This is
    `rust_cedarc_policy_set_encoded_complete` with the hypothesis `cedarcMeas ≤ Usize.max`
    replaced by two hypotheses on the Lean input `inp'`, schema `s'`, kind and metadata `md'`:
    `hfit` states that `cedarcCompileMeasB` is at most `Usize.max`, and `hfmt` states that
    `cedarcWireMeasP` is below `2^32`. If `compilePolicySetEncodedH inp' s' kind md' H` returns
    the bytes `b`, the Rust compiler returns bytes `r` on the related `inp`, `s`, `kind` and `md`
    with the hash `H`, and `r` holds the bytes of `b`. The proof derives
    `cedarcMeas ≤ Usize.max` from `hfit` and `hfmt` (`cedarcMeas_le_usize_P`). -/
theorem rust_cedarc_policy_set_encoded_complete_wire {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray} (hb : compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b)
    (hfit : cedarcCompileMeasB inp' s' (absProgKind kind) ≤ Usize.max)
    (hfmt : cedarcWireMeasP inp' s' (absProgKind kind) md' ≤ 2^32 - 1) :
    ∃ r, RustCompilePolicySet inp s kind md H r ∧ RBytes r b :=
  rust_cedarc_policy_set_encoded_complete hi hs kind hmd H hH hb (cedarcMeas_le_usize_P hfit hfmt)

/-- **Completeness of the Rust `cedarc --trusted-cesc`, on the input measures.** This is
    `rust_cedarc_policy_set_encoded_c_complete` with the hypothesis `cedarcMeasC ≤ Usize.max`
    replaced by `hfit : cedarcCompileMeasBC ≤ Usize.max` and `hfmt : cedarcWireMeasPC ≤ 2^32 - 1`,
    the measures `cedarcCompileMeasB` and `cedarcWireMeasP` on the schema that
    `decompileSchema cs'` returns. If `compilePolicySetEncodedHC inp' cs' kind md' H` returns the
    bytes `b`, then `decompile_schema cs` returns a schema `s`, the Rust compiler returns bytes `r`
    on `inp`, `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`. -/
theorem rust_cedarc_policy_set_encoded_c_complete_wire {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray}
    (hb : Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b)
    (hfit : cedarcCompileMeasBC inp' cs' (absProgKind kind) ≤ Usize.max)
    (hfmt : cedarcWireMeasPC inp' cs' (absProgKind kind) md' ≤ 2^32 - 1) :
    ∃ s r, cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b := by
  have hb' := hb
  unfold Cedarc.Schema.compilePolicySetEncodedHC at hb'
  obtain ⟨s', hs', -⟩ := except_bind_ok_iff.1 hb'
  refine rust_cedarc_policy_set_encoded_c_complete hi hcs kind hmd H hH hb ?_
  simp only [cedarcCompileMeasBC, cedarcWireMeasPC, hs'] at hfit hfmt
  simp only [cedarcMeasC, hs']
  exact cedarcMeas_le_usize_P hfit hfmt

/-! ### Accepted policy sets on the input measures -/


/-- We say that the compilation of the Lean input `inp` for the schema `s`, the kind `kind` and
    the metadata `md` *fits on the input measures* if `cedarcCompileMeasB inp s kind` is at most
    `Usize.max` and `cedarcWireMeasP inp s kind md` is at most `2^30`. Both are explicit
    functions of the sizes of the input, listed in the module docstrings of
    `CompletenessInput.lean` and of this module; one of them, the number of slot candidates
    `(slotCandidates s).length`, is computed by the spec function `slotCandidates` and is at most
    `schemaSize s`. By `cedarcCompileMeas_le_B` and `cedarcFormatMeas_le_P`, this implies
    `CompileFits inp s kind md`. -/
abbrev CompileFitsI (inp : Cedarc.TInput) (s : Schema) (kind : Kind) (md : Wire.Metadata) :
    Prop :=
  cedarcCompileMeasB inp s kind ≤ Usize.max ∧ cedarcWireMeasP inp s kind md ≤ 2^30

/-- For every Lean input `inp`, schema `s`, kind `kind` and metadata `md`, if the compilation
    fits on the input measures (`CompileFitsI`), then it fits (`CompileFits`). -/
theorem CompileFitsI.fits {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {md : Wire.Metadata}
    (h : CompileFitsI inp s kind md) : CompileFits inp s kind md :=
  ⟨cedarcCompileMeas_le_B h.1, le_trans (cedarcFormatMeas_le_P _ _ _ _) h.2⟩

/-- **The Rust `cedarc --full` and `--decision` return bytes on every accepted policy set whose
    input measures fit.** This is `rust_cedarc_accepted_complete` with the size hypothesis
    `CompileFits`, which is on values that the Lean compiler computes, replaced by
    `CompileFitsI` on the Lean input `inp'`, schema `s'`, kind and metadata `md'`. The other
    hypotheses and the conclusion are those of `rust_cedarc_accepted_complete`: the Lean
    `compilePolicySetEncodedH` returns bytes `b`, the Rust compiler returns bytes `r` on `inp`,
    `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`. -/
theorem rust_cedarc_accepted_complete_wire {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    (hacc : Cedarc.Thm.AcceptedInput inp' s') (hmdok : MetadataOk md')
    (hfits : CompileFitsI inp' s' (absProgKind kind) md') :
    ∃ b r, compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b :=
  rust_cedarc_accepted_complete hi hs kind hmd H hH hacc hmdok hfits.fits

/-- **The Rust `cedarc --trusted-cesc` returns bytes on every accepted policy set whose input
    measures fit.** This is `rust_cedarc_accepted_c_complete` with `CompileFits`
    replaced by `CompileFitsI` on the Lean input `inp'`, schema `s'`, kind and metadata `md'`, as
    in `rust_cedarc_accepted_complete_wire`. The other hypotheses and
    the conclusion are those of `rust_cedarc_accepted_c_complete`: the Lean
    `compilePolicySetEncodedHC` returns bytes `b`, `decompile_schema cs` returns a schema `s`, the
    Rust compiler returns bytes `r` on `inp`, `s`, `kind` and `md` with the hash `H`, and `r`
    holds the bytes of `b`. -/
theorem rust_cedarc_accepted_c_complete_wire {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs') {s' : Schema}
    (hsc : Cedarc.Schema.compileSchema s' = .ok cs')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    (hacc : Cedarc.Thm.AcceptedInput inp' s') (hmdok : MetadataOk md')
    (hfits : CompileFitsI inp' s' (absProgKind kind) md') :
    ∃ b s r, Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b ∧
      cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b :=
  rust_cedarc_accepted_c_complete hi hcs hsc kind hmd H hH hacc hmdok hfits.fits

end CedarcProofs
