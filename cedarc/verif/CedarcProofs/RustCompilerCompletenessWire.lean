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
import CedarcProofs.Size.Wire.Pay
import CedarcProofs.RustCompilerCompleteness

/-!
# Completeness of the Rust `cedarc` on accepted policy sets, on the input measures

The theorems on accepted policy sets of `RustCompilerCompleteness.lean` take the hypothesis
`CompileFits`, a bound on the format measure `cedarcFormatMeas`, which is computed by the Lean
compiler. This module states them with `CompileFitsI`, the same hypothesis with the input
measure `cedarcWireMeasP inp s kind md` (`Size/Wire/Pay.lean`) in place of the format measure.
`cedarcWireMeasP` bounds `cedarcFormatMeas` (`cedarcFormatMeas_le_P`), and so every `u32` field and
the size of the compiled policy set. It is an explicit function of the sizes of the input listed
in the docstring of `CompletenessInput.lean`, with in addition the payload `polPay` of the static
policies and `templatePay` of each template (`Size/Pay.lean`) and the literal sums of
`Size/LitInput.lean`. The attribute hint words of the generated programs are not terms of the
measure.

`rust_cedarc_policy_set_encoded_complete_wire` and `rust_cedarc_policy_set_encoded_c_complete_wire`
are `rust_cedarc_policy_set_encoded_complete` and `rust_cedarc_policy_set_encoded_c_complete`,
which have no size hypothesis.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass
open Cedarc.Compiler (except_bind_ok_iff exprNodes mnodes)

namespace CedarcProofs

/-! ### The converse of `rust_cedarc_policy_set_encoded` -/

/-- **Completeness of the Rust `cedarc --full` and `--decision`.** This is
    `rust_cedarc_policy_set_encoded_complete`: assume a 64-bit platform (`hplat`), let the Rust
    input `inp`, schema `s` and metadata `md` be related to the Lean `inp'`, `s'` and `md'`, and
    let the hash `H` return 32 bytes on every input. If
    `compilePolicySetEncodedH inp' s' kind md' H` returns the bytes `b`, the Rust compiler returns
    bytes `r` on `inp`, `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`. -/
theorem rust_cedarc_policy_set_encoded_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray} (hb : compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b) :
    ∃ r, RustCompilePolicySet inp s kind md H r ∧ RBytes r b :=
  rust_cedarc_policy_set_encoded_complete hplat hi hs kind hmd H hH hb

/-- **Completeness of the Rust `cedarc --trusted-cesc`.** This is
    `rust_cedarc_policy_set_encoded_c_complete`: assume a 64-bit platform (`hplat`); if
    `compilePolicySetEncodedHC inp' cs' kind md' H` returns the bytes `b`, then
    `decompile_schema cs` returns a schema `s`, the Rust compiler returns bytes `r` on `inp`, `s`,
    `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`. -/
theorem rust_cedarc_policy_set_encoded_c_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    {b : ByteArray}
    (hb : Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b) :
    ∃ s r, cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b :=
  rust_cedarc_policy_set_encoded_c_complete hplat hi hcs kind hmd H hH hb

/-! ### Accepted policy sets on the input measures -/


/-- We say that the compilation of the Lean input `inp` for the schema `s`, the kind `kind` and
    the metadata `md` *fits on the input measures* if the input is within the limits of
    `cedarc --policies` (`Cedarc.Limits.withinLimits`) and `cedarcWireMeasP inp s kind md` is at
    most `2^30`. `cedarcWireMeasP` is an explicit function of the sizes of the input, listed in
    the module docstrings of `CompletenessInput.lean` and of this module; one of them, the number
    of slot candidates `(slotCandidates s).length`, is computed by the spec function
    `slotCandidates` and is at most `schemaSize s`. By `cedarcFormatMeas_le_P`, this implies
    `CompileFits inp s kind md`. -/
abbrev CompileFitsI (inp : Cedarc.TInput) (s : Schema) (kind : Kind) (md : Wire.Metadata) :
    Prop :=
  Cedarc.Limits.withinLimits inp s = true ∧ cedarcWireMeasP inp s kind md ≤ 2^30

/-- For every Lean input `inp`, schema `s`, kind `kind` and metadata `md`, if the compilation
    fits on the input measures (`CompileFitsI`), then it fits (`CompileFits`). -/
theorem CompileFitsI.fits {inp : Cedarc.TInput} {s : Schema} {kind : Kind} {md : Wire.Metadata}
    (h : CompileFitsI inp s kind md) : CompileFits inp s kind md :=
  ⟨h.1, le_trans (cedarcFormatMeas_le_P _ _ _ _) h.2⟩

/-- **The Rust `cedarc --full` and `--decision` return bytes on every accepted policy set whose
    input measures fit.** This is `rust_cedarc_accepted_complete` with the size hypothesis
    `CompileFits`, which is on values that the Lean compiler computes, replaced by
    `CompileFitsI` on the Lean input `inp'`, schema `s'`, kind and metadata `md'`. The other
    hypotheses and the conclusion are those of `rust_cedarc_accepted_complete`: the Lean
    `compilePolicySetEncodedH` returns bytes `b`, the Rust compiler returns bytes `r` on `inp`,
    `s`, `kind` and `md` with the hash `H`, and `r` holds the bytes of `b`. -/
theorem rust_cedarc_accepted_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
    {inp' : Cedarc.TInput} (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray) (hH : HashOut32 H)
    (hacc : Cedarc.Thm.AcceptedInput inp' s') (hmdok : MetadataOk md')
    (hfits : CompileFitsI inp' s' (absProgKind kind) md') :
    ∃ b r, compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b ∧
      RustCompilePolicySet inp s kind md H r ∧ RBytes r b :=
  rust_cedarc_accepted_complete hplat hi hs kind hmd H hH hacc hmdok hfits.fits

/-- **The Rust `cedarc --trusted-cesc` returns bytes on every accepted policy set whose input
    measures fit.** This is `rust_cedarc_accepted_c_complete` with `CompileFits`
    replaced by `CompileFitsI` on the Lean input `inp'`, schema `s'`, kind and metadata `md'`, as
    in `rust_cedarc_accepted_complete_wire`. The other hypotheses and
    the conclusion are those of `rust_cedarc_accepted_c_complete`: the Lean
    `compilePolicySetEncodedHC` returns bytes `b`, `decompile_schema cs` returns a schema `s`, the
    Rust compiler returns bytes `r` on `inp`, `s`, `kind` and `md` with the hash `H`, and `r`
    holds the bytes of `b`. -/
theorem rust_cedarc_accepted_c_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput}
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
  rust_cedarc_accepted_c_complete hplat hi hcs hsc kind hmd H hH hacc hmdok hfits.fits

end CedarcProofs
