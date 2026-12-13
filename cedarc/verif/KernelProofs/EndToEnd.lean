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

import KernelProofs.ArtifactH
import KernelProofs.RelinkCheck
import KernelProofs.SchemaWrite
import KernelProofs.SchemaDecompile
import CedarcSpec.Thm.Compilation
import CedarcSpec.Thm.Authorization

/-!
# The Rust `cedarc` writes the bytes of the Lean `cedarc`

The three modes of the command-line tool (`spec/Cli/Cedarc.lean`, `cedarc/src/main.rs`) each
run the kernel in two stages around a SHA-256 the glue computes (`cedarc/src/lib.rs`:
`compile_artifact_h`, `compile_schema`, `relink`). The theorems below hold for any hash `H`:
if the digest the glue passes to the second stage holds the bytes of `H` of the bytes the first
stage returned, and both stages return `ok`, the Rust bytes are those the Lean function returns.

* `rust_cedarc_artifact`: `--full` and `--decision`, `compileArtifactH` (`Authorizer.lean:283`).
* `rust_cedarc_artifact_c`: `--full` and `--decision` with `--trusted-cesc`,
  `compileArtifactHC` (`SchemaDecompile.lean`): `decompile_schema` of the tables, then the
  stages of `rust_cedarc_artifact`. By `compileArtifactHC_eq` (`Thm/SchemaDecompile.lean`) it
  is `compileArtifactH` on the schema the tables were compiled from, given
  `FromCompileSchema`, which the Rust tool assumes and does not check.
* `rust_cedarc_schema`: `--schema`, `tablesOf s >>= fun t => compileSchemaArtifact (H t) s`
  (`Cli/Cedarc.lean`).
* `rust_cedarc_relink`: `--relink`, `compileRelink` (`Relink.lean:316`).

With `H` the SHA-256 of `Cli.Sha256.hash` and the same inputs, these are the bytes the Lean
`cedarc` writes. So every theorem stated over those bytes holds of the Rust bytes: the
end-to-end theorems of `cedarx/verif` (`KernelProofs/EndToEnd.lean`, `end_to_end`,
`end_to_end_t` and the decision variants, whose hypothesis is `compileArtifact … = .ok bytes`
or `compileArtifactH … = .ok bytes`) and of `cedarz/verif` (`CedarzProofs/Artifact.lean`). This
package does not require `cedarx/verif` or `cedarz/verif`; the equality is what transfers them.

The corollaries restate the theorems of `CedarcSpec/Thm` of the Rust output:
`rust_cedarc_accepted` (`compilesT_accepted`: the Rust tool writes an artifact only for a set
the validator accepts), `rust_cedarc_authorization` and `rust_cedarc_decision`
(`authorization_correct_t`, `decision_correct_t`: the set the Rust bytes encode, up to its links
digest, runs as Cedar on the VM), and `rust_cedarc_accepted_compiles` (`acceptedT_compiles`).

The programs the Lean compiler builds run the fixed sequences of optimization passes of
`CedarcSpec/Exec/Steps.lean`, and the Rust kernel calls the same steps in the same order
(`kernel/src/steps.rs`); `KernelProofs/Steps.lean` proves each Rust sequence against the `Step`
list of `CedarcSpec/OptPasses.lean`, and `decision_prog_rel` and `full_prog_rel` (`Pipeline.lean`)
carry that into the theorems below.

What the theorems assume, and what they do not say:
- The inputs are related (`RTInput`, `RSchema`, `RMetadata`, `RBytes`, `RLink`, `RStr`). The
  glue builds the kernel inputs from cedar-policy-core values and the metadata from SHA-256 and
  `tables_of`; that conversion is trusted, and checked by the differential tests
  (`cedarx-integration/tests/*_diff.rs`).
- The refinement is partial. A kernel error code, a failed `Vec` push or a function that does
  not terminate (`docs/CEDARC_RUST.md` §5) gives no bytes, and the theorems say nothing
  about it. In particular `rust_cedarc_accepted_compiles` gives the Lean artifact for an
  accepted set, not that the Rust tool returns it.
- When `tables_of` fails, the glue writes a schema id of 32 zeros, as the Lean tool does when
  `tablesOf` fails (`Cli/Cedarc.lean`); that the two fail on the same schemas is not
  proved.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.Schema
open Cedar.Thm (InstanceOfWellFormedEnvironment)
open Cedarc.Compiler (InputsCanonical)

namespace KernelProofs

/-- `--full`/`--decision`: on related inputs, for any hash `H` of the links digest, the bytes of
    the two kernel stages are those of `compileArtifactH inp' s' kind md' H`. -/
theorem rust_cedarc_artifact {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.authorizer.compile_artifact_h_1 inp s kind md = ok (.Ok (cps, md2, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.authorizer.compile_artifact_h_2 cps md2 d = ok (.Ok r)) :
    ∃ b, compileArtifactH inp' s' (absProgKind kind) md' H = .ok b ∧ RBytes r b :=
  compile_artifact_h_rel hi hs kind hmd H h1 hd h2

/-- `--trusted-cesc`: `decompile_schema` of the tables `cs` returns the schema `s`, and the
    two kernel stages on it write the bytes of `compileArtifactHC inp' cs' kind md' H`. The
    theorem does not use `FromCompileSchema`: it relates the Rust to the Lean function on any
    tables. -/
theorem rust_cedarc_artifact_c {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : CompiledSchema} (hcs : RCompiledSchema cs cs') {s : cedarc_kernel.types.Schema}
    (hd0 : cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s))
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.authorizer.compile_artifact_h_1 inp s kind md = ok (.Ok (cps, md2, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.authorizer.compile_artifact_h_2 cps md2 d = ok (.Ok r)) :
    ∃ b, Cedarc.Schema.compileArtifactHC inp' cs' (absProgKind kind) md' H = .ok b ∧ RBytes r b := by
  obtain ⟨s', hdec, hs⟩ := rust_cedarc_decompile hcs hd0
  obtain ⟨b, hb, hr⟩ := rust_cedarc_artifact hi hs kind hmd H h1 hd h2
  refine ⟨b, ?_, hr⟩
  simp only [Cedarc.Schema.compileArtifactHC, hdec, hb, Bind.bind, Except.bind]

/-- `--schema`: for any hash `H` of the tables, the bytes of `tables_of`, then
    `compile_schema_artifact` of the id, are those of
    `tablesOf s' >>= fun t => compileSchemaArtifact (H t) s'`. -/
theorem rust_cedarc_schema {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (H : ByteArray → ByteArray) {t d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.schema_check.tables_of s = ok (.Ok t))
    (hd : ∀ y, RBytes t y → RBytes d (H y))
    (h2 : cedarc_kernel.schema_check.compile_schema_artifact d s = ok (.Ok r)) :
    ∃ b, (tablesOf s' >>= fun t => compileSchemaArtifact (H t) s') = .ok b ∧ RBytes r b :=
  schema_artifact_h_rel hs H h1 hd h2

/-- `--relink`: on related inputs, for any hash `H` of the links digest, the bytes of the two
    kernel stages are those of `compileRelink H art' cesc' A R`. -/
theorem rust_cedarc_relink {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) (H : ByteArray → ByteArray)
    {sp : cedarc_kernel.relink.Split} {rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.relink.compile_relink_2 sp rows d = ok (.Ok r)) :
    ∃ b, compileRelink H art' cesc' A R = .ok b ∧ RBytes r b :=
  compile_relink_rel hart hc ha hR H h1 hd h2

/-- What `compileArtifactH` encodes: the set `compileSetT` compiles, with its links digest set
    to some `ld`, under the metadata with the link types section added. -/
theorem compileArtifactH_set {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compileArtifactH inp s kind md H = .ok b) :
    ∃ cps lt ld, compileSetT inp s kind = .ok cps ∧ linkTypesSection inp s = .ok lt ∧
      Wire.encodePolicySet { md with sections := md.sections ++ lt }
        { cps with linksDigest := ld } = .ok b := by
  unfold compileArtifactH at h
  cases hc : compileSetT inp s kind with
  | error _ => simp [hc, Bind.bind, Except.bind] at h
  | ok cps =>
  cases hl : linkTypesSection inp s with
  | error _ => simp [hc, hl, Bind.bind, Except.bind] at h
  | ok lt =>
  simp only [hc, hl, Bind.bind, Except.bind] at h
  split at h
  · exact ⟨cps, lt, cps.linksDigest, rfl, rfl, h⟩
  · cases hdi : Wire.linksDigestInput cps with
    | error _ => simp [hdi] at h
    | ok di => exact ⟨cps, lt, H di, rfl, rfl, by simpa [hdi] using h⟩

/-- `compiles_accepted` of the Rust output (`compilesT_accepted`): if the Rust tool writes an
    artifact, the schema is well formed, `validatePolicies` accepts the static policies, every
    template has a slot and a valid link, and every link links to a policy `validatePolicy`
    accepts. -/
theorem rust_cedarc_accepted {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.authorizer.compile_artifact_h_1 inp s kind md = ok (.Ok (cps, md2, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.authorizer.compile_artifact_h_2 cps md2 d = ok (.Ok r)) :
    s'.validateWellFormed = .ok () ∧ validatePolicies inp'.statics s' = .ok () ∧
      (∀ x ∈ inp'.templates, hasSlot x.2 = true ∧ hasValidLink x.2 s' = true) ∧
      ∃ lps, inp'.linked = .ok lps ∧ ∀ p ∈ lps, validatePolicy p s' = .ok () := by
  obtain ⟨b, hb, -⟩ := rust_cedarc_artifact hi hs kind hmd H h1 hd h2
  obtain ⟨c, -, -, hc, -, -⟩ := compileArtifactH_set hb
  exact Thm.compilesT_accepted hc

/-- `authorization_correct_t` of the Rust output: if the Rust tool writes the bytes `r` of a
    full artifact, they are the bytes of `compileArtifactH`, which encode the set `c` of
    `compileSetT` with some links digest; on every request of every environment of the schema
    the VM's run of `c` returns Cedar's response on the static policies followed by the linked
    policies, unless it runs out of memory. -/
theorem rust_cedarc_authorization {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.authorizer.compile_artifact_h_1 inp s .Full md = ok (.Ok (cps, md2, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.authorizer.compile_artifact_h_2 cps md2 d = ok (.Ok r)) :
    ∃ b c lt ld, compileArtifactH inp' s' .full md' H = .ok b ∧ RBytes r b ∧
      compileSetT inp' s' .full = .ok c ∧
      Wire.encodePolicySet { md' with sections := md'.sections ++ lt }
        { c with linksDigest := ld } = .ok b ∧
      ∀ {env : TypeEnv} {req : Request} {es : Entities} {store : Store},
        env ∈ s'.environments → InstanceOfWellFormedEnvironment req es env →
        InputsCanonical req es → Store.ofEntities es = some store →
        ∃ lps, inp'.linked = .ok lps ∧
          (isAuthorizedP c req store = .ok (isAuthorized req es (inp'.statics ++ lps)) ∨
           isAuthorizedP c req store = .error .outOfMemory) := by
  obtain ⟨b, hb, er⟩ := rust_cedarc_artifact hi hs .Full hmd H h1 hd h2
  obtain ⟨c, lt, ld, hc, -, he⟩ := compileArtifactH_set hb
  exact ⟨b, c, lt, ld, hb, er, hc, he, fun hmem henv hin hst =>
    Thm.authorization_correct_t hc hmem henv hin hst⟩

/-- `decision_correct_t` of the Rust output: as `rust_cedarc_authorization`, for a decision
    artifact: the VM's decision on `c` is Cedar's, unless it runs out of memory. -/
theorem rust_cedarc_decision {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
    {di d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.authorizer.compile_artifact_h_1 inp s .Decision md =
      ok (.Ok (cps, md2, di)))
    (hd : ∀ y, RBytes di y → RBytes d (H y))
    (h2 : cedarc_kernel.authorizer.compile_artifact_h_2 cps md2 d = ok (.Ok r)) :
    ∃ b c lt ld, compileArtifactH inp' s' .decision md' H = .ok b ∧ RBytes r b ∧
      compileSetT inp' s' .decision = .ok c ∧
      Wire.encodePolicySet { md' with sections := md'.sections ++ lt }
        { c with linksDigest := ld } = .ok b ∧
      ∀ {env : TypeEnv} {req : Request} {es : Entities} {store : Store},
        env ∈ s'.environments → InstanceOfWellFormedEnvironment req es env →
        InputsCanonical req es → Store.ofEntities es = some store →
        ∃ lps, inp'.linked = .ok lps ∧
          (decideP c req store = .ok (isAuthorized req es (inp'.statics ++ lps)).decision ∨
           decideP c req store = .error .outOfMemory) := by
  obtain ⟨b, hb, er⟩ := rust_cedarc_artifact hi hs .Decision hmd H h1 hd h2
  obtain ⟨c, lt, ld, hc, -, he⟩ := compileArtifactH_set hb
  exact ⟨b, c, lt, ld, hb, er, hc, he, fun hmem henv hin hst =>
    Thm.decision_correct_t hc hmem henv hin hst⟩

/-- `accepted_compiles` with the Rust output (`acceptedT_compiles`): for an accepted set, the
    Lean `compileSetT` compiles, and whenever the two Rust stages return bytes, they are those
    of `compileArtifactH`. That the Rust stages return `ok` is not proved (the refinement is
    partial). -/
theorem rust_cedarc_accepted_compiles {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {lps : Policies} (hw : s'.validateWellFormed = .ok ())
    (hst : validatePolicies inp'.statics s' = .ok ())
    (ht : ∀ x ∈ inp'.templates, hasSlot x.2 = true ∧ hasValidLink x.2 s' = true)
    (hl : inp'.linked = .ok lps) (hv : ∀ p ∈ lps, validatePolicy p s' = .ok ()) :
    (∃ c, compileSetT inp' s' (absProgKind kind) = .ok c) ∧
    ∀ {cps : cedarc_kernel.bytecode.PCompiledPolicySet} {md2 : cedarc_kernel.bytecode.Metadata}
      {di d r : alloc.vec.Vec Std.U8},
      cedarc_kernel.authorizer.compile_artifact_h_1 inp s kind md = ok (.Ok (cps, md2, di)) →
      (∀ y, RBytes di y → RBytes d (H y)) →
      cedarc_kernel.authorizer.compile_artifact_h_2 cps md2 d = ok (.Ok r) →
      ∃ b, compileArtifactH inp' s' (absProgKind kind) md' H = .ok b ∧ RBytes r b :=
  ⟨Thm.acceptedT_compiles hw hst ht hl hv, fun h1 hd h2 =>
    rust_cedarc_artifact hi hs kind hmd H h1 hd h2⟩

end KernelProofs
