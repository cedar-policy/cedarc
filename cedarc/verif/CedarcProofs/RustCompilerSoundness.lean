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

import CedarcProofs.ArtifactH
import CedarcProofs.RelinkCheck
import CedarcProofs.SchemaWrite
import CedarcProofs.SchemaDecompile
import CedarcSpec.Thm.Compilation
import CedarcSpec.Thm.Authorization
import CedarcSpec.Thm.SchemaSorted

/-!
# Soundness of the Rust `cedarc` with respect to the Lean `cedarc`

The three modes of the command-line tool (`spec/Cli/Cedarc.lean`, `cedarc/src/main.rs`) each
run the kernel in two stages around a SHA-256 that the main crate computes (`cedarc/src/lib.rs`:
`compile_policy_set_encoded_h`, `compile_schema`, `relink`). We define one proposition for each
mode, which states that the Rust function returns the bytes `r` with the hash `H`: the two kernel
stages return `ok`, and the digest that the main crate passes to the second stage holds the bytes
of `H` of the bytes that the first stage returned. These are `RustCompilePolicySet`,
`RustCompileSchema` and `RustRelink`. The theorems below hold for any hash `H`: under one of these
propositions, the Rust bytes are those that the Lean function returns.

* `rust_cedarc_policy_set_encoded`: `--full` and `--decision`, `compilePolicySetEncodedH`
  (`Authorizer.lean`).
* `rust_cedarc_policy_set_encoded_c`: `--full` and `--decision` with `--trusted-cesc`,
  `compilePolicySetEncodedHC` (`SchemaDecompile.lean`): `decompile_schema` of the tables, then the
  stages of `rust_cedarc_policy_set_encoded`. By `compilePolicySetEncodedHC_eq`
  (`Thm/SchemaDecompile.lean`) it is `compilePolicySetEncodedH` on the schema the tables were
  compiled from, given `FromCompileSchema`, which the Rust tool assumes and does not check.
* `rust_cedarc_schema`: `--schema`, `tablesOf s >>= fun t => compileSchemaEncoded (H t) s`
  (`Cli/Cedarc.lean`).
* `rust_cedarc_schema_sorted`: when the schema has an environment, the eid lists of the tables
  the Rust `--schema` writes are strictly increasing (`compileSchema_eids_sorted`); the cedarx
  decoder rejects a list that is not, and `decode_schema_complete` (`cedarx/verif`) applies to
  these bytes.
* `rust_cedarc_relink`: `cedarc relink`, `compileRelink` (`Relink.lean`).

With `H` the SHA-256 of `Cli.Sha256.hash` and the same inputs, these are the bytes the Lean
`cedarc` writes. So every theorem stated over those bytes holds of the Rust bytes. This package
does not require `cedarx/verif` or `cedarz/verif`. The composition with the end-to-end theorems of
`cedarx/verif` (`end_to_end_checked` and its variants, `CedarxProofs/CorrectOnBytesChecked.lean`,
whose hypothesis is `compilePolicySetEncoded … = .ok bytes` or
`compilePolicySetEncodedT … = .ok bytes`) is proved in the package `verif/`:
`Verif.cedarc_cedarx_end_to_end`, `cedarc_cedarx_end_to_end_decision` and their `_t` variants
(`verif/Verif/CompilerRuntimeComposition.lean`) start from `RustCompilePolicySet` and
`RustCompileSchema` and conclude Cedar's response of the cedarx kernel. The theorems of
`cedarz/verif` (`CedarzProofs/Artifact.lean`) are not composed with these; the equality of the bytes
is what transfers them.

The corollaries restate the theorems of `CedarcSpec/Thm` of the Rust output:
`rust_cedarc_accepted` (`compilesT_accepted`: the Rust tool writes a compiled policy set only for
a set the validator accepts), `rust_cedarc_authorization` and `rust_cedarc_decision`
(`authorization_correct_t`, `decision_correct_t`: the set the Rust bytes encode, up to its links
digest, runs as Cedar on the VM), and `rust_cedarc_accepted_compiles` (`acceptedT_compiles`).

The programs the Lean compiler builds run the fixed sequences of optimization passes of
`CedarcSpec/Exec/Steps.lean`, and the Rust kernel calls the same steps in the same order
(`kernel/src/steps.rs`); `CedarcProofs/Steps.lean` proves each Rust sequence against the `Step`
list of `CedarcSpec/OptPasses.lean`, and `decision_prog_rel` and `full_prog_rel` (`Pipeline.lean`)
carry that into the theorems below.

What the theorems assume, and what they do not say:
- The inputs are related (`RTInput`, `RSchema`, `RMetadata`, `RBytes`, `RLink`, `RStr`). The
  glue builds the kernel inputs from cedar-policy-core values and the metadata from SHA-256 and
  `tables_of`; that conversion is trusted, and checked by the differential tests
  (`cedarx-integration/tests/*_diff.rs`).
- The refinement is partial. A kernel error code, a failed `Vec` push or a function that does
  not terminate (`docs/CEDARC_RUST.md` §5) gives no bytes, and the theorems say nothing
  about it. In particular `rust_cedarc_accepted_compiles` gives the compiled policy set of the
  Lean compiler for an accepted set on a well-formed, non-vacuous schema, not that the Rust tool
  returns it. The converse theorems, on a 64-bit platform, are in
  `RustCompilerCompleteness.lean`: `rust_cedarc_policy_set_encoded_complete` (with no hypothesis
  on the size of the input), `rust_cedarc_accepted_complete` (the Rust tool returns bytes on an
  accepted set) and their `--trusted-cesc` variants.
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

namespace CedarcProofs

/-- The Rust `cedarc::compile_policy_set_encoded_h` with the hash `H` returns the bytes `r` on the
    input `inp`, the schema `s`, the kind `kind` and the metadata `md`. The kernel runs in two
    stages around the hash: the first stage, `compile_policy_set_encoded_h_1`, checks the limits
    on the input (`limits.rs`) and the order of the sections of `md` and returns the compiled set
    `cps`, the metadata `md2` with the link types section inserted into its sections, and the bytes
    `di` of the links digest input; the main crate computes the digest `d`, which holds `H` of the
    bytes of `di`; the second stage, `compile_policy_set_encoded_h_2`, writes `d` into the compiled
    set and encodes it as `r`. -/
def RustCompilePolicySet (inp : cedarc_kernel.tinput.TInput) (s : cedarc_kernel.types.Schema)
    (kind : cedarc_kernel.bytecode.Kind) (md : cedarc_kernel.bytecode.Metadata)
    (H : ByteArray → ByteArray) (r : alloc.vec.Vec Std.U8) : Prop :=
  ∃ (cps : cedarc_kernel.bytecode.PCompiledPolicySet) (md2 : cedarc_kernel.bytecode.Metadata)
    (di d : alloc.vec.Vec Std.U8),
    cedarc_kernel.authorizer.compile_policy_set_encoded_h_1 inp s kind md = ok (.Ok (cps, md2, di)) ∧
    (∀ y, RBytes di y → RBytes d (H y)) ∧
    cedarc_kernel.authorizer.compile_policy_set_encoded_h_2 cps md2 d = ok (.Ok r)

/-- The Rust `cedarc::compile_schema` with the hash `H` returns the bytes `r` of the compiled
    schema of `s`: `tables_of` returns the tables `t` of `s`, the main crate computes the schema id
    `d`, which holds `H` of the bytes of `t`, and `compile_schema_encoded` returns `r` with the
    schema id `d`. -/
def RustCompileSchema (s : cedarc_kernel.types.Schema) (H : ByteArray → ByteArray)
    (r : alloc.vec.Vec Std.U8) : Prop :=
  ∃ t d : alloc.vec.Vec Std.U8, cedarc_kernel.schema_check.tables_of s = ok (.Ok t) ∧
    (∀ y, RBytes t y → RBytes d (H y)) ∧
    cedarc_kernel.schema_check.compile_schema_encoded d s = ok (.Ok r)

/-- The Rust `cedarc::relink_with_links` with the hash `H` returns the bytes `r` on the compiled
    policy set `art`, the compiled schema `cesc`, the links to add `a` and the ids to remove `rm`.
    The kernel runs in two stages around the hash: the first stage, `compile_relink_1`, returns the
    split policy set `sp`, the new link rows `rows` and the links digest input `di`; the main crate
    computes the digest `d`, which holds `H` of the bytes of `di`; the second stage,
    `compile_relink_2`, writes `r`. -/
def RustRelink (art cesc : alloc.vec.Vec Std.U8)
    (a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy)
    (rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (H : ByteArray → ByteArray)
    (r : alloc.vec.Vec Std.U8) : Prop :=
  ∃ (sp : cedarc_kernel.relink.Split) (rows : alloc.vec.Vec cedarc_kernel.bytecode.PLink)
    (di d : alloc.vec.Vec Std.U8),
    cedarc_kernel.relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di)) ∧
    (∀ y, RBytes di y → RBytes d (H y)) ∧
    cedarc_kernel.relink.compile_relink_2 sp rows d = ok (.Ok r)

/-- **Soundness of the Rust `cedarc --full` and `--decision`.** Let the Rust input `inp`, schema
    `s` and metadata `md` be related to the Lean `inp'`, `s'` and `md'` (`hi`, `hs`, `hmd`), and
    let `H` be a hash function. If the Rust compiler returns the bytes `r` on `inp`, `s`, `kind`
    and `md` with the hash `H`, then the Lean compiler returns bytes `b` on `inp'`, `s'`, `kind`
    and `md'` with the same hash, and `r` holds the bytes of `b`:

        RustCompilePolicySet inp s kind md H r  →
          ∃ b, compilePolicySetEncodedH inp' s' kind md' H = .ok b ∧ RBytes r b

    This is partial correctness: the theorem says nothing when the Rust compiler fails
    (`GUARANTEES.md`, A7). The converse, on a 64-bit platform, is
    `rust_cedarc_policy_set_encoded_complete` (`RustCompilerCompleteness.lean`). `cedarc` takes `H`
    to be SHA-256. The hypothesis `hr` (`RustCompilePolicySet`) states the two kernel stages and the
    hash between them.

    That the main crate builds `inp`, `s` and `md` related to what the Lean `cedarc` decodes
    from the same input is not proved; it is tested (`GUARANTEES.md`, G16). -/
theorem rust_cedarc_policy_set_encoded {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {r : alloc.vec.Vec Std.U8} (hr : RustCompilePolicySet inp s kind md H r) :
    ∃ b, compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b ∧ RBytes r b :=
  let ⟨_, _, _, _, h1, hd, h2⟩ := hr
  compile_policy_set_encoded_h_rel hi hs kind hmd H h1 hd h2

/-- **Soundness of the Rust `cedarc --trusted-cesc`.** Let the Rust tables `cs` be related to the
    Lean tables `cs'` (`hcs`), and let `decompile_schema` return the schema `s` from `cs` (`hd0`).
    Under the other hypotheses of `rust_cedarc_policy_set_encoded`, if the Rust compiler returns the
    bytes `r` on `s`, then the Lean `compilePolicySetEncodedHC` returns bytes `b` on `cs'`, and `r`
    holds the bytes of `b`.

    The theorem holds for any tables. With the assumption that they were written by
    `cedarc --schema` (`FromCompileSchema`), `compilePolicySetEncodedHC_eq`
    (`spec/CedarcSpec/Thm/SchemaDecompile.lean`) shows that `b` is the output of
    `compilePolicySetEncodedH` on the schema the tables were compiled from. -/
theorem rust_cedarc_policy_set_encoded_c {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : CompiledSchema} (hcs : RCompiledSchema cs cs') {s : cedarc_kernel.types.Schema}
    (hd0 : cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s))
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {r : alloc.vec.Vec Std.U8} (hr : RustCompilePolicySet inp s kind md H r) :
    ∃ b, Cedarc.Schema.compilePolicySetEncodedHC inp' cs' (absProgKind kind) md' H = .ok b ∧ RBytes r b := by
  obtain ⟨s', hdec, hs⟩ := rust_cedarc_decompile hcs hd0
  obtain ⟨b, hb, hr⟩ := rust_cedarc_policy_set_encoded hi hs kind hmd H hr
  refine ⟨b, ?_, hr⟩
  simp only [Cedarc.Schema.compilePolicySetEncodedHC, hdec, hb, Bind.bind, Except.bind]

/-- **Soundness of the Rust `cedarc --schema`.** Let the Rust schema `s` be related to the Lean
    schema `s'` (`hs`), and let `H` be a hash function. If the Rust `compile_schema` returns the
    bytes `r` of the compiled schema of `s` with the hash `H` (`hr`, `RustCompileSchema`), then

        ∃ b, (tablesOf s' >>= fun t => compileSchemaEncoded (H t) s') = .ok b ∧ RBytes r b

    `cedarc` takes `H` to be SHA-256. The converse holds under size bounds
    (`rust_cedarc_schema_total`, `CedarcProofs/RustCompilerTotalitySchema.lean`). -/
theorem rust_cedarc_schema {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (H : ByteArray → ByteArray) {r : alloc.vec.Vec Std.U8} (hr : RustCompileSchema s H r) :
    ∃ b, (tablesOf s' >>= fun t => compileSchemaEncoded (H t) s') = .ok b ∧ RBytes r b :=
  let ⟨_, _, h1, hd, h2⟩ := hr
  compile_schema_encoded_h_rel hs H h1 hd h2

/-- **Sorted eid lists in the output of the Rust `cedarc --schema`.** Under the hypotheses of
    `rust_cedarc_schema`, if the Lean schema `s'` has an environment `env` (`henv`), then the bytes
    `r` hold the bytes `b` of `encodeSchema id cs`, for a schema id `id` and the compiled schema
    `cs` returned by `compileSchema s'`, and every eid list of the entity nodes and of the entity
    type entries of `cs` is strictly increasing. These are the lists that the cedarx decoder
    `decode_schema` requires to be strictly increasing.
    In the Lean spec, this is `compileSchema_eids_sorted` (`spec/CedarcSpec/Thm/SchemaSorted.lean`)
    applied to the output of `rust_cedarc_schema`. -/
theorem rust_cedarc_schema_sorted {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (H : ByteArray → ByteArray) {r : alloc.vec.Vec Std.U8} (hr : RustCompileSchema s H r)
    {env : TypeEnv} (henv : env ∈ s'.environments) :
    ∃ id cs b, compileSchema s' = .ok cs ∧ encodeSchema id cs = .ok b ∧ RBytes r b ∧
      (∀ (i : Nat) (ty : EntityType) (e : Eids), cs.nodes[i]? = some (.entity ty e) →
        Cedarc.Schema.Thm.EidsSorted e) ∧
      (∀ x ∈ cs.ets, Cedarc.Schema.Thm.EidsSorted x.eids) := by
  obtain ⟨b, hb, hr⟩ := rust_cedarc_schema hs H hr
  cases ht : tablesOf s' with
  | error e => rw [ht] at hb; cases hb
  | ok tb =>
    rw [ht] at hb
    simp only [Bind.bind, Except.bind, compileSchemaEncoded] at hb
    cases hc : compileSchema s' with
    | error e => rw [hc] at hb; cases hb
    | ok cs =>
      rw [hc] at hb
      obtain ⟨hN, hE⟩ := Cedarc.Schema.Thm.compileSchema_eids_sorted hc henv
      exact ⟨H tb, cs, b, rfl, hb, hr, hN, hE⟩

/-- **Soundness of the Rust `cedarc relink`.** Let the Rust vectors `art` and `cesc` hold the bytes
    of the compiled policy set `art'` and of the compiled schema `cesc'` (`hart`, `hc`), the links
    to add `a` be related one by one to the Lean links `A` (`ha`), and the ids to remove `rm` to the
    Lean ids `R` (`hR`). Let `H` be a hash function. If the Rust relink returns the bytes `r`
    (`hr`), then `compileRelink H art' cesc' A R` returns bytes `b`, and `r` holds the bytes of `b`.
    The hypothesis `hr` (`RustRelink`) states the two kernel stages and the hash between them. The
    converse holds on 64-bit platforms (`compile_relink_total`). -/
theorem rust_cedarc_relink {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List PolicyID} (hR : List.Forall₂ RStr rm.val R) (H : ByteArray → ByteArray)
    {r : alloc.vec.Vec Std.U8} (hr : RustRelink art cesc a rm H r) :
    ∃ b, compileRelink H art' cesc' A R = .ok b ∧ RBytes r b :=
  let ⟨_, _, _, _, h1, hd, h2⟩ := hr
  compile_relink_rel hart hc ha hR H h1 hd h2

/-- What the bytes of `compilePolicySetEncodedH` encode. If `compilePolicySetEncodedH` returns the
    bytes `b`, then `b` is the encoding of the set `cps` compiled by `compileSetT`, with some links
    digest `ld`, under the metadata `md` with the link types section `lt` inserted into its
    sections (`withLinkTypes`). -/
theorem compilePolicySetEncodedH_set {inp : Cedarc.TInput} {s : Schema} {kind : Kind}
    {md : Wire.Metadata} {H : ByteArray → ByteArray} {b : ByteArray}
    (h : compilePolicySetEncodedH inp s kind md H = .ok b) :
    ∃ cps lt ld, compileSetT inp s kind = .ok cps ∧ linkTypesSection inp s = .ok lt ∧
      Wire.encodePolicySet { md with sections := withLinkTypes md.sections lt }
        { cps with linksDigest := ld } = .ok b := by
  have h := Cedarc.Proof.compilePolicySetEncodedH_body h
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

/-- **Validity of the policy sets compiled by the Rust `cedarc`.** With the hypotheses
    of `rust_cedarc_policy_set_encoded`, if the Rust compiler returns bytes, then the
    schema is well formed, `validatePolicies` accepts the static policies, every template has a
    slot and a valid link, and every linked policy is accepted by `validatePolicy`.

    In the Lean spec, this is `compilesT_accepted` applied to the output of
    `rust_cedarc_policy_set_encoded`. -/
theorem rust_cedarc_accepted {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {r : alloc.vec.Vec Std.U8} (hr : RustCompilePolicySet inp s kind md H r) :
    s'.validateWellFormed = .ok () ∧ validatePolicies inp'.statics s' = .ok () ∧
      (∀ x ∈ inp'.templates, hasSlot x.2 = true ∧ hasValidLink x.2 s' = true) ∧
      ∃ lps, inp'.linked = .ok lps ∧ ∀ p ∈ lps, validatePolicy p s' = .ok () := by
  obtain ⟨b, hb, -⟩ := rust_cedarc_policy_set_encoded hi hs kind hmd H hr
  obtain ⟨c, -, -, hc, -, -⟩ := compilePolicySetEncodedH_set hb
  exact Thm.compilesT_accepted hc

/-- **Correctness of the output of the Rust `cedarc --full` on the Lean VM.** With the hypotheses of
    `rust_cedarc_policy_set_encoded` for a full program, the Rust bytes `r` hold the bytes `b` of
    `compilePolicySetEncodedH`, and `b` encodes the set `c` compiled by `compileSetT`, with some
    links digest `ld` and the link types section `lt`. On every request `req` and entities `es` that
    are an instance of an environment `env` of the schema and are canonical, the Lean VM's
    `isAuthorizedP` on `c` and the store built from `es` returns Cedar's `isAuthorized req es` on
    the static policies followed by the linked policies `lps`, or fails with `outOfMemory`.

    This theorem is about the Lean VM. The cedarx kernel on the same bytes is covered by
    `end_to_end_checked_t` (`cedarx/verif/CedarxProofs/CorrectOnBytesChecked.lean`), which this
    package does not import.

    In the Lean spec, this is `authorization_correct_t` applied to the output of
    `rust_cedarc_policy_set_encoded`. -/
theorem rust_cedarc_authorization {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {r : alloc.vec.Vec Std.U8} (hr : RustCompilePolicySet inp s .Full md H r) :
    ∃ b c lt ld, compilePolicySetEncodedH inp' s' .full md' H = .ok b ∧ RBytes r b ∧
      compileSetT inp' s' .full = .ok c ∧
      Wire.encodePolicySet { md' with sections := withLinkTypes md'.sections lt }
        { c with linksDigest := ld } = .ok b ∧
      ∀ {env : TypeEnv} {req : Request} {es : Entities} {store : Store},
        env ∈ s'.environments → InstanceOfWellFormedEnvironment req es env →
        InputsCanonical req es → Store.ofEntities es = some store →
        ∃ lps, inp'.linked = .ok lps ∧
          (isAuthorizedP c req store = .ok (isAuthorized req es (inp'.statics ++ lps)) ∨
           isAuthorizedP c req store = .error .outOfMemory) := by
  obtain ⟨b, hb, er⟩ := rust_cedarc_policy_set_encoded hi hs .Full hmd H hr
  obtain ⟨c, lt, ld, hc, -, he⟩ := compilePolicySetEncodedH_set hb
  exact ⟨b, c, lt, ld, hb, er, hc, he, fun hmem henv hin hst =>
    Thm.authorization_correct_t hc hmem henv hin hst⟩

/-- **Correctness of the output of the Rust `cedarc --decision` on the Lean VM.** This
    is `rust_cedarc_authorization` for a decision program: on the same requests and entities,
    the Lean VM's `decideP` on `c` returns the decision of Cedar's `isAuthorized`, or fails with
    `outOfMemory`.

    In the Lean spec, this is `decision_correct_t` applied to the output of
    `rust_cedarc_policy_set_encoded`. -/
theorem rust_cedarc_decision {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {r : alloc.vec.Vec Std.U8} (hr : RustCompilePolicySet inp s .Decision md H r) :
    ∃ b c lt ld, compilePolicySetEncodedH inp' s' .decision md' H = .ok b ∧ RBytes r b ∧
      compileSetT inp' s' .decision = .ok c ∧
      Wire.encodePolicySet { md' with sections := withLinkTypes md'.sections lt }
        { c with linksDigest := ld } = .ok b ∧
      ∀ {env : TypeEnv} {req : Request} {es : Entities} {store : Store},
        env ∈ s'.environments → InstanceOfWellFormedEnvironment req es env →
        InputsCanonical req es → Store.ofEntities es = some store →
        ∃ lps, inp'.linked = .ok lps ∧
          (decideP c req store = .ok (isAuthorized req es (inp'.statics ++ lps)).decision ∨
           decideP c req store = .error .outOfMemory) := by
  obtain ⟨b, hb, er⟩ := rust_cedarc_policy_set_encoded hi hs .Decision hmd H hr
  obtain ⟨c, lt, ld, hc, -, he⟩ := compilePolicySetEncodedH_set hb
  exact ⟨b, c, lt, ld, hb, er, hc, he, fun hmem henv hin hst =>
    Thm.decision_correct_t hc hmem henv hin hst⟩

/-- **Compilation of valid policy sets.** If the schema is well formed (`hw`) and non-vacuous
    (`hnv`), the policy set is valid (the conclusions of `rust_cedarc_accepted`: `hst`, `ht`,
    `hl`, `hv`) and every template with two slots has a schema with at most `slotCandidatesMax`
    slot candidates (`hcand`), then `compileSetT` returns a compiled set, and whenever the Rust compiler returns
    bytes (`RustCompilePolicySet`), they are the bytes of `compilePolicySetEncodedH`. That the Rust
    compiler returns bytes is not proved: the refinement is partial.

    In the Lean spec, this is `acceptedT_compiles` together with `rust_cedarc_policy_set_encoded`.
    -/
theorem rust_cedarc_accepted_compiles {inp : cedarc_kernel.tinput.TInput} {inp' : Cedarc.TInput}
    (hi : RTInput inp inp') {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hmd : RMetadata md md') (H : ByteArray → ByteArray)
    {lps : Policies} (hw : s'.validateWellFormed = .ok ())
    (hnv : Cedarc.Schema.NonVacuous s') (hst : validatePolicies inp'.statics s' = .ok ())
    (ht : ∀ x ∈ inp'.templates, hasSlot x.2 = true ∧ hasValidLink x.2 s' = true)
    (hcand : ∀ x ∈ inp'.templates, slotCandidatesFit x.2 s' = true)
    (hl : inp'.linked = .ok lps) (hv : ∀ p ∈ lps, validatePolicy p s' = .ok ()) :
    (∃ c, compileSetT inp' s' (absProgKind kind) = .ok c) ∧
    ∀ {r : alloc.vec.Vec Std.U8}, RustCompilePolicySet inp s kind md H r →
      ∃ b, compilePolicySetEncodedH inp' s' (absProgKind kind) md' H = .ok b ∧ RBytes r b :=
  ⟨Thm.acceptedT_compiles hw hnv hst ht hcand hl hv, fun hr =>
    rust_cedarc_policy_set_encoded hi hs kind hmd H hr⟩

end CedarcProofs
