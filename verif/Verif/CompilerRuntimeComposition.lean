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

import CedarcProofs.RustCompilerSoundness
import CedarcProofs.RustCompilerCompleteness
import CedarcProofs.RustCompilerCompletenessSchema
import CedarcProofs.CompletenessInput
import CedarcProofs.RustCompilerCompletenessWire
import CedarxProofs.CorrectOnBytesChecked
import CedarxProofs.ArtifactComplete
import CedarxProofs.LinksComplete
import CedarcSpec.Thm.SchemaCheck

/-!
# Composition of the theorems on the Rust `cedarc` and on the cedarx kernel

The theorems of this file compose the proofs about the Rust `cedarc` (`cedarc/verif`) with the
proofs about the Rust cedarx kernel (`cedarx/verif`). We prove that, for the compiled policy set
and the compiled schema that the Rust `cedarc` writes, the cedarx kernel decodes both, and on
every request and store that pass the checks of the kernel it returns Cedar's response, or fails
with `OutOfMemory`.

* `cedarc_cedarx_end_to_end`: static policies, a full program, `is_authorized` (`RunsFull`).
* `cedarc_cedarx_end_to_end_decision`: static policies, a decision program, `decide`
  (`RunsDecision`).
* `cedarc_cedarx_end_to_end_t`: templates and links, a full program, `is_authorized`
  (`RunsFullT`).
* `cedarc_cedarx_end_to_end_decision_t`: templates and links, a decision program, `decide`
  (`RunsDecisionT`).

Each composes `rust_cedarc_policy_set_encoded` and `rust_cedarc_schema`
(`cedarc/verif/CedarcProofs/RustCompilerSoundness.lean`), which give the bytes of the Lean compiler,
with `end_to_end_checked` and its variants (`cedarx/verif/CedarxProofs/CorrectOnBytesChecked.lean`),
which are stated on the bytes of the Lean compiler. The four theorems share the following
hypotheses:

* `hplat`: the platform has 64-bit words (`GUARANTEES.md`, A4).
* `hinput` (`CedarcInput`): the inputs of the Rust `cedarc` are related to those of the Lean
  `cedarc` (`GUARANTEES.md`, G16).
* `hr` (`RustCompilePolicySet`): the Rust `cedarc` returns the bytes `r` of the compiled policy
  set with the hash `H`; `hrs` (`RustCompileSchema`): the Rust `cedarc --schema` returns the
  bytes `rs` of the compiled schema with the hash `H`.
* For the static forms, `hstatic`: the Lean input `inp'` has no templates and no links; and
  `hsec`: the metadata `md'` has no sections (the Rust `cedarc` writes none).
* For the forms with templates, `hdec`: `decode_policy_set` returns `kps` on `r`.

The hypotheses of the run (on the program, the links, the request and the store) are explained
in the docstrings of `RunsFull` and `RunsFullT`; among them, the hypotheses on the main crate of
cedarx are `GUARANTEES.md` A5 and the transitive closure of the ancestors is A3. The decoder
rejects a compiled policy set of more than `2^30` bytes, and no hypothesis is needed for it: the
Rust and the Lean writers reject a larger one (`policySetMax`). The four theorems hold for every
hash `H`, a parameter with no hypothesis on it. The Rust `cedarc` uses SHA-256.

The theorems `cedarc_cedarx_end_to_end_complete`, `cedarc_cedarx_end_to_end_decision_complete`,
`cedarc_cedarx_end_to_end_t_complete` and `cedarc_cedarx_end_to_end_decision_t_complete` are the
four theorems above with `hr`, `hrs` and `hdec` replaced by hypotheses on the Lean inputs, which
are those of `rust_cedarc_accepted_complete`
(`cedarc/verif/CedarcProofs/RustCompilerCompleteness.lean`) and of `rust_cedarc_schema_complete`
(`cedarc/verif/CedarcProofs/RustCompilerCompletenessSchema.lean`):

* `hmd32`: the hash and the schema id of the metadata `md'` have 32 bytes (the Rust `cedarc`
  writes two SHA-256 digests there); `hsec`: the metadata `md'` has no sections, which implies
  that no section of `md'` is critical, and, for the forms with templates, that the sections of
  the compiled policy set, `md'.sections` followed by the link types section with the id 2 that
  the compiler appends, have increasing ids, as the decoder requires.
* `hacc` (`Cedarc.Thm.AcceptedInput inp' sch`): the input is accepted for the schema. For the
  static forms, given `hstatic`, it is equivalent to its first three conjuncts: `sch` is well
  formed and non-vacuous, and the Cedar validator accepts the static policies.
* `hH`: the hash `H` returns 32 bytes on every input.
* `hfits` (`CompileFits`): the measures of the compilation of the Lean input are at most
  `Usize.max` and `2^30`.
* `hsch` (`SchOk.SchemaFits sch`): the types of `sch` are nested at most `maxDepth` (1000) deep
  and its compiled schema has at most `2^32 - 1` bytes (`schemaMax`, the limit of both writers).

They conclude that the Rust `cedarc --schema` and the Rust `cedarc` return bytes, and the
conclusion of the theorem above on these bytes; for templates and links they also conclude that
`decode_policy_set` returns `Ok` on these bytes (`decode_policy_set_complete_t`,
`cedarx/verif/CedarxProofs/LinksComplete.lean`). The `_complete_wire` theorems state the size
hypotheses on the input measures instead: `CompileFitsI`
(`cedarc/verif/CedarcProofs/RustCompilerCompletenessWire.lean`) for `CompileFits`, and
`SchOk.SchemaFitsS` (`cedarc/verif/CedarcProofs/RustCompilerCompletenessSchemaSize.lean`) for
`SchOk.SchemaFits`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedar.Spec Cedar.Validation
open CedarxProofs
open CedarxProofs.CorrectOnBytes (MainCrateRequest MainCrateStore)
open CedarxProofs.LinksEnd (LoadLinks)

namespace Verif

/-- The inputs of the Rust `cedarc` (the input `inp`, the schema `s` and the metadata `md`) are
    related to those that the Lean `cedarc` reads (`inp'`, `sch` and `md'`). The main crate of
    cedarc builds the Rust inputs from cedar-policy values; that the conversion is right is
    tested, not proved (`GUARANTEES.md`, G16). -/
def CedarcInput (inp : cedarc_kernel.tinput.TInput) (s : cedarc_kernel.types.Schema)
    (md : cedarc_kernel.bytecode.Metadata) (inp' : Cedarc.TInput) (sch : Schema)
    (md' : Cedarx.Packed.Wire.Metadata) : Prop :=
  CedarcProofs.RTInput inp inp' ∧ CedarcProofs.RSchema s sch ∧ CedarcProofs.RMetadata md md'

/-- We say that a decoded policy set `kps` of kind full *runs as* the policies `ps`, with the
    decoded schema `ks` and the compiled schema `cs`, if the following holds. For every program
    `fp` loaded from `kps.prog` (`hload`, `LoadProg`: `fp` is the program that the policy set
    runs, `GUARANTEES.md` A5), every request `req` and entities `es` that are canonical (`hin`)
    with well-formed (`hanc`) and transitively closed (`htr`, `GUARANTEES.md` A3) ancestors, laid
    out by the main crate of cedarx as `rq`, `vars` and `bf`, `fe` (`hreq` and `hstore`,
    `MainCrateRequest` and `MainCrateStore`, A5), if `build_index` returns `ix0` (`hix0`),
    `check_store` returns the store `bf'` and the index `ix` (`hchk`), `check_request` returns
    `true` (`hcr`), and `nbase`, the first id of the actions of the compiled schema, is at least
    the number of index entries (`hnb`) and leaves room for an id per action (`hlen`), then the
    result of `is_authorized` on `kps.links` and every links index `lx` and scratch vectors is
    Cedar's full response on `ps`, `req` and `addActions cs es` (`Authz.FullPost`). -/
def RunsFull (ps : Policies) (kps : cepa.KPolicySet) (ks : schema.KSchema)
    (cs : Cedarc.Schema.CompiledSchema) : Prop :=
  ∀ {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities} {ix0 : index.SortedIndex}
    (hstore : MainCrateStore es bf fe) (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32)
    (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
    (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
  authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars
      ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres permits forbids erroring
    ⦃ r => Authz.FullPost ps req (Cedarc.Schema.addActions cs es) r ⦄

/-- We say that a decoded policy set `kps` of kind decision *runs as* the policies `ps`, with the
    decoded schema `ks` and the compiled schema `cs`, if, under the hypotheses of the run of
    `RunsFull`, the result of `decide` on `kps.links` and every links index `lx` and scratch
    vectors is Cedar's decision on `ps`, `req` and `addActions cs es` (`Authz.DecisionPost`). -/
def RunsDecision (ps : Policies) (kps : cepa.KPolicySet) (ks : schema.KSchema)
    (cs : Cedarc.Schema.CompiledSchema) : Prop :=
  ∀ {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities} {ix0 : index.SortedIndex}
    (hstore : MainCrateStore es bf fe) (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32)
    (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (res tres : alloc.vec.Vec Std.U8),
  authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩
      wk stack refs fields res tres
    ⦃ r => Authz.DecisionPost ps req (Cedarc.Schema.addActions cs es) r ⦄

/-- We say that a decoded policy set `kps` of kind full with templates *runs as* the policies
    `ps`, with the decoded schema `ks` and the compiled schema `cs`, if the following holds. For
    every program `fp` loaded from `kps.prog` (`hload`), every decoded links `flk` of `kps.links`
    (`hlinks`, `LoadLinks`, `GUARANTEES.md` A5) and its index `lx` (`hlx`, `LinksEnd.LoadIndex`,
    A5), and every request and store with the hypotheses `hin` to `hlen` of `RunsFull`, the
    result of `is_authorized` on `flk`, `lx` and every scratch vectors is Cedar's full response
    on `ps`, `req` and `addActions cs es` (`Authz.FullPost`). -/
def RunsFullT (ps : Policies) (kps : cepa.KPolicySet) (ks : schema.KSchema)
    (cs : Cedarc.Schema.CompiledSchema) : Prop :=
  ∀ {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities} {ix0 : index.SortedIndex}
    (hstore : MainCrateStore es bf fe) (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
    (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
  authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars
      ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres permits forbids erroring
    ⦃ r => Authz.FullPost ps req (Cedarc.Schema.addActions cs es) r ⦄

/-- We say that a decoded policy set `kps` of kind decision with templates *runs as* the policies
    `ps`, with the decoded schema `ks` and the compiled schema `cs`, if, under the hypotheses of
    the run of `RunsFullT` with `hlx` stating that `link_index` returns the index `lx` of the
    links `flk`, the result of `decide` on `flk`, `lx` and every scratch vectors is Cedar's
    decision on `ps`, `req` and `addActions cs es` (`Authz.DecisionPost`). -/
def RunsDecisionT (ps : Policies) (kps : cepa.KPolicySet) (ks : schema.KSchema)
    (cs : Cedarc.Schema.CompiledSchema) : Prop :=
  ∀ {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities} {ix0 : index.SortedIndex}
    (hstore : MainCrateStore es bf fe) (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val)
    (hlen : nbase.val + ks.acts.val.length < 2^32)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
    (res tres : alloc.vec.Vec Std.U8),
  authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩
      wk stack refs fields res tres
    ⦃ r => Authz.DecisionPost ps req (Cedarc.Schema.addActions cs es) r ⦄

/-- Converts the relation `RBytes` of `cedarc/verif` to the form of `cedarx/verif`: both state
    that the vector `v` holds the bytes of `b`, with the same conversion of a byte. -/
theorem rbytes_toU8 {v : alloc.vec.Vec Std.U8} {b : ByteArray} (h : CedarcProofs.RBytes v b) :
    v.val.map CedarxProofs.toU8 = b.data.toList := h

/-- **The compiled schema of the Rust `cedarc`, decoded by the cedarx kernel.** If the Rust
    schema `s` is related to the Lean schema `sch` (`hs`) and the Rust `compile_schema` returns
    the bytes `rs` with the hash `H` (`hrs`), then there is a schema id `sid` such that
    `compileSchemaEncoded sid sch` returns bytes `sbytes` that `rs` holds, `compileSchema sch`
    returns the compiled schema `cs`, and `decode_schema` returns the tables `ks` on `rs`. The
    proof takes `sid = H t` for the tables `t` of `sch`; the statement does not record it. -/
theorem cedarc_schema_decoded (hplat : System.Platform.numBits = 64)
    {s : cedarc_kernel.types.Schema} {sch : Schema} (hs : CedarcProofs.RSchema s sch)
    (H : ByteArray → ByteArray) {rs : alloc.vec.Vec Std.U8}
    (hrs : CedarcProofs.RustCompileSchema s H rs) :
    ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema) (sid sbytes : ByteArray),
      Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes ∧
      rs.val.map CedarxProofs.toU8 = sbytes.data.toList ∧
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs := by
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_schema hs H hrs
  cases ht : Cedarc.Schema.tablesOf sch with
  | error e => rw [ht] at hb; cases hb
  | ok t =>
    rw [ht] at hb
    simp only [Bind.bind, Except.bind] at hb
    have hc := hb
    unfold Cedarc.Schema.compileSchemaEncoded at hc
    obtain ⟨cs0, hcs0, -⟩ := DecodeInstr.except_bind_ok hc
    obtain ⟨env, henv⟩ :=
      Cedarc.Schema.Thm.nonVacuous_iff.1 (Cedarc.Schema.Thm.compileSchema_nonVacuous hcs0)
    obtain ⟨cs, ks, hcs, hdec, -⟩ :=
      CorrectOnBytesChecked.decode_schema_complete hplat hb rs (rbytes_toU8 hrb) henv
    exact ⟨ks, cs, H t, b, hb, rbytes_toU8 hrb, hdec, hcs⟩

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, static policies, full
    program.** Assume `hplat`, `hinput`, `hstatic`, `hsec`, and that the Rust `cedarc` returns
    the bytes `r` of a compiled policy set of kind full (`hr`) and the bytes `rs` of the compiled
    schema (`hrs`), with the hash `H`. Then `decode_policy_set` returns `kps` on `r`,
    `decode_schema` returns `ks` on `rs`, `compileSchema sch` returns `cs`, `kps` holds a full
    program, and `kps` runs as the static policies of `inp'` with `ks` and `cs` (`RunsFull`).

    The proof composes `rust_cedarc_policy_set_encoded`, `compilePolicySetEncodedH_static`,
    `artifact_roundtrip`, `rust_cedarc_schema`, `decode_schema_complete` and
    `end_to_end_checked`. -/
theorem cedarc_cedarx_end_to_end (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (H : ByteArray → ByteArray)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Full md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs) :
    ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_FULL ∧ RunsFull inp'.statics kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Full hmd H hr
  have hb' : Cedarc.compilePolicySetEncoded inp'.statics sch .full md' = .ok b := by
    rw [← Cedarc.Thm.compilePolicySetEncodedH_static hstatic.1 hstatic.2]; exact hb
  have hord : ArtifactComplete.Incr 0 md'.sections := by rw [hsec]; trivial
  obtain ⟨kps, hdec, hDA⟩ :=
    ArtifactComplete.artifact_roundtrip hplat hb' hord r (rbytes_toU8 hrb)
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_FULL := by
    apply UScalar.eq_of_val_eq; rw [hDA.2.2.2.2.2.2.2.1]; unfold cepa.KIND_FULL; rfl
  refine ⟨kps, ks, cs, hdec, hsdec, hcs, hkind, ?_⟩
  intro fp hload req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix empty bf' hchk
    e1 e2 e3 hcr nbase hnb hlen lx wk stack refs fields res tres permits forbids erroring
  exact (CorrectOnBytesChecked.end_to_end_checked hplat hb' r (rbytes_toU8 hrb) hdec hload hsc rs hsv
    hsdec hcs hin hanc htr hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen).2
    lx wk stack refs fields res tres permits forbids erroring

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, static policies,
    decision program.** Assume the hypotheses of `cedarc_cedarx_end_to_end`, with `hr` for a
    compiled policy set of kind decision (`.Decision`). Then the decodings of `r` and `rs` are as
    in `cedarc_cedarx_end_to_end`, `kps` holds a decision program, and `kps` runs as the static
    policies of `inp'` with `ks` and `cs` (`RunsDecision`).

    The proof composes `rust_cedarc_policy_set_encoded`, `compilePolicySetEncodedH_static`,
    `artifact_roundtrip`, `rust_cedarc_schema`, `decode_schema_complete` and
    `end_to_end_checked_decision`. -/
theorem cedarc_cedarx_end_to_end_decision (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (H : ByteArray → ByteArray)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Decision md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs) :
    ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_DECISION ∧ RunsDecision inp'.statics kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Decision hmd H hr
  have hb' : Cedarc.compilePolicySetEncoded inp'.statics sch .decision md' = .ok b := by
    rw [← Cedarc.Thm.compilePolicySetEncodedH_static hstatic.1 hstatic.2]; exact hb
  have hord : ArtifactComplete.Incr 0 md'.sections := by rw [hsec]; trivial
  obtain ⟨kps, hdec, hDA⟩ :=
    ArtifactComplete.artifact_roundtrip hplat hb' hord r (rbytes_toU8 hrb)
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_DECISION := by
    apply UScalar.eq_of_val_eq; rw [hDA.2.2.2.2.2.2.2.1]; unfold cepa.KIND_DECISION; rfl
  refine ⟨kps, ks, cs, hdec, hsdec, hcs, hkind, ?_⟩
  intro fp hload req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix empty bf' hchk
    e1 e2 e3 hcr nbase hnb hlen lx wk stack refs fields res tres
  exact (CorrectOnBytesChecked.end_to_end_checked_decision hplat hb' r (rbytes_toU8 hrb) hdec hload hsc
    rs hsv hsdec hcs hin hanc htr hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen).2
    lx wk stack refs fields res tres

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, templates and links,
    full program.** Assume `hplat`, `hinput`, that the Rust `cedarc` returns the bytes `r` of a
    compiled policy set of kind full (`hr`) and the bytes `rs` of the compiled schema (`hrs`),
    with the hash `H`, and that `decode_policy_set` returns `kps` on `r` (`hdec`). Then
    `decode_schema` returns `ks` on `rs`, `compileSchema sch` returns `cs`, `kps` holds a full
    program, the links of `inp'` give the linked policies `lps`, and `kps` runs as
    `inp'.statics ++ lps` with `ks` and `cs` (`RunsFullT`).

    `cedarc_cedarx_end_to_end_t_complete` proves `hdec` under the hypotheses on the Lean inputs
    of `rust_cedarc_accepted_complete`. The proof composes `rust_cedarc_policy_set_encoded`,
    `compilePolicySetEncodedH_T`, `rust_cedarc_schema`, `decode_schema_complete` and
    `end_to_end_checked_t`. -/
theorem cedarc_cedarx_end_to_end_t (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (H : ByteArray → ByteArray)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Full md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set r = Result.ok (.Ok kps)) :
    ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp'.linked = .ok lps ∧
      RunsFullT (inp'.statics ++ lps) kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Full hmd H hr
  obtain ⟨lt, ld, -, hT⟩ := Cedarc.Thm.compilePolicySetEncodedH_T hb
  have hT' : Cedarc.compilePolicySetEncodedT inp' sch .full
      { md' with sections := md'.sections ++ lt } ld = .ok b := hT
  have H0 := LinksDecode.decode_policy_set_correct_t hplat hT' r (rbytes_toU8 hrb)
  rw [hdec, WP.spec_ok] at H0
  obtain ⟨cps, hcps, -, -, -, -, -, -, -, -, hk, -⟩ := H0 kps rfl
  obtain ⟨lps, hlps, -⟩ := CorrectOnBytes.header_t hcps
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_FULL := by
    apply UScalar.eq_of_val_eq; rw [hk]; unfold cepa.KIND_FULL; rfl
  refine ⟨ks, cs, hsdec, hcs, hkind, lps, hlps, ?_⟩
  intro fp hload flk hlinks lx hlx req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix
    empty bf' hchk e1 e2 e3 hcr nbase hnb hlen wk stack refs fields res tres permits forbids
    erroring
  obtain ⟨-, lps', hlps', hP⟩ := CorrectOnBytesChecked.end_to_end_checked_t hplat hT' r (rbytes_toU8 hrb)
    hdec hload hlinks hlx hsc rs hsv hsdec hcs hin hanc htr hreq hstore hix0 hchk e1 e2 e3 hcr
    hnb hlen
  rw [hlps] at hlps'
  cases hlps'
  exact hP wk stack refs fields res tres permits forbids erroring

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, templates and links,
    decision program.** Assume the hypotheses of `cedarc_cedarx_end_to_end_t`, with `hr` for a
    compiled policy set of kind decision (`.Decision`). Then the decoding of `rs` is as in
    `cedarc_cedarx_end_to_end_t`, `kps` holds a decision program, the links of `inp'` give the
    linked policies `lps`, and `kps` runs as `inp'.statics ++ lps` with `ks` and `cs`
    (`RunsDecisionT`).

    The proof composes `rust_cedarc_policy_set_encoded`, `compilePolicySetEncodedH_T`,
    `rust_cedarc_schema`, `decode_schema_complete` and `end_to_end_checked_decision_t`. -/
theorem cedarc_cedarx_end_to_end_decision_t (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (H : ByteArray → ByteArray)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Decision md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set r = Result.ok (.Ok kps)) :
    ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp'.linked = .ok lps ∧
      RunsDecisionT (inp'.statics ++ lps) kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Decision hmd H hr
  obtain ⟨lt, ld, -, hT⟩ := Cedarc.Thm.compilePolicySetEncodedH_T hb
  have hT' : Cedarc.compilePolicySetEncodedT inp' sch .decision
      { md' with sections := md'.sections ++ lt } ld = .ok b := hT
  have H0 := LinksDecode.decode_policy_set_correct_t hplat hT' r (rbytes_toU8 hrb)
  rw [hdec, WP.spec_ok] at H0
  obtain ⟨cps, hcps, -, -, -, -, -, -, -, -, hk, -⟩ := H0 kps rfl
  obtain ⟨lps, hlps, -⟩ := CorrectOnBytes.header_t hcps
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_DECISION := by
    apply UScalar.eq_of_val_eq; rw [hk]; unfold cepa.KIND_DECISION; rfl
  refine ⟨ks, cs, hsdec, hcs, hkind, lps, hlps, ?_⟩
  intro fp hload flk hlinks lx hlx req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix
    empty bf' hchk e1 e2 e3 hcr nbase hnb hlen wk stack refs fields res tres
  obtain ⟨-, lps', hlps', hP⟩ := CorrectOnBytesChecked.end_to_end_checked_decision_t hplat hT' r
    (rbytes_toU8 hrb) hdec hload hlinks hlx hsc rs hsv hsdec hcs hin hanc htr hreq hstore hix0
    hchk e1 e2 e3 hcr hnb hlen
  rw [hlps] at hlps'
  cases hlps'
  exact hP wk stack refs fields res tres

/-- For every schema `sch` related to the Rust schema `s` (`hs`), well formed (`hw`),
    non-vacuous (`hnv`) and that fits (`hsch : SchOk.SchemaFits sch`), and every hash `H` that
    returns 32 bytes (`hH`): if `cedarcCompileMeas inp' sch kind` is at most `Usize.max` (it
    bounds the number of environments of `sch`), then the Rust `cedarc --schema` returns bytes
    `rs`. This is `rust_cedarc_schema_complete`. -/
theorem rust_schema_returns {inp' : Cedarc.TInput} {s : cedarc_kernel.types.Schema} {sch : Schema}
    {kind} (hs : CedarcProofs.RSchema s sch)
    (hw : sch.validateWellFormed = .ok ()) (hnv : Cedarc.Schema.NonVacuous sch)
    (hsch : CedarcProofs.SchOk.SchemaFits sch)
    {H : ByteArray → ByteArray} (hH : CedarcProofs.HashOut32 H)
    (hfit : CedarcProofs.cedarcCompileMeas inp' sch kind ≤ Usize.max) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs :=
  CedarcProofs.rust_cedarc_schema_complete hs hw hnv hsch
    (le_trans CedarcProofs.environments_le_cedarcCompileMeas hfit) H hH

/-- For metadata `md` with no sections, no section of `md` is critical. -/
theorem noCrit_of_nil {md : Cedarx.Packed.Wire.Metadata} (hsec : md.sections = []) :
    ∀ x ∈ md.sections, x.1 < Cedarx.Packed.Wire.sectionCritical := by
  simp [hsec]

/-! ### The composed theorems without the hypothesis on the Rust output

The four theorems below are the four theorems above with the hypotheses `hr` and `hrs`, which
state that the Rust `cedarc` returns the bytes `r` of the compiled policy set and the bytes `rs`
of the compiled schema, and for templates `hdec`, replaced by the hypotheses on the Lean inputs
listed in the module docstring. The proof applies `rust_cedarc_schema_complete`
(`cedarc/verif/CedarcProofs/RustCompilerCompletenessSchema.lean`) and
`rust_cedarc_accepted_complete` (`cedarc/verif/CedarcProofs/RustCompilerCompleteness.lean`), which
composes `acceptedT_compiles` with the converse of `rust_cedarc_policy_set_encoded`, and then the
theorem above. -/

/-- **The Rust `cedarc` and the cedarx kernel, static policies, full program, for every accepted
    policy set.** Assume `hplat`, `hinput`, `hstatic`, `hsec`, `hmd32`, that `inp'` is accepted
    for `sch` (`hacc`), `hH`, that the compilation fits (`hfits : CompileFits inp' sch .full md'`)
    and that `sch` fits (`hsch`). Then the Rust `cedarc --schema` returns the bytes `rs` of the
    compiled schema, the Rust `cedarc` returns the bytes `r` of a compiled policy set of kind
    full, both with the hash `H`, and the conclusion of `cedarc_cedarx_end_to_end` holds for `rs`
    and `r`. -/
theorem cedarc_cedarx_end_to_end_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFits inp' sch .full md')
    (hsch : CedarcProofs.SchOk.SchemaFits sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r, CedarcProofs.RustCompilePolicySet inp s .Full md H r ∧
      ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_FULL ∧ RunsFull inp'.statics kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨rs, hrs⟩ := rust_schema_returns hs hacc.1 hacc.2.1 hsch hH hfits.1
  obtain ⟨b, r, hb, hr, er⟩ := CedarcProofs.rust_cedarc_accepted_complete hi hs .Full hmd H hH
    hacc ⟨noCrit_of_nil hsec, hmd32⟩ hfits
  exact ⟨rs, hrs, r, hr, cedarc_cedarx_end_to_end hplat ⟨hi, hs, hmd⟩ hstatic hsec H hr hrs⟩

/-- **The Rust `cedarc` and the cedarx kernel, static policies, decision program, for every
    accepted policy set.** Assume the hypotheses of `cedarc_cedarx_end_to_end_complete`, with
    `hfits : CompileFits inp' sch .decision md'`. Then the Rust `cedarc --schema` returns the
    bytes `rs` of the compiled schema, the Rust `cedarc` returns the bytes `r` of a compiled
    policy set of kind decision, both with the hash `H`, and the conclusion of
    `cedarc_cedarx_end_to_end_decision` holds for `rs` and `r`. -/
theorem cedarc_cedarx_end_to_end_decision_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFits inp' sch .decision md')
    (hsch : CedarcProofs.SchOk.SchemaFits sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r, CedarcProofs.RustCompilePolicySet inp s .Decision md H r ∧
      ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_DECISION ∧ RunsDecision inp'.statics kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨rs, hrs⟩ := rust_schema_returns hs hacc.1 hacc.2.1 hsch hH hfits.1
  obtain ⟨b, r, hb, hr, er⟩ := CedarcProofs.rust_cedarc_accepted_complete hi hs .Decision hmd H
    hH hacc ⟨noCrit_of_nil hsec, hmd32⟩ hfits
  exact ⟨rs, hrs, r, hr, cedarc_cedarx_end_to_end_decision hplat ⟨hi, hs, hmd⟩ hstatic hsec H hr hrs⟩

/-- The link types section has the id `sectionLinkTypes` (2), so the sections of metadata with
    no sections of its own, followed by it, have increasing ids. -/
theorem incr_linkTypes {inp' : Cedarc.TInput} {sch : Schema} {lt : List (UInt32 × ByteArray)}
    (h : Cedarc.linkTypesSection inp' sch = .ok lt) : ArtifactComplete.Incr 0 lt := by
  unfold Cedarc.linkTypesSection at h
  split at h
  · cases h; trivial
  · simp only [Bind.bind, Except.bind] at h
    split at h
    · cases h
    · cases h
      exact ⟨by show 0 < Cedarx.Packed.Wire.sectionLinkTypes.toNat; decide, trivial⟩

/-- **The Rust `cedarc` and the cedarx kernel, templates and links, full program, for every
    accepted policy set.** Assume `hplat`, `hinput`, `hsec`, `hmd32`, that `inp'` is accepted
    for `sch` (`hacc`), `hH`, that the compilation fits (`hfits : CompileFits inp' sch .full md'`)
    and that `sch` fits (`hsch`). Then the Rust `cedarc --schema` returns the bytes `rs` of the
    compiled schema, the Rust `cedarc` returns the bytes `r` of a compiled policy set of kind
    full, both with the hash `H`, `decode_policy_set` returns `kps` on `r`, and the conclusion of
    `cedarc_cedarx_end_to_end_t` holds for `rs`, `r` and `kps`. The hypothesis `hdec` of
    `cedarc_cedarx_end_to_end_t` is proved by `decode_policy_set_complete_t`. -/
theorem cedarc_cedarx_end_to_end_t_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFits inp' sch .full md')
    (hsch : CedarcProofs.SchOk.SchemaFits sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r kps, CedarcProofs.RustCompilePolicySet inp s .Full md H r ∧
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp'.linked = .ok lps ∧
        RunsFullT (inp'.statics ++ lps) kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨rs, hrs⟩ := rust_schema_returns hs hacc.1 hacc.2.1 hsch hH hfits.1
  obtain ⟨b, r, hb, hr, er⟩ := CedarcProofs.rust_cedarc_accepted_complete hi hs .Full hmd H hH
    hacc ⟨noCrit_of_nil hsec, hmd32⟩ hfits
  obtain ⟨lt, ld, hlt, hT⟩ := Cedarc.Thm.compilePolicySetEncodedH_T hb
  have hord : ArtifactComplete.Incr 0 ({ md' with sections := md'.sections ++ lt } :
      Cedarx.Packed.Wire.Metadata).sections := by
    simp only [hsec, List.nil_append]; exact incr_linkTypes hlt
  obtain ⟨x, hx, kps, rfl⟩ := of_spec (LinksComplete.decode_policy_set_complete_t hplat hT hord r
    (rbytes_toU8 er))
  exact ⟨rs, hrs, r, kps, hr, hx, cedarc_cedarx_end_to_end_t hplat ⟨hi, hs, hmd⟩ H hr hrs hx⟩

/-- **The Rust `cedarc` and the cedarx kernel, templates and links, decision program, for every
    accepted policy set.** Assume the hypotheses of `cedarc_cedarx_end_to_end_t_complete`, with
    `hfits : CompileFits inp' sch .decision md'`. Then the Rust `cedarc --schema` returns the
    bytes `rs` of the compiled schema, the Rust `cedarc` returns the bytes `r` of a compiled
    policy set of kind decision, both with the hash `H`, `decode_policy_set` returns `kps` on
    `r`, and the conclusion of `cedarc_cedarx_end_to_end_decision_t` holds for `rs`, `r` and
    `kps`. -/
theorem cedarc_cedarx_end_to_end_decision_t_complete (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFits inp' sch .decision md')
    (hsch : CedarcProofs.SchOk.SchemaFits sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r kps, CedarcProofs.RustCompilePolicySet inp s .Decision md H r ∧
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp'.linked = .ok lps ∧
        RunsDecisionT (inp'.statics ++ lps) kps ks cs := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨rs, hrs⟩ := rust_schema_returns hs hacc.1 hacc.2.1 hsch hH hfits.1
  obtain ⟨b, r, hb, hr, er⟩ := CedarcProofs.rust_cedarc_accepted_complete hi hs .Decision hmd H
    hH hacc ⟨noCrit_of_nil hsec, hmd32⟩ hfits
  obtain ⟨lt, ld, hlt, hT⟩ := Cedarc.Thm.compilePolicySetEncodedH_T hb
  have hord : ArtifactComplete.Incr 0 ({ md' with sections := md'.sections ++ lt } :
      Cedarx.Packed.Wire.Metadata).sections := by
    simp only [hsec, List.nil_append]; exact incr_linkTypes hlt
  obtain ⟨x, hx, kps, rfl⟩ := of_spec (LinksComplete.decode_policy_set_complete_t hplat hT hord r
    (rbytes_toU8 er))
  exact ⟨rs, hrs, r, kps, hr, hx, cedarc_cedarx_end_to_end_decision_t hplat ⟨hi, hs, hmd⟩ H hr hrs hx⟩

/-! ### The composed theorems on the input measures

The four theorems below are the four `_complete` theorems above with the size hypotheses stated
on the Lean input (`cedarc/verif/CedarcProofs/RustCompilerCompletenessWire.lean` and
`cedarc/verif/CedarcProofs/RustCompilerCompletenessSchemaSize.lean`): `hfits : CompileFitsI …` in
place of `CompileFits …` (`CompileFitsI.fits`), and `hsch : SchOk.SchemaFitsS sch` in place of
`SchOk.SchemaFits sch` (`SchOk.SchemaFitsS.fits`). `cedarcCompileMeasB` is the minimum of the input
measures `cedarcCompileMeasI` (`CompletenessInput.lean`) and `cedarcCompileMeasU`, so a bound on
either gives the first conjunct of `CompileFitsI`. The docstring of `cedarcWireMeasP`
(`cedarc/verif/CedarcProofs/Size/Wire/Pay.lean`) gives numbers of policies for which the second
conjunct holds. -/

/-- **The Rust `cedarc` and the cedarx kernel, static policies, full program, on the input
    measures.** This is `cedarc_cedarx_end_to_end_complete` with
    `hfits : CompileFitsI inp' sch .full md'` and `hsch : SchOk.SchemaFitsS sch`; the
    conclusion is that of `cedarc_cedarx_end_to_end_complete`. -/
theorem cedarc_cedarx_end_to_end_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFitsI inp' sch .full md')
    (hsch : CedarcProofs.SchOk.SchemaFitsS sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r, CedarcProofs.RustCompilePolicySet inp s .Full md H r ∧
      ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_FULL ∧ RunsFull inp'.statics kps ks cs :=
  cedarc_cedarx_end_to_end_complete hplat hinput hstatic hsec hmd32 hacc H hH hfits.fits hsch.fits

/-- **The Rust `cedarc` and the cedarx kernel, static policies, decision program, on the input
    measures.** This is `cedarc_cedarx_end_to_end_decision_complete` with
    `hfits : CompileFitsI inp' sch .decision md'` and `hsch : SchOk.SchemaFitsS sch`; the
    conclusion is that of `cedarc_cedarx_end_to_end_decision_complete`. -/
theorem cedarc_cedarx_end_to_end_decision_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFitsI inp' sch .decision md')
    (hsch : CedarcProofs.SchOk.SchemaFitsS sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r, CedarcProofs.RustCompilePolicySet inp s .Decision md H r ∧
      ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_DECISION ∧ RunsDecision inp'.statics kps ks cs :=
  cedarc_cedarx_end_to_end_decision_complete hplat hinput hstatic hsec hmd32
    hacc H hH hfits.fits hsch.fits

/-- **The Rust `cedarc` and the cedarx kernel, templates and links, full program, on the input
    measures.** This is `cedarc_cedarx_end_to_end_t_complete` with
    `hfits : CompileFitsI inp' sch .full md'` and `hsch : SchOk.SchemaFitsS sch`; the
    conclusion is that of `cedarc_cedarx_end_to_end_t_complete`. -/
theorem cedarc_cedarx_end_to_end_t_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFitsI inp' sch .full md')
    (hsch : CedarcProofs.SchOk.SchemaFitsS sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r kps, CedarcProofs.RustCompilePolicySet inp s .Full md H r ∧
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp'.linked = .ok lps ∧
        RunsFullT (inp'.statics ++ lps) kps ks cs :=
  cedarc_cedarx_end_to_end_t_complete hplat hinput hsec hmd32 hacc H hH hfits.fits hsch.fits

/-- **The Rust `cedarc` and the cedarx kernel, templates and links, decision program, on the input
    measures.** This is `cedarc_cedarx_end_to_end_decision_t_complete` with
    `hfits : CompileFitsI inp' sch .decision md'` and `hsch : SchOk.SchemaFitsS sch`; the
    conclusion is that of `cedarc_cedarx_end_to_end_decision_t_complete`. -/
theorem cedarc_cedarx_end_to_end_decision_t_complete_wire (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hsec : md'.sections = [])
    (hmd32 : md'.hash.size = 32 ∧ md'.schemaId.size = 32)
    (hacc : Cedarc.Thm.AcceptedInput inp' sch)
    (H : ByteArray → ByteArray) (hH : CedarcProofs.HashOut32 H)
    (hfits : CedarcProofs.CompileFitsI inp' sch .decision md')
    (hsch : CedarcProofs.SchOk.SchemaFitsS sch) :
    ∃ rs, CedarcProofs.RustCompileSchema s H rs ∧
    ∃ r kps, CedarcProofs.RustCompilePolicySet inp s .Decision md H r ∧
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
        schema.decode_schema rs = Result.ok (.Ok ks) ∧
        Cedarc.Schema.compileSchema sch = .ok cs ∧
        kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp'.linked = .ok lps ∧
        RunsDecisionT (inp'.statics ++ lps) kps ks cs :=
  cedarc_cedarx_end_to_end_decision_t_complete hplat hinput hsec hmd32
    hacc H hH hfits.fits hsch.fits

end Verif
