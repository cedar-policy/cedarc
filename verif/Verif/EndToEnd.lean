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

import CedarcProofs.EndToEnd
import CedarxProofs.CheckedEndToEnd
import CedarxProofs.ArtifactComplete
import CedarcSpec.Thm.SchemaCheck

/-!
# The Rust `cedarc` and the cedarx kernel, end to end

The theorems of this file compose the proofs about the Rust `cedarc` (`cedarc/verif`) with the
proofs about the Rust cedarx kernel (`cedarx/verif`). We prove that, for the compiled policy set
and the compiled schema that the Rust `cedarc` writes, the cedarx kernel decodes both, and on
every request and store that pass the checks of the kernel it returns Cedar's response, or fails
with `OutOfMemory`.

* `cedarc_cedarx_end_to_end`: static policies, a full program, `is_authorized`.
* `cedarc_cedarx_end_to_end_decision`: static policies, a decision program, `decide`.
* `cedarc_cedarx_end_to_end_t`: templates and links, a full program, `is_authorized`.
* `cedarc_cedarx_end_to_end_decision_t`: templates and links, a decision program, `decide`.

Each composes `rust_cedarc_policy_set_encoded` and `rust_cedarc_schema`
(`cedarc/verif/CedarcProofs/EndToEnd.lean`), which give the bytes of the Lean compiler, with
`end_to_end_checked` and its variants (`cedarx/verif/CedarxProofs/CheckedEndToEnd.lean`), which
are stated on the bytes of the Lean compiler. The gaps that remain are hypotheses with names:
the conversion of the inputs by the main crate of cedarc (`hinput`, `GUARANTEES.md` G16), the
hypotheses on the main crate of cedarx (`hload`, `hlinks`, `hlx`, `hreq`, `hstore`, A5), the
decoding of a compiled policy set with templates (`hdec`, G12) and the size bound of the decoder
on static policy sets (`hsize`). The other hypotheses are assumptions of every theorem of cedarx:
a 64-bit platform (`hplat`, A4) and closed ancestors (`htr`, A3).

The four theorems hold for every hash `H`: no proof uses the hypothesis `hH` that `H` returns 32
bytes. `hH` is kept in the statements to record the hash that `cedarc` uses (SHA-256).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedar.Spec Cedar.Validation
open CedarxProofs
open CedarxProofs.EndToEnd (MainCrateRequest MainCrateStore)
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

/-- The vector of the indices of the permit policies that are satisfied, in the result `r` of
    `authz.is_authorized`. -/
abbrev permitsOf (r : Authz.AuthzOut) : alloc.vec.Vec Std.U32 := r.2.2.2.2.2.2.2.1

/-- The vector of the indices of the forbid policies that are satisfied, in the result `r` of
    `authz.is_authorized`. -/
abbrev forbidsOf (r : Authz.AuthzOut) : alloc.vec.Vec Std.U32 := r.2.2.2.2.2.2.2.2.1

/-- The vector of the indices of the policies whose evaluation errors, with the error, in the
    result `r` of `authz.is_authorized`. -/
abbrev erroringOf (r : Authz.AuthzOut) : alloc.vec.Vec (Std.U32 × prog.CedarError) :=
  r.2.2.2.2.2.2.2.2.2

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
      CheckedEndToEnd.decode_schema_complete hplat hb rs (rbytes_toU8 hrb) henv
    exact ⟨ks, cs, H t, b, hb, rbytes_toU8 hrb, hdec, hcs⟩

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, static policies, full
    program.** For the compiled policy set and the compiled schema that the Rust `cedarc` writes
    for a policy set without templates, the cedarx kernel decodes both, and `is_authorized`
    returns Cedar's response on the static policies for every request and store that pass the
    checks of the kernel, or fails with `OutOfMemory`.

    The hypotheses:
    - `hplat`: the platform has 64-bit words (`GUARANTEES.md`, A4).
    - `hinput` (`CedarcInput`): the Rust input `inp`, schema `s` and metadata `md` are related to
      the Lean `inp'`, `sch` and `md'` (`GUARANTEES.md`, G16).
    - `hstatic`: `inp'` has no templates and no links. `hsec`: the metadata has no sections.
    - `hH`: the hash `H` returns 32 bytes. No proof uses `hH`, so the theorem holds for every
      `H`; `hH` records the hash that `cedarc` uses.
    - `hr` (`RustCompilePolicySet`): the Rust `cedarc` returns the bytes `r` of the compiled
      policy set of kind full with the hash `H`. `hrs` (`RustCompileSchema`): it returns the bytes
      `rs` of the compiled schema. `hsize`: `r` has at most `2^30` bytes; the decoder is not
      proved complete above this bound.
    - For the run: `hload` (`LoadProg`: `fp` is the program that the policy set runs; A5), `hin`,
      `hanc`, `htr` (the request `req` and the entities `es` are canonical, with well-formed and
      transitively closed ancestors; `htr` is A3), `hreq` and `hstore` (`MainCrateRequest`,
      `MainCrateStore`: the main crate of cedarx lays out `req` and `es`; A5),
      `hix0` (`build_index` returns `ix0`), `hchk` (`check_store` returns the store `bf'`, `ix`),
      `hcr` (`check_request` returns `true`), `hnb` and `hlen` (the first id `nbase` of the
      actions of the compiled schema).

    The conclusion: `decode_policy_set` returns `kps` on `r`, `decode_schema` returns `ks` on
    `rs`, `compileSchema sch` returns `cs`, `kps` holds a full program, and `is_authorized`
    satisfies `AuthzPost` on the static policies, `req` and `addActions cs es` (every failure is
    `OutOfMemory`, and on `Ok allow` the decision is Cedar's); on `Ok allow` the vectors
    `permitsOf`, `forbidsOf` and `erroringOf`, mapped to policy ids, are Cedar's lists of the
    satisfied permits, the satisfied forbids and the erroring policies.

    The proof composes `rust_cedarc_policy_set_encoded`, `compilePolicySetEncodedH_static`,
    `artifact_roundtrip`, `rust_cedarc_schema`, `decode_schema_complete` and
    `end_to_end_checked`. -/
theorem cedarc_cedarx_end_to_end (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (H : ByteArray → ByteArray) (hH : ∀ x, (H x).size = 32)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Full md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs) (hsize : r.val.length ≤ 2^30) :
    ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_FULL ∧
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
        ⦃ r => Authz.AuthzPost inp'.statics req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            (permitsOf r).val.map (fun k => inp'.statics[k.val]!.id) =
              inp'.statics.filterMap
                (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            (forbidsOf r).val.map (fun k => inp'.statics[k.val]!.id) =
              inp'.statics.filterMap
                (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            (erroringOf r).val.map (fun x => inp'.statics[x.1.val]!.id) =
              inp'.statics.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄ := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Full hmd H hr
  have hb' : Cedarc.compilePolicySetEncoded inp'.statics sch .full md' = .ok b := by
    rw [← Cedarc.Thm.compilePolicySetEncodedH_static hstatic.1 hstatic.2]; exact hb
  have hord : ArtifactComplete.Incr 0 md'.sections := by rw [hsec]; trivial
  obtain ⟨kps, hdec, hDA⟩ :=
    ArtifactComplete.artifact_roundtrip hplat hb' hord r (rbytes_toU8 hrb) hsize
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_FULL := by
    apply UScalar.eq_of_val_eq; rw [hDA.2.2.2.2.2.2.2.1]; unfold cepa.KIND_FULL; rfl
  refine ⟨kps, ks, cs, hdec, hsdec, hcs, hkind, ?_⟩
  intro fp hload req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix empty bf' hchk
    e1 e2 e3 hcr nbase hnb hlen lx wk stack refs fields res tres permits forbids erroring
  exact (CheckedEndToEnd.end_to_end_checked hplat hb' r (rbytes_toU8 hrb) hdec hload hsc rs hsv
    hsdec hcs hin hanc htr hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen).2
    lx wk stack refs fields res tres permits forbids erroring

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, static policies,
    decision program.** This is `cedarc_cedarx_end_to_end` for a compiled policy set of kind
    decision (`.Decision` in `hr`). The hypotheses are those of `cedarc_cedarx_end_to_end`. The
    conclusion: the decodings of `r` and `rs` as in `cedarc_cedarx_end_to_end`, `kps` holds a
    decision program, and `decide` fails only with `OutOfMemory` and, on `Ok allow`, `allow` is
    `true` exactly when Cedar's decision on `req`, `addActions cs es` and the static policies is
    `allow`.

    The proof composes `rust_cedarc_policy_set_encoded`, `compilePolicySetEncodedH_static`,
    `artifact_roundtrip`, `rust_cedarc_schema`, `decode_schema_complete` and
    `end_to_end_checked_decision`. -/
theorem cedarc_cedarx_end_to_end_decision (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (hstatic : inp'.templates = [] ∧ inp'.links = []) (hsec : md'.sections = [])
    (H : ByteArray → ByteArray) (hH : ∀ x, (H x).size = 32)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Decision md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs) (hsize : r.val.length ≤ 2^30) :
    ∃ (kps : cepa.KPolicySet) (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      cepa.decode_policy_set r = Result.ok (.Ok kps) ∧
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_DECISION ∧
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
          wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔
            (isAuthorized req (Cedarc.Schema.addActions cs es) inp'.statics).decision = .allow)) ⦄ := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Decision hmd H hr
  have hb' : Cedarc.compilePolicySetEncoded inp'.statics sch .decision md' = .ok b := by
    rw [← Cedarc.Thm.compilePolicySetEncodedH_static hstatic.1 hstatic.2]; exact hb
  have hord : ArtifactComplete.Incr 0 md'.sections := by rw [hsec]; trivial
  obtain ⟨kps, hdec, hDA⟩ :=
    ArtifactComplete.artifact_roundtrip hplat hb' hord r (rbytes_toU8 hrb) hsize
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_DECISION := by
    apply UScalar.eq_of_val_eq; rw [hDA.2.2.2.2.2.2.2.1]; unfold cepa.KIND_DECISION; rfl
  refine ⟨kps, ks, cs, hdec, hsdec, hcs, hkind, ?_⟩
  intro fp hload req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix empty bf' hchk
    e1 e2 e3 hcr nbase hnb hlen lx wk stack refs fields res tres
  exact (CheckedEndToEnd.end_to_end_checked_decision hplat hb' r (rbytes_toU8 hrb) hdec hload hsc
    rs hsv hsdec hcs hin hanc htr hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen).2
    lx wk stack refs fields res tres

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, templates and links,
    full program.** For the compiled policy set and the compiled schema that the Rust `cedarc`
    writes for a policy set with templates and links, if the cedarx kernel decodes the compiled
    policy set, then it decodes the compiled schema, and `is_authorized` returns Cedar's response
    on the static policies followed by the linked policies for every request and store that pass
    the checks of the kernel, or fails with `OutOfMemory`.

    The hypotheses are those of `cedarc_cedarx_end_to_end` without `hstatic`, `hsec` and
    `hsize`, with two more for the main crate of cedarx (A5), `hlinks` (`LoadLinks`: `flk` are
    the decoded links) and `hlx` (`LinksEnd.LoadIndex`: `lx` is the index of the links), and with
    `hdec`: `decode_policy_set` returns `kps` on `r`. That the decoder returns `Ok` on a compiled
    policy set with templates is not proved (`GUARANTEES.md`, G12).

    The conclusion: `decode_schema` returns `ks` on `rs`, `compileSchema sch` returns `cs`, `kps`
    holds a full program, the links of `inp'` give the linked policies `lps`, and `is_authorized`
    satisfies `AuthzPost` on `inp'.statics ++ lps`, `req` and `addActions cs es`, with the
    vectors `permitsOf`, `forbidsOf` and `erroringOf` as in `cedarc_cedarx_end_to_end`.

    The proof composes `rust_cedarc_policy_set_encoded`, `compilePolicySetEncodedH_T`,
    `rust_cedarc_schema`, `decode_schema_complete` and `end_to_end_checked_t`. -/
theorem cedarc_cedarx_end_to_end_t (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (H : ByteArray → ByteArray) (hH : ∀ x, (H x).size = 32)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Full md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set r = Result.ok (.Ok kps)) :
    ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp'.linked = .ok lps ∧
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
        ⦃ r => Authz.AuthzPost (inp'.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            (permitsOf r).val.map (fun k => (inp'.statics ++ lps)[k.val]!.id) =
              (inp'.statics ++ lps).filterMap
                (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            (forbidsOf r).val.map (fun k => (inp'.statics ++ lps)[k.val]!.id) =
              (inp'.statics ++ lps).filterMap
                (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            (erroringOf r).val.map (fun x => (inp'.statics ++ lps)[x.1.val]!.id) =
              (inp'.statics ++ lps).filterMap
                (errored · req (Cedarc.Schema.addActions cs es)) ⦄ := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Full hmd H hr
  obtain ⟨lt, ld, -, hT⟩ := Cedarc.Thm.compilePolicySetEncodedH_T hb
  have hT' : Cedarc.compilePolicySetEncodedT inp' sch .full
      { md' with sections := md'.sections ++ lt } ld = .ok b := hT
  have H0 := LinksDecode.decode_policy_set_correct_t hplat hT' r (rbytes_toU8 hrb)
  rw [hdec, WP.spec_ok] at H0
  obtain ⟨cps, hcps, -, -, -, -, -, -, -, -, hk, -⟩ := H0 kps rfl
  obtain ⟨lps, hlps, -⟩ := EndToEnd.header_t hcps
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_FULL := by
    apply UScalar.eq_of_val_eq; rw [hk]; unfold cepa.KIND_FULL; rfl
  refine ⟨ks, cs, hsdec, hcs, hkind, lps, hlps, ?_⟩
  intro fp hload flk hlinks lx hlx req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix
    empty bf' hchk e1 e2 e3 hcr nbase hnb hlen wk stack refs fields res tres permits forbids
    erroring
  obtain ⟨-, lps', hlps', hP⟩ := CheckedEndToEnd.end_to_end_checked_t hplat hT' r (rbytes_toU8 hrb)
    hdec hload hlinks hlx hsc rs hsv hsdec hcs hin hanc htr hreq hstore hix0 hchk e1 e2 e3 hcr
    hnb hlen
  rw [hlps] at hlps'
  cases hlps'
  exact hP wk stack refs fields res tres permits forbids erroring

/-- **Correctness of the cedarx kernel on the output of the Rust `cedarc`, templates and links,
    decision program.** This is `cedarc_cedarx_end_to_end_t` for a compiled policy set of kind
    decision (`.Decision` in `hr`), with `hlx` stating that `link_index` returns the index `lx`
    of the links. The conclusion: the decoding of `rs` as in `cedarc_cedarx_end_to_end_t`, `kps`
    holds a decision program, the links of `inp'` give the linked policies `lps`, and `decide`
    fails only with `OutOfMemory` and, on `Ok allow`, `allow` is `true` exactly when Cedar's
    decision on `req`, `addActions cs es` and `inp'.statics ++ lps` is `allow`.

    The proof composes `rust_cedarc_policy_set_encoded`, `compilePolicySetEncodedH_T`,
    `rust_cedarc_schema`, `decode_schema_complete` and `end_to_end_checked_decision_t`. -/
theorem cedarc_cedarx_end_to_end_decision_t (hplat : System.Platform.numBits = 64)
    {inp : cedarc_kernel.tinput.TInput} {s : cedarc_kernel.types.Schema}
    {md : cedarc_kernel.bytecode.Metadata} {inp' : Cedarc.TInput} {sch : Schema}
    {md' : Cedarx.Packed.Wire.Metadata} (hinput : CedarcInput inp s md inp' sch md')
    (H : ByteArray → ByteArray) (hH : ∀ x, (H x).size = 32)
    {r rs : alloc.vec.Vec Std.U8}
    (hr : CedarcProofs.RustCompilePolicySet inp s .Decision md H r)
    (hrs : CedarcProofs.RustCompileSchema s H rs)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set r = Result.ok (.Ok kps)) :
    ∃ (ks : schema.KSchema) (cs : Cedarc.Schema.CompiledSchema),
      schema.decode_schema rs = Result.ok (.Ok ks) ∧
      Cedarc.Schema.compileSchema sch = .ok cs ∧
      kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp'.linked = .ok lps ∧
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
          wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es)
            (inp'.statics ++ lps)).decision = .allow)) ⦄ := by
  obtain ⟨hi, hs, hmd⟩ := hinput
  obtain ⟨b, hb, hrb⟩ := CedarcProofs.rust_cedarc_policy_set_encoded hi hs .Decision hmd H hr
  obtain ⟨lt, ld, -, hT⟩ := Cedarc.Thm.compilePolicySetEncodedH_T hb
  have hT' : Cedarc.compilePolicySetEncodedT inp' sch .decision
      { md' with sections := md'.sections ++ lt } ld = .ok b := hT
  have H0 := LinksDecode.decode_policy_set_correct_t hplat hT' r (rbytes_toU8 hrb)
  rw [hdec, WP.spec_ok] at H0
  obtain ⟨cps, hcps, -, -, -, -, -, -, -, -, hk, -⟩ := H0 kps rfl
  obtain ⟨lps, hlps, -⟩ := EndToEnd.header_t hcps
  obtain ⟨ks, cs, sid, sbytes, hsc, hsv, hsdec, hcs⟩ := cedarc_schema_decoded hplat hs H hrs
  have hkind : kps.kind = cepa.KIND_DECISION := by
    apply UScalar.eq_of_val_eq; rw [hk]; unfold cepa.KIND_DECISION; rfl
  refine ⟨ks, cs, hsdec, hcs, hkind, lps, hlps, ?_⟩
  intro fp hload flk hlinks lx hlx req es hin hanc htr rq vars hreq bf fe ix0 hstore hix0 ix
    empty bf' hchk e1 e2 e3 hcr nbase hnb hlen wk stack refs fields res tres
  obtain ⟨-, lps', hlps', hP⟩ := CheckedEndToEnd.end_to_end_checked_decision_t hplat hT' r
    (rbytes_toU8 hrb) hdec hload hlinks hlx hsc rs hsv hsdec hcs hin hanc htr hreq hstore hix0
    hchk e1 e2 e3 hcr hnb hlen
  rw [hlps] at hlps'
  cases hlps'
  exact hP wk stack refs fields res tres

end Verif
