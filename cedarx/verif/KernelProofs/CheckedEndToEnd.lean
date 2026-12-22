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

import KernelProofs.SchemaDecode
import KernelProofs.EndToEnd
import KernelProofs.StoreExists
import KernelProofs.ProtoRequest

/-!
# End to end, with the inputs checked against the schema

`end_to_end_checked` is `EndToEnd.end_to_end` with the kernel's schema checks
(`schema.check_request`, `schema.check_entities`, `kernel/src/schema.rs`) in place of the
hypothesis that the request and the entities are an instance of an environment of the schema
(`InstanceOfWellFormedEnvironment`). The checks read the compiled schema: the `.cesc` that
`cedarc --schema` writes, `Cedarc.Schema.compileSchemaArtifact sid schema` for a schema id
`sid`, decoded by `decode_schema`. That it comes from the same schema as the artifact is a
hypothesis here (`sch` in both). `PolicySet` checks at load that the schema id in the header of
the artifact is equal to the schema id in the header of the compiled schema. The ids are hashes
that `cedarc` writes, and nothing proves them.

What remains of the hypotheses on the inputs: that they are canonical (`InputsCanonical`; the
`_packed` theorems below prove it, see the next paragraph), that
the ancestor sets of the entities are well formed (`Set.WellFormed`, which canonical inputs built
with `Set.make` have; Cedar's `==` on the ancestors of an action entity is structural), that `es`
is transitively closed, and the main-crate hypotheses of `end_to_end`.

`end_to_end_checked_packed`, `end_to_end_checked_decision_packed`, `end_to_end_checked_t_packed` and
`end_to_end_checked_decision_t_packed` replace `hin`, `hanc`, `hreq` and `hstore` by
`hreqP : MainCrateRequestP rq vars` and `hstoreP : MainCrateStoreP bf fe`, and keep
`htr : ∀ es, MainCrateStore es bf fe → es.Transitive`. They conclude that a canonical request `req`
and canonical entities `es` with `MainCrateRequest` and `MainCrateStore` exist and satisfy the
conclusion of the unpacked theorem. `MainCrateRequestP` and `MainCrateStoreP` state that the packed values
satisfy `PW`: UTF-8 strings and ids, entity type bytes that encode a `Name`, and IP fields in range.
`end_to_end_many_checked_packed` (`ManyEndToEnd.lean`) is the same for several programs.

`PolicySet` (`cedarx/src/authz.rs`) is the entry point that runs the checks:
the store loaders run `check_entities` on the store once, and `is_authorized` and `decide` run
`check_request` on each request, with empty segments for the store, the literals and the work
arena, as the statement has them (`e1`, `e2`, `e3`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm

namespace KernelProofs.CheckedEndToEnd

open KernelProofs KernelProofs.SchemaCheck KernelProofs.SchemaDecode
open KernelProofs.EndToEnd (MainCrateRequest MainCrateStore MainCrateRequestP MainCrateStoreP
  request_exists store_exists request_facts end_to_end end_to_end_decision end_to_end_t end_to_end_decision_t)
open KernelProofs.LinksEnd (LoadLinks)

/-- **The decoder of the compiled schema.** On the bytes `compileSchemaArtifact sid sch` returns,
    for any schema id `sid`,
    `decode_schema`, if it returns `Ok ks`, returns the tables of `compileSchema sch`. -/
theorem decode_schema_correct (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {sch : Schema}
    {bytes : ByteArray} (hc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {ks : schema.KSchema} (hdec : schema.decode_schema v = Result.ok (.Ok ks)) :
    ∃ cs, Cedarc.Schema.compileSchema sch = .ok cs ∧ KSR ks cs := by
  unfold Cedarc.Schema.compileSchemaArtifact at hc
  obtain ⟨cs, hcs, henc⟩ := DecodeInstr.except_bind_ok hc
  have hP : DecodeInstr.Pre bytes v := by
    show bytes.data.toList <+: v.val.map toU8
    rw [hv]
  have H := decode_schema_enc hplat henc hP
  rw [hdec, WP.spec_ok] at H
  exact ⟨cs, hcs, (H ks rfl).1⟩

/-- **Completeness of the decoder of the compiled schema.** On the exact bytes
    `compileSchemaArtifact sid sch` returns, for any schema id `sid`, `decode_schema` returns
    `Ok ks`, with `ks` related to `compileSchema sch`. -/
theorem decode_schema_complete (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {sch : Schema}
    {bytes : ByteArray} (hc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList) :
    ∃ cs ks, Cedarc.Schema.compileSchema sch = .ok cs ∧
      schema.decode_schema v = Result.ok (.Ok ks) ∧ KSR ks cs := by
  unfold Cedarc.Schema.compileSchemaArtifact at hc
  obtain ⟨cs, hcs, henc⟩ := DecodeInstr.except_bind_ok hc
  have H := decode_schema_enc_complete hplat henc hv
  generalize hr : schema.decode_schema v = r at H
  cases r with
  | ret x =>
    obtain ⟨ks, rfl, hK, -⟩ := (WP.spec_ok x).1 H
    exact ⟨cs, ks, hcs, rfl, hK⟩
  | vis e k => exact ((WP.spec_vis e k).1 H).elim
  | div => exact (WP.spec_div.1 H).elim

/-- **Correctness of the cedarx kernel on checked inputs, full program.** Let `bytes` be the
    artifact that the Lean compiler writes for the policies `ps` and the schema `sch` (`hc`), and
    `sbytes` the compiled schema that it writes for `sch` (`hsc`). Let `kps` and `ks` be their
    decodings by the kernel (`hv`, `hdec`, `hsv`, `hsdec`), and `fp` the program that the policy
    set runs (`hload`). Let the request `req` and the entities `es` be canonical, with well-formed
    and transitively closed ancestors (`hin`, `hanc`, `htr`), laid out by the main crate (`hreq`,
    `hstore`, `hix`), and accepted by `check_request` and `check_entities` on `ks` (`hcr`, `hce`).
    Then `kps` holds a full program, and `is_authorized` on `fp` returns Cedar's response
    `isAuthorized req es ps`, or fails with `OutOfMemory`.

    Precisely, `is_authorized` satisfies `AuthzPost ps req es`: every VM failure is
    `OutOfMemory`, and on `Ok allow` the decision, the determining policies and the erroring
    policies are those of `isAuthorized req es ps`. The three vectors it returns, mapped to
    policy ids, are Cedar's lists before `Set.make`, in order.

    The hypotheses that stand for the untranslated main crate are `hload` (`LoadProg`: `fp` is
    `kps.prog` for `PolicySet::from_bytes`, or the program with superinstructions of
    `fuse_program` for `PolicySet::from_bytes_with`), `hreq` and `hstore` (`MainCrateRequest`,
    `MainCrateStore`; `GUARANTEES.md`, A5). That the artifact and the compiled schema come from
    the same schema is a hypothesis (`sch` in `hc` and `hsc`); `PolicySet` compares their
    schema ids at load (`GUARANTEES.md`, A6). `Store` runs `check_entities` once when it is
    built, and `Session` runs `check_request` on each request.

    This is `EndToEnd.end_to_end` with the checks in place of its hypothesis that `req` and `es`
    are an instance of an environment of the schema (`InstanceOfWellFormedEnvironment`). -/
theorem end_to_end_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp kps.links lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req es) ⦄) := by
  -- the tables
  obtain ⟨cs, hcs, hK⟩ := decode_schema_correct hplat hsc sv hsv hsdec
  -- the request
  have hR := request_facts hplat hreq
  have hreqOK := check_request_sound e1 rq e2 e3 hplat hcs hK hR hin.1 hcr
  -- the store
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
  have hs0 : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs0 hpk hargs
  have hentOK := check_entities_sound hplat hcs hK hixok hsem hall hin.2.1 hin.2.2 hanc hce
  -- the inputs are an instance of an environment of the schema
  obtain ⟨env, hmem, hwf⟩ := Cedarc.Schema.Thm.checked_instance hcs hreqOK hentOK hin
  exact end_to_end hplat hc v hv hdec hload hmem hwf hin htr hreq hstore hix

/-- `end_to_end_checked` from the packed request and the packed store. The Cedar request `req` and the
    entities `es` are not hypotheses: they exist (`request_exists`, `store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp kps.links lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req es) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked hplat hc v hv hdec hload hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

/-- **Correctness of the cedarx kernel on checked inputs, decision program.** This is
    `end_to_end_checked` for the artifact of a decision program
    (`compileArtifact ps sch .decision md`): the kind byte of `kps` is `KIND_DECISION`, and the
    kernel's `decide` (run by `Session::decide`) fails only with `OutOfMemory` and, on `Ok allow`,
    `allow` is `true` exactly when Cedar's decision is `allow`. The hypotheses are those of
    `end_to_end_checked`. -/
theorem end_to_end_checked_decision (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp kps.links lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄) := by
  -- the tables
  obtain ⟨cs, hcs, hK⟩ := decode_schema_correct hplat hsc sv hsv hsdec
  -- the request
  have hR := request_facts hplat hreq
  have hreqOK := check_request_sound e1 rq e2 e3 hplat hcs hK hR hin.1 hcr
  -- the store
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
  have hs0 : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs0 hpk hargs
  have hentOK := check_entities_sound hplat hcs hK hixok hsem hall hin.2.1 hin.2.2 hanc hce
  -- the inputs are an instance of an environment of the schema
  obtain ⟨env, hmem, hwf⟩ := Cedarc.Schema.Thm.checked_instance hcs hreqOK hentOK hin
  exact end_to_end_decision hplat hc v hv hdec hload hmem hwf hin htr hreq hstore hix

/-- `end_to_end_checked_decision` from the packed request and the packed store. The Cedar request `req` and the
    entities `es` are not hypotheses: they exist (`request_exists`, `store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked_decision` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_decision_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp kps.links lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision hplat hc v hv hdec hload hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

/-- The request and the entities, checked against the schema, are an instance of an environment
    of the schema (the common part of the checked theorems). -/
theorem checked_env (hplat : System.Platform.numBits = 64) {sch : Schema}
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ env, env ∈ sch.environments ∧ InstanceOfWellFormedEnvironment req es env := by
  obtain ⟨cs, hcs, hK⟩ := decode_schema_correct hplat hsc sv hsv hsdec
  have hR := request_facts hplat hreq
  have hreqOK := check_request_sound e1 rq e2 e3 hplat hcs hK hR hin.1 hcr
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
  have hs0 : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs0 hpk hargs
  have hentOK := check_entities_sound hplat hcs hK hixok hsem hall hin.2.1 hin.2.2 hanc hce
  exact Cedarc.Schema.Thm.checked_instance hcs hreqOK hentOK hin

/-- **Correctness of the cedarx kernel on checked inputs, full program with templates.** Under
    the hypotheses of `end_to_end_checked`, with `bytes` the artifact that the Lean compiler
    writes for the input `inp` with templates and links and any links digest `ld`
    (`compileArtifactT inp sch .full md ld`), `kps` holds a full program, and `is_authorized`
    returns Cedar's response on the static policies of `inp` followed by its linked policies
    `lps`, or fails with `OutOfMemory`.

    Two more hypotheses stand for the main crate: `hlinks` (`LoadLinks`: `flk` are the decoded
    links, with the template blocks and the forbids program of either load path) and `hlx`
    (`LinksEnd.LoadIndex`: `lx` is an index without buckets for `from_bytes`, or the index that
    `link_index` builds for `from_bytes_with`).

    The output of the Rust `cedarc` is of this form: `rust_cedarc_artifact`
    (`cedarc/verif/KernelProofs/EndToEnd.lean`) gives the bytes of `compileArtifactH`, and
    `compileArtifactH_T` (`spec/CedarcSpec/Thm/Compilation.lean`) those of `compileArtifactT`
    with the link types section added to the metadata. No theorem composes the two yet
    (`docs/RENAMING_PLAN.md`). -/
theorem end_to_end_checked_t (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp flk lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req es) ⦄) := by
  obtain ⟨env, hmem, hwf⟩ := checked_env hplat hsc sv hsv hsdec hin hanc htr hreq hstore hix
    e1 e2 e3 hcr hce
  exact end_to_end_t hplat hc v hv hdec hload hlinks hlx hmem hwf hin htr hreq hstore hix

/-- `end_to_end_checked_t` from the packed request and the packed store. The Cedar request `req` and the
    entities `es` are not hypotheses: they exist (`request_exists`, `store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked_t` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_t_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp flk lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req es) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

/-- **Correctness of the cedarx kernel on checked inputs, decision program with
    templates.** This is `end_to_end_checked_t` for the artifact of a decision program
    (`compileArtifactT inp sch .decision md ld`), with the conclusion of
    `end_to_end_checked_decision` on the static policies followed by the linked policies. `hlx`
    states that `link_index` returned the index `lx`. -/
theorem end_to_end_checked_decision_t (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp flk lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨env, hmem, hwf⟩ := checked_env hplat hsc sv hsv hsdec hin hanc htr hreq hstore hix
    e1 e2 e3 hcr hce
  exact end_to_end_decision_t hplat hc v hv hdec hload hlinks hlx hmem hwf hin htr hreq hstore hix

/-- `end_to_end_checked_decision_t` from the packed request and the packed store. The Cedar request `req` and the
    entities `es` are not hypotheses: they exist (`request_exists`, `store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked_decision_t` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_decision_t_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp flk lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

/-- `end_to_end_checked` from the protobuf bytes `br` of the request and the packed store. The Cedar request `req` is the one
    `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), and the entities `es` are not a
    hypothesis: they exist (`store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp kps.links lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req es) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked hplat hc v hv hdec hload hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

/-- `end_to_end_checked_decision` from the protobuf bytes `br` of the request and the packed store. The Cedar request `req` is the one
    `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), and the entities `es` are not a
    hypothesis: they exist (`store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked_decision` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_decision_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp kps.links lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision hplat hc v hv hdec hload hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

/-- `end_to_end_checked_t` from the protobuf bytes `br` of the request and the packed store. The Cedar request `req` is the one
    `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), and the entities `es` are not a
    hypothesis: they exist (`store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked_t` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_t_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp flk lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req es) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

/-- `end_to_end_checked_decision_t` from the protobuf bytes `br` of the request and the packed store. The Cedar request `req` is the one
    `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), and the entities `es` are not a
    hypothesis: they exist (`store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked_decision_t` holds for them. `htr` says that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_decision_t_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp flk lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce⟩

end KernelProofs.CheckedEndToEnd
