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
import KernelProofs.WithActions
import KernelProofs.ParentActions
import CedarcSpec.Thm.SchemaSorted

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

The run is on the indexed store `ix` read through `WithActions` (`kernel/src/actions.rs`) with
the tables `ks`, and the store segment `bf'`, which is the packed store `bf` followed by a record
with no fields (`WithActions.MainCrateEmpty`). It is the checked store `Store::check` returns when
the store names no schema action that it lacks; the `_loaded` theorems at the end of this file
start from every store `Store::check` returns. The response is Cedar's on `Cedarc.Schema.insertActions cs es`:
the entities `es` with the schema's actions they lack, with no attributes, no tags and the
schema's ancestors (`insertActions_eq_cedar`: cedar-spec's `actionSchemaEntryToEntityData`), for
`cs = compileSchema sch` (`hcs`). `nbase`, the first id of the actions read from the table, is
at least the number of index entries (`hnb`), and leaves room for an id per action (`hlen`);
`Store::check` passes `entries()` and checks `entries() + acts.len() < u32::MAX`.

What remains of the hypotheses on the inputs: that they are canonical (`InputsCanonical`; the
`_packed` theorems below prove it, see the next paragraph), that
the ancestor sets of the entities are well formed (`Set.WellFormed`, which canonical inputs built
with `Set.make` have; Cedar's `==` on the ancestors of an action entity is structural), that `es`
is transitively closed, and the main-crate hypotheses of `end_to_end` and `MainCrateEmpty`.

`end_to_end_checked_packed`, `end_to_end_checked_decision_packed`, `end_to_end_checked_t_packed` and
`end_to_end_checked_decision_t_packed` replace `hin`, `hanc`, `hreq` and `hstore` by
`hreqP : MainCrateRequestP rq vars` and `hstoreP : MainCrateStoreP bf fe`, and keep
`htr : ∀ es, MainCrateStore es bf fe → es.Transitive`. They conclude that a canonical request `req`
and canonical entities `es` with `MainCrateRequest` and `MainCrateStore` exist and satisfy the
conclusion of the unpacked theorem. `MainCrateRequestP` and `MainCrateStoreP` state that the packed values
satisfy `PW`: UTF-8 strings and ids, entity type bytes that encode a `Name`, and IP fields in range.
`end_to_end_many_checked_packed` (`ManyEndToEnd.lean`) is the same for several programs.

`PolicySet` (`cedarx/src/authz.rs`) is the entry point that runs the checks:
the store loaders run `check_entities` on the store once (`Store::check`), and `is_authorized` and `decide` run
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

/-- If the kernel eid list `ke` is related to the eids `e` of entity type `ety` (`hE`), and `e` is
    strictly increasing (`hs`), then `ke` is not `Unsorted`. -/
theorem eidsR_not_unsorted {bf : alloc.vec.Vec Std.U8} {ety : EntityType} {ke : schema.SEids}
    {e : Cedarc.Schema.Eids} (hE : EidsR bf ety ke e) (hs : Cedarc.Schema.Thm.EidsSorted e) :
    ∀ l, ke ≠ .Unsorted l := by
  intro l hk
  subst hk
  cases e with
  | any => exact hE
  | oneOf es => exact hE.2 hs

/-- **Sorted eid lists in the decoded compiled schema.** Let `bytes` be the compiled schema that
    `compileSchemaArtifact sid sch` returns for a schema id `sid` (`hc`), and let the schema `sch`
    have an environment `env` (`henv`). Then `decode_schema` returns `Ok ks` on `bytes`, `ks` is
    related to `compileSchema sch`, and no eid list of `ks` is `Unsorted`, so `key_ok` searches
    each one by bisection (`eid_in_sorted`).
    In the Lean spec, the eid lists of `compileSchema sch` are strictly increasing by
    `compileSchema_eids_sorted` (`spec/CedarcSpec/Thm/SchemaSorted.lean`). -/
theorem decode_schema_sorted (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {sch : Schema}
    {bytes : ByteArray} (hc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {env : TypeEnv} (henv : env ∈ sch.environments) :
    ∃ cs ks, Cedarc.Schema.compileSchema sch = .ok cs ∧
      schema.decode_schema v = Result.ok (.Ok ks) ∧ KSR ks cs ∧
      (∀ n ∈ ks.nodes.val, ∀ tyk l, n ≠ .Entity tyk (.Unsorted l)) ∧
      (∀ x ∈ ks.ets.val, ∀ l, x.eids ≠ .Unsorted l) := by
  obtain ⟨cs, ks, hcs, hd, hK⟩ := decode_schema_complete hplat hc v hv
  obtain ⟨hN, hE⟩ := Cedarc.Schema.Thm.compileSchema_eids_sorted hcs henv
  refine ⟨cs, ks, hcs, hd, hK, ?_, ?_⟩
  · intro n hn tyk l he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hn
    obtain ⟨y, hy, hr⟩ := hK.1.get hi
    subst he
    cases y with
    | entity ety eids => exact eidsR_not_unsorted hr.2.2 (hN i ety eids hy) l rfl
    | _ => exact absurd hr (by simp [NodeR])
  · intro x hx l he
    obtain ⟨e, he', hr⟩ := Cedarc.Schema.Thm.forall₂_mem hK.2.1 hx
    exact eidsR_not_unsorted hr.2.2.1 (hE e he') l he

/-- **Instance of an environment from the checks.** Under the hypotheses of `end_to_end_checked`
    on the compiled schema, the request and the store, if `check_request` and `check_entities`
    return `true` (`hcr`, `hce`), then the request `req` and the entities
    `insertActions cs es`, which are `es` with the schema's missing actions added, are an
    instance of an environment of the schema. The checked theorems below share this step. -/
theorem checked_env (hplat : System.Platform.numBits = 64) {sch : Schema}
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true) :
    ∃ env, env ∈ sch.environments ∧ InstanceOfWellFormedEnvironment req (Cedarc.Schema.insertActions cs es) env := by
  obtain ⟨cs', hcs', hK⟩ := decode_schema_correct hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  have hR := request_facts hplat hreq
  have hreqOK := check_request_sound e1 rq e2 e3 hplat hcs hK hR hin.1 hcr
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  obtain ⟨hixok, hsem⟩ := IndexBuild.build_index_sem hix hrel htr
  have hs0 : (0#u32 : Std.U32).val < 4 := by decide
  obtain ⟨-, -, hall⟩ := Pack.pack_store_spec hplat hs0 hpk hargs
  obtain ⟨env0, henv0⟩ := env_of_checkRequest hcs hin.1 hreqOK
  have hentOK := check_entities_sound hplat hcs hK hixok hsem hall hin.2.1 hin.2.2 hanc henv0 hce
  exact Cedarc.Schema.Thm.checked_instance hcs hreqOK hentOK
    ⟨hin.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hin.2.1,
      Cedarc.Schema.Thm.insertActions_wf cs hin.2.2⟩

/-- **Facts shared by the checked theorems.** Under the hypotheses of `end_to_end_checked`, the
    packed request `rq` is related to `req`; the request and `insertActions cs es` are canonical
    and are an instance of an environment of the schema; and the store `ix`, read through
    `WithActions` with the tables `ks`, is related to `insertActions cs es`
    (`WithActions.checked_storeR`). -/
theorem checked_facts (hplat : System.Platform.numBits = 64) {sch : Schema}
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    Pack.ReqR rq req vars ∧ Cedarc.Compiler.InputsCanonical req (Cedarc.Schema.insertActions cs es) ∧
    (∃ env, env ∈ sch.environments ∧
      InstanceOfWellFormedEnvironment req (Cedarc.Schema.insertActions cs es) env) ∧
    ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩
      (Cedarc.Schema.insertActions cs es) := by
  obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  have hR := request_facts hplat hreq
  have hreqOK := check_request_sound e1 rq e2 e3 hplat hcs hK hR hin.1 hcr
  obtain ⟨env0, henv0⟩ := env_of_checkRequest hcs hin.1 hreqOK
  have hdist := acts_distinct_env hcs henv0
  have hlK := hK.2.2.length_eq
  refine ⟨hR, ⟨hin.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hin.2.1,
      Cedarc.Schema.Thm.insertActions_wf cs hin.2.2⟩,
    checked_env hplat hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix e1 e2 e3 hcr hce,
    fun li wk => WithActions.checked_storeR hplat hstore hix htr hemp hK hO hdist hE hnb
      (by omega) rq li wk⟩

/-- **Correctness of the cedarx kernel on checked inputs, full program.** Let `bytes` be the
    artifact that the Lean compiler writes for the policies `ps` and the schema `sch` (`hc`),
    `sbytes` the compiled schema that it writes for `sch` (`hsc`), and `cs` the result of
    `compileSchema sch` (`hcs`). Let `kps` and `ks` be the decodings of `bytes` and `sbytes` by
    the kernel (`hv`, `hdec`, `hsv`, `hsdec`), and `fp` the program that the policy set runs
    (`hload`). Let the request `req` and the entities `es` be canonical, with well-formed and
    transitively closed ancestors (`hin`, `hanc`, `htr`), laid out by the main crate (`hreq`,
    `hstore`, `hix`), and accepted by `check_request` and `check_entities` on `ks` (`hcr`, `hce`).
    Let the store segment `bf'` be the packed store `bf` followed by a record with no fields at
    `empty` (`hemp`), and let `nbase`, the first entity id of the actions read from `ks`, be at
    least the number of index entries and leave room for one id per action (`hnb`, `hlen`).
    Then `kps` holds a full program, and `is_authorized` on `fp` and the store `ix` read through
    `WithActions` with the tables `ks` returns Cedar's response
    `isAuthorized req (insertActions cs es) ps`, or fails with `OutOfMemory`. The entities
    `insertActions cs es` are `es` with the schema's actions that `es` lacks added, each with no
    attributes, no tags and its ancestors in the schema.

    Precisely, `is_authorized` satisfies `AuthzPost ps req (insertActions cs es)`: every VM
    failure is `OutOfMemory`, and on `Ok allow` the decision, the determining policies and the
    erroring policies are those of `isAuthorized req (insertActions cs es) ps`. The three
    vectors it returns, mapped to policy ids, are Cedar's lists before `Set.make`, in order.

    The hypotheses that stand for the untranslated main crate are `hload` (`LoadProg`: `fp` is
    `kps.prog` for `PolicySet::from_bytes`, or the program with superinstructions of
    `fuse_program` for `PolicySet::from_bytes_with`), `hreq`, `hstore` and `hemp`
    (`MainCrateRequest`, `MainCrateStore`, `WithActions.MainCrateEmpty`; `GUARANTEES.md`, A5).
    That the artifact and the compiled schema come from the same schema is a hypothesis (`sch`
    in `hc` and `hsc`); `PolicySet` compares their schema ids at load (`GUARANTEES.md`, A6).
    `Store` runs `check_entities` once when it is built, and `Session` runs `check_request` on
    each request.

    This is `EndToEnd.end_to_end` with the checks in place of its hypothesis that `req` and the
    entities are an instance of an environment of the schema (`InstanceOfWellFormedEnvironment`),
    and with the schema's actions read from `ks`. -/
theorem end_to_end_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen
  exact WithActions.end_to_end_on hplat hc v hv hdec hload hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

/-- **Correctness of the cedarx kernel on checked inputs, decision program.** This is
    `end_to_end_checked` for the artifact of a decision program
    (`compileArtifact ps sch .decision md`): the kind byte of `kps` is `KIND_DECISION`, and the
    kernel's `decide` (run by `Session::decide`) fails only with `OutOfMemory` and, on `Ok allow`,
    `allow` is `true` exactly when Cedar's decision on `req` and `insertActions cs es` is
    `allow`. The hypotheses are those of `end_to_end_checked`. -/
theorem end_to_end_checked_decision (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps).decision = .allow)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen
  exact WithActions.end_to_end_decision_on hplat hc v hv hdec hload hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

/-- **Correctness of the cedarx kernel on checked inputs, full program with templates.** Under
    the hypotheses of `end_to_end_checked`, with `bytes` the artifact that the Lean compiler
    writes for the input `inp` with templates and links and any links digest `ld`
    (`compileArtifactT inp sch .full md ld`), `kps` holds a full program, and `is_authorized`
    returns Cedar's response on `req`, `insertActions cs es` and the static policies of `inp`
    followed by its linked policies `lps`, or fails with `OutOfMemory`.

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen
  exact WithActions.end_to_end_t_on hplat hc v hv hdec hload hlinks hlx hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen
  exact WithActions.end_to_end_decision_t_on hplat hc v hv hdec hload hlinks hlx hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix : index.SortedIndex}
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

/-! ### From the store the main crate packed

The theorems above take the store `Store::check` reads as `build_index` on the packed store
followed by the empty record (`WithActions.MainCrateEmpty`), and conclude on
`insertActions cs es`. The `_loaded` theorems below take the store `Store::check` builds: the
packed store `bf` (`MainCrateStore`), indexed by `build_index` into `ix0`, then
`actions.add_parent_actions ks bf ix0`, which packs the record with no fields at `empty` and adds
the schema actions the store names as ancestors and lacks, returning the index `ix` and the
buffer `bf'`. `check_entities` runs on `bf'` and `ix`. They conclude on
`Cedarc.Schema.addActions cs es`, the entities of the Lean model's
`checked_store_authorization_correct`. -/

/-- **The loaded store.** Let `cs` be the compiled schema of `sch`, with an environment, `ks`
    its tables as `cedarc` writes them, and `es` canonical, well-formed and transitively closed
    entities with well-formed ancestor sets, packed and indexed into `ix0` (`MainCrateStore`,
    `build_index`). If `add_parent_actions ks bf ix0` returns the index `ix`, the address
    `empty` and the buffer `bf'`, and `check_entities` returns `true` on `bf'` and `ix`, then
    `ix` on `bf'` is a store of entities `es1` that satisfy `ParentClosure cs es es1`, the Lean
    checker accepts `insertActions cs es1`, and `insertActions cs es1` is `addActions cs es`. -/
theorem loaded_store (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : SchemaComplete.OrderR ks cs)
    (hE : ∀ a ∈ cs.acts, ∀ w ∈ a.ancestors, (utf8 w.eid).length < 2^32)
    {es : Entities} (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Cedar.Data.Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (hce : schema.check_entities ks bf' ix = Result.ok true) :
    ∃ es1, ParentActions.ParentClosure cs es es1 ∧ es1.Transitive ∧
      Cedar.Data.Map.WellFormed es1 ∧ Cedarc.Compiler.EsCanonical es1 ∧
      (∀ u d, es1.find? u = some d → d.ancestors.WellFormed) ∧ Index.IxOK ix ∧
      (∃ ds1 addrs1, Index.IndexSem ix es1 ds1 addrs1) ∧
      (∀ rq li wk, StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix es1) ∧
      BExt (toBytes bf) (toBytes bf') ∧
      Pack.Holds 0 (toBytes bf') (.record Cedar.Data.Map.empty) (toU32 empty) ∧
      Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es1) = true ∧
      Cedarc.Schema.insertActions cs es1 = Cedarc.Schema.addActions cs es := by
  have hdist := acts_distinct_env hcs henv
  obtain ⟨P, es1, hP, hcl, htr1, hwf1, hixok, ⟨ds1, addrs1, hsem, hall⟩, hsto1, hext, hhold, -⟩ :=
    ParentActions.add_parent_actions_storeR hplat hK hO hdist hE hstore hix0 hwf htr hanc hadd
  have hpc : ParentActions.ParentClosure cs es es1 := ⟨P, hP, hcl⟩
  have hcan1 := ParentActions.parentClosure_esCanonical hcan hpc
  have hanc1 : ∀ u d, es1.find? u = some d → d.ancestors.WellFormed := fun u d hf => by
    obtain ⟨_, _, _, _, h, _⟩ := hcl.to_es u d hf
    exact h
  have hentOK := check_entities_sound hplat hcs hK hixok hsem hall hcan1 hwf1 hanc1 henv hce
  exact ⟨es1, hpc, htr1, hwf1, hcan1, hanc1, hixok, ⟨ds1, addrs1, hsem⟩, hsto1, hext, hhold, hentOK,
    ParentActions.parentClosure_insertActions hcs henv hwf htr hanc hpc hentOK⟩

/-- **The facts of the checked theorems, from the loaded store.** As `checked_facts`, with the
    store `add_parent_actions` returns in place of `hix` and `hemp`, `check_entities` on that
    store, and `addActions cs es` in place of `insertActions cs es`. -/
theorem checked_facts_loaded (hplat : System.Platform.numBits = 64) {sch : Schema}
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    Pack.ReqR rq req vars ∧ Cedarc.Compiler.InputsCanonical req (Cedarc.Schema.addActions cs es) ∧
    (∃ env, env ∈ sch.environments ∧
      InstanceOfWellFormedEnvironment req (Cedarc.Schema.addActions cs es) env) ∧
    ∀ li wk, StoreR (Mem.ofVecs bf' rq li wk) (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩
      (Cedarc.Schema.addActions cs es) := by
  obtain ⟨cs', hcs', hK, hO, hE⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  have hR := request_facts hplat hreq
  have hreqOK := check_request_sound e1 rq e2 e3 hplat hcs hK hR hin.1 hcr
  obtain ⟨env0, henv0⟩ := env_of_checkRequest hcs hin.1 hreqOK
  have hdist := acts_distinct_env hcs henv0
  have hlK := hK.2.2.length_eq
  obtain ⟨es1, -, -, hwf1, hcan1, -, hixok, -, hsto1, -, hhold, hentOK, heq⟩ :=
    loaded_store hplat hcs henv0 hK hO hE hin.2.1 hin.2.2 hanc htr hstore hix0 hadd hce
  have hin1 : Cedarc.Compiler.InputsCanonical req (Cedarc.Schema.insertActions cs es1) :=
    ⟨hin.1, Cedarc.Schema.Thm.insertActions_esCanonical cs hcan1,
      Cedarc.Schema.Thm.insertActions_wf cs hwf1⟩
  rw [← heq]
  refine ⟨hR, hin1, ?_, fun li wk => ?_⟩
  · obtain ⟨env, hm, hi⟩ := Cedarc.Schema.Thm.checked_instance hcs hreqOK hentOK hin1
    exact ⟨env, hm, hi⟩
  · refine WithActions.withActions_storeR Index.EI ix (hsto1 rq li wk) hK hO hdist hE ?_
      (by omega) (hhold _ (Pack.segIs_st bf' rq li wk))
    intro a u s o n id hk he
    have := Overlay.indexEI_entity_lt hixok hk he
    omega

/-- **End to end, checked, from the loaded store.** As `end_to_end_checked`, on the store
    `Store::check` builds: the packed store `bf` indexed into `ix0`, then
    `add_parent_actions ks bf ix0`, which returns the index `ix`, the address `empty` of the record
    with no fields and the buffer `bf'`; `check_entities` returns `true` on `bf'` and `ix`. The
    response is Cedar's on `addActions cs es`, the entities `es` with the schema's actions. -/
theorem end_to_end_checked_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts_loaded hplat hsc sv hsv hsdec hcs hin hanc
    htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen
  exact WithActions.end_to_end_on hplat hc v hv hdec hload hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- `end_to_end_checked_loaded` from the packed request and the packed store, as
    `end_to_end_checked_packed`: a canonical request `req` and canonical entities `es` with
    `MainCrateRequest` and `MainCrateStore` exist and satisfy the conclusion of
    `end_to_end_checked_loaded`. -/
theorem end_to_end_checked_packed_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_loaded hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- **End to end, checked, decision program, from the loaded store.** As
    `end_to_end_checked_decision`, on the store `add_parent_actions` returns (see
    `end_to_end_checked_loaded`); the decision is Cedar's on `addActions cs es`. -/
theorem end_to_end_checked_decision_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts_loaded hplat hsc sv hsv hsdec hcs hin hanc
    htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen
  exact WithActions.end_to_end_decision_on hplat hc v hv hdec hload hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- `end_to_end_checked_decision_loaded` from the packed request and the packed store, as
    `end_to_end_checked_decision_packed`. -/
theorem end_to_end_checked_decision_packed_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_loaded hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- `end_to_end_checked_loaded` from the protobuf bytes `br` of the request and the packed store,
    as `end_to_end_checked_preq`. -/
theorem end_to_end_checked_preq_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_loaded hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- `end_to_end_checked_decision_loaded` from the protobuf bytes `br` of the request and the
    packed store, as `end_to_end_checked_decision_preq`. -/
theorem end_to_end_checked_decision_preq_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_loaded hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- `end_to_end_checked_t` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_checked_t_loaded (hplat : System.Platform.numBits = 64)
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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts_loaded hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen
  exact WithActions.end_to_end_t_on hplat hc v hv hdec hload hlinks hlx hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- `end_to_end_checked_t_packed` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_checked_t_packed_loaded (hplat : System.Platform.numBits = 64)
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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_t_loaded hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- `end_to_end_checked_decision_t` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_checked_decision_t_loaded (hplat : System.Platform.numBits = 64)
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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts_loaded hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen
  exact WithActions.end_to_end_decision_t_on hplat hc v hv hdec hload hlinks hlx hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- `end_to_end_checked_decision_t_packed` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_checked_decision_t_packed_loaded (hplat : System.Platform.numBits = 64)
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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : MainCrateRequestP rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_t_loaded hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- `end_to_end_checked_t_preq` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_checked_t_preq_loaded (hplat : System.Platform.numBits = 64)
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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_t_loaded hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- `end_to_end_checked_decision_t_preq` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_checked_decision_t_preq_loaded (hplat : System.Platform.numBits = 64)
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
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (hstoreP : MainCrateStoreP bf fe)
    (htr : ∀ es, MainCrateStore es bf fe → es.Transitive)
    {ix0 : index.SortedIndex}
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_checked_decision_t_loaded hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

end KernelProofs.CheckedEndToEnd
