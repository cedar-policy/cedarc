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

import CedarxProofs.SchemaDecode
import CedarxProofs.EndToEnd
import CedarxProofs.StoreExists
import CedarxProofs.ProtoRequest
import CedarxProofs.WithActions
import CedarxProofs.StoreCheck
import CedarcSpec.Thm.SchemaSorted

/-!
# End to end, with the inputs checked against the schema

`end_to_end_checked` is `EndToEnd.end_to_end` with the kernel's schema checks
(`schema.check_request` in `kernel/src/schema.rs`, `actions.check_store` in
`kernel/src/actions.rs`) in place of the
hypothesis that the request and the entities are an instance of an environment of the schema
(`InstanceOfWellFormedEnvironment`). The checks read the compiled schema: the `.cesc` that
`cedarc --schema` writes, `Cedarc.Schema.compileSchemaEncoded sid schema` for a schema id
`sid`, decoded by `decode_schema`. That it comes from the same schema as the compiled policy set is a
hypothesis here (`sch` in both). `PolicySet` checks at load that the schema id in the header of
the compiled policy set is equal to the schema id in the header of the compiled schema. The ids are hashes
that `cedarc` writes, and nothing proves them.

The store is the one `Store::check` builds. The main crate packs the entities `es` into the
store segment `bf` and indexes them into `ix0` (`MainCrateStore`, `build_index`); then
`actions::check_store ks bf ix0` (`kernel/src/actions.rs`) packs a record with no fields at
`empty`, checks the store against the tables `ks` with every action entity of the store closed
over the schema's action hierarchy (`schema::check_entities_closed`), and clears the data of the
action entities, returning the buffer `bf'` and the index `ix`. The run is on `ix` read through
`WithActions` with the tables `ks`, which supplies every action from the schema's table. The
response is Cedar's on `Cedarc.Schema.addActions cs es`, for `cs = compileSchema sch` (`hcs`):
the entities `es` with the ancestors of each action entity closed over the schema's hierarchy,
and with the schema's actions they lack, with no attributes, no tags and the schema's ancestors.
`nbase`, the first id of the actions read from the table, is at least the number of index
entries (`hnb`), and leaves room for an id per action (`hlen`); `Store::check` passes
`entries()` and checks `entries() + acts.len() < u32::MAX`.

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
the store loaders run `check_store` on the store once (`Store::check`), and `is_authorized` and `decide` run
`check_request` on each request, with empty segments for the store, the literals and the work
arena, as the statement has them (`e1`, `e2`, `e3`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm

namespace CedarxProofs.CheckedEndToEnd

open CedarxProofs CedarxProofs.SchemaCheck CedarxProofs.SchemaDecode
open CedarxProofs.EndToEnd (MainCrateRequest MainCrateStore MainCrateRequestP MainCrateStoreP
  request_exists store_exists request_facts end_to_end end_to_end_decision end_to_end_t end_to_end_decision_t)
open CedarxProofs.LinksEnd (LoadLinks)

/-- **The decoder of the compiled schema.** On the bytes `compileSchemaEncoded sid sch` returns,
    for any schema id `sid`,
    `decode_schema`, if it returns `Ok ks`, returns the tables of `compileSchema sch`. -/
theorem decode_schema_correct (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {sch : Schema}
    {bytes : ByteArray} (hc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {ks : schema.KSchema} (hdec : schema.decode_schema v = Result.ok (.Ok ks)) :
    ∃ cs, Cedarc.Schema.compileSchema sch = .ok cs ∧ KSR ks cs := by
  unfold Cedarc.Schema.compileSchemaEncoded at hc
  obtain ⟨cs, hcs, henc⟩ := DecodeInstr.except_bind_ok hc
  have hP : DecodeInstr.Pre bytes v := by
    show bytes.data.toList <+: v.val.map toU8
    rw [hv]
  have H := decode_schema_enc hplat henc hP
  rw [hdec, WP.spec_ok] at H
  exact ⟨cs, hcs, (H ks rfl).1⟩

/-- **Completeness of the decoder of the compiled schema.** For every schema `sch` with a request
    environment `env` (`henv`), every schema id `sid` and the exact bytes
    `compileSchemaEncoded sid sch` returns, `decode_schema` returns `Ok ks`, with `ks` related to
    `compileSchema sch`. `decode_schema` rejects a `.cesc` with an eid list that is not strictly
    increasing; for a schema with a request environment, `compileSchema` writes none
    (`Cedarc.Schema.Thm.compileSchema_eids_sorted`, `spec/CedarcSpec/Thm/SchemaSorted.lean`). -/
theorem decode_schema_complete (hplat : System.Platform.numBits = 64) {sid : ByteArray}
    {sch : Schema}
    {bytes : ByteArray} (hc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {env : TypeEnv} (henv : env ∈ sch.environments) :
    ∃ cs ks, Cedarc.Schema.compileSchema sch = .ok cs ∧
      schema.decode_schema v = Result.ok (.Ok ks) ∧ KSR ks cs := by
  unfold Cedarc.Schema.compileSchemaEncoded at hc
  obtain ⟨cs, hcs, henc⟩ := DecodeInstr.except_bind_ok hc
  have H := decode_schema_enc_complete hplat
    (Cedarc.Schema.Thm.compileSchema_eids_sorted hcs henv) henc hv
  generalize hr : schema.decode_schema v = r at H
  cases r with
  | ret x =>
    obtain ⟨ks, rfl, hK, -⟩ := (WP.spec_ok x).1 H
    exact ⟨cs, ks, hcs, rfl, hK⟩
  | vis e k => exact ((WP.spec_vis e k).1 H).elim
  | div => exact (WP.spec_div.1 H).elim

/-- **The checked store.** Let `cs` be the compiled schema of `sch`, with an environment `env`
    (`hcs`, `henv`), and `ks` its kernel tables (`hK`) in the order that `cedarc` writes (`hO`).
    Let `es` be well-formed, transitively closed entities with canonical records and well-formed
    ancestor sets (`hcan`, `hwf`, `htr`, `hanc`), packed by the main crate into `bf` and `fe`
    (`hstore`), and let `ix0` be the index that `build_index` returns on `fe` (`hix0`). If
    `check_store ks bf ix0` returns `Ok(empty)` with the buffer `bf'` and the index `ix`
    (`hchk`), then
    * `checkEntities` accepts `addActions cs es`, and `addActions cs es` is a well-formed map
      whose attribute and tag records are canonical;
    * `dropActions cs es`, the entities of `es` that are not actions of `cs`, is a well-formed
      map with canonical records, and `insertActions cs (dropActions cs es)` is
      `addActions cs es`;
    * `ix` has the invariant of `check`, holds `dropActions cs es` with its records packed in
      `bf'`, and is a store of `dropActions cs es` in every memory whose store segment is `bf'`;
    * `ix` differs from `ix0` only in its data flags, each entry of `ix` with data is an entry
      of `ix0` with data, and the keys of `ix` are keys of UIDs;
    * `bf'` extends `bf` and holds the record with no fields at `empty`.

    This is `StoreCheck.check_store_sound` with the facts on the maps that the checked theorems
    below use. -/
theorem checked_store (hplat : System.Platform.numBits = 64) {sch : Schema}
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {env : TypeEnv} (henv : env ∈ sch.environments) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : SchemaComplete.OrderR ks cs)
    {es : Entities} (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Cedar.Data.Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix)) :
    Cedarc.Schema.checkEntities cs (Cedarc.Schema.addActions cs es) = true ∧
      Cedarc.Compiler.EsCanonical (Cedarc.Schema.addActions cs es) ∧
      Cedar.Data.Map.WellFormed (Cedarc.Schema.addActions cs es) ∧
      Cedarc.Compiler.EsCanonical (StoreCheck.dropActions cs es) ∧
      Cedar.Data.Map.WellFormed (StoreCheck.dropActions cs es) ∧
      Cedarc.Schema.insertActions cs (StoreCheck.dropActions cs es) =
        Cedarc.Schema.addActions cs es ∧
      Index.IxOK ix ∧
      (∃ ds addrs, Index.IndexSem ix (StoreCheck.dropActions cs es) ds addrs ∧
        List.Forall₂ (Pack.EntAt 0 (toBytes bf')) addrs ds) ∧
      (∀ rq li wk, StoreR (Mem.ofVecs bf' rq li wk) Index.EI ix (StoreCheck.dropActions cs es)) ∧
      ix = { ix0 with has_data := ix.has_data } ∧ Index.N ix = Index.N ix0 ∧
      (∀ k, Index.hasData ix k = true → Index.hasData ix0 k = true) ∧
      SchemaComplete.KeysUid ix ∧
      BExt (toBytes bf) (toBytes bf') ∧
      Pack.Holds 0 (toBytes bf') (.record Cedar.Data.Map.empty) (toU32 empty) := by
  obtain ⟨hentOK, heq, hixok, hsem, hsto, hrest⟩ :=
    StoreCheck.check_store_sound hplat hcs henv hK hO hstore hix0 hcan hwf hanc htr hchk
  have hcanD : Cedarc.Compiler.EsCanonical (StoreCheck.dropActions cs es) := fun u d hf => by
    rw [StoreCheck.dropActions_find?] at hf
    split at hf
    · cases hf
    · exact hcan u d hf
  have hwfD := StoreCheck.dropActions_wf cs hwf
  refine ⟨hentOK, ?_, ?_, hcanD, hwfD, heq, hixok, hsem, hsto, hrest⟩
  · rw [← heq]; exact Cedarc.Schema.Thm.insertActions_esCanonical cs hcanD
  · rw [← heq]; exact Cedarc.Schema.Thm.insertActions_wf cs hwfD

/-- **Instance of an environment from the checks.** Under the hypotheses of `end_to_end_checked`
    on the compiled schema, the request and the store, if `check_request` returns `true` (`hcr`)
    and `check_store` returns `Ok` (`hchk`), then the request `req` and the entities
    `addActions cs es` are an instance of an environment of the schema. The checked theorems
    below share this step. -/
theorem checked_env (hplat : System.Platform.numBits = 64) {sch : Schema}
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true) :
    ∃ env, env ∈ sch.environments ∧
      InstanceOfWellFormedEnvironment req (Cedarc.Schema.addActions cs es) env := by
  obtain ⟨cs', hcs', hK, hO, -⟩ := WithActions.decode_schema_full hplat hsc sv hsv hsdec
  rw [hcs] at hcs'
  cases hcs'
  have hR := request_facts hplat hreq
  have hreqOK := check_request_sound e1 rq e2 e3 hplat hcs hK hR hin.1 hcr
  obtain ⟨env0, henv0⟩ := env_of_checkRequest hcs hin.1 hreqOK
  obtain ⟨hentOK, hcanA, hwfA, -⟩ :=
    checked_store hplat hcs henv0 hK hO hin.2.1 hin.2.2 hanc htr hstore hix0 hchk
  obtain ⟨env, hm, hi⟩ := Cedarc.Schema.Thm.checked_instance hcs hreqOK hentOK ⟨hin.1, hcanA, hwfA⟩
  exact ⟨env, hm, hi⟩

/-- **Facts shared by the checked theorems.** Under the hypotheses of `end_to_end_checked`, the
    packed request `rq` is related to `req`; the request and `addActions cs es` are canonical
    and are an instance of an environment of the schema; and the index `ix` that `check_store`
    returns, read through `WithActions` with the tables `ks`, is a store of `addActions cs es`
    (`WithActions.withActions_storeR` on `dropActions cs es`). -/
theorem checked_facts (hplat : System.Platform.numBits = 64) {sch : Schema}
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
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
  obtain ⟨hentOK, hcanA, hwfA, -, -, heq, hixok, -, hsto, -, -, -, -, -, hhold⟩ :=
    checked_store hplat hcs henv0 hK hO hin.2.1 hin.2.2 hanc htr hstore hix0 hchk
  have hinA : Cedarc.Compiler.InputsCanonical req (Cedarc.Schema.addActions cs es) :=
    ⟨hin.1, hcanA, hwfA⟩
  refine ⟨hR, hinA, ?_, fun li wk => ?_⟩
  · obtain ⟨env, hm, hi⟩ := Cedarc.Schema.Thm.checked_instance hcs hreqOK hentOK hinA
    exact ⟨env, hm, hi⟩
  · rw [← heq]
    refine WithActions.withActions_storeR Index.EI ix (hsto rq li wk) hK hO hdist hE ?_
      (by omega) (hhold _ (Pack.segIs_st bf' rq li wk))
    intro a u s o n id hk he
    have := Overlay.indexEI_entity_lt hixok hk he
    omega

/-- **Correctness of the cedarx kernel on checked inputs, full program.** Let `bytes` be the
    compiled policy set that the Lean compiler writes for the policies `ps` and the schema `sch` (`hc`),
    `sbytes` the compiled schema that it writes for `sch` (`hsc`), and `cs` the result of
    `compileSchema sch` (`hcs`). Let `kps` and `ks` be the decodings of `bytes` and `sbytes` by
    the kernel (`hv`, `hdec`, `hsv`, `hsdec`), and `fp` the program that the policy set runs
    (`hload`). Let the request `req` and the entities `es` be canonical, with well-formed and
    transitively closed ancestors (`hin`, `hanc`, `htr`), laid out by the main crate (`hreq`,
    `hstore`), and let `ix0` be the index that `build_index` returns on the packed store `bf`
    (`hix0`). Let `check_request` return `true` on `ks` (`hcr`), and let `check_store ks bf ix0`
    return `Ok(empty)` with the buffer `bf'` and the index `ix` (`hchk`). Let `nbase`, the first
    entity id of the actions read from `ks`, be at least the number of entries of `ix` and leave
    room for one id per action (`hnb`, `hlen`). Then `kps` holds a full program, and
    `is_authorized` on `fp` and the store `ix` read through `WithActions` with the tables `ks`
    returns Cedar's response `isAuthorized req (addActions cs es) ps`, or fails with
    `OutOfMemory`. The entities `addActions cs es` are `es` with the ancestors of each action
    entity closed over the schema's action hierarchy, and with the schema's actions that `es`
    lacks added, each with no attributes, no tags and its ancestors in the schema.

    Precisely, `is_authorized` satisfies `AuthzPost ps req (addActions cs es)`: every VM
    failure is `OutOfMemory`, and on `Ok allow` the decision, the determining policies and the
    erroring policies are those of `isAuthorized req (addActions cs es) ps`. The three
    vectors it returns, mapped to policy ids, are Cedar's lists before `Set.make`, in order.

    The hypotheses that stand for the untranslated main crate are `hload` (`LoadProg`: `fp` is
    `kps.prog` for `PolicySet::from_bytes`, or the program with superinstructions of
    `fuse_program` for `PolicySet::from_bytes_with`), `hreq` and `hstore` (`MainCrateRequest`,
    `MainCrateStore`; `GUARANTEES.md`, A5). That the compiled policy set and the compiled schema come from
    the same schema is a hypothesis (`sch` in `hc` and `hsc`); `PolicySet` compares their schema
    ids at load (`GUARANTEES.md`, A6). `Store::check` runs `check_store` once when the store is
    built and passes the number of index entries as `nbase`, and `Session` runs `check_request`
    on each request.

    This is `EndToEnd.end_to_end` with the checks in place of its hypothesis that `req` and the
    entities are an instance of an environment of the schema (`InstanceOfWellFormedEnvironment`),
    and with the schema's actions read from `ks`. -/
theorem end_to_end_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_FULL ∧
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
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc
    htr hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen
  exact WithActions.end_to_end_on hplat hc v hv hdec hload hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- **Correctness on checked inputs, full program, from the packed request and the packed store.**
    This is `end_to_end_checked` with the packed request and the packed store in place of `hin`,
    `hanc`, `hreq` and `hstore`. The Cedar request `req` and the entities `es` are not hypotheses:
    they exist (`request_exists`, `store_exists`), with a canonical context, canonical attribute and
    tag records and well-formed ancestor sets, and the conclusion of `end_to_end_checked` holds for
    them. `htr` states that the entities of every store related to `fe` are transitively closed. -/
theorem end_to_end_checked_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_FULL ∧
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
    end_to_end_checked hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

/-- **Correctness of the cedarx kernel on checked inputs, decision program.** This is
    `end_to_end_checked` for the compiled policy set of a decision program
    (`compilePolicySetEncoded ps sch .decision md`): the kind byte of `kps` is `KIND_DECISION`, and the
    kernel's `decide` (run by `Session::decide`) fails only with `OutOfMemory` and, on `Ok allow`,
    `allow` is `true` exactly when Cedar's decision on `req` and `addActions cs es` is
    `allow`. The hypotheses are those of `end_to_end_checked`. -/
theorem end_to_end_checked_decision (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc
    htr hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen
  exact WithActions.end_to_end_decision_on hplat hc v hv hdec hload hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- **Correctness on checked inputs, decision program, from the packed request and the packed
    store.** This is `end_to_end_checked_decision` with the packed request and the packed store in
    place of `hin`, `hanc`, `hreq` and `hstore`. The Cedar request `req` and the entities `es` are
    not hypotheses: they exist (`request_exists`, `store_exists`), with a canonical context,
    canonical attribute and tag records and well-formed ancestor sets, and the conclusion of
    `end_to_end_checked_decision` holds for them. `htr` states that the entities of every store
    related to `fe` are transitively closed. -/
theorem end_to_end_checked_decision_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_DECISION ∧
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
    end_to_end_checked_decision hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

/-- **Correctness of the cedarx kernel on checked inputs, full program with templates.** Under
    the hypotheses of `end_to_end_checked`, with `bytes` the compiled policy set that the Lean compiler
    writes for the input `inp` with templates and links and any links digest `ld`
    (`compilePolicySetEncodedT inp sch .full md ld`), `kps` holds a full program, and `is_authorized`
    returns Cedar's response on `req`, `addActions cs es` and the static policies of `inp`
    followed by its linked policies `lps`, or fails with `OutOfMemory`.

    Two more hypotheses stand for the main crate: `hlinks` (`LoadLinks`: `flk` are the decoded
    links, with the template blocks and the forbids program of either load path) and `hlx`
    (`LinksEnd.LoadIndex`: `lx` is an index without buckets for `from_bytes`, or the index that
    `link_index` builds for `from_bytes_with`).

    The output of the Rust `cedarc` is of this form: `rust_cedarc_policy_set_encoded`
    (`cedarc/verif/CedarcProofs/EndToEnd.lean`) gives the bytes of `compilePolicySetEncodedH`, and
    `compilePolicySetEncodedH_T` (`spec/CedarcSpec/Thm/Compilation.lean`) those of `compilePolicySetEncodedT`
    with the link types section added to the metadata. `Verif.cedarc_cedarx_end_to_end_t`
    (`verif/Verif/EndToEnd.lean`) composes the two with this theorem. -/
theorem end_to_end_checked_t (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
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
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen
  exact WithActions.end_to_end_t_on hplat hc v hv hdec hload hlinks hlx hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- **Correctness on checked inputs, full program with templates, from the packed request and the
    packed store.** This is `end_to_end_checked_t` with the packed request and the packed store in
    place of `hin`, `hanc`, `hreq` and `hstore`. The Cedar request `req` and the entities `es` are
    not hypotheses: they exist (`request_exists`, `store_exists`), with a canonical context,
    canonical attribute and tag records and well-formed ancestor sets, and the conclusion of
    `end_to_end_checked_t` holds for them. `htr` states that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_t_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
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
    end_to_end_checked_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

/-- **Correctness of the cedarx kernel on checked inputs, decision program with
    templates.** This is `end_to_end_checked_t` for the compiled policy set of a decision program
    (`compilePolicySetEncodedT inp sch .decision md ld`), with the conclusion of
    `end_to_end_checked_decision` on the static policies followed by the linked policies. `hlx`
    states that `link_index` returned the index `lx`. -/
theorem end_to_end_checked_decision_t (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := checked_facts hplat hsc sv hsv hsdec hcs hin hanc htr
    hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen
  exact WithActions.end_to_end_decision_t_on hplat hc v hv hdec hload hlinks hlx hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩ (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- **Correctness on checked inputs, decision program with templates, from the packed request and
    the packed store.** This is `end_to_end_checked_decision_t` with the packed request and the
    packed store in place of `hin`, `hanc`, `hreq` and `hstore`. The Cedar request `req` and the
    entities `es` are not hypotheses: they exist (`request_exists`, `store_exists`), with a
    canonical context, canonical attribute and tag records and well-formed ancestor sets, and the
    conclusion of `end_to_end_checked_decision_t` holds for them. `htr` states that the entities of
    every store related to `fe` are transitively closed. -/
theorem end_to_end_checked_decision_t_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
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
    end_to_end_checked_decision_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

/-- **Correctness on checked inputs, full program, from the protobuf request and the packed store.**
    This is `end_to_end_checked` with the protobuf bytes `br` of the request and the packed store in
    place of `hin`, `hanc`, `hreq` and `hstore`. The Cedar request `req` is the one
    `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), and the entities
    `es` are not a hypothesis: they exist (`store_exists`), with a canonical context, canonical
    attribute and tag records and well-formed ancestor sets, and the conclusion of
    `end_to_end_checked` holds for them. `htr` states that the entities of every store related to `fe`
    are transitively closed. -/
theorem end_to_end_checked_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (CedarxProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_FULL ∧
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
    end_to_end_checked hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

/-- **Correctness on checked inputs, decision program, from the protobuf request and the packed
    store.** This is `end_to_end_checked_decision` with the protobuf bytes `br` of the request and
    the packed store in place of `hin`, `hanc`, `hreq` and `hstore`. The Cedar request `req` is the
    one `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), and the
    entities `es` are not a hypothesis: they exist (`store_exists`), with a canonical context,
    canonical attribute and tag records and well-formed ancestor sets, and the conclusion of
    `end_to_end_checked_decision` holds for them. `htr` states that the entities of every store
    related to `fe` are transitively closed. -/
theorem end_to_end_checked_decision_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (CedarxProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_DECISION ∧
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
    end_to_end_checked_decision hplat hc v hv hdec hload hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

/-- **Correctness on checked inputs, full program with templates, from the protobuf request and the
    packed store.** This is `end_to_end_checked_t` with the protobuf bytes `br` of the request and
    the packed store in place of `hin`, `hanc`, `hreq` and `hstore`. The Cedar request `req` is the
    one `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), and the
    entities `es` are not a hypothesis: they exist (`store_exists`), with a canonical context,
    canonical attribute and tag records and well-formed ancestor sets, and the conclusion of
    `end_to_end_checked_t` holds for them. `htr` states that the entities of every store related to
    `fe` are transitively closed. -/
theorem end_to_end_checked_t_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (CedarxProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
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
    end_to_end_checked_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

/-- **Correctness on checked inputs, decision program with templates, from the protobuf request and
    the packed store.** This is `end_to_end_checked_decision_t` with the protobuf bytes `br` of the
    request and the packed store in place of `hin`, `hanc`, `hreq` and `hstore`. The Cedar request
    `req` is the one `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`),
    and the entities `es` are not a hypothesis: they exist (`store_exists`), with a canonical
    context, canonical attribute and tag records and well-formed ancestor sets, and the conclusion
    of `end_to_end_checked_decision_t` holds for them. `htr` states that the entities of every store
    related to `fe` are transitively closed. -/
theorem end_to_end_checked_decision_t_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok sbytes)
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
    (hchk : actions.check_store ks bf ix0 = Result.ok (.Ok empty, bf', ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ (req : Request) (es : Entities), Cedarx.Proto.request (CedarxProofs.sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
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
    end_to_end_checked_decision_t hplat hc v hv hdec hload hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hchk e1 e2 e3 hcr hnb hlen⟩

end CedarxProofs.CheckedEndToEnd
