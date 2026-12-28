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

import CedarxProofs.Artifact
import CedarxProofs.Authz
import CedarxProofs.IndexBuild
import CedarxProofs.ProgRun
import CedarcSpec.Thm.Authorization.PolicyCorrect
import CedarxProofs.LinksEnd

/-!
# Correctness of the kernel on the bytes of the compiled policy set

We prove four theorems. Each starts from the bytes `bytes` that `cedarc` writes for a policy set
`ps` and a schema, and from a request `req` and entities `es`:

* `end_to_end`: on the compiled policy set of the full program
  (`Cedarc.compilePolicySetEncoded ps schema .full md`), `authz.is_authorized` returns Cedar's
  `isAuthorized req es ps` (the decision, and the determining and erroring policies in order), or
  fails with `OutOfMemory`.
* `end_to_end_decision`: on the compiled policy set of the decision program, `authz.decide` returns
  the decision of `isAuthorized req es ps`, or fails with `OutOfMemory`.
* `end_to_end_t`, `end_to_end_decision_t`: the same on the compiled policy set of
  `Cedarc.compilePolicySetEncodedT` (a set with templates and links), against the static policies
  followed by the linked policies `inp.linked`.

The hypotheses, named as in the statements:

* The kernel's decoder accepted the bytes (`hdec`), and the set runs the program of either
  load path (`LoadProg`: the decoded program, `PolicySet::from_bytes`, or the program with
  the superinstructions of `prog::fuse_program`, `PolicySet::from_bytes_with`), and
  for the `_t` theorems the links of either load path (`LinksEnd.LoadLinks`) and, for the
  full program, the index of the links of either load path (`LinksEnd.LoadIndex`: none, or
  `link_index` of the links); `end_to_end`, on a set without templates, holds for any index.
* The request and the entities are an instance of an environment `env` of the schema
  (`hmem`, `InstanceOfWellFormedEnvironment`) and canonical (`InputsCanonical`: the sets and
  maps of the context, the attributes, the tags and the entity map are sorted and
  duplicate-free, as `Set.make` and `Map.make` build them), and `es` is transitively closed.
* The main crate packed the request (`MainCrateRequest`) and the store (`MainCrateStore`),
  and `build_index` succeeded.
* `System.Platform.numBits = 64`.

`CorrectOnBytes` takes the canonicity of the request and the entities as a hypothesis
(`InputsCanonical`). The checked theorems of `CorrectOnBytesChecked` and `ProtoLoad` with the suffix
`_packed` prove it from `MainCrateRequestP` and `MainCrateStoreP` (`PackExists`, `StoreExists`),
which replace `MainCrateRequest` and `MainCrateStore` and are stated on the packed request and
store.

`CorrectOnBytesChecked` has the same theorems with the kernel's schema checks in place of the
instance hypothesis, and `ProtoLoad` with the kernel's protobuf loader in place of
`MainCrateStore`. `CorrectOnBytesMany` has `end_to_end_many` and its variants, for
`authz.is_authorized_many` on several full programs of one schema (`MultiPolicySet`).

The main crate (`cedarx/src/*.rs`) is not translated, so what it does between the kernel calls
is stated, not proved (`docs/DESIGN.md` §3.5): as the hypotheses whose names start with
`MainCrate` (`MainCrateRequest`: `LoadedRequest::repack`, `src/request.rs`; `MainCrateStore`:
`Store::new`, `src/store.rs`, up to the call of `build_index`), and as the choices of the
arguments of the kernel calls in the statement, which the docstring of `end_to_end` lists.

The proof composes the kernel results: the decoder (`Artifact.decode_policy_set_correct`),
the packers of the request (`Pack.request_spec`) and of the store
(`IndexBuild.storeR_of_build`), the program machine running the code to the statuses or the
decision (`LinksEnd.mainFull_prun`, `LinksEnd.mainDecision_prun`, from the Lean theorems), the
Rust program loop running the program of either load path as the program machine does
(`LinksEnd.progRun`: `ProgRun.exec_prog_correct`, `Fuse.loadProg_correct`), and the response
(`Authz.is_authorized_correct`, `Authz.is_authorized_ordered`, `Authz.decide_correct`). For the
`_t` theorems, the decoder also reads the links section (`LinksDecode.lean`),
`links::link_statuses` gives the statuses of the links (`LinksRun.lean`), and the template
blocks run as the theorems of the two paths say on a request whose environment is outside `failEnvs`
(`LinksEnd.lean`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm

namespace CedarxProofs.CorrectOnBytes

open CedarxProofs
open CedarxProofs.Artifact (effNat)

/-! ### The main-crate hypotheses -/

/-- `LoadedRequest::repack` (`src/request.rs`) on the request `req`, from a cleared buffer of
    segment 1 (`SEG_REQUEST`): `fill_bytes` and `fill_record` (`src/value.rs`) produced packer
    arguments related to `req` (`Pack.ReqArgs`), and `pack_uid` of the principal, the action
    and the resource, then `pack_record_in` of the context at depth 0 (`pack_pfields`), each
    returned `Ok`; `rq` is the final buffer and `vars` the four addresses (`vm::vars`). -/
structure MainCrateRequest (req : Request) (rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) :
    Prop where
  args : ∃ (pt pe at' ae rt re : alloc.vec.Vec Std.U8)
      (ctx : alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue))
      (b1 b2 b3 : alloc.vec.Vec Std.U8) (stk stk' : alloc.vec.Vec Std.U32),
    Pack.ReqArgs req pt pe at' ae rt re ctx ∧
    pack.pack_uid (alloc.vec.Vec.new Std.U8) 1#u32 pt pe = Result.ok (.Ok vars.principal, b1) ∧
    pack.pack_uid b1 1#u32 at' ae = Result.ok (.Ok vars.action, b2) ∧
    pack.pack_uid b2 1#u32 rt re = Result.ok (.Ok vars.resource, b3) ∧
    pack.pack_record_in b3 1#u32 ctx 0#u32 stk = Result.ok (.Ok vars.context, rq, stk')

/-- `Store::new` (`src/store.rs`) on the entities `es`, up to the call of `build_index`: from an
    empty buffer of segment 0 (`SEG_STORE`), `fill_record` and `pack_pfields` packed the
    attributes and then the tags of each entity with `pack_record_in` at depth 0, each call
    returning `Ok` (`Pack.PackStore`), on fields related to the entity data `ds`
    (`Pack.EntArgs`); `bf` is the final buffer; and the `KEntities` `fe` (the key bytes of the
    entities and of their parents in one buffer, the parent ranges, the two addresses of each
    entity) holds the entities `es` (`IndexBuild.KRel`). -/
structure MainCrateStore (es : Entities) (bf : alloc.vec.Vec Std.U8)
    (fe : build_index.KEntities) : Prop where
  pack : ∃ (st stf : alloc.vec.Vec Std.U32)
      (items : List (alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue) ×
        alloc.vec.Vec (alloc.vec.Vec Std.U8 × pack.PValue)))
      (addrs : List (Std.U32 × Std.U32))
      (ds : List EntityData) (us : List EntityUID),
    Pack.PackStore 0#u32 (alloc.vec.Vec.new Std.U8) st items bf stf addrs ∧
    List.Forall₂ Pack.EntArgs items ds ∧ IndexBuild.KRel fe es ds addrs us

/-! ### The request -/

/-- What the packed request holds (`Pack.request_spec`). -/
theorem request_facts (hplat : System.Platform.numBits = 64) {req : Request}
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (h : MainCrateRequest req rq vars) :
    Pack.ReqR rq req vars := by
  obtain ⟨pt, pe, at', ae, rt, re, ctx, b1, b2, b3, stk, stk', hargs, h1, h2, h3, h4⟩ := h.args
  obtain ⟨hR, -⟩ := Pack.request_spec hplat hargs h1 h2 h3 h4
  exact hR

/-! ### The end-to-end theorem -/

/-- The effect bytes of the decoded compiled policy set: `0` exactly for a permit. -/
theorem effects_of {ps : Policies} {kps : cepa.KPolicySet}
    (h : kps.effects.val.map (fun x => x.val) = ps.map (fun p => effNat p.effect)) :
    kps.effects.length = ps.length ∧
    ∀ (i : Nat) (hi : i < ps.length), (kps.effects.val[i]! = 0#u8 ↔ ps[i].effect = .permit) := by
  have hl : kps.effects.val.length = ps.length := by simpa using congrArg List.length h
  refine ⟨hl, fun i hi => ?_⟩
  have hi' : i < kps.effects.val.length := by omega
  have hv : (kps.effects.val[i]).val = effNat ps[i].effect := by
    have := congrArg (fun l => l[i]?) h
    simpa [List.getElem?_map, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hi'] using this
  rw [getElem!_pos kps.effects.val i hi']
  constructor
  · intro h0
    rw [h0] at hv
    cases hpe : ps[i].effect <;> simp_all [effNat]
  · intro hpm
    apply UScalar.eq_of_val_eq
    rw [hv, hpm]; rfl

/-- **End to end, full program.** The compiled policy set `bytes` that
    `Cedarc.compilePolicySetEncoded ps schema .full md` writes is decoded by `decode_policy_set` (in
    `PolicySet::from_bytes` and `PolicySet::from_bytes_with`) into `kps`, and `fp` is the
    program the policy set runs (`LoadProg`): `kps.prog` (`from_bytes`), or the program
    `fuse_program kps.prog` returns, with the superinstructions (`from_bytes_with`). The
    request `req` and the entities `es` are an instance
    of an environment `env` of the schema, canonical, and `es` is transitively closed. The main
    crate packed the request (`MainCrateRequest`: buffer `rq`, addresses `vars`) and the store
    (`MainCrateStore`, then `build_index` returned `ix`; buffer `bf`). Then the kind byte of
    `kps` is `KIND_FULL` (0), which `PolicySet::<kind::FullProgram>::from_bytes` checks, and
    `authz.is_authorized` on the program `fp`, the effect bytes of `kps`, the store and the
    request (`Session::is_authorized`) satisfies `AuthzPost ps req es`: it returns, every VM
    failure is `OutOfMemory`, and on `Ok allow` the decision, the determining policies and the
    erroring policies are those of `isAuthorized req es ps`; the three vectors it returns are,
    mapped to policy ids, Cedar's lists before `Set.make`, in order.

    Main-crate facts that are not hypotheses but choices of the arguments in this statement:
    the entity instance is `Index.EI` on `ix`. `PolicySet` passes `impl Entities for Store`
    (`src/store.rs`), which forwards to `SortedIndex`, or, when the program reads the
    principal's or the resource's entity and the store has `HINTED_MIN` (48) entries or more,
    `store::Hinted`, whose `entity` returns what `SortedIndex::entity_hint` returns, equal for
    every hint to `Index.EI`'s `entity` (`Index.entity_hint_eq`), and whose other methods
    forward to `SortedIndex`; the store segment is `bf` (`store.arena.data`); the program is
    `fp` and the effect bytes `kps.effects` (both moved out of the decoded set in
    `PolicySet::load`); the links are `kps.links`, which have no template and no link here
    (`PolicySet::load` moves them into the set unchanged, as `fuse_program` has no program of
    theirs to rewrite); the scratch vectors, `tres` among them, are arbitrary. -/
theorem end_to_end (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = cepa.KIND_FULL ∧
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
  -- the decoded compiled policy set
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, heffs, hkind, ⟨cpF, hpath, hfull⟩, hlt, hll⟩ := H kps rfl
  obtain ⟨helen, heff0⟩ := effects_of heffs
  have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
  have heff : ∀ (k : Nat) (h : k < ps.length),
      (kps.effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit) :=
    fun k h => by rw [hpermit]; exact heff0 k h
  have hmax : ps.length < 2^32 := (Artifact.compilePolicySetEncoded_ok hc).choose_spec.choose_spec.2.1
  -- the request and the store
  have hR := request_facts hplat hreq
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  have hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es :=
    IndexBuild.storeR_of_build hplat hpk hargs hix hrel htr
  -- the program machine runs the code, and the Rust loop runs it as the program machine does
  obtain ⟨hrun, hn⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
  have hFull : Authz.FullProgOK Index.EI fp bf rq vars ix (alloc.vec.Vec.len kps.effects)
      (ps.map fun q => IR.stat q.toExpr req es).toArray :=
    LinksEnd.progRun hplat schema.ets hfull hload hR hsto hrun _
      (by rw [alloc.vec.Vec.len_val, hn]; exact helen)
  refine ⟨?_, fun lx wk stack refs fields res tres permits forbids erroring => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold cepa.KIND_FULL; rfl
  have h1 := Authz.is_authorized_correct Index.EI ps kps.links lx hlt hll kps.effects hFull helen hmax
    heff wk stack refs fields res tres permits forbids erroring
  have h2 := Authz.is_authorized_ordered Index.EI ps kps.links lx hlt hll kps.effects hFull helen hmax
    heff wk stack refs fields res tres permits forbids erroring
  obtain ⟨x, hx, hx1⟩ := of_spec h1
  rw [hx, WP.spec_ok] at h2
  rw [hx, WP.spec_ok]
  exact ⟨hx1, h2⟩

/-- **End to end, decision program.** As `end_to_end`, for the compiled policy set
    `Cedarc.compilePolicySetEncoded ps schema .decision md` writes: the kind byte of `kps` is
    `KIND_DECISION` (1), which `PolicySet::<kind::DecisionProgram>::from_bytes` checks, and
    `authz.decide` on the program `fp` of either load path (`LoadProg`; `Session::decide`),
    with any index of the links `lx` (it reads none without templates), returns, every VM
    failure is
    `OutOfMemory`, and on `Ok allow`, `allow` is Cedar's decision. The entity instance is
    `Index.EI` on `ix`, for `impl Entities for Store` and for `store::Hinted` alike, as in
    `end_to_end`. -/
theorem end_to_end_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = cepa.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp kps.links lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄) := by
  -- the decoded compiled policy set
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, -, hkind, ⟨cpD, hpath, hdecp⟩, hlt, -⟩ := H kps rfl
  -- the request and the store
  have hR := request_facts hplat hreq
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  have hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es :=
    IndexBuild.storeR_of_build hplat hpk hargs hix hrel htr
  -- the program machine runs the code, and the Rust loop runs it as the program machine does
  obtain ⟨hrun, hn⟩ := LinksEnd.mainDecision_prun hpath hmem hwf hin
  have hDec : Authz.FullProgOK Index.EI fp bf rq vars ix 1#usize
      #[if (isAuthorized req es ps).decision = .allow then 1 else 0] :=
    LinksEnd.progRun hplat schema.ets hdecp hload hR hsto hrun 1#usize (by rw [hn]; rfl)
  refine ⟨?_, fun lx wk stack refs fields res tres =>
    Authz.decide_correct Index.EI ps kps.links lx hlt hDec wk stack refs fields res tres⟩
  apply UScalar.eq_of_val_eq; rw [hkind]; unfold cepa.KIND_DECISION; rfl

/-! ### Sets with templates -/

open CedarxProofs.LinksEnd (LoadLinks LoadIndex)

/-- The header of a set `compileSetT` compiled: the static policies, then the links. -/
theorem header_t {inp : TInput} {schema : Schema} {kind : Kind} {cps : PCompiledPolicySet}
    (hcps : Cedarc.compileSetT inp schema kind = .ok cps) :
    ∃ lps, inp.linked = .ok lps ∧
      cps.policies = (inp.statics ++ lps).map fun p => (p.id, p.effect) := by
  obtain ⟨c, lps, hc, hlps, -, -, hpol⟩ := Proof.compileSetT_main hcps
  obtain ⟨-, hcpol, -⟩ := Proof.compilePolicySet_inv hc
  exact ⟨lps, hlps, by rw [hpol, hcpol, List.map_append]⟩

/-- Without templates, the set has no link. -/
theorem noTemplates_t {inp : TInput} {schema : Schema} {kind : Kind} {cps : PCompiledPolicySet}
    (hcps : Cedarc.compileSetT inp schema kind = .ok cps) (ht : cps.templates = [])
    {lps : Policies} (hlps : inp.linked = .ok lps) : lps = [] := by
  obtain ⟨c, hc, -, -, -, hcases⟩ := Proof.compileSetT_inv hcps
  rcases hcases with ⟨hti, -⟩ | ⟨hne, tps, rows, fb, hF1, -, -, hcpsEq⟩
  · exact (Proof.linked_noTemplates hti hlps).2
  · exfalso
    have : tps = [] := by rw [hcpsEq] at ht; exact ht
    subst this
    exact hne (List.eq_nil_of_length_eq_zero (by simpa using hF1.length_eq))

theorem loadLinks_nil {l l' : links.KLinks} (h : LoadLinks l l') (ht : l.templates.val = [])
    (hl : l.links.val = []) : l'.templates.val = [] ∧ l'.links.val = [] := by
  obtain ⟨-, hll, hF, -⟩ := h
  rw [ht] at hF
  exact ⟨List.forall₂_nil_left_iff.1 hF, by rw [hll, hl]⟩

/-- The effects of the header of a set with templates. -/
theorem effects_t {ps : Policies} {kps : cepa.KPolicySet} {hdr : List (PolicyID × Effect)}
    (h : kps.effects.val.map (fun x => x.val) = hdr.map (fun x => effNat x.2))
    (hh : hdr = ps.map fun p => (p.id, p.effect)) :
    kps.effects.val.map (fun x => x.val) = ps.map (fun p => effNat p.effect) := by
  rw [h, hh, List.map_map]; rfl

/-- **End to end, full program, with templates.** As `end_to_end`, for the compiled policy set
    `bytes` that `Cedarc.compilePolicySetEncodedT inp schema .full md ld` writes for the input `inp`
    (static policies, templates, links): the linked policies `lps` of `inp` are defined
    (`inp.linked = .ok lps`), and `authz.is_authorized` on the program `fp`, the links `flk` and the
    index `lx` of either load path (`LoadProg`, `LoadLinks`, `LoadIndex`) satisfies
    `AuthzPost (inp.statics ++ lps)`, with the three vectors in the order of `inp.statics ++ lps`:
    Cedar's `isAuthorized` on the static policies followed by the linked policies, indices into that
    list (the policy table of the compiled policy set). The entity instance is `Index.EI` on `ix`,
    as in `end_to_end`. -/
theorem end_to_end_t (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp schema .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LoadIndex flk lx)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = cepa.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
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
  -- the decoded compiled policy set
  have H := LinksDecode.decode_policy_set_correct_t hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨cps, hcps, hpl, -, -, -, -, -, -, heffs, hkind, ⟨cp, hpath, hok⟩, hcase⟩ := H kps rfl
  obtain ⟨lps, hlps, hhdr⟩ := header_t hcps
  have heffs' := effects_t heffs hhdr
  obtain ⟨helen, heff0⟩ := effects_of heffs'
  have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
  have heff : ∀ (k : Nat) (h : k < (inp.statics ++ lps).length),
      (kps.effects.val[k]! = authz.PERMIT ↔ (inp.statics ++ lps)[k].effect = .permit) :=
    fun k h => by rw [hpermit]; exact heff0 k h
  have hmax : (inp.statics ++ lps).length < 2^32 := by
    rw [hhdr] at hpl; simpa using hpl
  refine ⟨?_, lps, hlps, fun wk stack refs fields res tres permits forbids erroring => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold cepa.KIND_FULL; rfl
  -- the request and the store
  have hR := request_facts hplat hreq
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  have hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es :=
    IndexBuild.storeR_of_build hplat hpk hargs hix hrel htr
  -- the main program
  obtain ⟨hrunS, hnS⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
  have hexec : ∀ n : Std.Usize, n.val = inp.statics.length →
      Authz.FullProgOK Index.EI fp bf rq vars ix n
        (inp.statics.map fun q => IR.stat q.toExpr req es).toArray :=
    fun n hn => LinksEnd.progRun hplat schema.ets hok hload hR hsto hrunS n (by rw [hn, hnS])
  have hrun : authz.is_authorized Index.EI fp flk lx kps.effects bf rq vars ix wk stack refs fields
      res tres permits forbids erroring ⦃ Authz.RunPost (inp.statics ++ lps) req es ⦄ := by
    rcases hcase with ⟨hct, hkt, hkl⟩ | ⟨hne, hntl, hLOK⟩
    · -- no template
      have hl0 := noTemplates_t hcps hct hlps
      subst hl0
      obtain ⟨hft, hfl⟩ := loadLinks_nil hlinks hkt hkl
      rw [List.append_nil] at helen hmax heff ⊢
      have hlen : (alloc.vec.Vec.len kps.effects).val = inp.statics.length := by
        simp only [alloc.vec.Vec.len_val]; exact helen
      exact Authz.is_authorized_run Index.EI inp.statics flk lx hft hfl kps.effects
        (hexec _ hlen) helen hmax heff wk stack refs fields res tres permits forbids erroring
    · -- with templates
      obtain ⟨-, hl2, hl3⟩ := LinksEnd.links_length hcps hne hLOK hlinks hlps
      have hlt : flk.templates.val ≠ [] := by
        intro h0
        have : cps.templates.length = 0 := by rw [← hl3, h0]; rfl
        exact hne (List.eq_nil_of_length_eq_zero this)
      have hlinksT : ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
          (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
          (res tres : alloc.vec.Vec Std.U8), Authz.StatAt inp.statics req es res →
          links.link_statuses Index.EI flk lx bf rq vars ix wk stack refs fields res tres ⦃ out =>
            (out.1 = .Ok () ∧ Authz.StatAt (inp.statics ++ lps) req es out.2.2.2.2.2.1) ∨
            out.1 = .Err .OutOfMemory ⦄ := by
        intro wk stack refs fields res tres hres
        have hrl : res.val.length = inp.statics.length := by
          have := congrArg List.length hres; simpa [Authz.StatAt] using this
        have hlm : lps.length < 2^32 := by simp only [List.length_append] at hmax; omega
        apply WP.spec_mono (LinksEnd.linkStatuses_gen hplat hcps hne hntl hLOK hlinks hlx hlps hlm hmem
          hwf hR hsto (fun x => IR.stat (trueified x.1 x.2).toExpr req es)
          (fun x cp hbp hlive => LinksEnd.blockFull_prun hbp hlive hwf hin)
          (fun p => IR.stat p.toExpr req es) (fun x l p hlk => Proof.link_stat hlk x.1 req es)
          wk stack refs fields res tres (by simp only [List.length_append] at hmax; omega))
        intro out hout
        rcases hout with ⟨h1, h2⟩ | h
        · left
          refine ⟨h1, ?_⟩
          simp only [Authz.StatAt] at hres ⊢
          rw [h2, hres, List.map_append]
        · exact .inr h
      exact Links.is_authorized_run_t Index.EI inp.statics lps flk lx hlt hl2 kps.effects hexec
        hlinksT helen hmax heff wk stack refs fields res tres permits forbids erroring
  exact WP.spec_mono hrun fun out h =>
    ⟨Authz.authzPost_of_run hmax out h, Authz.orderedPost_of_run hmax out h⟩

/-- **End to end, decision program, with templates.** As `end_to_end_decision`, for the compiled
    policy set `Cedarc.compilePolicySetEncodedT inp schema .decision md ld` writes: the linked
    policies `lps` of `inp` are defined, and `authz.decide` on the program `fp` and the links `flk`
    of either load path (`LoadProg`, `LoadLinks`), with the index `lx` that `link_index` builds from
    `flk` (`hlx`, what `PolicySet::load` stores), returns, every VM failure is `OutOfMemory`, and on
    `Ok allow`, `allow` is Cedar's decision on the static policies followed by the linked policies.
    -/
theorem end_to_end_decision_t (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncodedT inp schema .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hload : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = cepa.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp flk lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  -- the decoded compiled policy set
  have H := LinksDecode.decode_policy_set_correct_t hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨cps, hcps, hpl, -, -, -, -, -, -, -, hkind, ⟨cp, hpath, hok⟩, hcase⟩ := H kps rfl
  obtain ⟨lps, hlps, hhdr⟩ := header_t hcps
  have hmax : (inp.statics ++ lps).length < 2^32 := by
    rw [hhdr] at hpl; simpa using hpl
  refine ⟨?_, lps, hlps, fun wk stack refs fields res tres => ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold cepa.KIND_DECISION; rfl
  -- the request and the store
  have hR := request_facts hplat hreq
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  have hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es :=
    IndexBuild.storeR_of_build hplat hpk hargs hix hrel htr
  -- the main program
  obtain ⟨hrunS, hnS⟩ := LinksEnd.mainDecision_prun hpath hmem hwf hin
  have hexec := LinksEnd.progRun hplat schema.ets hok hload hR hsto hrunS 1#usize
    (by rw [hnS]; rfl)
  rcases hcase with ⟨hct, hkt, hkl⟩ | ⟨hne, hntl, hLOK⟩
  · -- no template
    have hl0 := noTemplates_t hcps hct hlps
    subst hl0
    obtain ⟨hft, -⟩ := loadLinks_nil hlinks hkt hkl
    rw [List.append_nil]
    exact Authz.decide_correct Index.EI inp.statics flk lx hft hexec wk stack refs fields res tres
  -- with templates
  obtain ⟨-, hl2, hl3⟩ := LinksEnd.links_length hcps hne hLOK hlinks hlps
  have hlt : flk.templates.val ≠ [] := by
    intro h0
    have : cps.templates.length = 0 := by rw [← hl3, h0]; rfl
    exact hne (List.eq_nil_of_length_eq_zero this)
  have hlm : lps.length < 2^32 := by simp only [List.length_append] at hmax; omega
  obtain ⟨LH, ltp, LB, -, htp, hH, hB, hWk⟩ := LinksEnd.linkFacts_gen hplat hcps hne hntl hLOK
    hlinks hlps hlm hmem hwf hR hsto (fun x => if satisfied (trueified x.1 x.2) req es then 1 else 0)
    (fun x cp hbp hlive => LinksEnd.blockDecision_prun hbp hlive hwf hin)
    (fun p => if satisfied p req es then 1 else 0)
    (fun x l p hlk => by
      rw [Proof.satisfied_link hlk x.1 req es]
      cases linkTests x.2 l.slotEnv req es <;> simp)
  have hsat : ∀ k (hk : k < lps.length),
      satisfied lps[k] req es = true ↔ LH k = true ∧ LB (ltp k) = 1#u8 := by
    intro k hk
    have h := hWk k hk
    cases hs : satisfied lps[k] req es <;> cases hh : LH k <;>
      simp only [hs, hh, Bool.false_eq_true, ↓reduceIte, false_and, true_and, false_iff,
        true_iff] at h ⊢
    · intro hb; rw [hb] at h; exact absurd h (by decide)
    · exact absurd h (by decide)
    · exact toU8_inj (h.symm.trans rfl)
  have hpe : ∀ k (hk : k < flk.links.val.length),
      ∃ ht : (flk.links.val[k]).tpl.val < flk.templates.val.length,
        ((flk.templates.val[(flk.links.val[k]).tpl.val]).effect = authz.PERMIT ↔
          (lps[k]'(hl2 ▸ hk)).effect = .permit) := by
    intro k hk
    obtain ⟨l, row, kl, lp, x, ct, -, hrow, hkl, hlp, hxi, hct, hcomp, -, hlk, htpl, -, -⟩ :=
      LinksEnd.link_at hcps hne hLOK hlinks hlps (k := k) (by omega)
    have hkl' : flk.links.val[k] = kl := (List.getElem?_eq_some_iff.1 hkl).2
    have hrt : row.tpl < cps.templates.length := (List.getElem?_eq_some_iff.1 hct).1
    obtain ⟨x', ct', kt, ft, cpT, -, hct', -, hft, -, -, -, -, hTR, hfe, -, -⟩ :=
      LinksEnd.tpl_at hcps hne hLOK hlinks hrt
    rw [hct] at hct'; cases hct'
    have hidx : (flk.links.val[k]).tpl.val = row.tpl := by rw [hkl', htpl]
    refine ⟨by rw [hidx, hl3]; exact hrt, ?_⟩
    have hft' : flk.templates.val[(flk.links.val[k]).tpl.val] = ft := by
      simp only [hidx]; exact (List.getElem?_eq_some_iff.1 hft).2
    have hlp' : lps[k] = lp := (List.getElem?_eq_some_iff.1 hlp).2
    rw [hft', hlp', hfe, Proof.link_effect hlk, ← (Proof.compileTemplate_inv hcomp).1]
    have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
    rw [hpermit]
    constructor
    · intro h0
      have := hTR.1; rw [h0] at this
      cases he : ct.effect <;> simp_all [effNat]
    · intro hp
      apply UScalar.eq_of_val_eq
      rw [hTR.1, hp]; rfl
  have hforbids : ∃ f, flk.forbids = some f ∧ Authz.FullProgOK Index.EI f bf rq vars ix 1#usize
      #[if Proof.hasSat .forbid inp.statics req es then 1 else 0] := by
    obtain ⟨c, tps, rows, fb, hc, -, -, -, hfb, hcpsEq⟩ := LinksEnd.cps_templates hcps hne
    obtain ⟨msF, f', htyF, hf', rfl⟩ := hfb
    have hLF := hLOK.2.2
    have hkk : cps.kind = .decision := by
      rw [hcpsEq]; exact (Proof.compilePolicySet_inv hc).1
    simp only [hkk] at hLF
    obtain ⟨f, kf, hf, hkf, hpf⟩ := hLF
    have hff : f = f' := by
      have : cps.forbids = some f' := by rw [hcpsEq]
      rw [hf] at this; exact Option.some.inj this
    subst hff
    obtain ⟨cpF, ms', hfeq, hcF, hasF⟩ := LinksDecode.forbidsProg_pathOK htyF hf'
    have hokF := hpf cpF (by rw [hfeq]; rfl)
      (Decode.resolveHints_litKind (Decode.assembleProg_litKind hasF))
    have hLL := hlinks.2.2.2
    rw [hkf] at hLL
    cases hflk : flk.forbids with
    | none => rw [hflk] at hLL; exact absurd hLL (by simp)
    | some ff =>
      rw [hflk] at hLL
      obtain ⟨hrunF, hnF⟩ := LinksEnd.forbids_prun hcF hasF hmem hwf hin
      exact ⟨ff, rfl, LinksEnd.progRun hplat schema.ets hokF hLL hR hsto hrunF 1#usize
        (by rw [hnF]; rfl)⟩
  have hlxOK : LinksIndex.IndexOK flk lx :=
    ok_of_spec (LinksIndex.link_index_spec hplat flk fun k hk => (htp k hk).1 ▸ (htp k hk).2) hlx
  exact Links.decide_correct_t hplat Index.EI inp.statics lps flk lx hlxOK hlt hl2 hexec LH ltp LB
    htp hH hB hsat hpe hforbids
    wk stack refs fields res tres

end CedarxProofs.CorrectOnBytes
