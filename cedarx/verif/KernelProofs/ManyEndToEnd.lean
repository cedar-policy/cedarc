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

import KernelProofs.Many
import KernelProofs.CheckedEndToEnd
import CedarcSpec.Thm.Union

/-!
# End to end, several full programs

`authz.is_authorized_many` on the programs of several artifacts compiled for one schema returns
Cedar's `isAuthorized` on the concatenation of their policy lists, the response of
`MultiPolicySet` (`cedarx/src/multi.rs`, docs/MULTI_POLICY_SET.md §4).

* `PartFrom schema p ps`: the program `p` is loaded from an artifact that `cedarc` compiled
  for `schema` and the policies `ps`, by either load path, with or without templates: the
  hypotheses of `EndToEnd.end_to_end` and `EndToEnd.end_to_end_t` for one artifact.
* `partRun_of_from`: such a program, run alone, gives `Authz.RunPost ps`. Its proof is the
  first half of the proofs of `end_to_end` and `end_to_end_t`, copied.
* `end_to_end_many`: `is_authorized_many` gives `AuthzPost` and `OrderedPost` of `pss.flatten`.
* `end_to_end_many_union`: the same, stated with the parts' responses: on `Ok allow`, `allow`
  is "no part has a satisfied forbid and some part has a satisfied permit", and the determining
  and erroring policies are the unions of those of the parts (`Cedarc.Thm.isAuthorized_flatten`).
* `end_to_end_many_checked`: `end_to_end_many` with the kernel's schema checks in place of the
  instance hypothesis, as `CheckedEndToEnd.end_to_end_checked`.

One `schema` for every part is the hypothesis that the artifacts were compiled for the same
schema. No hypothesis says the policy ids are distinct: Cedar's `isAuthorized` on a list does not
read them. The response's indices are global: index `k` is policy `k` of `pss.flatten`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm Cedar.Data

namespace KernelProofs.ManyEndToEnd

open KernelProofs
open KernelProofs.EndToEnd (MainCrateRequest MainCrateStore MainCrateRequestP MainCrateStoreP
  request_exists store_exists request_facts effects_of header_t
  noTemplates_t loadLinks_nil effects_t)
open KernelProofs.LinksEnd (LoadLinks LoadIndex)
open KernelProofs.Many (Part PartRun ManyOut toAuthzOut ManyPost)

/-- The program `p` (with its links, the index of its links and its effect bytes) is loaded
    from an artifact `cedarc` compiled for `schema` and the policies `ps`.

    * `static`: the hypotheses of `EndToEnd.end_to_end`: `Cedarc.compileArtifact ps schema .full
      md` wrote `bytes`, `decode_policy_set` decoded them into `kps`, `fp` is the program of
      either load path (`LoadProg`); the links are `kps.links`, and the index is any.
    * `templates`: the hypotheses of `EndToEnd.end_to_end_t`: `Cedarc.compileArtifactT inp schema
      .full md ld` wrote `bytes`, the program, the links and the index are those of either load
      path (`LoadProg`, `LoadLinks`, `LoadIndex`), and the policies are the static policies of
      `inp` followed by its linked policies `lps`. -/
inductive PartFrom (schema : Schema) : Part → Policies → Prop
  | static {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
      (hc : Cedarc.compileArtifact ps schema .full md = .ok bytes)
      (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
      {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
      {fp : prog.Program} (hload : LoadProg kps.prog fp) (lx : links.KLinkIndex) :
      PartFrom schema (fp, kps.links, lx, kps.effects) ps
  | templates {inp : TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
      (hc : Cedarc.compileArtifactT inp schema .full md ld = .ok bytes)
      (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
      {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
      {fp : prog.Program} (hload : LoadProg kps.prog fp)
      {flk : links.KLinks} (hlinks : LoadLinks kps.links flk)
      {lx : links.KLinkIndex} (hlx : LoadIndex flk lx)
      {lps : Policies} (hlps : inp.linked = .ok lps) :
      PartFrom schema (fp, flk, lx, kps.effects) (inp.statics ++ lps)

/-- `partRun_of_from` for any `Entities` instance that is a store of `es`. -/
theorem partRun_of_on (hplat : System.Platform.numBits = 64) {schema : Schema} {p : Part}
    {ps : Policies} (hfrom : PartFrom schema p ps)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es) :
    PartRun EI bf rq vars ix req es p ps ∧ ps.length < 2^32 := by
  -- the request and the store
  have hpermit : authz.PERMIT = 0#u8 := by simp [authz.PERMIT]
  cases hfrom with
  | static hc v hv hdec hload lx =>
    rename_i md bytes kps fp
    -- as `end_to_end`
    have H := Artifact.decode_policy_set_correct hplat hc v hv
    rw [hdec, WP.spec_ok] at H
    obtain ⟨-, -, -, -, -, -, heffs, -, ⟨cpF, hpath, hfull⟩, hlt, hll⟩ := H kps rfl
    obtain ⟨helen, heff0⟩ := effects_of heffs
    have heff : ∀ (k : Nat) (h : k < ps.length),
        (kps.effects.val[k]! = authz.PERMIT ↔ ps[k].effect = .permit) :=
      fun k h => by rw [hpermit]; exact heff0 k h
    have hmax : ps.length < 2^32 := (Artifact.compileArtifact_ok hc).choose_spec.choose_spec.2.1
    obtain ⟨hrun, hn⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
    have hFull : Authz.FullProgOK EI fp bf rq vars ix (alloc.vec.Vec.len kps.effects)
        (ps.map fun q => IR.stat q.toExpr req es).toArray :=
      LinksEnd.progRunG hplat schema.ets hfull hload hR EI ix hlarge hsto hrun _
        (by rw [alloc.vec.Vec.len_val, hn]; exact helen)
    exact ⟨⟨helen, fun wk stack refs fields res tres permits forbids erroring =>
      Authz.is_authorized_run EI ps kps.links lx hlt hll kps.effects hFull helen hmax heff
        wk stack refs fields res tres permits forbids erroring⟩, hmax⟩
  | templates hc v hv hdec hload hlinks hlx hlps =>
    rename_i inp md ld bytes kps fp flk lx lps
    -- as `end_to_end_t`
    have H := LinksDecode.decode_policy_set_correct_t hplat hc v hv
    rw [hdec, WP.spec_ok] at H
    obtain ⟨cps, hcps, hpl, -, -, -, -, -, -, heffs, -, ⟨cp, hpath, hok⟩, hcase⟩ := H kps rfl
    obtain ⟨lps', hlps', hhdr⟩ := header_t hcps
    have : lps' = lps := by
      have := hlps'.symm.trans hlps
      simpa using this
    subst this
    have heffs' := effects_t heffs hhdr
    obtain ⟨helen, heff0⟩ := effects_of heffs'
    have heff : ∀ (k : Nat) (h : k < (inp.statics ++ lps').length),
        (kps.effects.val[k]! = authz.PERMIT ↔ (inp.statics ++ lps')[k].effect = .permit) :=
      fun k h => by rw [hpermit]; exact heff0 k h
    have hmax : (inp.statics ++ lps').length < 2^32 := by
      rw [hhdr] at hpl; simpa using hpl
    refine ⟨⟨helen, fun wk stack refs fields res tres permits forbids erroring => ?_⟩, hmax⟩
    obtain ⟨hrunS, hnS⟩ := LinksEnd.mainFull_prun hpath hmem hwf hin
    have hexec : ∀ n : Std.Usize, n.val = inp.statics.length →
        Authz.FullProgOK EI fp bf rq vars ix n
          (inp.statics.map fun q => IR.stat q.toExpr req es).toArray :=
      fun n hn => LinksEnd.progRunG hplat schema.ets hok hload hR EI ix hlarge hsto hrunS n (by rw [hn, hnS])
    rcases hcase with ⟨hct, hkt, hkl⟩ | ⟨hne, hntl, hLOK⟩
    · -- no template
      have hl0 := noTemplates_t hcps hct hlps'
      subst hl0
      obtain ⟨hft, hfl⟩ := loadLinks_nil hlinks hkt hkl
      rw [List.append_nil] at helen hmax heff ⊢
      have hlen : (alloc.vec.Vec.len kps.effects).val = inp.statics.length := by
        simp only [alloc.vec.Vec.len_val]; exact helen
      exact Authz.is_authorized_run EI inp.statics flk lx hft hfl kps.effects
        (hexec _ hlen) helen hmax heff wk stack refs fields res tres permits forbids erroring
    · -- with templates
      obtain ⟨-, hl2, hl3⟩ := LinksEnd.links_length hcps hne hLOK hlinks hlps'
      have hlt : flk.templates.val ≠ [] := by
        intro h0
        have : cps.templates.length = 0 := by rw [← hl3, h0]; rfl
        exact hne (List.eq_nil_of_length_eq_zero this)
      have hlinksT : ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
          (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
          (res tres : alloc.vec.Vec Std.U8), Authz.StatAt inp.statics req es res →
          links.link_statuses EI flk lx bf rq vars ix wk stack refs fields res tres ⦃ out =>
            (out.1 = .Ok () ∧ Authz.StatAt (inp.statics ++ lps') req es out.2.2.2.2.2.1) ∨
            out.1 = .Err .OutOfMemory ⦄ := by
        intro wk stack refs fields res tres hres
        have hrl : res.val.length = inp.statics.length := by
          have := congrArg List.length hres; simpa [Authz.StatAt] using this
        have hlm : lps'.length < 2^32 := by simp only [List.length_append] at hmax; omega
        apply WP.spec_mono (LinksEnd.linkStatuses_on hplat hcps hne hntl hLOK hlinks hlx hlps' hlm
          hmem hwf hR EI ix hlarge hsto (fun x => IR.stat (trueified x.1 x.2).toExpr req es)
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
      exact Links.is_authorized_run_t EI inp.statics lps' flk lx hlt hl2 kps.effects hexec
        hlinksT helen hmax heff wk stack refs fields res tres permits forbids erroring

/-- A program loaded from an artifact of `schema`, run alone on a request and a store of an
    environment of `schema`, gives `RunPost` of its policies. -/
theorem partRun_of_from (hplat : System.Platform.numBits = 64) {schema : Schema} {p : Part}
    {ps : Policies} (hfrom : PartFrom schema p ps)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    PartRun Index.EI bf rq vars ix req es p ps ∧ ps.length < 2^32 := by
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  exact partRun_of_on hplat hfrom hmem hwf hin (request_facts hplat hreq) Index.EI ix
    (WithActions.indexEI_large ix)
    (fun li wk => IndexBuild.storeR_of_build hplat hpk hargs hix hrel htr rq li wk)

/-- **End to end, several full programs.** The programs `parts` are loaded from artifacts
    `cedarc` compiled for one schema `schema` and the policy lists `pss` (`PartFrom`, for each
    part either load path, with or without templates), with fewer than `2^32` policies together;
    the `Parts` instance `PI` on `s` counts them (`hcount`) and returns part `i` for `i` below the
    count (`hpart`). The request, the entities, the packed request and the store are as in
    `EndToEnd.end_to_end`. Then `authz.is_authorized_many` satisfies `AuthzPost` and
    `OrderedPost` of `pss.flatten` on its output without the scratch vectors `pp`, `pf`, `pe`
    (`Many.toAuthzOut`): it returns, every VM failure is `OutOfMemory`, and on `Ok allow` the
    decision, the determining policies and the erroring policies are those of
    `isAuthorized req es pss.flatten`, and the three vectors, mapped to policy ids, are Cedar's
    lists before `Set.make`, in order. The indices are global: index `k` is policy `k` of
    `pss.flatten`.

    Main-crate facts that are not hypotheses but choices of the arguments in this statement, as
    in `end_to_end`: the entity instance is `Index.EI` on `ix` (`Store`, or `store::Hinted`); the
    store segment is `bf`. `MultiPolicySet` (`cedarx/src/multi.rs`) is the `Parts` instance: its
    `count` is the number of sets, and its `part i` returns the program, `klinks()`, `kindex()` and
    effect bytes of set `i`, which `PolicySet::load` built as `PartFrom` says. That the sets were
    compiled for one schema is checked at construction by comparing their schema ids, hashes
    that `cedarc` writes and nothing proves (as in `PolicySet`); the bound on the total
    number of policies is checked there too. -/
theorem end_to_end_many (hplat : System.Platform.numBits = 64) {schema : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom schema) parts pss)
    (htot : pss.flatten.length < 2^32)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many Index.EI PI s bf rq vars ix wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req es (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req es (toAuthzOut r) ⦄ := by
  intro wk stack refs fields res tres pp pf pe permits forbids erroring
  have hruns : List.Forall₂ (PartRun Index.EI bf rq vars ix req es) parts pss :=
    hfrom.imp fun p ps h =>
      (partRun_of_from hplat h hmem hwf hin htr hreq hstore hix).1
  apply WP.spec_mono (Many.is_authorized_many_run Index.EI PI s parts pss ⟨n, hcount, hn⟩ hpart
    hruns htot wk stack refs fields res tres pp pf pe permits forbids erroring)
  intro out h
  exact ⟨Many.authzPost_of_many htot out h, Many.orderedPost_of_many htot out h⟩


/-- `end_to_end_many` for any `Entities` instance that is a store of `es`. -/
theorem end_to_end_many_on (hplat : System.Platform.numBits = 64) {schema : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom schema) parts pss)
    (htot : pss.flatten.length < 2^32)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es) :
    ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many EI PI s bf rq vars ix wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req es (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req es (toAuthzOut r) ⦄ := by
  intro wk stack refs fields res tres pp pf pe permits forbids erroring
  have hruns : List.Forall₂ (PartRun EI bf rq vars ix req es) parts pss :=
    hfrom.imp fun p ps h =>
      (partRun_of_on hplat h hmem hwf hin hR EI ix hlarge hsto).1
  apply WP.spec_mono (Many.is_authorized_many_run EI PI s parts pss ⟨n, hcount, hn⟩ hpart
    hruns htot wk stack refs fields res tres pp pf pe permits forbids erroring)
  intro out h
  exact ⟨Many.authzPost_of_many htot out h, Many.orderedPost_of_many htot out h⟩

/-- The postcondition of `end_to_end_many_union`, on the output of `is_authorized_many`: every
    VM failure is `OutOfMemory`, and on `Ok allow`, `allow` is "no part has a satisfied forbid
    and some part has a satisfied permit", the ids of the determining vector (`permits` if
    `allow`, `forbids` otherwise) are the union of the parts' satisfied permits (or forbids), and
    the ids of `erroring` are the union of the parts' erroring policies. -/
def UnionPost (pss : List Policies) (req : Request) (es : Entities) : ManyOut → Prop
  | (r, _, _, _, _, _, _, _, _, _, permits, forbids, erroring) =>
    (∀ f, r = .Err f → f = .OutOfMemory) ∧
    (∀ allow, r = .Ok allow →
      (allow = true ↔ (∀ ps ∈ pss, (satisfiedPolicies .forbid ps req es).isEmpty) ∧
        (∃ ps ∈ pss, (satisfiedPolicies .permit ps req es).isEmpty = false)) ∧
      Set.make ((if allow then permits else forbids).val.map (fun k => pss.flatten[k.val]!.id)) =
        (if allow then Cedarc.Thm.unionAll (pss.map (satisfiedPolicies .permit · req es))
         else Cedarc.Thm.unionAll (pss.map (satisfiedPolicies .forbid · req es))) ∧
      Set.make (erroring.val.map (fun x => pss.flatten[x.1.val]!.id)) =
        Cedarc.Thm.unionAll (pss.map (errorPolicies · req es)))

theorem unionPost_of_authzPost {pss : List Policies} {req : Request} {es : Entities}
    (out : ManyOut) (h : Authz.AuthzPost pss.flatten req es (toAuthzOut out)) :
    UnionPost pss req es out := by
  obtain ⟨r, _, _, _, _, _, _, _, _, _, P, F, Er⟩ := out
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, fun allow hr => ?_⟩
  obtain ⟨hdec, hdet, herr, -⟩ := h2 allow hr
  have hU := Cedarc.Thm.isAuthorized_flatten req es pss
  have hD := Cedarc.Thm.isAuthorized_flatten_decision req es pss
  dsimp only at hU
  refine ⟨hdec.trans hD, ?_, ?_⟩
  · rw [← hdet]
    split at hU
    · rw [hU] at hdec ⊢
      have : allow = true := hdec.mpr rfl
      subst this; simp
    · rw [hU] at hdec ⊢
      have : allow = false := by
        cases allow
        · rfl
        · exact absurd (hdec.mp rfl) (by simp)
      subst this; simp
  · rw [← herr]
    split at hU <;> rw [hU]

/-- **End to end, several full programs, as the union of the parts.** As `end_to_end_many`,
    with the response stated through the parts' responses (`UnionPost`, from
    `Cedarc.Thm.isAuthorized_flatten`): on `Ok allow`, `allow` holds iff no part has a satisfied
    forbid and some part has a satisfied permit, and the determining and erroring policies are the
    unions of those of the parts. -/
theorem end_to_end_many_union (hplat : System.Platform.numBits = 64) {schema : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom schema) parts pss)
    (htot : pss.flatten.length < 2^32)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many Index.EI PI s bf rq vars ix wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ UnionPost pss req es ⦄ := by
  intro wk stack refs fields res tres pp pf pe permits forbids erroring
  exact WP.spec_mono (end_to_end_many hplat PI s parts pss hcount hn hpart hfrom htot hmem hwf hin
    htr hreq hstore hix wk stack refs fields res tres pp pf pe permits forbids erroring)
    fun out h => unionPost_of_authzPost out h.1

/-- **End to end, several full programs, checked.** As `end_to_end_many`, with, in place of
    `env ∈ sch.environments` and `InstanceOfWellFormedEnvironment req es env`, the hypotheses of
    `CheckedEndToEnd.end_to_end_checked`: the compiled schema `sbytes` that
    `compileSchemaArtifact sid sch` writes, decoded by `decode_schema` into `ks`, and
    `check_request` and `check_entities` returning `true` on the packed request and the indexed
    store. The artifacts and the compiled schema are of one schema `sch`; `CheckedMultiPolicySet`
    checks it by comparing the schema ids of the sets with that of the compiled schema. -/
theorem end_to_end_many_checked (hplat : System.Platform.numBits = 64) {sch : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom sch) parts pss)
    (htot : pss.flatten.length < 2^32)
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
    ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many (WithActions.WAI Index.EI) PI s bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req (Cedarc.Schema.insertActions cs es) (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req (Cedarc.Schema.insertActions cs es) (toAuthzOut r) ⦄ := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := CheckedEndToEnd.checked_facts hplat hsc sv hsv hsdec
    hcs hin hanc htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen
  exact end_to_end_many_on hplat PI s parts pss hcount hn hpart hfrom htot hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩
    (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- `end_to_end_many_checked` from the packed request and the packed store. The Cedar request
    `req` and the entities `es` are not hypotheses: they exist (`request_exists`,
    `store_exists`), with a canonical context, canonical attribute and tag records and
    well-formed ancestor sets, and the conclusion of `end_to_end_many_checked` holds for them.
    `htr` says that the entities of every store related to `fe` are transitively closed. -/
theorem end_to_end_many_checked_packed (hplat : System.Platform.numBits = 64) {sch : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom sch) parts pss)
    (htot : pss.flatten.length < 2^32)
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
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many (WithActions.WAI Index.EI) PI s bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req (Cedarc.Schema.insertActions cs es) (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req (Cedarc.Schema.insertActions cs es) (toAuthzOut r) ⦄) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_many_checked hplat PI s parts pss hcount hn hpart hfrom htot hsc sv hsv hsdec hcs
      ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

/-- `end_to_end_many_checked` from the protobuf bytes `br` of the request and the packed store. The
    Cedar request `req` is the one `Cedarx.Proto.request` decodes from `br`
    (`ProtoRequest.load_request_exists`), and the entities `es` are not a hypothesis: they exist
    (`store_exists`), with a canonical context, canonical attribute and tag records and
    well-formed ancestor sets, and the conclusion of `end_to_end_many_checked` holds for them.
    `htr` says that the entities of every store related to `fe` are transitively closed. -/
theorem end_to_end_many_checked_preq (hplat : System.Platform.numBits = 64) {sch : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom sch) parts pss)
    (htot : pss.flatten.length < 2^32)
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
    ∃ (req : Request) (es : Entities),
    Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧ Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many (WithActions.WAI Index.EI) PI s bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req (Cedarc.Schema.insertActions cs es) (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req (Cedarc.Schema.insertActions cs es) (toAuthzOut r) ⦄) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_many_checked hplat PI s parts pss hcount hn hpart hfrom htot hsc sv hsv hsdec hcs
      ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen⟩

/-- **End to end, several full programs, checked, from the loaded store.** As
    `end_to_end_many_checked`, on the store `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The responses are Cedar's on `addActions cs es`. -/
theorem end_to_end_many_checked_loaded (hplat : System.Platform.numBits = 64) {sch : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom sch) parts pss)
    (htot : pss.flatten.length < 2^32)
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
    ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many (WithActions.WAI Index.EI) PI s bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req (Cedarc.Schema.addActions cs es) (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req (Cedarc.Schema.addActions cs es) (toAuthzOut r) ⦄ := by
  obtain ⟨hR, hin', ⟨env, hmem, hwf⟩, hsto⟩ := CheckedEndToEnd.checked_facts_loaded hplat hsc sv hsv
    hsdec hcs hin hanc htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen
  exact end_to_end_many_on hplat PI s parts pss hcount hn hpart hfrom htot hmem hwf hin' hR
    (WithActions.WAI Index.EI) ⟨ix, ks, nbase, empty⟩
    (WithActions.waI_large _ _ (WithActions.indexEI_large ix)) hsto

/-- `end_to_end_many_checked_loaded` from the packed request and the packed store, as
    `end_to_end_many_checked_packed`. -/
theorem end_to_end_many_checked_packed_loaded (hplat : System.Platform.numBits = 64) {sch : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom sch) parts pss)
    (htot : pss.flatten.length < 2^32)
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
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many (WithActions.WAI Index.EI) PI s bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req (Cedarc.Schema.addActions cs es) (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req (Cedarc.Schema.addActions cs es) (toAuthzOut r) ⦄) := by
  obtain ⟨req, hctx, hreq⟩ := request_exists hreqP
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hctx, hesC, hwf, hreq, hstore,
    end_to_end_many_checked_loaded hplat PI s parts pss hcount hn hpart hfrom htot hsc sv hsv hsdec hcs
      ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

/-- `end_to_end_many_checked_loaded` from the protobuf bytes `br` of the request and the packed
    store, as `end_to_end_many_checked_preq`. -/
theorem end_to_end_many_checked_preq_loaded (hplat : System.Platform.numBits = 64) {sch : Schema}
    {S : Type} (PI : authz.Parts S) (s : S) (parts : List Part) (pss : List Policies)
    {n : Std.Usize} (hcount : PI.count s = Result.ok n) (hn : n.val = parts.length)
    (hpart : ∀ (i : Std.Usize) (h : i.val < parts.length),
      PI.part s i = Result.ok (some parts[i.val]))
    (hfrom : List.Forall₂ (PartFrom sch) parts pss)
    (htot : pss.flatten.length < 2^32)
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
    ∃ (req : Request) (es : Entities),
    Cedarx.Proto.request (KernelProofs.sBytes br) = .ok req ∧ Canonical (.record req.context) ∧
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
    MainCrateRequest req rq vars ∧ MainCrateStore es bf fe ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (pp pf : alloc.vec.Vec Std.U32)
      (pe : alloc.vec.Vec (Std.U32 × prog.CedarError)) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized_many (WithActions.WAI Index.EI) PI s bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres pp pf pe
        permits forbids erroring ⦃ r =>
          Authz.AuthzPost pss.flatten req (Cedarc.Schema.addActions cs es) (toAuthzOut r) ∧
          Authz.OrderedPost pss.flatten req (Cedarc.Schema.addActions cs es) (toAuthzOut r) ⦄) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  obtain ⟨es, hesC, hwf, hanc, hstore⟩ := store_exists hix0 hstoreP
  exact ⟨req, es, hrqd, hctx, hesC, hwf, hreq, hstore,
    end_to_end_many_checked_loaded hplat PI s parts pss hcount hn hpart hfrom htot hsc sv hsv hsdec hcs
      ⟨hctx, hesC, hwf⟩ hanc (htr es hstore) hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

end KernelProofs.ManyEndToEnd
