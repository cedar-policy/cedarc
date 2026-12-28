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

import CedarxProofs.LinksDecode
import CedarxProofs.IndexBuild
import CedarxProofs.Fuse
import CedarcSpec.Thm.Authorization.TemplateCorrect

/-!
# The programs of a set with templates, run by the Rust loop

What the program machine computes on the programs `compileSetT` writes (the Lean theorems of
the two compilation paths), and what the Rust loop `exec_prog` computes on their decoded programs, on either
load path (`progRun`):

* the main program (`mainFull_prun`, `mainDecision_prun`), as in `CorrectOnBytes.end_to_end`;
* the block of a template, on a request of an environment of `envsLive` (`blockFull_prun`,
  `blockDecision_prun`);
* the forbids program (`forbids_prun`).

`LoadLinks` is what `PolicySet::load` (`cedarx/src/authz.rs`) does to the links of the decoded
set: nothing (`from_bytes`), or `fuse_program` on each template block and on the forbids program
(`from_bytes_with`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm

namespace CedarxProofs.LinksEnd

open CedarxProofs CedarxProofs.Artifact CedarxProofs.LinksDecode CedarxProofs.Links

/-! ### The load paths of the links -/

/-- The links `l'` the policy set runs are the decoded links `l`, with each program of either
    load path (`LoadProg`): the same links and digest, the same effect and slot tests of each
    template, its block or the block with superinstructions, and the same for the forbids
    program. The main crate (`PolicySet::load`) is not translated; this is the hypothesis that
    stands for it, as `LoadProg` does for the main program. -/
def LoadLinks (l l' : links.KLinks) : Prop :=
  l'.digest = l.digest ∧ l'.links = l.links ∧
  List.Forall₂ (fun t t' => t'.effect = t.effect ∧ t'.ptest = t.ptest ∧ t'.rtest = t.rtest ∧
    LoadProg t.prog t'.prog) l.templates.val l'.templates.val ∧
  (match l.forbids, l'.forbids with
   | none, none => True
   | some f, some f' => LoadProg f f'
   | _, _ => False)

/-- The index of the links `l` that `is_authorized` reads: an index without buckets, with which
    `link_statuses` tests every link (`PolicySet::from_bytes`, and every set without templates), or
    the index `link_index` builds from `l` (`PolicySet::from_bytes_with`). As `LoadLinks`,
    this is the hypothesis that stands for the main crate. -/
def LoadIndex (l : links.KLinks) (lx : links.KLinkIndex) : Prop :=
  lx.bb.val = [] ∨ links.link_index l = Result.ok lx

/-! ### The Rust loop on a decoded program -/

/-- The Rust loop on the program `fp` of either load path of a decoded program `rp` of the
    assembled `cp` computes what the program machine computes on `cp`, or runs out of memory,
    for any entity instance `EI` on `ents` (`large` returns, `hsto` answers for the one request
    buffer `rq`). `progRun` is the instance `Index.EI`; the entity overlay uses `OvI Index.EI`. -/
theorem progRunG (hplat : System.Platform.numBits = 64) (ets : EntitySchema) {cp : CompiledProg}
    {rp fp : prog.Program} (hok : ProgOK (resolveHints ets cp) rp) (hload : LoadProg rp fp)
    {req : Request} {es : Entities} {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8}
    {E : Type} (EI : exec.Entities E) (ents : E)
    (hlarge : EI.large ents ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ents es)
    {r : Array UInt8} (hrun : ProgSem.prun cp.instrs.size cp req es = .done r)
    (n : Std.Usize) (hn : n.val = cp.nres) :
    Authz.FullProgOK EI fp bf rq vars ents n r := by
  intro wk stack refs fields res
  obtain ⟨hwfF, hlitsF, hsimF⟩ := loadProg_correct hok.1 hok.2.1 hload
  have henvP : ∀ wk0 : alloc.vec.Vec Std.U8, wk0.val = [] →
      EnvR (Mem.ofVecs bf rq rp.lits wk0)
        (InstrSem.Env.of ⟨(resolveHints ets cp).instrs, (resolveHints ets cp).lits⟩ req es)
        (DecodeInstr.litAddrs (seedLits (resolveHints ets cp).lits).2) EI vars ents :=
    fun wk0 _ => Decode.envR_of (hok.2.2 bf rq wk0)
      ⟨hR.principal _ _ _, hR.action _ _ _, hR.resource _ _ _, hR.context _ _ _, hR.ctxCanon⟩
  refine ProgRun.exec_prog_correct
    (c := ⟨(resolveHints ets cp).instrs, (resolveHints ets cp).lits⟩)
    hplat hwfF hsimF (fun wk0 h => hlitsF ▸ henvP wk0 h) (fun wk0 => hsto _ wk0)
    hlarge wk stack refs fields res _ _ ?_
  rw [hn]
  have hs : (resolveHints ets cp).instrs.size = cp.instrs.size := by simp [resolveHints]
  dsimp only
  rw [hs]
  exact (Proof.prun_resolveHints ets cp _ req es).trans hrun

/-- The Rust loop on the program `fp` of either load path of a decoded program `rp` of the
    assembled `cp` computes what the program machine computes on `cp`, or runs out of memory. -/
theorem progRun (hplat : System.Platform.numBits = 64) (ets : EntitySchema) {cp : CompiledProg}
    {rp fp : prog.Program} (hok : ProgOK (resolveHints ets cp) rp) (hload : LoadProg rp fp)
    {req : Request} {es : Entities} {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8} {ix : index.SortedIndex}
    (hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es)
    {r : Array UInt8} (hrun : ProgSem.prun cp.instrs.size cp req es = .done r)
    (n : Std.Usize) (hn : n.val = cp.nres) :
    Authz.FullProgOK Index.EI fp bf rq vars ix n r :=
  progRunG hplat ets hok hload hR Index.EI ix
    (by simp [index.SortedIndex.Insts.Cedarx_kernelExecEntities.large])
    (fun li wk => hsto rq li wk) hrun n hn

/-! ### What the programs compute -/

theorem assemble_nres {nres : Nat} {c : IR.Code} {cp : CompiledProg}
    (h : assembleProg nres c = .ok cp) : cp.nres = nres :=
  OptPasses.assembleProg_nres h

/-- The main program of a full set. -/
theorem mainFull_prun {schema : Schema} {ps : Policies} {cp : CompiledProg}
    (hpath : PathOK schema ps .full cp) {req : Request} {es : Entities} {env : TypeEnv}
    (hmem : env ∈ schema.environments) (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) :
    ProgSem.prun cp.instrs.size cp req es = .done (ps.map fun q => IR.stat q.toExpr req es).toArray ∧
    cp.nres = ps.length := by
  obtain ⟨ms₀, hty, hasF⟩ := hpath
  obtain ⟨qs, ms, hN, hF, hpm⟩ := stepsFull_facts hty
  unfold Steps.fullCode at hasF
  rw [hpm] at hasF
  have hmlen : qs.length = ms.length := hF.length_eq
  have hok := fun (cp : CompiledProg) =>
    Proof.items_ok (E := ProgSem.Env.ofProg cp req es) hF hmem hwf
  have hact : req.action ∈ IR.envActions schema.environments := by
    simp only [IR.envActions, List.mem_eraseDups, List.mem_map]
    exact ⟨_, hmem, hwf.2.1.2.1.symm⟩
  have hexec := FullPath.codeOf_exec .dispatch (ps := qs.zip ms) hmem hwf
    (fun it h => (hok cp it h).2.1) (Proof.items_safe hF hmem hwf) (Proof.items_false hF hmem hwf)
  rw [List.length_zip, ← hmlen, Nat.min_self, ← Proof.simLength hN] at hexec
  have hrun := OptPasses.assembleProg_correct hasF req es (fun cp =>
    ⟨Proof.leaves_arrange _ .dispatch _ _ _ hmem hwf hact
      (fun it h => Proof.leaves_fullBlock hin (hok cp it (List.mem_filter.1 h).1).1)
      (fun us hu it h => Proof.leaves_classBlock hin (hok cp it (List.mem_filter.1 h).1).1
        ((hok cp it (List.mem_filter.1 h).1).2.2 us hu)),
      trivial⟩) hexec
  refine ⟨?_, assemble_nres hasF⟩
  rw [hrun]
  congr 2
  rw [show (fun pm : Policy × Merged.MTypedExpr => IR.stat pm.1.toExpr req es) =
    (fun q => IR.stat q.toExpr req es) ∘ Prod.fst from rfl, ← List.map_map,
    List.map_fst_zip (by omega), Proof.stats_sim hN hwf hmem]

/-- The main program of a decision set. -/
theorem mainDecision_prun {schema : Schema} {ps : Policies} {cp : CompiledProg}
    (hpath : PathOK schema ps .decision cp) {req : Request} {es : Entities} {env : TypeEnv}
    (hmem : env ∈ schema.environments) (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) :
    ProgSem.prun cp.instrs.size cp req es =
      .done #[if (isAuthorized req es ps).decision = .allow then 1 else 0] ∧ cp.nres = 1 := by
  obtain ⟨ms₀, hty, hasD⟩ := hpath
  have hD := OptPasses.decisionCode_ok (Proof.typePolicies_inv hty).2.2
  exact ⟨OptPasses.assembleProg_correct hasD req es
    (fun cp => hD.2.1 (E := ProgSem.Env.ofProg cp req es) hwf hin hmem)
    (hD.1 hwf hmem), assemble_nres hasD⟩

/-- The block of a template of a full set, on a request of a live environment. -/
theorem blockFull_prun {schema : Schema} {x : TemplateID × Template} {cp : CompiledProg}
    (hb : BlockCode schema .full x cp) {req : Request} {es : Entities} {env : TypeEnv}
    (hlive : env ∈ envsLive x.2 schema) (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) :
    ProgSem.prun cp.instrs.size cp req es =
      .done #[IR.stat (trueified x.1 x.2).toExpr req es] ∧ cp.nres = 1 := by
  obtain ⟨m₀, hm₀, hasm⟩ := hb
  -- The block compiles the normalized template (`normMerged`): a `Normed` policy `q` with its
  -- merged typing `m`, which evaluates as the trueified template.
  obtain ⟨hN, hm⟩ := Proof.normMerged_inv hm₀
  generalize Normalize.normMerged (trueified x.1 x.2) m₀ = qm at hasm hN hm
  obtain ⟨q, m⟩ := qm
  dsimp only at hN hm
  have hmem : env ∈ schema.environments := ((Proof.envsLive_mem_iff x.2 schema env).1 hlive).1
  have hok := Proof.mergedFacts hm hlive hwf
  have hcls : ∀ (us : List EntityUID), req.action ∈ us →
      Pass.Valid req es q.toExpr
        (Pass.classTyping (envsLive x.2 schema) us m) :=
    fun us hu => Proof.classValid (Proof.mergedIn_inv hm)
      (Proof.Merged.mergedIn_typechecks hm) hlive hwf hu
  have hact : req.action ∈ IR.envActions (envsLive x.2 schema) := by
    simp only [IR.envActions, List.mem_eraseDups, List.mem_map]
    exact ⟨env, hlive, hwf.2.1.2.1.symm⟩
  have hitem : ∀ it ∈ Pass.index 0 [(q, m)], it = (0, q, m) := by
    intro it hit
    simpa [Pass.index] using hit
  have hexec := FullPath.codeOf_exec .dispatch (ps := [(q, m)]) hlive hwf
    (fun it h => by rw [hitem it h]; exact ⟨hok.2.1, hok.2.2⟩)
    (fun it h => by
      rw [hitem it h]
      exact Proof.itemSafe_of_merged (Proof.mergedIn_inv hm) (Proof.Merged.mergedIn_typechecks hm) hlive hwf)
    (Proof.items_false_in hm hlive hwf)
  have hrun := OptPasses.assembleProg_correct hasm req es (fun _ =>
    ⟨Proof.leaves_arrange _ .dispatch _ _ _ hlive hwf hact
      (fun it h => Proof.leaves_fullBlock hin (by rw [hitem it (List.mem_filter.1 h).1]; exact hok.1))
      (fun us hu it h => Proof.leaves_classBlock hin
        (by rw [hitem it (List.mem_filter.1 h).1]; exact hok.1)
        (by rw [hitem it (List.mem_filter.1 h).1]; exact hcls us hu)),
      trivial⟩) hexec
  have hstat : IR.stat q.toExpr req es = IR.stat (trueified x.1 x.2).toExpr req es := by
    simp only [IR.stat, hN.eval]
  rw [← hstat]
  exact ⟨by simpa using hrun, assemble_nres hasm⟩

/-- The block of a template of a decision set, on a request of a live environment: `1` iff the
    trueified template is satisfied. -/
theorem blockDecision_prun {schema : Schema} {x : TemplateID × Template} {cp : CompiledProg}
    (hb : BlockCode schema .decision x cp) {req : Request} {es : Entities} {env : TypeEnv}
    (hlive : env ∈ envsLive x.2 schema) (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) :
    ProgSem.prun cp.instrs.size cp req es =
      .done #[if satisfied (trueified x.1 x.2) req es then 1 else 0] ∧ cp.nres = 1 := by
  obtain ⟨m₀, hm₀, hasm⟩ := hb
  -- The block compiles the normalized template (`normMerged`), which has the authorization of
  -- the trueified template with effect `permit`.
  obtain ⟨hN, hm⟩ := Proof.normMerged_inv hm₀
  generalize Normalize.normMerged { trueified x.1 x.2 with effect := .permit } m₀ = qm at hasm hN hm
  obtain ⟨q, m⟩ := qm
  dsimp only at hN hm
  have hF : List.Forall₂ (fun p m => mergedIn p (envsLive x.2 schema) = .ok m) [q] [m] :=
    .cons hm .nil
  have h := OptPasses.assembleProg_correct hasm req es
    (fun cp => DecisionPath.codeOf_leaves hF (E := ProgSem.Env.ofProg cp req es) hwf hin hlive)
    (DecisionPath.codeOf_exec hF hwf hlive)
  refine ⟨?_, assemble_nres hasm⟩
  rw [h, Proof.isAuthorized_normed (.cons hN .nil)]
  have hd := Proof.decision_permit req es { trueified x.1 x.2 with effect := .permit } rfl
  have hsat : satisfied { trueified x.1 x.2 with effect := .permit } req es =
      satisfied (trueified x.1 x.2) req es := rfl
  rw [hsat] at hd
  by_cases hx : satisfied (trueified x.1 x.2) req es = true
  · simp [hd.2 hx, hx]
  · have hn : ¬ (isAuthorized req es [{ trueified x.1 x.2 with effect := .permit }]).decision =
        .allow := fun h' => hx (hd.1 h')
    simp only [hn, ↓reduceIte, hx]
    simp

/-- The forbids program: `1` iff a forbid of `ps` is satisfied. -/
theorem forbids_prun {schema : Schema} {ps : Policies} {cp : CompiledProg} {ms' : List Merged.MTypedExpr}
    (hF : List.Forall₂ (fun q m => mergedIn q schema.environments = .ok m)
      ((ps.filter (·.effect == .forbid)).map fun p => { p with effect := .permit }) ms')
    (hasm : assembleProg 1 (DecisionPath.codeOf schema.environments
      (((ps.filter (·.effect == .forbid)).map fun p => { p with effect := .permit }).zip ms')) =
        .ok cp) {req : Request} {es : Entities} {env : TypeEnv}
    (hmem : env ∈ schema.environments) (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) :
    ProgSem.prun cp.instrs.size cp req es =
      .done #[if Proof.hasSat .forbid ps req es then 1 else 0] ∧ cp.nres = 1 := by
  have h := OptPasses.assembleProg_correct hasm req es
    (fun cp => DecisionPath.codeOf_leaves hF (E := ProgSem.Env.ofProg cp req es) hwf hin hmem)
    (DecisionPath.codeOf_exec hF hwf hmem)
  refine ⟨?_, assemble_nres hasm⟩
  rw [h]
  have hd : (isAuthorized req es ((ps.filter (·.effect == .forbid)).map fun p =>
      { p with effect := .permit })).decision = .allow ↔ Proof.hasSat .forbid ps req es = true := by
    rw [Proof.hasSat_iff, ← allowed_iff_explicitly_permitted_and_not_denied]
    simp only [IsExplicitlyPermitted, IsExplicitlyForbidden, HasSatisfiedEffect, List.mem_map,
      List.mem_filter]
    constructor
    · rintro ⟨⟨q, ⟨f, ⟨hf, hfe⟩, rfl⟩, -, hq⟩, -⟩
      exact ⟨f, hf, by simpa using hfe, hq⟩
    · rintro ⟨f, hf, hfe, hq⟩
      refine ⟨⟨{ f with effect := .permit }, ⟨f, ⟨hf, by simp [hfe]⟩, rfl⟩, rfl, hq⟩, ?_⟩
      rintro ⟨q, ⟨g, -, rfl⟩, hge, -⟩
      cases hge
  by_cases hx : Proof.hasSat .forbid ps req es = true
  · simp [hd.2 hx, hx]
  · have hn : ¬ (isAuthorized req es ((ps.filter (·.effect == .forbid)).map fun p =>
        { p with effect := .permit })).decision = .allow := fun h' => hx (hd.1 h')
    simp only [hn, ↓reduceIte]
    simp only [Bool.not_eq_true] at hx
    simp [hx]

/-! ### The links of a compiled set, index by index -/

section Facts
variable {schema : Schema} {inp : TInput} {kind : Kind} {cps : PCompiledPolicySet}
  {klk flk : links.KLinks}

theorem cps_templates (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ []) :
    ∃ c tps rows fb, compilePolicySet inp.statics schema kind .dispatch = .ok c ∧
      List.Forall₂ (fun x ct => compileTemplate x.1 x.2 schema kind .dispatch = .ok ct)
        inp.templates tps ∧
      List.Forall₂ (fun l row => linkRow inp.templates l = .ok row) inp.links rows ∧
      (∀ l ∈ inp.links, ∃ x, inp.templates.find? (·.1 == l.templateId) = some x ∧
        linkValid x.2 l.slotEnv schema = true) ∧
      (match kind with
       | .full => fb = none
       | .decision => ∃ ms f, typePolicies inp.statics schema = .ok ms ∧
           forbidsProg inp.statics ms schema = .ok f ∧ fb = some f) ∧
      cps = { c with
        policies := c.policies ++ rows.map fun l => (l.id, (tps[l.tpl]?.map (·.effect)).getD .permit),
        templates := tps, links := rows, forbids := fb } := by
  obtain ⟨c, hc, -, -, hlv, hcases⟩ := Proof.compileSetT_inv hcps
  rcases hcases with ⟨-, rfl⟩ | ⟨-, tps, rows, fb, hF1, hF2, hfb, hcpsEq⟩
  · exact absurd (Proof.compilePolicySet_templates hc) hne
  · exact ⟨c, tps, rows, fb, hc, hF1, hF2, hlv, hfb, hcpsEq⟩

/-- What the compiler, the decoder and the load give about the template `t`. -/
theorem tpl_at (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ [])
    (hLOK : LinksOK schema.ets cps klk) (hLL : LoadLinks klk flk)
    {t : Nat} (ht : t < cps.templates.length) :
    ∃ x ct kt ft cp, inp.templates[t]? = some x ∧ cps.templates[t]? = some ct ∧
      klk.templates.val[t]? = some kt ∧ flk.templates.val[t]? = some ft ∧
      compileTemplate x.1 x.2 schema kind .dispatch = .ok ct ∧
      BlockCode schema kind x cp ∧
      ProgOK (resolveHints schema.ets cp) kt.prog ∧ LoadProg kt.prog ft.prog ∧
      TplR schema.ets ct kt ∧ ft.effect = kt.effect ∧ ft.ptest = kt.ptest ∧ ft.rtest = kt.rtest := by
  obtain ⟨c, tps, rows, fb, hc, hF1, -, -, -, hcpsEq⟩ := cps_templates hcps hne
  have htc : cps.templates = tps := by rw [hcpsEq]
  have hct : cps.templates[t]? = some cps.templates[t] := List.getElem?_eq_getElem ht
  obtain ⟨x, hx, hcomp⟩ := Proof.forall₂_getElem?_right hF1 (by rw [← htc]; exact hct)
  obtain ⟨kt, hkt, hTR⟩ := Proof.forall₂_getElem? hLOK.1 hct
  obtain ⟨ft, hft, he, hp, hr, hld⟩ := Proof.forall₂_getElem? hLL.2.2.1 hkt
  obtain ⟨cp, hcp, hbp⟩ := compileTemplate_blockCode hcomp
  obtain ⟨cT, hcT⟩ := blockCode_assemble hbp
  refine ⟨x, _, kt, ft, cp, hx, hct, hkt, hft, hcomp, hbp, ?_, hld, hTR, he, hp, hr⟩
  exact hTR.2.2 cp (by rw [hcp]; rfl)
    (Decode.resolveHints_litKind (Decode.assembleProg_litKind hcT))

/-- What the compiler, the decoder and the load give about the link `k`. -/
theorem link_at (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ [])
    (hLOK : LinksOK schema.ets cps klk) (hLL : LoadLinks klk flk)
    {lps : Policies} (hlps : inp.linked = .ok lps) {k : Nat} (hk : k < lps.length) :
    ∃ l row kl lp x ct, inp.links[k]? = some l ∧ cps.links[k]? = some row ∧
      flk.links.val[k]? = some kl ∧ lps[k]? = some lp ∧
      inp.templates[row.tpl]? = some x ∧ cps.templates[row.tpl]? = some ct ∧
      compileTemplate x.1 x.2 schema kind .dispatch = .ok ct ∧
      linkValid x.2 l.slotEnv schema = true ∧ x.2.link? l.id l.slotEnv = .ok lp ∧
      kl.tpl.val = row.tpl ∧ KLinkR kl ct row ∧
      (∀ es req, linkHoldsE es req ct row = linkTests x.2 l.slotEnv req es) := by
  obtain ⟨c, tps, rows, fb, hc, hF1, hF2, hlv, -, hcpsEq⟩ := cps_templates hcps hne
  have htc : cps.templates = tps := by rw [hcpsEq]
  have hrc : cps.links = rows := by rw [hcpsEq]
  have hF3 := List.mapM_ok_iff_forall₂.1 hlps
  have hlp : lps[k]? = some lps[k] := List.getElem?_eq_getElem hk
  obtain ⟨l, hl, hlink⟩ := Proof.forall₂_getElem?_right hF3 hlp
  obtain ⟨row, hrow, hlrow⟩ := Proof.forall₂_getElem? hF2 hl
  have hrow' : cps.links[k]? = some row := by rw [hrc]; exact hrow
  obtain ⟨kl, hkl, hRR⟩ := Proof.forall₂_getElem? hLOK.2.1 hrow'
  have hkl' : flk.links.val[k]? = some kl := by rw [hLL.2.1]; exact hkl
  have hlmem : l ∈ inp.links := List.mem_of_getElem? hl
  obtain ⟨x, ct, hx, hxi, hct, hcomp, hvalid, -⟩ := Proof.row_facts hF1 hlv hlmem hlrow
  obtain ⟨x', hx', hlk⟩ := Proof.linkWith_inv hlink
  rw [hx] at hx'; cases hx'
  obtain ⟨htpl, ct', hct', hKL⟩ := hRR
  have hct2 : cps.templates[row.tpl]? = some ct := by rw [htc]; exact hct
  rw [hct2] at hct'; cases hct'
  obtain ⟨-, x'', -, hxi'', ps, rs, htp, htr, huids, hbp, hbr⟩ := Proof.linkRow_inv hlrow
  rw [hxi] at hxi''; cases hxi''
  obtain ⟨-, ps', rs', htp', htr', hpt, hrt, -⟩ := Proof.compileTemplate_inv hcomp
  rw [htp] at htp'; cases htp'
  rw [htr] at htr'; cases htr'
  exact ⟨l, row, kl, lps[k], x, ct, hl, hrow', hkl', hlp, hxi, hct2, hcomp, hvalid, hlk, htpl, hKL,
    fun es req => linkHoldsE_iff es req htp htr hpt hrt huids hbp hbr⟩

theorem links_length (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ [])
    (hLOK : LinksOK schema.ets cps klk) (hLL : LoadLinks klk flk)
    {lps : Policies} (hlps : inp.linked = .ok lps) :
    cps.links.length = lps.length ∧ flk.links.val.length = lps.length ∧
      flk.templates.val.length = cps.templates.length := by
  obtain ⟨c, tps, rows, fb, hc, hF1, hF2, hlv, -, hcpsEq⟩ := cps_templates hcps hne
  have hF3 := List.mapM_ok_iff_forall₂.1 hlps
  have h1 : cps.links.length = lps.length := by
    rw [hcpsEq]; exact hF2.length_eq.symm.trans hF3.length_eq
  refine ⟨h1, ?_, ?_⟩
  · rw [hLL.2.1, ← hLOK.2.1.length_eq, h1]
  · rw [← hLL.2.2.1.length_eq, ← hLOK.1.length_eq]

end Facts

/-! ### The statuses of the links -/

section Statuses
variable {schema : Schema} {inp : TInput} {kind : Kind} {cps : PCompiledPolicySet}
  {klk flk : links.KLinks}

/-- Whether the link `k` of `cps` holds on the request. -/
def holdsAt (cps : PCompiledPolicySet) (es : Entities) (req : Request) (k : Nat) : Bool :=
  match cps.links[k]? with
  | some row => match cps.templates[row.tpl]? with
    | some ct => linkHoldsE es req ct row
    | none => false
  | none => false

/-- The template index of the link `k` of `cps`. -/
def tplAt (cps : PCompiledPolicySet) (k : Nat) : Nat := (cps.links[k]?.map (·.tpl)).getD 0

/-- A status byte as a Rust byte. -/
def u8 (x : UInt8) : Std.U8 := ⟨x.toBitVec⟩

theorem toU8_u8 (x : UInt8) : toU8 (u8 x) = x := rfl

theorem anyHolds_exists {H : Nat → Bool} {tp : Nat → Nat} {n t : Nat}
    (h : anyHolds H tp n t = true) : ∃ k, k < n ∧ tp k = t ∧ H k = true := by
  simp only [anyHolds, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨k, hk, h1, h2⟩ := h
  exact ⟨k, hk, h1, h2⟩

/-- `linkFacts_gen` for any `Entities` instance that is a store of `es`. -/
theorem linkFacts_on (hplat : System.Platform.numBits = 64)
    (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ [])
    (hntl : cps.templates.length < 2^32)
    (hLOK : LinksOK schema.ets cps klk) (hLL : LoadLinks klk flk)
    {lps : Policies} (hlps : inp.linked = .ok lps) (hlpl : lps.length < 2^32)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es)
    (V : TemplateID × Template → UInt8)
    (hblock : ∀ x cp, BlockCode schema kind x cp → env ∈ envsLive x.2 schema →
      ProgSem.prun cp.instrs.size cp req es = .done #[V x] ∧ cp.nres = 1)
    (W : Policy → UInt8)
    (hW : ∀ (x : TemplateID × Template) (l : TemplateLinkedPolicy) (p : Policy),
      x.2.link? l.id l.slotEnv = .ok p → W p = if linkTests x.2 l.slotEnv req es then V x else 0) :
    ∃ (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8),
      flk.links.val.length = lps.length ∧
      (∀ k (hk : k < flk.links.val.length),
        (flk.links.val[k]).tpl.val = tp k ∧ tp k < flk.templates.val.length) ∧
      (∀ vk, LinksIndex.VarKeysR bf rq vars vk → ∀ k : Std.Usize, k.val < flk.links.val.length →
        links.link_holds_at EI bf rq vars ix vk flk k ⦃ b => b = H k.val ⦄) ∧
      (∀ t (ht : t < flk.templates.val.length), anyHolds H tp flk.links.val.length t = true →
        Authz.FullProgOK EI (flk.templates.val[t]).prog bf rq vars ix 1#usize #[toU8 (B t)]) ∧
      (∀ k (hk : k < lps.length), W lps[k] = toU8 (if H k then B (tp k) else 0#u8)) := by
  obtain ⟨hl1, hl2, hl3⟩ := links_length hcps hne hLOK hLL hlps
  let H := holdsAt cps es req
  let tp := tplAt cps
  let B : Nat → Std.U8 := fun t => match inp.templates[t]? with
    | some x => u8 (V x)
    | none => 0#u8
  -- the facts of each link
  have hlinkK : ∀ k (hk : k < flk.links.val.length), ∃ l row kl lp x ct,
      inp.links[k]? = some l ∧ cps.links[k]? = some row ∧ flk.links.val[k]? = some kl ∧
      lps[k]? = some lp ∧ inp.templates[row.tpl]? = some x ∧ cps.templates[row.tpl]? = some ct ∧
      compileTemplate x.1 x.2 schema kind .dispatch = .ok ct ∧
      linkValid x.2 l.slotEnv schema = true ∧ x.2.link? l.id l.slotEnv = .ok lp ∧
      kl.tpl.val = row.tpl ∧ KLinkR kl ct row ∧
      (∀ es req, linkHoldsE es req ct row = linkTests x.2 l.slotEnv req es) :=
    fun k hk => link_at hcps hne hLOK hLL hlps (by omega)
  have hHk : ∀ {k row ct}, cps.links[k]? = some row → cps.templates[row.tpl]? = some ct →
      H k = linkHoldsE es req ct row := by
    intro k row ct h1 h2; simp only [H, holdsAt, h1, h2]
  have htpk : ∀ {k row}, cps.links[k]? = some row → tp k = row.tpl := by
    intro k row h1; simp only [tp, tplAt, h1, Option.map_some, Option.getD_some]
  have htp : ∀ k (hk : k < flk.links.val.length),
      (flk.links.val[k]).tpl.val = tp k ∧ tp k < flk.templates.val.length := by
    intro k hk
    obtain ⟨l, row, kl, lp, x, ct, -, hrow, hkl, -, -, hct, -, -, -, htpl, -, -⟩ := hlinkK k hk
    have : flk.links.val[k] = kl := (List.getElem?_eq_some_iff.1 hkl).2
    rw [this, htpl, htpk hrow, hl3]
    exact ⟨rfl, (List.getElem?_eq_some_iff.1 hct).1⟩
  have hH : ∀ vk, LinksIndex.VarKeysR bf rq vars vk → ∀ k : Std.Usize,
      k.val < flk.links.val.length →
      links.link_holds_at EI bf rq vars ix vk flk k ⦃ b => b = H k.val ⦄ := by
    intro vk hvk k hk
    obtain ⟨l, row, kl, lp, x, ct, -, hrow, hkl, -, -, hct, -, -, -, htpl, hKL, -⟩ := hlinkK k.val hk
    have hkl' : flk.links.val[k.val] = kl := (List.getElem?_eq_some_iff.1 hkl).2
    have hrt : row.tpl < cps.templates.length := (List.getElem?_eq_some_iff.1 hct).1
    obtain ⟨x', ct', kt, ft, cp, -, hct', -, hft, -, -, -, -, hTR, -, hfp, hfr⟩ :=
      tpl_at hcps hne hLOK hLL hrt
    rw [hct] at hct'; cases hct'
    have ht : (flk.links.val[k.val]).tpl.val < flk.templates.val.length := by
      rw [hkl', htpl, hl3]; exact hrt
    have hft' : flk.templates.val[(flk.links.val[k.val]).tpl.val] = ft := by
      have : (flk.links.val[k.val]).tpl.val = row.tpl := by rw [hkl', htpl]
      simp only [this]
      exact (List.getElem?_eq_some_iff.1 hft).2
    have hkt : KTestR (flk.templates.val[(flk.links.val[k.val]).tpl.val]) ct := by
      rw [hft']; exact ⟨by rw [hfp]; exact hTR.2.1.1, by rw [hfr]; exact hTR.2.1.2⟩
    have hkl2 : KLinkR (flk.links.val[k.val]) ct row := by rw [hkl']; exact hKL
    apply WP.spec_mono (link_holds_at_spec hplat EI ix es bf rq vars req
      hsto (fun li wk => hR.principal bf li wk)
      (fun li wk => hR.resource bf li wk) vk hvk flk k hk ht hkt hkl2)
    intro b hb
    rw [hb, hHk hrow hct]
  have hB : ∀ t (ht : t < flk.templates.val.length), anyHolds H tp flk.links.val.length t = true →
      Authz.FullProgOK EI (flk.templates.val[t]).prog bf rq vars ix 1#usize #[toU8 (B t)] := by
    intro t ht hany
    obtain ⟨k, hk, htk, hHk'⟩ := anyHolds_exists hany
    obtain ⟨l, row, kl, lp, x, ct, -, hrow, -, -, hxi, hct, -, hvalid, -, -, -, hlh⟩ := hlinkK k hk
    rw [hHk hrow hct, hlh] at hHk'
    have hlive := Proof.mem_envsLive hvalid hmem hwf hHk'
    rw [htpk hrow] at htk
    subst htk
    have hrt : row.tpl < cps.templates.length := (List.getElem?_eq_some_iff.1 hct).1
    obtain ⟨x', ct', kt, ft, cp, hx', hct', -, hft, -, hbp, hok, hld, -⟩ :=
      tpl_at hcps hne hLOK hLL hrt
    rw [hxi] at hx'; cases hx'
    have hft' : flk.templates.val[row.tpl] = ft := (List.getElem?_eq_some_iff.1 hft).2
    rw [hft']
    obtain ⟨hrun, hnres⟩ := hblock x cp hbp hlive
    have hBt : toU8 (B row.tpl) = V x := by simp only [B, hxi, toU8_u8]
    rw [hBt]
    exact progRunG hplat schema.ets hok hld hR EI ix hlarge hsto hrun 1#usize (by rw [hnres]; rfl)
  refine ⟨H, tp, B, by omega, htp, hH, hB, ?_⟩
  intro k hk1
  obtain ⟨l, row, kl, lp, x, ct, -, hrow, -, hlp, hxi, hct, -, -, hlk, -, -, hlh⟩ :=
    hlinkK k (by omega)
  have hlp' : lps[k] = lp := (List.getElem?_eq_some_iff.1 hlp).2
  rw [hlp', hW x l lp hlk, hHk hrow hct, hlh, htpk hrow]
  split
  · simp only [B, hxi, toU8_u8]
  · rfl

/-- `linkStatuses_gen` for any `Entities` instance that is a store of `es`. -/
theorem linkStatuses_on (hplat : System.Platform.numBits = 64)
    (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ [])
    (hntl : cps.templates.length < 2^32)
    (hLOK : LinksOK schema.ets cps klk) (hLL : LoadLinks klk flk)
    {lx : links.KLinkIndex} (hlx : LoadIndex flk lx)
    {lps : Policies} (hlps : inp.linked = .ok lps) (hlpl : lps.length < 2^32)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8} {E : Type} (EI : exec.Entities E) (ix : E)
    (hlarge : EI.large ix ⦃ _ => True ⦄)
    (hsto : ∀ li wk, StoreR (Mem.ofVecs bf rq li wk) EI ix es)
    (V : TemplateID × Template → UInt8)
    (hblock : ∀ x cp, BlockCode schema kind x cp → env ∈ envsLive x.2 schema →
      ProgSem.prun cp.instrs.size cp req es = .done #[V x] ∧ cp.nres = 1)
    (W : Policy → UInt8)
    (hW : ∀ (x : TemplateID × Template) (l : TemplateLinkedPolicy) (p : Policy),
      x.2.link? l.id l.slotEnv = .ok p → W p = if linkTests x.2 l.slotEnv req es then V x else 0)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (hres : res.val.length < 2^32) :
    links.link_statuses EI flk lx bf rq vars ix wk stack refs fields res tres ⦃ out =>
      (out.1 = .Ok () ∧ out.2.2.2.2.2.1.val.map toU8 = res.val.map toU8 ++ lps.map W) ∨
      out.1 = .Err .OutOfMemory ⦄ := by
  obtain ⟨H, tp, B, hl2, htp, hH, hB, hWk⟩ := linkFacts_on hplat hcps hne hntl hLOK hLL hlps
    hlpl hmem hwf hR EI ix hlarge hsto V hblock W hW
  have hl3 : flk.templates.val.length = cps.templates.length := by
    obtain ⟨-, -, h⟩ := links_length hcps hne hLOK hLL hlps
    exact h
  have hsz : res.val.length + flk.links.val.length + flk.templates.val.length ≤ Usize.max := by
    rw [usize_max_of hplat, hl2, hl3]; omega
  have hlxOK : lx.bb.val ≠ [] → LinksIndex.IndexOK flk lx := by
    intro hne
    rcases hlx with h | h
    · exact absurd h hne
    · exact ok_of_spec (LinksIndex.link_index_spec hplat flk
        fun k hk => (htp k hk).1 ▸ (htp k hk).2) h
  apply WP.spec_mono (link_statuses_spec EI bf rq vars ix hplat flk lx hlxOK H tp B htp hH hB wk stack refs
    fields res tres hsz)
  intro out hout
  rcases hout with ⟨h1, h2⟩ | h
  · refine .inl ⟨h1, ?_⟩
    rw [h2, List.map_append]
    congr 1
    apply List.ext_getElem (by simp [hl2])
    intro k hk1 hk2
    simp only [List.length_map, List.length_range] at hk1
    simp only [List.getElem_map, List.getElem_range]
    exact (hWk k (by omega)).symm
  · exact .inr h

/-- The facts about the links of a set with templates that `link_statuses` and `any_link_sat`
    need: whether each link holds (`H`, `link_holds_at`), its template (`tp`), what the block
    of each template computes when some link of it holds (`B`, from `hblock`), and the status
    `W` of each linked policy in terms of them (`hW`). -/
theorem linkFacts_gen (hplat : System.Platform.numBits = 64)
    (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ [])
    (hntl : cps.templates.length < 2^32)
    (hLOK : LinksOK schema.ets cps klk) (hLL : LoadLinks klk flk)
    {lps : Policies} (hlps : inp.linked = .ok lps) (hlpl : lps.length < 2^32)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8} {ix : index.SortedIndex}
    (hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es)
    (V : TemplateID × Template → UInt8)
    (hblock : ∀ x cp, BlockCode schema kind x cp → env ∈ envsLive x.2 schema →
      ProgSem.prun cp.instrs.size cp req es = .done #[V x] ∧ cp.nres = 1)
    (W : Policy → UInt8)
    (hW : ∀ (x : TemplateID × Template) (l : TemplateLinkedPolicy) (p : Policy),
      x.2.link? l.id l.slotEnv = .ok p → W p = if linkTests x.2 l.slotEnv req es then V x else 0) :
    ∃ (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8),
      flk.links.val.length = lps.length ∧
      (∀ k (hk : k < flk.links.val.length),
        (flk.links.val[k]).tpl.val = tp k ∧ tp k < flk.templates.val.length) ∧
      (∀ vk, LinksIndex.VarKeysR bf rq vars vk → ∀ k : Std.Usize, k.val < flk.links.val.length →
        links.link_holds_at Index.EI bf rq vars ix vk flk k ⦃ b => b = H k.val ⦄) ∧
      (∀ t (ht : t < flk.templates.val.length), anyHolds H tp flk.links.val.length t = true →
        Authz.FullProgOK Index.EI (flk.templates.val[t]).prog bf rq vars ix 1#usize #[toU8 (B t)]) ∧
      (∀ k (hk : k < lps.length), W lps[k] = toU8 (if H k then B (tp k) else 0#u8)) :=
  linkFacts_on hplat hcps hne hntl hLOK hLL hlps hlpl hmem hwf hR Index.EI ix
    (by simp [index.SortedIndex.Insts.Cedarx_kernelExecEntities.large]) (fun li wk => hsto rq li wk) V hblock W hW

/-- `link_statuses` on a set with templates, from the statuses of the static policies: it
    appends a status per link, the status of a template's block (`V`) if the link holds and `0`
    otherwise, given what each block computes on a request of a live environment (`hblock`), with
    the index of either load path (`LoadIndex`). -/
theorem linkStatuses_gen (hplat : System.Platform.numBits = 64)
    (hcps : compileSetT inp schema kind = .ok cps) (hne : cps.templates ≠ [])
    (hntl : cps.templates.length < 2^32)
    (hLOK : LinksOK schema.ets cps klk) (hLL : LoadLinks klk flk)
    {lx : links.KLinkIndex} (hlx : LoadIndex flk lx)
    {lps : Policies} (hlps : inp.linked = .ok lps) (hlpl : lps.length < 2^32)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars}
    (hR : Pack.ReqR rq req vars) {bf : alloc.vec.Vec Std.U8} {ix : index.SortedIndex}
    (hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es)
    (V : TemplateID × Template → UInt8)
    (hblock : ∀ x cp, BlockCode schema kind x cp → env ∈ envsLive x.2 schema →
      ProgSem.prun cp.instrs.size cp req es = .done #[V x] ∧ cp.nres = 1)
    (W : Policy → UInt8)
    (hW : ∀ (x : TemplateID × Template) (l : TemplateLinkedPolicy) (p : Policy),
      x.2.link? l.id l.slotEnv = .ok p → W p = if linkTests x.2 l.slotEnv req es then V x else 0)
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (hres : res.val.length < 2^32) :
    links.link_statuses Index.EI flk lx bf rq vars ix wk stack refs fields res tres ⦃ out =>
      (out.1 = .Ok () ∧ out.2.2.2.2.2.1.val.map toU8 = res.val.map toU8 ++ lps.map W) ∨
      out.1 = .Err .OutOfMemory ⦄ :=
  linkStatuses_on hplat hcps hne hntl hLOK hLL hlx hlps hlpl hmem hwf hR Index.EI ix
    (by simp [index.SortedIndex.Insts.Cedarx_kernelExecEntities.large]) (fun li wk => hsto rq li wk) V hblock W hW
    wk stack refs fields res tres hres

end Statuses

end CedarxProofs.LinksEnd
