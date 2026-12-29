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

import CedarxProofs.SliceEnd

/-!
# Slicing: end to end, decision program

Design `docs/SLICING_DESIGN.md` §4.6, `SliceDecision`. Experimental.

`SliceEnd.end_to_end_sliced` for the decision kind. `slice::slice_program` runs on the decoded
decision program with a one-byte effects vector `effs` (the decision is one result slot), and the
main crate (`UncheckedSlicedDecisionSet`, `cedarx/src/slice.rs`) runs the sliced program with
`exec_prog_f` at the fuel of the decoded program, one result slot, then reads slot 0.

The theorem is stated at `exec_prog_f`, not at a kernel `decide`: `decide` runs `exec_prog` at the
length of the program it gets, and the sliced program is shorter than the fuel the unsliced program
needs (the sliced run keeps the unsliced fuel, as in `end_to_end_sliced`). The main crate reads
`res[0] == 1`; `Authz.slot_decision` gives `res[0] = 1 ↔ allow` for the slot `FullProgOK_f` leaves.

A sliced decision program has no result slot to write when no permit survives (`keep` is empty:
the forbid blocks and the default deny end in `Halt` with no `SetRes`). The run then happens on
`PState.init 0` while the main crate has one slot, so the theorem has two cases: `keep` empty,
where Cedar's decision is `deny` (the main crate returns `Deny` without running), and `keep` of
length 1, where the run on the sliced program satisfies `FullProgOK_f` at one slot.

A set with templates is not sliced (`UncheckedSlicedDecisionSet` loads it unfiltered). It is the
unfiltered set run by `authz.decide` at the fuel of its program, which is
`CorrectOnBytes.end_to_end_decision_t`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Thm
open Cedar.Data

namespace CedarxProofs.SliceDecision

open CedarxProofs CedarxProofs.SliceRust CedarxProofs.SliceAbs CedarxProofs.SliceLink
open CedarxProofs.SliceEnd

/-- **End to end, sliced decision program.** The compiled policy set `bytes` that
    `Cedarc.compilePolicySetEncoded ps schema .decision md` writes is decoded into `kps`; the main
    crate packed the fixed UIDs (and, with `pin.hier`, the pinned ancestors) into `req0`
    (`MainCrateSliceRequest`), and `slice_program` on the decoded program, a one-byte effects vector
    `effs`, `rq0`, `vars0` and the flags `fx` returned `sp`; `fp` is the program the sliced set runs
    (`LoadSliceProg`) and the fuel is the number of instructions of the decoded program. For a
    request `req` that agrees with `req0` on the variables `fx` fixes (`Agrees`), whose entities
    give each fixed entity exactly the pinned ancestors when `pin.hier` holds (`HierAgrees`), with
    the hypotheses of `CorrectOnBytes.end_to_end_decision` on `req`, `es` and the main crate: the
    kind byte is `KIND_DECISION`, the decoded set has no template, and either

    * `sp.keep` is empty and Cedar's decision is `deny` (the sliced program writes no result slot;
      the main crate returns `Deny`), or
    * `sp.keep` has one entry and `exec_prog_f` on `fp`, the fuel and one result slot either runs
      out of memory or ends `Ok` with slot 0 equal to 1 exactly when Cedar's decision is `allow`.

    Main-crate facts that are choices of the arguments (design §7.4): the program is `fp`, the
    fuel `|kps.prog|`, `nres` is 1; `effs` has length 1; `fx`, `rq0`, `vars0` and `pin` are those
    that `slice_program` got. The read of slot 0 and the shortcut for `keep` empty are in
    `cedarx/src/slice.rs`, not translated. -/
theorem end_to_end_sliced_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {fx : slice.SliceFix} {rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {req0 : Request}
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID}
    (hreq0 : MainCrateSliceRequest req0 rq0 vars0 pin Pv)
    {effs : alloc.vec.Vec Std.U8} (heff1 : effs.length = 1)
    {sp : slice.Sliced}
    (hsp : slice.slice_program kps.prog effs rq0 vars0 pin fx = Result.ok (.Ok sp))
    {fp : prog.Program} (hload : LoadSliceProg sp fp) {fuel : Std.Usize}
    (hfuel : fuel.val = kps.prog.ops.length)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive) (hagree : Agrees fx req0 req)
    (hhier : pin.hier = true → HierAgrees fx Pv req es)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : CorrectOnBytes.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hstore : CorrectOnBytes.MainCrateStore es bf fe)
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = cepa.KIND_DECISION ∧ kps.links.templates.val = [] ∧
    ((sp.keep.length = 0 ∧ (isAuthorized req es ps).decision = .deny) ∨
     (sp.keep.length = 1 ∧
      Authz.FullProgOK_f Index.EI fp fuel bf rq vars ix 1#usize
        #[if (isAuthorized req es ps).decision = .allow then 1 else 0])) := by
  -- the decoded compiled policy set
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, -, -, hkind, ⟨cpD, hpath, hdecp⟩, hlt, -⟩ := H kps rfl
  obtain ⟨nA, cA, hasm⟩ := hpath.assemble
  have hlk := Decode.resolveHints_litKind (ets := schema.ets) (Decode.assembleProg_litKind hasm)
  have hd : DecOK ⟨(resolveHints schema.ets cpD).instrs, (resolveHints schema.ets cpD).lits⟩ kps.prog
      (DecodeInstr.litAddrs (seedLits (resolveHints schema.ets cpD).lits).2) :=
    ⟨hdecp.1, hdecp.2.1, hdecp.2.2, hlk⟩
  -- the requests and the store
  have hR := CorrectOnBytes.request_facts hplat hreq
  obtain ⟨hR0, hPR⟩ := sliceRequest_facts hplat hreq0
  obtain ⟨st, stf, items, addrs, ds, us, hpk, hargs, hrel⟩ := hstore.pack
  have hsto : ∀ rq li wk, StoreR (Mem.ofVecs bf rq li wk) Index.EI ix es :=
    IndexBuild.storeR_of_build hplat hpk hargs hix hrel htr
  -- the program machine runs the code
  obtain ⟨hrun, hn⟩ := LinksEnd.mainDecision_prun hpath hmem hwf hin
  have hsz : (resolveHints schema.ets cpD).instrs.size = cpD.instrs.size := by simp [resolveHints]
  have hrun' : ProgSem.pexec (resolveHints schema.ets cpD).instrs.size
      (InstrSem.Env.of ⟨(resolveHints schema.ets cpD).instrs, (resolveHints schema.ets cpD).lits⟩ req es)
      (ProgSem.PState.init effs.length) =
        .done #[if (isAuthorized req es ps).decision = .allow then 1 else 0] := by
    have := (Proof.prun_resolveHints schema.ets cpD _ req es).trans hrun
    rw [hsz]
    have hnr : (resolveHints schema.ets cpD).nres = effs.length := by
      simp [resolveHints, hn, heff1]
    rw [← hnr]
    exact this
  -- the slicing
  obtain ⟨c', used, hcl, hsim', hwf', hlits', hkeep, hul, heffs', hslice⟩ :=
    slice_run hplat hd hR0 (fun _ => hPR) hsp
  rw [heff1] at hkeep hul
  obtain ⟨r', hr', hrs, hrs', hrj, hr0⟩ := hslice req es (agrees_fixP hagree) (anc_of_hier hhier) _ hrun'
  refine ⟨?_, hlt, ?_⟩
  · apply UScalar.eq_of_val_eq; rw [hkind]; unfold cepa.KIND_DECISION; rfl
  by_cases hu : used[0]! = true
  · -- the permit survives: one slot
    right
    have hm1 : marks used 1 = [0] := by
      rw [show (1 : Nat) = 0 + 1 from rfl, marks_succ]
      have : marks used 0 = [] := by simp [marks]
      simp [this, hu]
    rw [hm1] at hkeep
    have hk1 : sp.keep.length = 1 := by
      have := congrArg List.length hkeep; simpa using this
    have hk0 : (sp.keep.val[0]!).val = 0 := by
      obtain ⟨x, hx⟩ : ∃ x, sp.keep.val = [x] := by
        match h : sp.keep.val, (show sp.keep.val.length = 1 from hk1) with
        | [x], _ => exact ⟨x, rfl⟩
      rw [hx] at hkeep ⊢
      simpa using hkeep
    have hr'eq : r' = #[if (isAuthorized req es ps).decision = .allow then 1 else 0] := by
      apply Array.ext
      · simp [hrs', hk1]
      · intro j h1 h2
        have hj : j = 0 := by
          have : j < 1 := by simpa [hrs', hk1] using h1
          omega
        subst hj
        have e1 := hrj 0 (by rw [hk1]; exact Nat.one_pos)
        rw [hk0, getElem!_pos r' 0 h1] at e1
        rw [e1]
        simp
    refine ⟨hk1, ?_⟩
    have hlitsS : ∀ st rq wk : alloc.vec.Vec Std.U8,
        Decode.LitsEnv (Mem.ofVecs st rq sp.prog.lits wk) c'.lits
          (DecodeInstr.litAddrs (seedLits (resolveHints schema.ets cpD).lits).2) := by
      intro st rq wk; rw [hlits', hcl]; exact hd.lits st rq wk
    have hm : (resolveHints schema.ets cpD).instrs.size ≤ fuel.val := by
      rw [hfuel, ← hd.sim.size]
    refine progRun_sliced hplat hwf' hsim' hlitsS hload hR hsto _ hm ?_
    rw [← hr'eq]
    show ProgSem.pexec _ _ (ProgSem.PState.init 1) = _
    rw [← hk1]; exact hr'
  · -- no permit survives: the slot is 0
    left
    have hu0 : used[0]! = false := by simpa using hu
    have hm0 : marks used 1 = [] := by
      rw [show (1 : Nat) = 0 + 1 from rfl, marks_succ]
      have : marks used 0 = [] := by simp [marks]
      simp [this, hu0]
    rw [hm0] at hkeep
    refine ⟨?_, ?_⟩
    · have := congrArg List.length hkeep; simpa using this
    · have h := hr0 0 (by rw [heff1]; exact Nat.one_pos) hu0
      cases hdc : (isAuthorized req es ps).decision <;> simp_all [getElem!_pos]

end CedarxProofs.SliceDecision
