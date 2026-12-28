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

import CedarzProofs.Bridge
import CedarxProofs.CorrectOnBytes
import CedarxProofs.CorrectOnBytesChecked

/-!
# From the bytes of the compiled policy set to the leaves

`run_sym_sound` (Bridge.lean) takes the program-side facts as hypotheses: `ProgOK`, `LitKind`, the
size of the seeded arena and the number of instructions. Here they are proved for the program that
`decode_policy_set` returns on the bytes of `Cedarc.compilePolicySetEncoded ps schema kind md`
(`artifact_prog`), and composed with the cedarx theorems on what the program machine computes:

* `run_sym_full_sound`: on the full program (`.full`), every leaf whose guard holds evaluates
  to the statuses of the policies (`IR.stat`, in the order of `ps`);
* `run_sym_decision_sound`: on the decision program (`.decision`), every leaf whose guard holds
  evaluates to Cedar's decision (`1` for allow).

Both hold for a concrete input that is an instance of an environment of the schema and
canonical, as in `CedarxProofs.CorrectOnBytes.end_to_end`. Assumed, not proved: the index meets
`IndexSpec` (`hS`), and the arena and the partial input decode to the Lean ones (`ArenaOK`,
`InputR`), as `cedarz/src/input.rs`, which is not translated, builds them.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarz (Term)
open Cedarx Cedarx.Packed Cedarc
open CedarxProofs

namespace CedarzProofs

/-! ### The input, without the program -/

variable {I : Type}

/-- The Rust partial store and request decode to the Lean ones, in the memory `M` and the arena
    `nodes`: `CtxR` without the program, which `CtxR` does not constrain. -/
structure InputR (view : I → Std.U64 → List Std.U32) (store : input.PStore I)
    (req : input.PRequest) (pst : Cedarz.PStore) (preq : Cedarz.PRequest) (M : CedarxProofs.Mem)
    (nodes : List term.Node) : Prop where
  store : PStoreR view M nodes store pst
  principal : TR M nodes req.principal.val preq.principal
  action : TR M nodes req.action.val preq.action
  resource : TR M nodes req.resource.val preq.resource
  context : TR M nodes req.context.val preq.context

theorem InputR.ctxR {view : I → Std.U64 → List Std.U32} {store : input.PStore I}
    {req : input.PRequest} {pst : Cedarz.PStore} {preq : Cedarz.PRequest} {M : CedarxProofs.Mem}
    {nodes : List term.Node} (h : InputR view store req pst preq M nodes) (p : prog.Program)
    (m : term.Mem) (P : PProgram) (A : Cedarx.Packed.Arena) :
    CtxR view m ⟨p, m, store, req⟩ ⟨P, A, pst, preq⟩ M nodes :=
  ⟨rfl, h.store, h.principal, h.action, h.resource, h.context⟩

/-! ### The program side -/

/-- The hypotheses of `run_sym_sound` about the program `rp` decoded for `cp`. -/
structure ProgSide (cp : CompiledProg) (rp : prog.Program) : Prop where
  ok : Artifact.ProgOK cp rp
  litKind : ∀ i ∈ cp.instrs.toList, Decode.LitKind cp.lits i
  fits : (seedLits cp.lits).1.data.size < UInt32.size
  len : rp.ops.val.length ≤ (Usize.max - 16) / 4

theorem forall₂_fn_unique {α β ε : Type} {f : α → Except ε β} :
    ∀ {l : List α} {u u' : List β}, List.Forall₂ (fun a b => f a = .ok b) l u →
      List.Forall₂ (fun a b => f a = .ok b) l u' → u = u'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h1 h2, .cons h1' h2' => by
    rw [h1] at h1'; cases h1'; rw [forall₂_fn_unique h2 h2']

/-- The encoder writes the size of the seeded arena and the number of instructions as `u32`s. -/
theorem encodeProgram_sizes {cp : CompiledProg} {b b' : ByteArray}
    (h : Wire.encodeProgram b (toPacked ⟨cp.instrs, cp.lits⟩).1 (toPacked ⟨cp.instrs, cp.lits⟩).2
      = .ok b') :
    (seedLits cp.lits).1.data.size < UInt32.size ∧ cp.instrs.size < 2^32 := by
  rw [DecodeInstr.encodeProgram_eq] at h
  obtain ⟨x, hx, h⟩ := DecodeInstr.except_bind_ok h
  obtain ⟨y, hy, -⟩ := DecodeInstr.except_bind_ok h
  have h1 := (DecodeInstr.u32_ok hx).1
  have h2 := (DecodeInstr.u32_ok hy).1
  refine ⟨by simpa [Decode.toPacked_arena] using h1, ?_⟩
  simpa [toPacked] using h2

theorem progSide_of (hplat : System.Platform.numBits = 64) {cp : CompiledProg} {rp : prog.Program}
    (hok : Artifact.ProgOK cp rp) (hk : ∀ i ∈ cp.instrs.toList, Decode.LitKind cp.lits i)
    {b b' : ByteArray}
    (henc : Wire.encodeProgram b (toPacked ⟨cp.instrs, cp.lits⟩).1
      (toPacked ⟨cp.instrs, cp.lits⟩).2 = .ok b') :
    ProgSide cp rp := by
  obtain ⟨hfits, hsz⟩ := encodeProgram_sizes henc
  refine ⟨hok, hk, hfits, ?_⟩
  have e : rp.ops.val.length = cp.instrs.size := by
    have := hok.2.1.size; simpa [alloc.vec.Vec.length] using this.symm
  have hm : Usize.max = 2^64 - 1 := by simp [Usize.max, Usize.numBits, hplat]
  rw [e, hm]; omega

theorem resolveHints_nres (ets : EntitySchema) (cp : CompiledProg) :
    (resolveHints ets cp).nres = cp.nres := rfl

/-- The code of a kind assembles to one program. -/
theorem pathOK_unique {schema : Schema} {ps : Policies} {kind : Kind} {cp cp' : CompiledProg}
    (h : Artifact.PathOK schema ps kind cp) (h' : Artifact.PathOK schema ps kind cp') :
    cp = cp' := by
  cases kind with
  | full =>
    obtain ⟨pm, hpm, ha⟩ := h
    obtain ⟨pm', hpm', ha'⟩ := h'
    rw [hpm] at hpm'; cases hpm'
    rw [ha] at ha'; cases ha'; rfl
  | decision =>
    obtain ⟨pm, hpm, ha⟩ := h
    obtain ⟨pm', hpm', ha'⟩ := h'
    rw [hpm] at hpm'; cases hpm'
    rw [ha] at ha'; cases ha'; rfl

/-- **The program side of the compiled policy set.** If `decode_policy_set` returns `kps` on the
    bytes of `Cedarc.compilePolicySetEncoded ps schema kind md`, the program of `kps` meets the
    program-side hypotheses of `run_sym_sound` for the assembled code of `kind`, and `kps.ids` has
    one entry per policy. -/
theorem artifact_prog (hplat : System.Platform.numBits = 64) {schema : Schema} {ps : Policies}
    {kind : Kind} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps schema kind md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps)) :
    ∃ cp, Artifact.PathOK schema ps kind cp ∧
      ProgSide (resolveHints schema.ets cp) kps.prog ∧
      kps.ids.length = ps.length := by
  have H := Artifact.decode_policy_set_correct hplat hc v hv
  rw [hdec, WP.spec_ok] at H
  obtain ⟨-, -, -, -, -, hids, -, -, ⟨cp, hpath, hok⟩, -⟩ := H kps rfl
  obtain ⟨cp', b2, hpath', -, -, hb3, -⟩ := Artifact.compilePolicySetEncoded_ok hc
  obtain rfl := pathOK_unique hpath hpath'
  obtain ⟨_, _, hasm⟩ := hpath.assemble
  have hk := Decode.resolveHints_litKind (ets := schema.ets) (Decode.assembleProg_litKind hasm)
  refine ⟨cp, hpath, progSide_of hplat hok hk hb3, ?_⟩
  have := congrArg List.length hids
  simpa [alloc.vec.Vec.length] using this

/-! ### What the program machine computes -/

/-- The full program runs to the statuses of the policies (`LinksEnd.mainFull_prun`, through
    `resolveHints`). -/
theorem full_prun {schema : Schema} {ps : Policies} {cpF : CompiledProg}
    (hpath : Artifact.PathOK schema ps .full cpF)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) :
    ProgSem.prun (resolveHints schema.ets cpF).instrs.size (resolveHints schema.ets cpF) req es =
      .done (ps.map fun q => IR.stat q.toExpr req es).toArray := by
  have hs : (resolveHints schema.ets cpF).instrs.size = cpF.instrs.size := by simp [resolveHints]
  rw [hs]
  exact (Proof.prun_resolveHints schema.ets cpF _ req es).trans
    (LinksEnd.mainFull_prun hpath hmem hwf hin).1

/-- The decision program runs to Cedar's decision (`LinksEnd.mainDecision_prun`, through
    `resolveHints`). -/
theorem decision_prun {schema : Schema} {ps : Policies} {cpD : CompiledProg}
    (hpath : Artifact.PathOK schema ps .decision cpD)
    {req : Request} {es : Entities} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env)
    (hin : Cedarc.Compiler.InputsCanonical req es) :
    ProgSem.prun (resolveHints schema.ets cpD).instrs.size (resolveHints schema.ets cpD) req es =
      .done #[if (isAuthorized req es ps).decision = .allow then 1 else 0] := by
  have hs : (resolveHints schema.ets cpD).instrs.size = cpD.instrs.size := by simp [resolveHints]
  rw [hs]
  exact (Proof.prun_resolveHints schema.ets cpD _ req es).trans
    (LinksEnd.mainDecision_prun hpath hmem hwf hin).1

/-! ### The end-to-end statements -/

section Main
variable {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-- **The full program of the compiled policy set.** `kps` is decoded by `decode_policy_set` from
    the bytes that `Cedarc.compilePolicySetEncoded ps schema .full md` writes, and `run_sym` runs
    its program with one result slot per policy (`Cedarz::full`) on a partial input that decodes to
    `(pst, preq)`. If `run_sym` returns leaves, they decode to Lean leaves `Ls`, and on every
    concrete request and entities that are an instance of an environment of the schema, canonical
    and consistent with the partial input (through `σ`): some leaf's guard holds, and every leaf
    whose guard holds evaluates to the statuses of the policies, in the order of `ps`. Assumed: `hS`
    (the index meets `IndexSpec`), `hA` and `hin` (the arena and the partial input decode to the
    Lean ones, `ArenaOK`, `InputR`; built by `cedarz/src/input.rs`, not translated). -/
theorem run_sym_full_sound (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {nres : Std.Usize} (hn : nres = alloc.vec.Vec.len kps.ids)
    {m : term.Mem} (hli : m.li = kps.prog.lits)
    {store : input.PStore I} {req : input.PRequest} {terms : term.Terms I}
    {pst : Cedarz.PStore} {preq : Cedarz.PRequest}
    (hA : ArenaOK inst view m (alloc.vec.Vec.new Std.U8) terms)
    (hin : InputR view store req pst preq (memOf m (alloc.vec.Vec.new Std.U8)) terms.nodes.val)
    {r : vm.Run I} (h : vm.run_sym inst kps.prog nres m store req terms = Result.ok r)
    {ls : alloc.vec.Vec vm.Leaf} (hls : r.leaves = some ls)
    (req' : Request) (es : Entities) (σ : Nat → Value)
    (hcons : Cedarz.Thm.Consistent σ es preq pst req')
    {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req' es env)
    (hcan : Cedarc.Compiler.InputsCanonical req' es) :
    ∃ Ls, List.Forall₂ (LeafR (memOf m r.wk) r.terms.nodes.val) ls.val Ls ∧
      (∃ l ∈ Ls, l.Holds σ es) ∧
      (∀ l ∈ Ls, l.Holds σ es →
        l.evalOut σ es = .done (ps.map fun q => IR.stat q.toExpr req' es).toArray) := by
  obtain ⟨cpF, hpath, hP, hids⟩ := artifact_prog hplat hc v hv hdec
  have hnv : nres.val = (resolveHints schema.ets cpF).nres := by
    rw [resolveHints_nres, (LinksEnd.mainFull_prun hpath hmem hwf hcan).2, hn,
      alloc.vec.Vec.len_val]
    simpa [alloc.vec.Vec.length] using hids
  exact run_sym_sound hplat hS hP.ok hP.litKind hP.fits hP.len hnv hli hA (hin.ctxR _ _ _ _) h hls
    req' es σ hcons (full_prun hpath hmem hwf hcan) (by simp) (by simp)

/-- **The decision program of the compiled policy set.** As `run_sym_full_sound`, for the compiled
    policy set `Cedarc.compilePolicySetEncoded ps schema .decision md` writes, its program run with
    one result slot (`Cedarz::decide`): every leaf whose guard holds evaluates to Cedar's decision
    on the concrete input, `1` for allow and `0` for deny. Assumed, as for `run_sym_full_sound`:
    `hS`, `hA` and `hin`. -/
theorem run_sym_decision_sound (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compilePolicySetEncoded ps schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : cepa.KPolicySet} (hdec : cepa.decode_policy_set v = Result.ok (.Ok kps))
    {m : term.Mem} (hli : m.li = kps.prog.lits)
    {store : input.PStore I} {req : input.PRequest} {terms : term.Terms I}
    {pst : Cedarz.PStore} {preq : Cedarz.PRequest}
    (hA : ArenaOK inst view m (alloc.vec.Vec.new Std.U8) terms)
    (hin : InputR view store req pst preq (memOf m (alloc.vec.Vec.new Std.U8)) terms.nodes.val)
    {r : vm.Run I} (h : vm.run_sym inst kps.prog 1#usize m store req terms = Result.ok r)
    {ls : alloc.vec.Vec vm.Leaf} (hls : r.leaves = some ls)
    (req' : Request) (es : Entities) (σ : Nat → Value)
    (hcons : Cedarz.Thm.Consistent σ es preq pst req')
    {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req' es env)
    (hcan : Cedarc.Compiler.InputsCanonical req' es) :
    ∃ Ls, List.Forall₂ (LeafR (memOf m r.wk) r.terms.nodes.val) ls.val Ls ∧
      (∃ l ∈ Ls, l.Holds σ es) ∧
      (∀ l ∈ Ls, l.Holds σ es →
        l.evalOut σ es = .done #[if (isAuthorized req' es ps).decision = .allow then 1 else 0]) := by
  obtain ⟨cpD, hpath, hP, -⟩ := artifact_prog hplat hc v hv hdec
  have hnv : (1#usize : Std.Usize).val = (resolveHints schema.ets cpD).nres := by
    rw [resolveHints_nres, (LinksEnd.mainDecision_prun hpath hmem hwf hcan).2]; rfl
  exact run_sym_sound hplat hS hP.ok hP.litKind hP.fits hP.len hnv hli hA (hin.ctxR _ _ _ _) h hls
    req' es σ hcons (decision_prun hpath hmem hwf hcan) (by simp) (by simp)

end Main

/-! ### The schema side

The store's schema tables come from the bytes `cedarc --schema` writes. Decoded by the cedarx
kernel, they are related to the Lean tables (`SchemaR`). When the cedarx kernel's checker
accepts a concrete store of entities `es`, `checkEntities` holds of `insertActions cs es`, the
entities `es` with the schema's actions added where `es` lacks them; this is the hypothesis that
`Consistent` adds for the tables, for those entities. -/

theorem schema_side (hplat : System.Platform.numBits = 64) {sid : ByteArray} {sch : Schema}
    {bytes : ByteArray} (hc : Cedarc.Schema.compileSchemaEncoded sid sch = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {ks : cedarx_kernel.schema.KSchema}
    (hdec : cedarx_kernel.schema.decode_schema v = Result.ok (.Ok ks)) :
    ∃ cs, SchemaR (some ks) (some cs) ∧
      ∀ {ix : cedarx_kernel.index.SortedIndex} {es : Entities} {ds : List EntityData}
        {addrs : List (Std.U32 × Std.U32)} {st : alloc.vec.Vec Std.U8} {env : TypeEnv},
        CedarxProofs.Index.IxOK ix → CedarxProofs.Index.IndexSem ix es ds addrs →
        List.Forall₂ (CedarxProofs.Pack.EntAt 0 (CedarxProofs.toBytes st)) addrs ds →
        Cedarc.Compiler.EsCanonical es → Map.WellFormed es →
        (∀ u d, es.find? u = some d → d.ancestors.WellFormed) →
        env ∈ sch.environments →
        cedarx_kernel.schema.check_entities ks st ix = Result.ok true →
        Cedarc.Schema.checkEntities cs (Cedarc.Schema.insertActions cs es) = true := by
  obtain ⟨cs, hcs, hK⟩ := CedarxProofs.CorrectOnBytesChecked.decode_schema_correct hplat hc v hv hdec
  exact ⟨cs, hK, fun hix hS hE hcan hwf hanc henv h =>
    CedarxProofs.SchemaCheck.check_entities_sound hplat hcs hK hix hS hE hcan hwf hanc henv h⟩

end CedarzProofs
