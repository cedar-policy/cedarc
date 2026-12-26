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

import CedarzProofs.Run
import CedarzSpec.Thm.Step
import CedarzSpec.Thm.Sound

/-!
# From the decoded program to `ProgR`

The program a Rust run takes is the one `cedarx/verif` proves the decoder returns (`ProgOK`): an
`OpRel` per instruction against the assembled program, its literals held at the literal table.
`progR_of_ok` turns that into `ProgR` against the packed Lean program `toPackedProg`.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open CedarxProofs

namespace CedarzProofs

/-! ### Records -/

theorem idx_below_loop_ok (mr : prog.MkRec) (h : ∀ i (hi : i < mr.idx.val.length), (mr.idx.val[i]).val < mr.n.val) :
    ∀ (k : Nat) (i : Std.Usize), mr.idx.val.length - i.val = k → i.val ≤ mr.idx.val.length →
      fold.idx_below_loop mr i = ok true := by
  intro k
  induction k with
  | zero =>
    intro i hk hi
    rw [fold.idx_below_loop]
    have : ¬ i < alloc.vec.Vec.len mr.idx := by rw [lt_len]; omega
    rw [ite_eq_right this]
  | succ k ih =>
    intro i hk hi
    rw [fold.idx_below_loop]
    have hil : i.val < mr.idx.val.length := by omega
    have hlt : i < alloc.vec.Vec.len mr.idx := (lt_len _ _).mpr hil
    rw [ite_eq_left hlt, index_ok mr.idx i hil, bind_ok]
    have : ¬ mr.idx.val[i.val] ≥ mr.n := by
      rw [ge_iff_le, UScalar.le_equiv]; have := h i.val hil; omega
    split
    · contradiction
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by have := mr.idx.property; omega)
    rw [hi2, bind_ok]
    exact ih i2 (by omega) (by omega)

theorem key_at_loop_ok (mr : prog.MkRec) (hlen : mr.idx.val.length = mr.keys.val.length)
    (p : Std.U32) :
    ∀ (k : Nat) (j : Std.Usize) {r}, mr.idx.val.length - j.val = k → j.val ≤ mr.idx.val.length →
      vm.key_at_loop mr p j = ok r →
      match r with
      | some kk => ∃ i, ∃ (hi : i < mr.idx.val.length), (mr.idx.val[i]) = p ∧
          mr.keys.val[i]'(by omega) = kk
      | none => ∀ i (hi : i < mr.idx.val.length), j.val ≤ i → (mr.idx.val[i]) ≠ p := by
  intro k
  induction k with
  | zero =>
    intro j r hk hj h
    rw [vm.key_at_loop] at h
    have : ¬ j < alloc.vec.Vec.len mr.idx := by rw [lt_len]; omega
    rw [ite_eq_right this] at h
    simp only [ok.injEq] at h; subst h
    intro i hi h1; omega
  | succ k ih =>
    intro j r hk hj h
    rw [vm.key_at_loop] at h
    have hjl : j.val < mr.idx.val.length := by omega
    have hlt : j < alloc.vec.Vec.len mr.idx := (lt_len _ _).mpr hjl
    rw [ite_eq_left hlt, index_ok mr.idx j hjl, bind_ok] at h
    obtain ⟨j2, hj2, hjv⟩ := usize_succ j (by have := mr.idx.property; omega)
    by_cases he : mr.idx.val[j.val] = p
    · split at h
      swap; · contradiction
      have hjk : j < alloc.vec.Vec.len mr.keys := (lt_len _ _).mpr (by omega)
      rw [ite_eq_left hjk, index_ok mr.keys j (by omega), bind_ok] at h
      simp only [ok.injEq] at h; subst h
      exact ⟨j.val, hjl, he, rfl⟩
    · split at h
      · contradiction
      rw [hj2, bind_ok] at h
      have := ih j2 (by omega) (by omega) h
      cases r with
      | some kk => exact this
      | none =>
        intro i hi h1
        rcases Nat.lt_or_eq_of_le h1 with h1 | h1
        · exact this i hi (by omega)
        · subst h1; exact he

/-- The first occurrences of `ks` are the positions `keepFirst` keeps. -/
theorem keepFirst_iff (ks : List String) (p : Nat) (hp : p < ks.length) :
    ((keepFirst [] ks)[p]? = some (some ks[p])) ↔ ∀ j < p, ks[j]? ≠ some ks[p] := by
  constructor
  · intro h; exact (DecodeLits.keepFirst_some [] ks p ks[p] h).2.2
  · intro h; exact DecodeLits.keepFirst_first [] ks p ks[p] (by simp [hp]) (by simp) h

theorem keepFirst_get (ks : List String) (p : Nat) (hp : p < ks.length) :
    (keepFirst [] ks)[p]? = some (some ks[p]) ∨ (keepFirst [] ks)[p]? = some none := by
  have hl := DecodeLits.length_keepFirst [] ks
  rcases h : (keepFirst [] ks)[p]? with _ | o
  · rw [List.getElem?_eq_none_iff] at h; omega
  · rcases o with _ | s
    · exact .inr rfl
    · have := DecodeLits.keepFirst_some [] ks p s h
      have e : s = ks[p] := by
        have := this.1; rw [List.getElem?_eq_getElem hp] at this; simp at this; exact this.symm
      subst e; exact .inl rfl

theorem keptOf_eq {β : Type} (l : List (Option String × β)) :
    keptOf l = l.filterMap (fun p => p.1.map (·, p.2)) := by
  unfold keptOf; apply List.filterMap_congr; intro x _; obtain ⟨a, b⟩ := x; rfl

theorem recKeys_of_mkRecW (hplat : System.Platform.numBits = 64) {m : term.Mem} {ks : List String}
    {mk : prog.MkRec}
    (hW : MkRecW ks mk m.li) : RecKeys m mk (keepFirst [] ks) := by
  obtain ⟨hn, hR⟩ := hW
  have hR0 := hR m.st m.rq (alloc.vec.Vec.new _)
  have hlen := hR0.len
  have hlen' : mk.idx.val.length = mk.keys.val.length := by
    simpa [alloc.vec.Vec.length] using hlen
  have hkl := DecodeLits.length_keepFirst [] ks
  refine ⟨by rw [hn, hkl], ?_, ?_, ?_⟩
  · unfold fold.mkrec_ok
    have : alloc.vec.Vec.len mk.keys = alloc.vec.Vec.len mk.idx := by
      rw [UScalar.eq_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.len_val]
      simp [alloc.vec.Vec.length, hlen]
    rw [ite_eq_left this]
    exact idx_below_loop_ok mk (fun i hi => by rw [hn]; exact hR0.lt i hi) _ 0#usize rfl (by simp)
  · intro p hp r hr
    have hp' : p.val < ks.length := by omega
    have := key_at_loop_ok mk hlen' p _ 0#usize rfl (by simp) hr
    cases r with
    | some kk =>
      obtain ⟨i, hi, hip, hik⟩ := this
      have hfirst := hR0.first i hi
      have hkf : (keepFirst [] ks)[p.val]? = some (some ks[p.val]) := by
        apply (keepFirst_iff ks p.val hp').mpr
        intro j hj e
        rw [hip] at hfirst
        apply hfirst j hj
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, e,
          List.getElem?_eq_getElem hp']
      rw [List.getElem?_eq_getElem (by omega)] at hkf
      simp only [Option.some.injEq] at hkf
      rw [hkf]
      intro wk
      have hk := (hR m.st m.rq wk).key i (by rw [← hlen']; exact hi) hi
      rw [hip, hik] at hk
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hp'] at hk
      exact hk.mcorr
    | none =>
      rcases keepFirst_get ks p.val hp' with hkf | hkf
      · exfalso
        obtain ⟨i, hi, he⟩ := hR0.cover p.val hp'
        have hfi := hR0.first i hi
        have hip := (keepFirst_iff ks p.val hp').mp hkf
        have hil : (mk.idx.val[i]).val < ks.length := hR0.lt i hi
        rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hp'] at he
        simp only [Option.getD_some] at he
        rcases Nat.lt_trichotomy (mk.idx.val[i]).val p.val with hlt | heq | hgt
        · exact hip _ hlt (by rw [List.getElem?_eq_getElem hil, he])
        · exact this i hi (by simp) (UScalar.eq_of_val_eq heq)
        · apply hfi p.val hgt
          rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
            List.getElem?_eq_getElem hil, List.getElem?_eq_getElem hp']
          simp [he]
      · rw [List.getElem?_eq_getElem (by omega)] at hkf
        simp only [Option.some.injEq] at hkf
        rw [hkf]; trivial
  · intro wk cs vs' hvl hcs hcan f wk' h
    unfold fold.build_record at h
    obtain ⟨⟨r, wk1, fields⟩, hr, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨f1, hf1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have hcl := hcs.length_eq
    have := spec_ok_imp (op_mkrec_spec hplat m.st m.rq m.li wk cs 0#usize
      (alloc.vec.Vec.len cs) mk (alloc.vec.Vec.new _) (ks := ks) (vs := vs') (by simp) (by simp)
      (by rw [hvl, hkl])
      (by simp only [CellsO, alloc.vec.Vec.len_val, alloc.vec.Vec.length]; simpa using hcs)
      (hR m.st m.rq wk)) hr
    obtain ⟨xs, hxs, hok, herr⟩ := this
    refine ⟨xs, hxs, ?_⟩
    have hmk : Map.make (ks.zip vs') = Map.make (keptOf ((keepFirst [] ks).zip vs')) := by
      rw [keptOf_eq]; exact Cedarz.Thm.make_keepFirst (by omega)
    unfold fold.of_cell at hf1
    rcases r with c | e
    · simp only [ok.injEq] at hf1; subst hf1
      simp only [RecOut]
      rw [← hmk]; exact hok c rfl
    · obtain rfl := herr e rfl
      simp only [fold.of_stop, ok.injEq] at hf1
      subst hf1; trivial

/-! ### Instructions -/

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l : List α} {u : List β}, List.Forall₂ R l u → (∀ a b, a ∈ l → R a b → S a b) →
      List.Forall₂ S l u
  | _, _, .nil, _ => .nil
  | _, _, .cons h1 h2, h => .cons (h _ _ (by simp) h1)
      (forall₂_imp_mem h2 (fun a b ha hr => h a b (by simp [ha]) hr))

theorem forall₂_bytesR : ∀ {chain : List (alloc.vec.Vec Std.U8)} {names : List String},
    chain.map (fun x => x.val.map toU8) = names.map utf8 → List.Forall₂ BytesR chain names
  | [], [], _ => .nil
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | c :: chain, n :: names, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_bytesR h.2)

/-- A literal of the table, read from the Lean arena and from memory. -/
theorem litAt_of {m : term.Mem} {A : Cedarx.Packed.Arena} {lits : Array Lit}
    {refs : Array Cedarx.Packed.Ref} (hlits : Cedarx.Simulate.LitsRel A lits refs)
    {la : Array UInt32}
    (henv : ∀ wk, Decode.LitsEnv (memOf m wk) lits la) {l : Nat} {lit : Lit} (hl : lits[l]? = some lit)
    {t8 : Std.U8} (ht : toU8 t8 = valTag (Cedarx.Simulate.litValue lit)) {a : Std.U32}
    (ha : la[l]? = some (toU32 a)) :
    LitAt m A (Cedarz.Thm.litTag lit) refs[l]! t8 a := by
  refine ⟨_, Cedarz.Thm.litOfRef_ok hlits hl, litValue_canonical lit, fun wk => ?_⟩
  obtain ⟨a', ha', hm⟩ := henv wk l lit hl
  rw [ha] at ha'; simp only [Option.some.injEq] at ha'; subst ha'
  have := spec_ok_imp (cref_ocorr (memOf m wk) t8 a _ ht (litValue_tag lit).1 (litValue_tag lit).2 hm)
    (cref_ok t8 a)
  exact this

theorem instrR_of_opRel (hplat : System.Platform.numBits = 64) {m : term.Mem} {lits : Array Lit}
    (hlits : Cedarx.Simulate.LitsRel (seedLits lits).1 lits (seedLits lits).2)
    (henv : ∀ wk, Decode.LitsEnv (memOf m wk) lits (DecodeInstr.litAddrs (seedLits lits).2))
    {i : Instr} (hk : Decode.LitKind lits i) {op : prog.Op}
    (hop : OpRel m.li (DecodeInstr.litAddrs (seedLits lits).2) i op) :
    InstrR m (seedLits lits).1 (toPInstr (seedLits lits).2 i) op := by
  cases hop with
  | pushBool b => exact .pshbol b
  | pushInt k => exact .pshint k
  | pushNum kd t k ht => simp only [toPInstr]; rw [← ht]; exact .pshnum t k
  | pushStr l a ha =>
    obtain ⟨s, hs⟩ := hk
    exact .pshref _ _ _ a (litAt_of hlits henv hs (by simp [Cedarx.Simulate.litValue, valTag,
      toU8_TAG_STR]) ha)
  | pushUid l a ha =>
    obtain ⟨u, hu⟩ := hk
    exact .pshref _ _ _ a (litAt_of hlits henv hu (by simp [Cedarx.Simulate.litValue, valTag,
      toU8_TAG_UID]) ha)
  | pushIp l a ha =>
    obtain ⟨n, hn⟩ := hk
    exact .pshref _ _ _ a (litAt_of hlits henv hn (by simp [Cedarx.Simulate.litValue, valTag,
      toU8_TAG_IP]) ha)
  | loadVar v => exact .ldvar v
  | raise e => exact .errhlt e
  | jmp t => exact .jmpalw t
  | jmpIfFalse t => exact .jmpfal t
  | jmpIfTrue t => exact .jmptru t
  | jmpAct tbl rt rd hF hS =>
    refine .jmpact _ rt rd ?_
    simp only [List.forall₂_map_left_iff]
    refine forall₂_imp_mem hF (fun e r he h => ⟨h.2.1, ?_⟩)
    obtain ⟨u, hu⟩ := hk e he
    exact litAt_of hlits henv hu (by simp [Cedarx.Simulate.litValue, valTag, toU8_TAG_UID]) h.1
  | jmpUid v tbl rt rd _ hF hS =>
    refine .jmpuid v _ rt rd ?_
    simp only [List.forall₂_map_left_iff]
    refine forall₂_imp_mem hF (fun e r he h => ⟨h.2.1, ?_⟩)
    obtain ⟨u, hu⟩ := hk e he
    exact litAt_of hlits henv hu (by simp [Cedarx.Simulate.litValue, valTag, toU8_TAG_UID]) h.1
  | ret => exact .retval
  | not => exact .notbol
  | neg => exact .negint
  | isEmpty => exact .isempt
  | isType ety bs h => exact .istype _ bs h
  | like p pat h => exact .strlik p pat h
  | eq => exact .eqcell
  | less => exact .lssint
  | lessEq => exact .leqint
  | add => exact .addint
  | sub => exact .subint
  | mul => exact .mulint
  | mem => exact .inuids
  | contains => exact .setcon
  | containsAll => exact .setall
  | containsAny => exact .setany
  | hasTag => exact .hastag
  | getTag => exact .gettag
  | getAttr a h bs g hb => exact .getatr a _ bs g hb
  | hasAttr a bs hb => exact .hasatr a bs hb
  | hasAttrs a as' chain h => exact .hasatc a as' chain (forall₂_bytesR h)
  | mkSet n => exact .mkset n
  | mkRecord ks mk h => exact .mkrec _ mk (recKeys_of_mkRecW hplat h)
  | decimalLt => exact .declss
  | decimalLe => exact .decleq
  | decimalGt => exact .decgtr
  | decimalGe => exact .decgeq
  | offset => exact .dtoffs
  | durationSince => exact .dtsinc
  | toMilliseconds => exact .dumsec
  | toSeconds => exact .dusecs
  | toMinutes => exact .dumins
  | toHours => exact .duhour
  | toDays => exact .dudays
  | toTime => exact .dttime
  | toDate => exact .dtdate
  | isIpv4 => exact .ipisv4
  | isIpv6 => exact .ipisv6
  | isLoopback => exact .iploop
  | isMulticast => exact .ipmcst
  | isInRange n => exact .iprnge n
  | setRes k => exact .setres k
  | setErr k => exact .seterr k
  | tryBeg t => exact .trybeg t
  | tryEnd => exact .tryend
  | pick d => exact .pickst d
  | dup k => exact .dupcel k
  | nip => exact .nipcel
  | halt => exact .haltpg

/-- The decoded program and the packed Lean program. -/
theorem progR_of_ok (hplat : System.Platform.numBits = 64) {m : term.Mem} {cp : CompiledProg}
    {rp : prog.Program} (hok : Artifact.ProgOK cp rp) (hli : m.li = rp.lits)
    (hk : ∀ i ∈ cp.instrs.toList, Decode.LitKind cp.lits i)
    (hfits : (seedLits cp.lits).1.data.size < UInt32.size) {C : Cedarz.Ctx}
    (hCp : C.prog = (toPackedProg cp).1) (hCa : C.arena = (toPackedProg cp).2) :
    ProgR m C rp := by
  obtain ⟨-, hsim, henv⟩ := hok
  have hlits := Cedarx.Simulate.seedLits_lits cp.lits hfits
  have henv' : ∀ wk, Decode.LitsEnv (memOf m wk) cp.lits (DecodeInstr.litAddrs (seedLits cp.lits).2) := by
    intro wk; have := henv m.st m.rq wk; rw [← hli] at this; exact this
  refine ⟨?_, fun pc h1 h2 => ?_⟩
  · rw [hCp]; simp [toPackedProg, hsim.size]
  · have h1' : pc < cp.instrs.size := by rw [hCp] at h1; simpa [toPackedProg] using h1
    have hop := hsim.ops pc cp.instrs[pc] rp.ops.val[pc] (by simp [h1']) (by simp [h2])
    have hI := instrR_of_opRel hplat hlits henv' (hk cp.instrs[pc] (by simp)) (by rw [hli]; exact hop)
    have e : C.prog[pc] = toPInstr (seedLits cp.lits).2 cp.instrs[pc] := by
      simp only [hCp, toPackedProg]; simp
    rw [e, hCa]
    exact hI

/-! ### The end-to-end statement -/

section Main
variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-- **Soundness of the Rust symbolic VM**, for every `Index` instance that meets `IndexSpec`. `prog`
    is the program decoded from the compiled policy set of `cp` (`ProgOK`), and the Rust partial
    input decodes to the Lean one (`CtxR`). If `run_sym` returns leaves, they decode to the leaves
    of `runSym`, and for a concrete input consistent with the partial one on which the program
    machine ends with an outcome `o` other than a fault: some leaf's guard holds, and every leaf
    whose guard holds evaluates to `o`. -/
theorem run_sym_sound (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
    {cp : CompiledProg} {prog : prog.Program} (hok : Artifact.ProgOK cp prog)
    (hk : ∀ i ∈ cp.instrs.toList, Decode.LitKind cp.lits i)
    (hfits : (seedLits cp.lits).1.data.size < UInt32.size)
    (hlen : prog.ops.val.length ≤ (Usize.max - 16) / 4)
    {nres : Std.Usize} (hn : nres.val = cp.nres) {m : term.Mem} (hli : m.li = prog.lits)
    {store : input.PStore I} {req : input.PRequest} {terms : term.Terms I}
    {pst : Cedarz.PStore} {preq : Cedarz.PRequest}
    (hA : ArenaOK inst view m (alloc.vec.Vec.new Std.U8) terms)
    (hctx : CtxR view m ⟨prog, m, store, req⟩ ⟨(toPackedProg cp).1, (toPackedProg cp).2, pst, preq⟩
      (memOf m (alloc.vec.Vec.new Std.U8)) terms.nodes.val)
    {r : vm.Run I} (h : vm.run_sym inst prog nres m store req terms = ok r)
    {ls : alloc.vec.Vec vm.Leaf} (hls : r.leaves = some ls)
    (req' : Request) (es : Entities) (σ : Nat → Value) (hcons : Cedarz.Thm.Consistent σ es preq pst req')
    {fuel : Nat} {o : Cedarx.ProgSem.POut} (hexec : Cedarx.ProgSem.prun fuel cp req' es = o)
    (hf : o ≠ .fault) (ho : o ≠ .outOfFuel) :
    ∃ Ls, List.Forall₂ (LeafR (memOf m r.wk) r.terms.nodes.val) ls.val Ls ∧
      (∃ l ∈ Ls, l.Holds σ es) ∧ (∀ l ∈ Ls, l.Holds σ es → l.evalOut σ es = o) := by
  have hP := progR_of_ok hplat (C := ⟨(toPackedProg cp).1, (toPackedProg cp).2, pst, preq⟩) hok hli
    hk hfits rfl rfl
  obtain ⟨Ls, hLs, hrel⟩ := run_sym_ok hplat hS hA hctx hP hlen h hls
  rw [hn] at hLs
  exact ⟨Ls, hrel, Cedarz.Thm.runSym_sound cp req' es σ preq pst hfits hcons hLs hexec hf ho⟩

end Main

end CedarzProofs
