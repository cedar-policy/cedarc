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

import KernelProofs.SliceRust

/-!
# Slicing: the sliced program simulates the original

Design `docs/SLICING_DESIGN.md` §7.3. From what `slice_program` returned
(`SliceRust.SliceFacts`) and the facts about the decoded program (`ProgSim`, `WfP`, the literals),
this file builds the two abstract programs of `SliceAbs`:

* `c1`, the original program with the rewritten instructions (`rewrite_correct`): it pairs with
  the rewritten Rust instructions (`ProgSim`), satisfies `AbsRewrite` for the fixed request, and
  `verify`'s heights still hold for it (`WfP`);
* `c'`, the instructions of `c1` that pass 1 marked, renumbered (`compact_correct`): it pairs with
  the sliced Rust program, satisfies `CompactHyp`, and the sliced program is `WfP`.

`slice_run` then states the run: a run of the original program on a request that agrees with the
fixed one, and whose entities give each fixed entity no ancestor among the UID literals outside its
pinned ancestors (`PinP`), is reproduced by the sliced program at the same fuel, with the slots of
the kept policies in their new positions, and the other slots 0.

`PinR rq0 pin Pv`: the pinned addresses of each variable `v` hold the UIDs `Pv v` in the fixed
request `rq0`. It is needed only with `pin.hier`; without it no `in` window is rewritten.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs.SliceLink

open KernelProofs KernelProofs.SliceRust KernelProofs.SliceAbs

/-- The variables that `fx` fixes, as a predicate on Cedar's variables. -/
def FixP (fx : slice.SliceFix) : Var → Prop
  | .principal => fx.principal = true
  | .action => fx.action = true
  | .resource => fx.resource = true
  | .context => False

theorem fixP_of {fx : slice.SliceFix} {v : prog.Var} (h : fixedB fx v = true) : FixP fx (toVar v) := by
  cases v <;> simp_all [fixedB, FixP, toVar]

/-- The inverse of `toVar`. -/
def ofVar : Var → prog.Var
  | .principal => .Principal
  | .action => .Action
  | .resource => .Resource
  | .context => .Context

@[simp] theorem ofVar_toVar (v : prog.Var) : ofVar (toVar v) = v := by cases v <;> rfl

/-- The pinned addresses of each variable other than the context hold the UIDs `Pv v` in the
    fixed request `rq0`. -/
def PinR (rq0 : alloc.vec.Vec Std.U8) (pin : slice.Pin) (Pv : prog.Var → List EntityUID) : Prop :=
  ∀ v, v ≠ .Context → (pinL pin v).length = (Pv v).length ∧
    ∀ k (hk : k < (Pv v).length) (st li wk : alloc.vec.Vec Std.U8),
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID (Pv v)[k])) (toU32 (pinL pin v).val[k]!)

/-- The pinned ancestors of the variable `v`, as `SliceAbs.AbsRewrite` reads them: every UID when
    the hierarchy is not pinned. -/
def PinP (hier : Bool) (Pv : prog.Var → List EntityUID) (v : Var) (u : EntityUID) : Prop :=
  hier = false ∨ u ∈ Pv (ofVar v)

theorem fixed_ne_context {fx : slice.SliceFix} {v : prog.Var} (h : fixedB fx v = true) :
    v ≠ .Context := by
  rintro rfl; simp [fixedB] at h

theorem opRel_in {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr}
    (h : OpRel li la i .In) : i = .mem := by
  cases h; rfl

theorem opRel_mkSet {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {m : Std.U32}
    (h : OpRel li la i (.MkSet m)) : i = .mkSet m.val := by
  cases h; rfl

/-- A list with one element for each `k < n`. -/
theorem list_of_choice {α : Type} {n : Nat} {Q : Nat → α → Prop} (h : ∀ k < n, ∃ a, Q k a) :
    ∃ l : List α, l.length = n ∧ ∀ k (hk : k < l.length), Q k l[k] := by
  induction n with
  | zero => exact ⟨[], rfl, fun k hk => by simp at hk⟩
  | succ n ih =>
    obtain ⟨l, hl, hq⟩ := ih (fun k hk => h k (by omega))
    obtain ⟨a, ha⟩ := h n (by omega)
    refine ⟨l ++ [a], by simp [hl], fun k hk => ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_ge k l.length with h1 | h1
    · rw [List.getElem_append_left h1]; exact hq k h1
    · have : k = l.length := by omega
      subst this
      rw [List.getElem_append_right (by omega)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rw [← hl] at ha; exact ha

/-! ### `OpRel` inversions -/

theorem opRel_loadVar {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {v : prog.Var}
    (h : OpRel li la i (.LoadVar v)) : i = .loadVar (toVar v) := by
  cases h; rfl

theorem opRel_eq {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr}
    (h : OpRel li la i .Eq) : i = .eq := by
  cases h; rfl

theorem opRel_jmpFalse {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {t : Std.U32}
    (h : OpRel li la i (.JmpFalse t)) : i = .jmpIfFalse t.val := by
  cases h; rfl

theorem opRel_pushBool {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {b : Bool}
    (h : OpRel li la i (.PushBool b)) : i = .pushBool b := by
  cases h; rfl

theorem opRel_jmpTrue {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {t : Std.U32}
    (h : OpRel li la i (.JmpTrue t)) : i = .jmpIfTrue t.val := by
  cases h; rfl

theorem opRel_pushUid {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {r : Std.U32}
    (h : OpRel li la i (.PushRef mem.TAG_UID r)) : ∃ l, i = .pushUid l ∧ la[l]? = some (toU32 r) := by
  generalize ho : prog.Op.PushRef mem.TAG_UID r = op at h
  cases h <;> simp only [prog.Op.PushRef.injEq, reduceCtorEq] at ho
  · exact absurd ho.1 (by simp [mem.TAG_STR, mem.TAG_UID])
  · rename_i l a hl; obtain ⟨-, rfl⟩ := ho; exact ⟨l, rfl, hl⟩
  · exact absurd ho.1 (by simp [mem.TAG_IP, mem.TAG_UID])

/-! ### The rewritten program `c1` -/

open Classical in
/-- Instruction `i` of `c1`: the instruction of `c`, or `jmp t` where pass 1 wrote `Jmp t`. -/
noncomputable def rwI (cis : Array Instr) (ops0 ops1 : List prog.Op) (i : Nat) : Instr :=
  if ops1[i]? = ops0[i]? then cis[i]! else
    match ops1[i]? with
    | some (.Jmp t) => .jmp t.val
    | _ => cis[i]!

/-- The program `c1`. -/
noncomputable def c1Of (c : Compiled) (ops0 ops1 : List prog.Op) : Compiled :=
  ⟨((List.range c.instrs.size).map (rwI c.instrs ops0 ops1)).toArray, c.lits⟩

theorem c1_get (c : Compiled) (ops0 ops1 : List prog.Op) (i : Nat) :
    (c1Of c ops0 ops1).instrs[i]? =
      if i < c.instrs.size then some (rwI c.instrs ops0 ops1 i) else none := by
  simp only [c1Of, List.getElem?_toArray, List.getElem?_map]
  split
  · rename_i h; rw [List.getElem?_range h]; rfl
  · rename_i h; rw [List.getElem?_eq_none (by simp; omega)]; rfl

theorem c1_size (c : Compiled) (ops0 ops1 : List prog.Op) :
    (c1Of c ops0 ops1).instrs.size = c.instrs.size := by
  simp [c1Of]

theorem opRel_jmpAct {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr}
    {rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)} {rd : Std.U32}
    (h : OpRel li la i (.JmpAct rt rd)) : ∃ tbl, i = .jmpAct .action tbl rd.val ∧
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt.val ∧ JmpAct.TblSorted li rt.val := by
  cases h; rename_i tbl hF hS; exact ⟨tbl, rfl, hF, hS⟩

theorem opRel_jmpUid {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {v : prog.Var}
    {rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)} {rd : Std.U32}
    (h : OpRel li la i (.JmpUid v rt rd)) : (v = .Principal ∨ v = .Resource) ∧
      ∃ tbl, i = .jmpAct (toVar v) tbl rd.val ∧
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt.val ∧ JmpAct.TblSorted li rt.val := by
  cases h; rename_i tbl hv hF hS; exact ⟨hv, tbl, rfl, hF, hS⟩

theorem actTarget_some {lits : Array Lit} {a : EntityUID} :
    ∀ {tbl : List (Nat × Nat)} (d : Nat), (∀ e ∈ tbl, ∃ u, lits[e.1]? = some (.uid u)) →
      ∃ t, InstrSem.actTarget lits a tbl d = some t
  | [], d, _ => ⟨d, rfl⟩
  | (l, t) :: tbl, d, h => by
    obtain ⟨u, hu⟩ := h (l, t) (by simp)
    simp only [InstrSem.actTarget, hu]
    split
    · exact ⟨t, rfl⟩
    · exact actTarget_some d (fun e he => h e (by simp [he]))

/-- The request `req0` packed in `rq0`: the cell of a fixed variable holds its UID. -/
theorem fixed_var_ocorr {rq0 : alloc.vec.Vec Std.U8} {req0 : Request} {vars0 : exec.Vars}
    (hR0 : Pack.ReqR rq0 req0 vars0) {fx : slice.SliceFix} {v : prog.Var} (hv : fixedB fx v = true)
    (st li wk : alloc.vec.Vec Std.U8) :
    ∃ a0, varUid req0 (toVar v) = some a0 ∧
      OCorr (Mem.ofVecs st rq0 li wk) (.prim (.entityUID a0)) (toU32 (varAddr vars0 v)) := by
  cases v
  · exact ⟨_, rfl, hR0.principal st li wk⟩
  · exact ⟨_, rfl, hR0.action st li wk⟩
  · exact ⟨_, rfl, hR0.resource st li wk⟩
  · simp [fixedB] at hv

theorem cref_uid_cellO {m : Mem} {u : EntityUID} {a : Std.U32} {c : prog.Cell}
    (h : OCorr m (.prim (.entityUID u)) (toU32 a)) (hc : exec.cref mem.TAG_UID a = ok c) :
    CellO m (.prim (.entityUID u)) c :=
  ok_of_spec (cref_ocorr _ _ a _ (by simp [valTag, mem.TAG_UID]; rfl)
    (by simp only [valTag]; decide) (by simp only [valTag]; decide) h) hc

/-- The rewritten program pairs with the rewritten Rust instructions. -/
theorem rewrite_progSim {c : Compiled} {p : prog.Program} {la : Array UInt32} (hprog : ProgSim c p la)
    {lits rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars} {pin : slice.Pin} {fx : slice.SliceFix}
    {ops1 : alloc.vec.Vec prog.Op} (hl : ops1.length = p.ops.length)
    (hrw : ∀ q, RwAt lits rq0 vars0 pin fx p.ops.val ops1.val q) :
    ProgSim (c1Of c p.ops.val ops1.val) { p with ops := ops1 } la := by
  refine ⟨by rw [c1_size, hprog.size]; exact hl.symm, fun pc i op hi hop => ?_⟩
  simp only at hop ⊢
  rw [c1_get] at hi
  split at hi
  · rename_i hpc
    cases hi
    have hci : c.instrs[pc]? = some c.instrs[pc]! := by
      rw [getElem!_pos c.instrs pc hpc]; exact Array.getElem?_eq_getElem hpc
    unfold rwI
    split
    · rename_i he
      exact hprog.ops pc _ op hci (he ▸ hop)
    · rename_i hne
      rcases hrw pc with h | ⟨t, h1, _⟩
      · exact absurd h hne
      · rw [hop] at h1; cases h1; rw [hop]; exact .jmp t
  · cases hi

/-- The facts about the decoded program that the slicing proofs use (`ProgOK` and the literal
    kinds). -/
structure DecOK (c : Compiled) (p : prog.Program) (la : Array UInt32) : Prop where
  wf    : Heights.WfP p
  sim   : ProgSim c p la
  lits  : ∀ st rq wk : alloc.vec.Vec Std.U8, Decode.LitsEnv (Mem.ofVecs st rq p.lits wk) c.lits la
  kinds : ∀ i ∈ c.instrs.toList, Decode.LitKind c.lits i

theorem DecOK.instr {c : Compiled} {p : prog.Program} {la : Array UInt32} (h : DecOK c p la)
    {i : Nat} {op : prog.Op} (hop : p.ops.val[i]? = some op) :
    ∃ ci, c.instrs[i]? = some ci ∧ OpRel p.lits la ci op ∧ Decode.LitKind c.lits ci := by
  have hi : i < c.instrs.size := by
    rw [h.sim.size]; exact (List.getElem?_eq_some_iff.1 hop).1
  refine ⟨c.instrs[i], Array.getElem?_eq_getElem hi, h.sim.ops i _ op (Array.getElem?_eq_getElem hi) hop,
    h.kinds _ (by simp)⟩

theorem getD_of_lt {l : List prog.Op} {i : Nat} (h : i < l.length) : l[i]? = some l[i]! := by
  rw [getElem!_pos l i h]; exact List.getElem?_eq_getElem h

/-- The `in` window of `InWinOK` is the window `InWin` of `SliceAbs` on the abstract program,
    with UIDs that are neither the fixed one nor pinned ancestors. -/
theorem inWin_abs (hplat : System.Platform.numBits = 64) {c : Compiled} {p : prog.Program}
    {la : Array UInt32} (hd : DecOK c p la)
    {rq0 : alloc.vec.Vec Std.U8} {req0 : Request} {vars0 : exec.Vars} (hR0 : Pack.ReqR rq0 req0 vars0)
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} (hpin : pin.hier = true → PinR rq0 pin Pv)
    {fx : slice.SliceFix} {i : Nat} {t : Std.U32} (h : InWinOK p.lits rq0 vars0 pin fx p.ops.val i t)
    (req : Request) (es : Entities) :
    ∃ v a0 us, FixP fx v ∧ varUid req0 v = some a0 ∧ (∀ u ∈ us, a0 ≠ u ∧ ¬ PinP pin.hier Pv v u) ∧
      InWin (InstrSem.Env.of c req es) i v us t.val := by
  obtain ⟨hh, v, n, e0, hfx, hn, hpush, hshape⟩ := h
  have hLL : p.ops.length = p.ops.val.length := rfl
  have hlen : i + n + 2 < p.ops.length := by
    rcases hshape with ⟨rfl, a, -⟩ | ⟨a, -⟩ <;> omega
  have g : ∀ k, k ≤ n + 2 → p.ops.val[i + k]? = some p.ops.val[i + k]! :=
    fun k hk => getD_of_lt (by omega)
  obtain ⟨a0, hva, hoc⟩ := fixed_var_ocorr hR0 hfx (alloc.vec.Vec.new Std.U8) p.lits
    (alloc.vec.Vec.new Std.U8)
  have hPR := hpin hh (v) (fixed_ne_context hfx)
  -- the UIDs pushed
  have hus : ∀ k < n, ∃ u, ∃ l, c.instrs[i + 1 + k]? = some (.pushUid l) ∧ c.lits[l]? = some (.uid u) ∧
      a0 ≠ u ∧ u ∉ Pv v := by
    intro k hk
    obtain ⟨gk, hgk, hnh⟩ := hpush k hk
    obtain ⟨ci, hci, hr, hkk⟩ := hd.instr (g (1 + k) (by omega))
    rw [show i + (1 + k) = i + 1 + k by omega] at hci hr
    rw [hgk] at hr
    obtain ⟨l, rfl, hla⟩ := opRel_pushUid hr
    obtain ⟨u, hu⟩ := hkk
    obtain ⟨a, ha, hoa⟩ := hd.lits (alloc.vec.Vec.new Std.U8) rq0 (alloc.vec.Vec.new Std.U8) l _ hu
    rw [hla] at ha; cases ha
    have hC2 := fun {c2} (hc2 : exec.cref mem.TAG_UID gk = ok c2) => cref_uid_cellO hoa hc2
    refine ⟨u, l, hci, hu, ?_, ?_⟩
    · obtain ⟨c1, c2, hc1, hc2, hceq⟩ := hnh.1
      have hEq := ok_of_spec (cell_eq_corr _ _ _ _ hplat (canonical_prim _) (canonical_prim _)
        (cref_uid_cellO hoc hc1) (hC2 hc2)) hceq
      exact fun e => by subst e; simp at hEq
    · intro hmem
      obtain ⟨m, hm, hmu⟩ := List.getElem_of_mem hmem
      have hmL : m < (pinL pin v).length := by rw [hPR.1]; exact hm
      obtain ⟨c1, c2, hc1, hc2, hceq⟩ := hnh.2 m hmL
      have hom := hPR.2 m hm (alloc.vec.Vec.new Std.U8) p.lits (alloc.vec.Vec.new Std.U8)
      have hEq := ok_of_spec (cell_eq_corr _ _ _ _ hplat (canonical_prim _) (canonical_prim _)
        (cref_uid_cellO hom hc1) (hC2 hc2)) hceq
      rw [hmu] at hEq; simp at hEq
  obtain ⟨us, hl, hq⟩ := list_of_choice hus
  refine ⟨toVar v, a0, us, fixP_of hfx, hva, fun u hu => ?_, ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
    obtain ⟨l, -, -, hne, hnp⟩ := hq k hk
    refine ⟨hne, fun hP => ?_⟩
    rcases hP with hP | hP
    · rw [hh] at hP; cases hP
    · simp only [ofVar_toVar] at hP; exact hnp hP
  obtain ⟨ci0, hi0, hr0, -⟩ := hd.instr (g 0 (by omega))
  simp only [Nat.add_zero] at hr0 hi0
  rw [e0] at hr0
  have q0 := opRel_loadVar hr0
  subst q0
  refine ⟨?_, by simpa [InstrSem.Env.of] using hi0, fun k hk => ?_, ?_⟩
  · intro he; rw [he] at hl; simp at hl; omega
  · obtain ⟨l, h1, h2, -⟩ := hq k hk
    exact ⟨l, by simpa [InstrSem.Env.of] using h1, by simpa [InstrSem.Env.of] using h2⟩
  · rcases hshape with ⟨rfl, hlt, e2, e3⟩ | ⟨hlt, ⟨m, e1, hm⟩, e2, e3⟩
    · obtain ⟨ci2, hi2, hr2, -⟩ := hd.instr (g 2 (by omega))
      obtain ⟨ci3, hi3, hr3, -⟩ := hd.instr (getD_of_lt (show i + 3 < p.ops.val.length by omega))
      rw [e2] at hr2; rw [e3] at hr3
      have q2 := opRel_in hr2
      have q3 := opRel_jmpFalse hr3
      subst q2 q3
      exact .inl ⟨hl, by simpa [InstrSem.Env.of] using hi2, by simpa [InstrSem.Env.of] using hi3⟩
    · obtain ⟨ci1, hi1, hr1, -⟩ := hd.instr (getD_of_lt (show i + n + 1 < p.ops.val.length by omega))
      obtain ⟨ci2, hi2, hr2, -⟩ := hd.instr (getD_of_lt (show i + n + 2 < p.ops.val.length by omega))
      obtain ⟨ci3, hi3, hr3, -⟩ := hd.instr (getD_of_lt (show i + n + 3 < p.ops.val.length by omega))
      rw [e1] at hr1; rw [e2] at hr2; rw [e3] at hr3
      have q1 := opRel_mkSet hr1
      have q2 := opRel_in hr2
      have q3 := opRel_jmpFalse hr3
      subst q1 q2 q3
      refine .inr ⟨?_, ?_, ?_⟩
      · rw [hl]; rw [hm] at hi1; simpa [InstrSem.Env.of] using hi1
      · rw [hl]; simpa [InstrSem.Env.of] using hi2
      · rw [hl]; simpa [InstrSem.Env.of] using hi3

/-- The rewrite of pass 1 is the abstract rewrite of `SliceAbs` for the fixed request and the
    pinned ancestors `PinP pin.hier Pv`. -/
theorem rewrite_abs (hplat : System.Platform.numBits = 64) {c : Compiled} {p : prog.Program}
    {la : Array UInt32} (hd : DecOK c p la)
    {rq0 : alloc.vec.Vec Std.U8} {req0 : Request} {vars0 : exec.Vars} (hR0 : Pack.ReqR rq0 req0 vars0)
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} (hpin : pin.hier = true → PinR rq0 pin Pv)
    {fx : slice.SliceFix} {ops1 : alloc.vec.Vec prog.Op} (hl : ops1.length = p.ops.length)
    (hrw : ∀ q, RwAt p.lits rq0 vars0 pin fx p.ops.val ops1.val q) (req : Request) (es : Entities) :
    AbsRewrite (FixP fx) (PinP pin.hier Pv) req0 (InstrSem.Env.of c req es)
      (InstrSem.Env.of (c1Of c p.ops.val ops1.val) req es) := by
  refine ⟨rfl, rfl, rfl, c1_size c _ _, fun i => ?_⟩
  simp only [InstrSem.Env.of]
  rw [c1_get]
  split
  case isFalse hge =>
    left
    rw [Array.getElem?_eq_none (by omega)]
  case isTrue hlt =>
  unfold rwI
  split
  case isTrue he =>
    left
    rw [getElem!_pos c.instrs i hlt]; exact (Array.getElem?_eq_getElem hlt).symm
  case isFalse hne =>
  rcases hrw i with h | ⟨t, h1, hwin | htab | hinw | hfold⟩
  · exact absurd h hne
  · -- the window
    right; left
    rw [h1]; simp only
    obtain ⟨hlen, v, r, e0, hfx, e1, e2, e3, c1, c2, hc1, hc2, hceq⟩ := hwin
    have g : ∀ k, k ≤ 3 → p.ops.val[i + k]? = some p.ops.val[i + k]! :=
      fun k hk => getD_of_lt (by omega)
    obtain ⟨ci0, hi0, hr0, -⟩ := hd.instr (g 0 (by omega))
    obtain ⟨ci1, hi1, hr1, hk1⟩ := hd.instr (g 1 (by omega))
    obtain ⟨ci2, hi2, hr2, -⟩ := hd.instr (g 2 (by omega))
    obtain ⟨ci3, hi3, hr3, -⟩ := hd.instr (g 3 (by omega))
    simp only [Nat.add_zero] at hr0 hi0
    rw [e0] at hr0; rw [e1] at hr1; rw [e2] at hr2; rw [e3] at hr3
    have q0 := opRel_loadVar hr0
    obtain ⟨l, q1, hla⟩ := opRel_pushUid hr1
    have q2 := opRel_eq hr2
    have q3 := opRel_jmpFalse hr3
    subst q0 q1 q2 q3
    obtain ⟨u, hu⟩ := hk1
    obtain ⟨a0, hva, hoc⟩ := fixed_var_ocorr hR0 hfx (alloc.vec.Vec.new Std.U8) p.lits
      (alloc.vec.Vec.new Std.U8)
    obtain ⟨a, ha, hoa⟩ := hd.lits (alloc.vec.Vec.new Std.U8) rq0 (alloc.vec.Vec.new Std.U8) l _ hu
    rw [hla] at ha; cases ha
    have hC1 := cref_uid_cellO hoc hc1
    have hC2 := cref_uid_cellO hoa hc2
    have hEq := ok_of_spec (cell_eq_corr _ _ _ _ hplat (canonical_prim _) (canonical_prim _) hC1 hC2) hceq
    have hne' : a0 ≠ u := fun e => by subst e; simp at hEq
    exact ⟨toVar v, a0, l, u, t.val, fixP_of hfx, hva, hu, hne', hi0, hi1, hi2, hi3, rfl⟩
  · -- the table jump
    right; right; left
    rw [h1]; simp only
    obtain ⟨hlt', htab⟩ := htab
    obtain ⟨ci, hci, hrc, hkc⟩ := hd.instr (getD_of_lt hlt')
    rcases htab with ⟨tbl, d, e0, hfa, hja⟩ | ⟨v, tbl, d, e0, hfv, hju⟩
    · rw [e0] at hrc
      obtain ⟨tb, rfl, hF, ks, hK, hP, hs⟩ := opRel_jmpAct hrc
      obtain ⟨t', ht'⟩ := actTarget_some (a := req0.action) d.val hkc
      have hra : MCorr (Mem.ofVecs (alloc.vec.Vec.new Std.U8) rq0 p.lits (alloc.vec.Vec.new Std.U8))
          (.prim (.entityUID req0.action)) (toU32 vars0.action) := (hR0.action _ _ _).mcorr
      have hr := ok_of_spec (JmpAct.jmp_act_spec hplat _ _ _ _ _ _ hra tbl d ks hK hP hs) hja
      have htv := JmpAct.jmp_target_eq hplat (hd.lits _ rq0 _) req0.action hra tb tbl d ks t' hF hK hs
        ht' t hr
      exact ⟨.action, req0.action, tb, d.val, t.val, hfa, rfl, htv ▸ ht', hci, rfl⟩
    · rw [e0] at hrc
      obtain ⟨hvpr, tb, rfl, hF, ks, hK, hP, hs⟩ := opRel_jmpUid hrc
      obtain ⟨a0, hva, hoc⟩ := fixed_var_ocorr hR0 hfv (alloc.vec.Vec.new Std.U8) p.lits
        (alloc.vec.Vec.new Std.U8)
      obtain ⟨t', ht'⟩ := actTarget_some (a := a0) d.val hkc
      have hra := hoc.mcorr
      have hav : (v = .Principal ∧ varAddr vars0 v = vars0.principal) ∨
          (v = .Resource ∧ varAddr vars0 v = vars0.resource) := by
        rcases hvpr with rfl | rfl <;> simp [varAddr]
      have hr := ok_of_spec (JmpAct.jmp_uid_spec hplat _ _ _ _ vars0 v _ hav a0 hra tbl d ks hK hP hs) hju
      have htv := JmpAct.jmp_target_eq hplat (hd.lits _ rq0 _) a0 hra tb tbl d ks t' hF hK hs ht' t hr
      exact ⟨toVar v, a0, tb, d.val, t.val, fixP_of hfv, hva, htv ▸ ht', hci, rfl⟩
  · -- the `in` window
    right; right; right; left
    rw [h1]; simp only
    obtain ⟨v, a0, us, hfx, hva, hus, hw⟩ := inWin_abs hplat hd hR0 hpin hinw req es
    exact ⟨v, a0, us, t.val, hfx, hva, hus, hw, rfl⟩
  · -- the constant branch
    right; right; right; right
    rw [h1]; simp only
    obtain ⟨hlt1, cc, hc, hj⟩ := hfold
    have hlt0 : i < p.ops.val.length := by
      have := hd.sim.size
      have hLL : p.ops.length = p.ops.val.length := rfl
      omega
    obtain ⟨ci0, hi0, hr0, -⟩ := hd.instr (getD_of_lt hlt0)
    obtain ⟨ci1, hi1, hr1, -⟩ := hd.instr (getD_of_lt hlt1)
    rw [hc] at hr0
    have q0 := opRel_pushBool hr0
    subst q0
    rcases hj with ⟨t', e1, e2⟩ | ⟨t', e1, e2⟩
    · rw [e1] at hr1
      have q1 := opRel_jmpFalse hr1
      subst q1
      exact ⟨cc, .jmpIfFalse t'.val, t.val, hi0, hi1, by simp [foldTo, e2], rfl⟩
    · rw [e1] at hr1
      have q1 := opRel_jmpTrue hr1
      subst q1
      exact ⟨cc, .jmpIfTrue t'.val, t.val, hi0, hi1, by simp [foldTo, e2], rfl⟩

/-! ### `verify`'s heights for `c1` -/

/-- The jump that replaces a table jump goes to a target of the table. -/
theorem tableOK_target (hplat : System.Platform.numBits = 64) {c : Compiled} {p : prog.Program}
    {la : Array UInt32} (hd : DecOK c p la)
    {rq0 : alloc.vec.Vec Std.U8} {req0 : Request} {vars0 : exec.Vars} (hR0 : Pack.ReqR rq0 req0 vars0)
    {fx : slice.SliceFix} {i : Nat} (hi : i < p.ops.length) {t : Std.U32}
    (h : TableOK p.lits rq0 vars0 fx p.ops.val[i]! t) : Heights.TblTarget p.ops.val[i]! t.val := by
  obtain ⟨ci, -, hrc, -⟩ := hd.instr (getD_of_lt hi)
  rcases h with ⟨tbl, d, e0, -, hja⟩ | ⟨v, tbl, d, e0, hfv, hju⟩
  · rw [e0] at hrc ⊢
    obtain ⟨tb, -, -, ks, hK, hP, hs⟩ := opRel_jmpAct hrc
    have hra : MCorr (Mem.ofVecs (alloc.vec.Vec.new Std.U8) rq0 p.lits (alloc.vec.Vec.new Std.U8))
        (.prim (.entityUID req0.action)) (toU32 vars0.action) := (hR0.action _ _ _).mcorr
    rcases ok_of_spec (JmpAct.jmp_act_spec hplat _ _ _ _ _ _ hra tbl d ks hK hP hs) hja with
      ⟨j, -, hj, -, rfl⟩ | ⟨-, rfl⟩
    · exact .inr ⟨_, List.getElem_mem hj, rfl⟩
    · exact .inl rfl
  · rw [e0] at hrc ⊢
    obtain ⟨hvpr, tb, -, -, ks, hK, hP, hs⟩ := opRel_jmpUid hrc
    obtain ⟨a0, -, hoc⟩ := fixed_var_ocorr hR0 hfv (alloc.vec.Vec.new Std.U8) p.lits
      (alloc.vec.Vec.new Std.U8)
    have hav : (v = .Principal ∧ varAddr vars0 v = vars0.principal) ∨
        (v = .Resource ∧ varAddr vars0 v = vars0.resource) := by
      rcases hvpr with rfl | rfl <;> simp [varAddr]
    rcases ok_of_spec (JmpAct.jmp_uid_spec hplat _ _ _ _ vars0 v _ hav a0 hoc.mcorr tbl d ks hK hP hs) hju
      with ⟨j, -, hj, -, rfl⟩ | ⟨-, rfl⟩
    · exact .inr ⟨_, List.getElem_mem hj, rfl⟩
    · exact .inl rfl

theorem hgt_ne_noh {hs : List Std.U32} {k cap : Nat} (h : Heights.hgt hs k ≤ cap)
    (hc : cap < Heights.NOH) : Heights.hgt hs k ≠ Heights.NOH := by omega

/-- An instruction that falls through: the height of the next one. -/
theorem wf_fall {ops : List prog.Op} {hs : List Std.U32} {cap q : Nat} {op : prog.Op}
    (hw : Heights.WfAt ops hs cap q) (hop : ops[q]? = some op) (hn : Heights.hgt hs q ≠ Heights.NOH)
    (hf : (Heights.succN op).2.2 = true) :
    q + 1 < ops.length ∧ Heights.hgt hs (q + 1) = Heights.hgt hs q - (Heights.effN op).1 + (Heights.effN op).2 ∧
      (Heights.effN op).1 ≤ Heights.hgt hs q ∧
      Heights.hgt hs q - (Heights.effN op).1 + (Heights.effN op).2 ≤ cap := by
  obtain ⟨-, a2, a3, ⟨-, s2, -⟩, -⟩ := hw op hop hn
  obtain ⟨b1, b2⟩ := s2 hf
  exact ⟨b1, b2, a2, a3⟩

/-- The heights along a run of `n` pushes from `q`. -/
theorem wf_pushes {ops : List prog.Op} {hs : List Std.U32} {cap : Nat} (hcap : cap < Heights.NOH)
    (hw : ∀ r, r < ops.length → Heights.WfAt ops hs cap r) {q n : Nat}
    (hp : ∀ k < n, ∃ g, ops[q + k]! = .PushRef mem.TAG_UID g) (hq : q + n ≤ ops.length)
    (h0 : Heights.hgt hs q ≤ cap) :
    ∀ k ≤ n, Heights.hgt hs (q + k) = Heights.hgt hs q + k ∧ Heights.hgt hs (q + k) ≤ cap := by
  intro k
  induction k with
  | zero => intro _; exact ⟨rfl, h0⟩
  | succ k ih =>
    intro hk
    obtain ⟨e, ec⟩ := ih (by omega)
    obtain ⟨g, hg⟩ := hp k (by omega)
    have hlt : q + k < ops.length := by omega
    have hop : ops[q + k]? = some (.PushRef mem.TAG_UID g) := by
      rw [← hg]; exact getD_of_lt hlt
    obtain ⟨-, f2, -, f4⟩ := wf_fall (hw _ hlt) hop (by omega) rfl
    simp only [Heights.effN] at f2 f4
    rw [show q + (k + 1) = q + k + 1 by omega, f2]
    omega

/-- The rewrite keeps `wf_at` (`lemma_rewrite_wf_at` in `slice.rs`). -/
theorem rewrite_wf (hplat : System.Platform.numBits = 64) {c : Compiled} {p : prog.Program}
    {la : Array UInt32} (hd : DecOK c p la)
    {rq0 : alloc.vec.Vec Std.U8} {req0 : Request} {vars0 : exec.Vars} (hR0 : Pack.ReqR rq0 req0 vars0)
    {pin : slice.Pin} {fx : slice.SliceFix} {ops1 : alloc.vec.Vec prog.Op}
    (hl : ops1.length = p.ops.length)
    (hrw : ∀ q, RwAt p.lits rq0 vars0 pin fx p.ops.val ops1.val q) :
    Heights.WfP { p with ops := ops1 } := by
  have hwf := hd.wf
  have hlv : ops1.val.length = p.ops.val.length := hl
  refine ⟨by simp only; rw [hl]; exact hwf.ne, by simp only; rw [hl]; exact hwf.len, hwf.h0, hwf.cap,
    fun q hq => ?_⟩
  simp only at hq ⊢
  have hq' : q < p.ops.length := by rw [← hl]; exact hq
  rcases hrw q with he | ⟨t, h1, hwin | ⟨_, htab⟩ | hinw | hfold⟩
  · exact WfAt.congr (hwf.wfat q hq') hlv he
  · obtain ⟨hlen, v, r, e0, -, e1, e2, e3, -⟩ := hwin
    intro op hop hn
    rw [h1] at hop; cases hop
    have g : ∀ k, k ≤ 3 → p.ops.val[q + k]? = some p.ops.val[q + k]! :=
      fun k hk => getD_of_lt (by omega)
    have hcap := hwf.cap
    have hlen' : q + 3 < p.ops.length := hlen
    have hNOH : Heights.NOH = 4294967295 := rfl
    rw [hNOH] at hcap hn
    obtain ⟨a1, -, a3, ⟨-, a4, -⟩, -⟩ := hwf.wfat q hq' _ (g 0 (by omega)) (by rw [hNOH]; exact hn)
    simp only [Nat.add_zero, e0, Heights.effN, Heights.succN] at a4 a3
    obtain ⟨-, b2⟩ := a4 trivial
    have hn1 : Heights.hgt p.heights.val (q + 1) ≠ Heights.NOH := by rw [hNOH]; omega
    obtain ⟨-, -, c3, ⟨-, c4, -⟩, -⟩ := hwf.wfat (q + 1) (by omega) _ (g 1 (by omega)) hn1
    simp only [e1, Heights.effN, Heights.succN] at c4 c3
    obtain ⟨-, c5⟩ := c4 trivial
    have hn2 : Heights.hgt p.heights.val (q + 1 + 1) ≠ Heights.NOH := by rw [hNOH]; omega
    obtain ⟨-, -, d3, ⟨-, d4, -⟩, -⟩ := hwf.wfat (q + 2) (by omega) _ (g 2 (by omega)) (by
      rw [show q + 2 = q + 1 + 1 by omega]; exact hn2)
    simp only [e2, Heights.effN, Heights.succN] at d4 d3
    obtain ⟨-, d5⟩ := d4 trivial
    have hn3 : Heights.hgt p.heights.val (q + 2 + 1) ≠ Heights.NOH := by rw [hNOH]; omega
    obtain ⟨-, -, -, ⟨f4, -, -⟩, -⟩ := hwf.wfat (q + 3) (by omega) _ (g 3 (by omega)) (by
      rw [show q + 3 = q + 2 + 1 by omega]; exact hn3)
    simp only [e3, Heights.effN, Heights.succN] at f4
    obtain ⟨f5, f6, f7⟩ := f4 trivial
    refine ⟨a1, by simp [Heights.effN], by simp [Heights.effN]; omega,
      ⟨fun _ => ⟨by simp [Heights.succN]; omega, by simp [Heights.succN]; omega, ?_⟩,
       fun h => by simp [Heights.succN] at h, fun t' h => by simp [Heights.TblTarget] at h⟩,
      by simp [Heights.OpOk]⟩
    simp only [Heights.succN, Heights.effN]
    rw [f7]
    rw [show q + 2 + 1 = q + 3 by omega] at d5
    rw [show q + 1 + 1 = q + 2 by omega] at c5
    omega
  · intro op hop hn
    rw [h1] at hop; cases hop
    have hT := tableOK_target hplat hd hR0 hq' htab
    obtain ⟨a1, a2, a3, ⟨-, -, a6⟩, -⟩ := hwf.wfat q hq' _ (getD_of_lt hq') hn
    have heff : Heights.effN p.ops.val[q]! = (0, 0) := by
      revert hT; cases p.ops.val[q]! <;> simp [Heights.TblTarget, Heights.effN]
    rw [heff] at a2 a3 a6
    obtain ⟨g1, g2, g3⟩ := a6 _ hT
    refine ⟨a1, by simp [Heights.effN], by simp [Heights.effN]; omega,
      ⟨fun _ => ⟨by simp [Heights.succN]; omega, by simp [Heights.succN]; omega, ?_⟩,
       fun h => by simp [Heights.succN] at h, fun t' h => by simp [Heights.TblTarget] at h⟩,
      by simp [Heights.OpOk]⟩
    simp only [Heights.succN, Heights.effN]
    rw [g3]
  · -- the `in` window: the height at `q` is the height at the target
    intro op hop hn
    rw [h1] at hop; cases hop
    obtain ⟨-, v, n, e0, -, hn1, hpush, hshape⟩ := hinw
    have hLL : p.ops.length = p.ops.val.length := rfl
    have hcap := hwf.cap
    have hw := fun r hr => hwf.wfat r hr
    obtain ⟨a1, -, -, -, -⟩ := hwf.wfat q hq' _ (getD_of_lt hq') hn
    have hlen : q + n + 2 < p.ops.length := by
      rcases hshape with ⟨rfl, a, -⟩ | ⟨a, -⟩ <;> omega
    have hop0 : p.ops.val[q]? = some (.LoadVar v) := by rw [← e0]; exact getD_of_lt hq'
    obtain ⟨-, f2, -, f4⟩ := wf_fall (hwf.wfat q hq') hop0 hn rfl
    simp only [Heights.effN] at f2 f4
    have hp := wf_pushes hcap hw (q := q + 1) (n := n)
      (fun k hk => by obtain ⟨g, hg, -⟩ := hpush k hk; exact ⟨g, hg⟩) (by omega) (by omega)
    obtain ⟨hpn, hpc⟩ := hp n (le_refl _)
    rw [f2] at hpn
    have hNOH : Heights.NOH = 4294967295 := rfl
    -- the target of the `jmpfal` at `q3`, with the height at `q3` one above that at `q`
    have key : ∀ q3 (t' : Std.U32), q3 < p.ops.length → q < q3 → p.ops.val[q3]! = .JmpFalse t' →
        Heights.hgt p.heights.val q3 = Heights.hgt p.heights.val q + 1 →
        Heights.hgt p.heights.val q3 ≤ p.cap.val →
        q < t'.val ∧ t'.val < p.ops.length ∧
          Heights.hgt p.heights.val t'.val = Heights.hgt p.heights.val q := by
      intro q3 t' h3 hq3 e3 hh3 hc3
      have hop3 : p.ops.val[q3]? = some (.JmpFalse t') := by rw [← e3]; exact getD_of_lt h3
      obtain ⟨-, b2, -, ⟨s1, -, -⟩, -⟩ := hwf.wfat q3 h3 _ hop3 (by rw [hNOH] at hcap ⊢; omega)
      obtain ⟨c1, c2, c3⟩ := s1 rfl
      simp only [Heights.succN, Heights.effN] at c1 c2 c3 b2
      exact ⟨by omega, c2, by rw [c3, hh3]; omega⟩
    have hfin : q < t.val ∧ t.val < p.ops.length ∧
        Heights.hgt p.heights.val t.val = Heights.hgt p.heights.val q := by
      rcases hshape with ⟨rfl, hlt, e2, e3⟩ | ⟨hlt, ⟨m, e1, hm⟩, e2, e3⟩
      · -- `in` at `q + 2`
        have h2 : p.ops.val[q + 2]? = some .In := by rw [← e2]; exact getD_of_lt (by omega)
        have hh2 : Heights.hgt p.heights.val (q + 2) = Heights.hgt p.heights.val q + 2 := by
          rw [show q + 2 = q + 1 + 1 by omega, hpn]; omega
        have hc2 : Heights.hgt p.heights.val (q + 2) ≤ p.cap.val := by
          rw [show q + 2 = q + 1 + 1 by omega]; exact hpc
        obtain ⟨-, g2, -, g4⟩ := wf_fall (hwf.wfat (q + 2) (by omega)) h2
          (by rw [hNOH] at hcap ⊢; omega) rfl
        simp only [Heights.effN] at g2 g4
        exact key (q + 3) t hlt (by omega) e3 (by rw [show q + 3 = q + 2 + 1 by omega, g2]; omega)
          (by rw [show q + 3 = q + 2 + 1 by omega, g2]; omega)
      · -- `mkset n` at `q + n + 1`, `in` at `q + n + 2`
        have h1' : p.ops.val[q + n + 1]? = some (.MkSet m) := by
          rw [← e1]; exact getD_of_lt (by omega)
        have hh1 : Heights.hgt p.heights.val (q + n + 1) = Heights.hgt p.heights.val q + 1 + n := by
          rw [show q + n + 1 = q + 1 + n by omega, hpn]; omega
        have hc1 : Heights.hgt p.heights.val (q + n + 1) ≤ p.cap.val := by
          rw [show q + n + 1 = q + 1 + n by omega]; exact hpc
        obtain ⟨-, g2, g3, g4⟩ := wf_fall (hwf.wfat (q + n + 1) (by omega)) h1'
          (by rw [hNOH] at hcap ⊢; omega) rfl
        simp only [Heights.effN, hm] at g2 g3 g4
        have h2 : p.ops.val[q + n + 2]? = some .In := by rw [← e2]; exact getD_of_lt (by omega)
        have hh2 : Heights.hgt p.heights.val (q + n + 2) = Heights.hgt p.heights.val q + 2 := by
          rw [show q + n + 2 = q + n + 1 + 1 by omega, g2]; omega
        obtain ⟨-, k2, -, k4⟩ := wf_fall (hwf.wfat (q + n + 2) (by omega)) h2
          (by rw [hNOH] at hcap ⊢; omega) rfl
        simp only [Heights.effN] at k2 k4
        exact key (q + n + 3) t hlt (by omega) e3
          (by rw [show q + n + 3 = q + n + 2 + 1 by omega, k2]; omega)
          (by rw [show q + n + 3 = q + n + 2 + 1 by omega, k2]; omega)
    obtain ⟨t1, t2, t3⟩ := hfin
    refine ⟨a1, by simp [Heights.effN], by simp [Heights.effN]; omega,
      ⟨fun _ => ⟨by simp [Heights.succN]; omega, by simp [Heights.succN]; rw [hlv]; exact t2, ?_⟩,
       fun h => by simp [Heights.succN] at h, fun t' h => by simp [Heights.TblTarget] at h⟩,
      by simp [Heights.OpOk]⟩
    simp only [Heights.succN, Heights.effN]
    rw [t3]; omega
  · -- the constant branch: the height at `q` is the height at the target of the pair
    intro op hop hn
    rw [h1] at hop; cases hop
    obtain ⟨hlt1, cc, hc, hj⟩ := hfold
    have hcap := hwf.cap
    have hNOH : Heights.NOH = 4294967295 := rfl
    obtain ⟨a1, -, -, -, -⟩ := hwf.wfat q hq' _ (getD_of_lt hq') hn
    have hop0 : p.ops.val[q]? = some (.PushBool cc) := by rw [← hc]; exact getD_of_lt hq'
    obtain ⟨-, f2, -, f4⟩ := wf_fall (hwf.wfat q hq') hop0 hn rfl
    simp only [Heights.effN] at f2 f4
    have hn1 : Heights.hgt p.heights.val (q + 1) ≠ Heights.NOH := by
      rw [hNOH] at hcap ⊢; omega
    have hop1 : p.ops.val[q + 1]? = some p.ops.val[q + 1]! := getD_of_lt hlt1
    obtain ⟨-, b2, -, ⟨s1, s2, -⟩, -⟩ := hwf.wfat (q + 1) hlt1 _ hop1 hn1
    have hLL : p.ops.length = p.ops.val.length := rfl
    have hfin : q < t.val ∧ t.val < p.ops.length ∧
        Heights.hgt p.heights.val t.val = Heights.hgt p.heights.val q := by
      rcases hj with ⟨t', e1, e2⟩ | ⟨t', e1, e2⟩ <;> rw [e1] at b2 s1 s2 <;>
        simp only [Heights.succN, Heights.effN] at b2 s1 s2 <;>
        obtain ⟨c1, c2, c3⟩ := s1 trivial <;> obtain ⟨d1, d2⟩ := s2 trivial <;>
        cases cc <;> simp only [Bool.false_eq_true, ↓reduceIte] at e2 <;>
        refine ⟨by omega, by omega, ?_⟩ <;>
        first
          | (rw [e2]; omega)
          | (rw [e2]; show Heights.hgt p.heights.val (q + 1 + 1) = _; omega)
    obtain ⟨t1, t2, t3⟩ := hfin
    refine ⟨a1, by simp [Heights.effN], by simp [Heights.effN]; omega,
      ⟨fun _ => ⟨by simp [Heights.succN]; omega, by simp [Heights.succN]; rw [hlv]; exact t2, ?_⟩,
       fun h => by simp [Heights.succN] at h, fun t' h => by simp [Heights.TblTarget] at h⟩,
      by simp [Heights.OpOk]⟩
    simp only [Heights.succN, Heights.effN]
    rw [t3]; omega

/-! ### The compacted program `c'` -/

theorem map_val_get {l : List Std.U32} {f : Nat → Nat} {n : Nat}
    (h : l.map (·.val) = (List.range n).map f) {t : Nat} (ht : t < n) : l[t]!.val = f t := by
  have hl : l.length = n := by simpa using congrArg List.length h
  have := congrArg (fun x => x[t]?) h
  simp only [List.getElem?_map, List.getElem?_range ht] at this
  rw [getElem!_pos l t (by omega)]
  rw [List.getElem?_eq_getElem (by omega)] at this
  simpa using this

theorem forall2_mem {α β : Type} {P : α → β → Prop} :
    ∀ {l1 : List α} {l2 : List β}, List.Forall₂ P l1 l2 → ∀ x ∈ l1, ∃ y ∈ l2, P x y
  | _, _, .nil, _, h => by cases h
  | _, _, .cons hp hr, x, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨_, by simp, hp⟩
    · obtain ⟨y, hy, hxy⟩ := forall2_mem hr x h; exact ⟨y, by simp [hy], hxy⟩

/-- A successor of the abstract instruction is a successor of the Rust instruction it pairs
    with. -/
theorem isucc_succOf {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {op : prog.Op}
    (h : OpRel li la i op) {pc q : Nat} (hq : ISucc pc i q) : Heights.SuccOf op pc q := by
  cases h
  case jmpAct tbl rt rd hF _ =>
    rcases hq with rfl | ⟨e, he, rfl⟩
    · exact .inr (.inr (.inl rfl))
    · obtain ⟨r, hr, -, hr2, -⟩ := forall2_mem hF e he
      exact .inr (.inr (.inr ⟨r, hr, hr2.symm⟩))
  case jmpUid v tbl rt rd _ hF _ =>
    rcases hq with rfl | ⟨e, he, rfl⟩
    · exact .inr (.inr (.inl rfl))
    · obtain ⟨r, hr, -, hr2, -⟩ := forall2_mem hF e he
      exact .inr (.inr (.inr ⟨r, hr, hr2.symm⟩))
  all_goals simp_all [ISucc, Heights.SuccOf, Heights.succN, Heights.TblTarget]

theorem tblSorted_ret (li : alloc.vec.Vec Std.U8) (newpc : List Std.U32)
    (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (h : JmpAct.TblSorted li rt.val) :
    JmpAct.TblSorted li (retT newpc rt).val := by
  obtain ⟨ks, hK, hP, hs⟩ := h
  refine ⟨ks, ?_, ?_, hs⟩
  · simp only [retT, alloc.vec.Vec.from_val]
    exact List.forall₂_map_left_iff.2 (hK.imp (fun _ _ h => by simpa [retE] using h))
  · simp only [retT, alloc.vec.Vec.from_val]
    exact List.forall₂_map_left_iff.2 (hP.imp (fun _ _ h => by simpa [retE] using h))

theorem forall2_ret {la : Array UInt32} {newpc : List Std.U32} {nc : Nat → Nat} :
    ∀ {tbl : List (Nat × Nat)} {rt : List (Std.U32 × Std.U32 × Std.U32)},
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        tbl rt → (∀ r ∈ rt, (newpc[r.2.1.val]!).val = nc r.2.1.val) →
      List.Forall₂ (fun e r => la[e.1]? = some (toU32 r.1) ∧ r.2.1.val = e.2 ∧ r.1.val / 2^30 = 2)
        (tbl.map fun e => (e.1, nc e.2)) (rt.map (retE newpc))
  | _, _, .nil, _ => .nil
  | e :: _, r :: _, .cons ⟨h1, h2, h3⟩ hr, hn => by
    refine .cons ⟨h1, ?_, h3⟩ (forall2_ret hr (fun r' h => hn r' (by simp [h])))
    simp only [retE]
    rw [hn r (by simp), h2]

/-- The renamed abstract instruction pairs with the renamed Rust instruction. -/
theorem opRel_ret {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {op : prog.Op}
    (h : OpRel li la i op) {newpc rank : List Std.U32} {nc rk : Nat → Nat} {pc : Nat}
    (hnc : ∀ t, Heights.SuccOf op pc t → (newpc[t]!).val = nc t)
    (hrk : ∀ k, (op = .SetRes k ∨ op = .SetErr k) → (rank[k.val]!).val = rk k.val) :
    OpRel li la (retI nc rk i) (retR newpc rank op) := by
  cases h
  case jmp t =>
    have := hnc t.val (.inl ⟨rfl, rfl⟩); simp only [retI, retR, ← this]; exact .jmp _
  case jmpIfFalse t =>
    have := hnc t.val (.inl ⟨rfl, rfl⟩); simp only [retI, retR, ← this]; exact .jmpIfFalse _
  case jmpIfTrue t =>
    have := hnc t.val (.inl ⟨rfl, rfl⟩); simp only [retI, retR, ← this]; exact .jmpIfTrue _
  case tryBeg t =>
    have := hnc t.val (.inl ⟨rfl, rfl⟩); simp only [retI, retR, ← this]; exact .tryBeg _
  case setRes k =>
    have := hrk k (.inl rfl); simp only [retI, retR, ← this]; exact .setRes _
  case setErr k =>
    have := hrk k (.inr rfl); simp only [retI, retR, ← this]; exact .setErr _
  case jmpAct tbl rt rd hF hS =>
    have hd := hnc rd.val (.inr (.inr (.inl rfl)))
    simp only [retI, retR, ← hd]
    refine .jmpAct _ _ _ ?_ (tblSorted_ret li newpc rt hS)
    simp only [retT, alloc.vec.Vec.from_val]
    exact forall2_ret hF (fun r hr => hnc _ (.inr (.inr (.inr ⟨r, hr, rfl⟩))))
  case jmpUid v tbl rt rd hv hF hS =>
    have hd := hnc rd.val (.inr (.inr (.inl rfl)))
    simp only [retI, retR, ← hd]
    refine .jmpUid _ _ _ _ hv ?_ (tblSorted_ret li newpc rt hS)
    simp only [retT, alloc.vec.Vec.from_val]
    exact forall2_ret hF (fun r hr => hnc _ (.inr (.inr (.inr ⟨r, hr, rfl⟩))))
  all_goals first | exact (by simp only [retI, retR]; constructor <;> assumption) | skip

theorem retR_effN (newpc rank : List Std.U32) (op : prog.Op) :
    Heights.effN (retR newpc rank op) = Heights.effN op := by
  cases op <;> rfl

theorem retR_opOk (newpc rank : List Std.U32) (op : prog.Op) (h : Nat) :
    Heights.OpOk (retR newpc rank op) h = Heights.OpOk op h := by
  cases op <;> rfl

theorem retR_succ1 (newpc rank : List Std.U32) (op : prog.Op) (hs : isSuperB op = false) :
    (Heights.succN (retR newpc rank op)).1 = (Heights.succN op).1 ∧
    (Heights.succN (retR newpc rank op)).2.2 = (Heights.succN op).2.2 ∧
    ((Heights.succN op).1 = true →
      (Heights.succN (retR newpc rank op)).2.1 = (newpc[(Heights.succN op).2.1]!).val) := by
  cases op <;> simp_all [retR, Heights.succN, isSuperB]

theorem retR_tbl (newpc rank : List Std.U32) (op : prog.Op) (t' : Nat)
    (h : Heights.TblTarget (retR newpc rank op) t') :
    ∃ t, Heights.TblTarget op t ∧ t' = (newpc[t]!).val := by
  cases op <;> simp only [retR, Heights.TblTarget] at h ⊢
  case JmpAct tbl d =>
    rcases h with rfl | ⟨e, he, rfl⟩
    · exact ⟨d.val, .inl rfl, rfl⟩
    · simp only [retT, alloc.vec.Vec.from_val, List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact ⟨r.2.1.val, .inr ⟨r, hr, rfl⟩, rfl⟩
  case JmpUid v tbl d =>
    rcases h with rfl | ⟨e, he, rfl⟩
    · exact ⟨d.val, .inl rfl, rfl⟩
    · simp only [retT, alloc.vec.Vec.from_val, List.mem_map] at he
      obtain ⟨r, hr, rfl⟩ := he
      exact ⟨r.2.1.val, .inr ⟨r, hr, rfl⟩, rfl⟩

theorem hgt_cnt {hs hs' : List Std.U32} {kept : List Bool} {n t : Nat}
    (h : hs' = (marks kept n).map (fun k => hs[k]!)) (hl : hs.length = n)
    (ht : kept[t]! = true) (htn : t < n) : Heights.hgt hs' (cnt kept t) = Heights.hgt hs t := by
  have hm := marks_get ht htn
  have hlt : cnt kept t < (marks kept n).length := cnt_marks_lt ht htn
  rw [Heights.hgt_of_lt hs' _ (by rw [h]; simpa using hlt), Heights.hgt_of_lt hs t (by omega)]
  simp only [h, List.getElem_map]
  rw [List.getElem?_eq_getElem hlt] at hm
  rw [Option.some.inj hm, getElem!_pos hs t (by omega)]

/-- The program `c'`: the copied instructions (`kept`) of `c1`, renamed. -/
noncomputable def cOf (c1 : Compiled) (kept used : List Bool) (n : Nat) : Compiled :=
  ⟨((marks kept n).map (fun k => retI (cnt kept) (cnt used) c1.instrs[k]!)).toArray, c1.lits⟩

theorem cOf_get {c1 : Compiled} {kept used : List Bool} {n k : Nat} (hk : kept[k]! = true)
    (hn : k < n) :
    (cOf c1 kept used n).instrs[cnt kept k]? = some (retI (cnt kept) (cnt used) c1.instrs[k]!) := by
  simp only [cOf, List.getElem?_toArray, List.getElem?_map, marks_get hk hn, Option.map_some]

theorem opRel_jmp {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {i : Instr} {t : Std.U32}
    (h : OpRel li la i (.Jmp t)) : i = .jmp t.val := by
  cases h; rfl

section compact
variable {p : prog.Program} {effects rq0 : alloc.vec.Vec Std.U8} {vars0 : exec.Vars}
  {pin : slice.Pin} {fx : slice.SliceFix} {sp : slice.Sliced} {ops1 : alloc.vec.Vec prog.Op}
  {reach used kept : alloc.vec.Vec Bool} {newpc rank : alloc.vec.Vec Std.U32}

theorem _root_.KernelProofs.SliceRust.SliceFacts.rlen' (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) :
    reach.val.length = p.ops.val.length := hF.rlen
theorem _root_.KernelProofs.SliceRust.SliceFacts.klen' (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) :
    kept.val.length = p.ops.val.length := hF.klen
theorem _root_.KernelProofs.SliceRust.SliceFacts.ulen' (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) :
    used.val.length = effects.val.length := hF.ulen
theorem _root_.KernelProofs.SliceRust.SliceFacts.len1' (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) :
    ops1.val.length = p.ops.val.length := hF.len1

theorem opRel_setRes_inv {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {j : Nat} {op : prog.Op}
    (h : OpRel li la (.setRes j) op) : ∃ kk : Std.U32, op = .SetRes kk ∧ kk.val = j := by
  generalize hi : Instr.setRes j = i at h
  cases h <;> simp only [reduceCtorEq, Instr.setRes.injEq] at hi
  rename_i kk; exact ⟨kk, rfl, hi.symm⟩

theorem opRel_setErr_inv {li : alloc.vec.Vec Std.U8} {la : Array UInt32} {j : Nat} {op : prog.Op}
    (h : OpRel li la (.setErr j) op) : ∃ kk : Std.U32, op = .SetErr kk ∧ kk.val = j := by
  generalize hi : Instr.setErr j = i at h
  cases h <;> simp only [reduceCtorEq, Instr.setErr.injEq] at hi
  rename_i kk; exact ⟨kk, rfl, hi.symm⟩

/-- The `j`th copied instruction is the renaming of the copied instruction `k`, which is marked. -/
theorem facts_marked (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) {j : Nat}
    (hj : j < (marks kept.val p.ops.length).length) :
    let k := (marks kept.val p.ops.length)[j]
    cnt kept.val k = j ∧ kept.val[k]! = true ∧ reach.val[k]! = true ∧ k < p.ops.length ∧
    sp.prog.ops.val[j]? = some (retR newpc.val rank.val ops1.val[k]!) ∧
    sp.prog.heights.val[j]? = some p.heights.val[k]! := by
  obtain ⟨h1, h2, h3⟩ := cnt_of_marks hj
  refine ⟨h1, h2, hF.esub _ h3 h2, h3, ?_, ?_⟩
  · rw [hF.opsE]; simp [hj]
  · rw [hF.hsE]; simp [hj]

theorem facts_np (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) {t : Nat}
    (ht : t < p.ops.length) : (newpc.val[t]!).val = cnt kept.val t :=
  map_val_get hF.np ht

theorem facts_rk (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) {t : Nat}
    (ht : t < effects.length) : (rank.val[t]!).val = cnt used.val t :=
  map_val_get hF.rk ht

/-- The renaming of `op` at a copied `k` is the one of `retI`. -/
theorem facts_ret (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) {k : Nat}
    (hk : k < p.ops.length) (hkr : reach.val[k]! = true) (hkk : kept.val[k]! = true) :
    (∀ t, Heights.SuccOf ops1.val[k]! k t → (newpc.val[t]!).val = cnt kept.val t) ∧
    (∀ kk, (ops1.val[k]! = .SetRes kk ∨ ops1.val[k]! = .SetErr kk) →
      (rank.val[kk.val]!).val = cnt used.val kk.val) := by
  obtain ⟨-, hcl, hsl⟩ := hF.emit k hk hkr hkk
  refine ⟨fun t ht => facts_np hF ?_, fun kk hkk' => facts_rk hF ?_⟩
  · have := (hcl t ht).1; rw [hF.rlen'] at this; exact this
  · have := (hsl kk hkk').1; rw [hF.ulen'] at this; exact this

/-- A marked instruction that is not copied is a `jmp` to a later marked instruction with the same
    image, and an image that is copied. -/
theorem facts_elide (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank) {k : Nat}
    (hk : k < p.ops.length) (hkr : reach.val[k]! = true) (hkf : kept.val[k]! = false) :
    ∃ t : Std.U32, ops1.val[k]! = .Jmp t ∧ k < t.val ∧ t.val < p.ops.length ∧
      reach.val[t.val]! = true ∧ cnt kept.val t.val = cnt kept.val k ∧
      cnt kept.val k < cnt kept.val p.ops.length := by
  obtain ⟨t, h1, h2, h3, h4, h5, h6⟩ := hF.elide k hk hkr hkf
  rw [hF.rlen'] at h3
  have e1 := facts_np hF h3
  have e2 := facts_np hF hk
  refine ⟨t, h1, h2, h3, h4, ?_, ?_⟩
  · rw [← e1, ← e2, h5]
  · have := h6; rw [e2] at this; exact this

/-- The copied instructions of `ops1`, renamed, pair with those of `c1`. -/
theorem compact_progSim {c1 : Compiled} {la : Array UInt32}
    (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank)
    (hsim1 : ProgSim c1 { p with ops := ops1 } la) :
    ProgSim (cOf c1 kept.val used.val p.ops.length) sp.prog la := by
  have hsz : (cOf c1 kept.val used.val p.ops.length).instrs.size = sp.prog.ops.length := by
    simp only [cOf, List.size_toArray, List.length_map]
    have := congrArg List.length hF.opsE
    simp only [List.length_map] at this
    exact this.symm
  refine ⟨hsz, fun j i op hi hop => ?_⟩
  have hj : j < (marks kept.val p.ops.length).length := by
    have := (Array.getElem?_eq_some_iff.1 hi).1
    simpa [cOf] using this
  obtain ⟨hcj, hkk, hkr, hkn, hopj, -⟩ := facts_marked hF hj
  rw [hopj] at hop; cases hop
  have hi' := cOf_get (c1 := c1) (used := used.val) hkk hkn
  rw [hcj, hi] at hi'; cases hi'
  have hk1 : ops1.val[(marks kept.val p.ops.length)[j]]? =
      some ops1.val[(marks kept.val p.ops.length)[j]]! := getD_of_lt (by rw [hF.len1']; exact hkn)
  have hc1k : c1.instrs[(marks kept.val p.ops.length)[j]]? =
      some c1.instrs[(marks kept.val p.ops.length)[j]]! := by
    have : (marks kept.val p.ops.length)[j] < c1.instrs.size := by rw [hsim1.size]; simp [hF.len1, hkn]
    rw [getElem!_pos c1.instrs _ this]; exact Array.getElem?_eq_getElem this
  have hrel := hsim1.ops _ _ _ hc1k hk1
  rw [hF.lits]
  obtain ⟨hn, hr⟩ := facts_ret hF hkn hkr hkk
  exact opRel_ret hrel hn hr

/-- `CompactHyp` for `c1` and `c'`: `R` is the marked set, `Z` the marked instructions that are not
    copied. -/
theorem compact_hyp {c1 : Compiled} {la : Array UInt32}
    (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank)
    (hsim1 : ProgSim c1 { p with ops := ops1 } la) (hne : 0 < p.ops.length) (req : Request) (es : Entities) :
    CompactHyp (InstrSem.Env.of c1 req es) (InstrSem.Env.of (cOf c1 kept.val used.val p.ops.length) req es)
      (fun k => k < p.ops.length ∧ reach.val[k]! = true)
      (fun k => k < p.ops.length ∧ reach.val[k]! = true ∧ kept.val[k]! = false)
      (cnt kept.val) (cnt used.val)
      (fun j => j < effects.length ∧ used.val[j]! = true) (marks used.val effects.length)
      effects.length := by
  have hkeptT : ∀ k, (k < p.ops.length ∧ reach.val[k]! = true) →
      ¬ (k < p.ops.length ∧ reach.val[k]! = true ∧ kept.val[k]! = false) → kept.val[k]! = true := by
    intro k ⟨h1, h2⟩ h3
    cases hb : kept.val[k]! with
    | true => rfl
    | false => exact absurd ⟨h1, h2, hb⟩ h3
  have hc1 : ∀ k, k < p.ops.length → ∃ ci, c1.instrs[k]? = some ci ∧
      ci = c1.instrs[k]! ∧ OpRel p.lits la ci ops1.val[k]! := by
    intro k hkn
    have hk1 : ops1.val[k]? = some ops1.val[k]! := getD_of_lt (by rw [hF.len1']; exact hkn)
    have hks : k < c1.instrs.size := by rw [hsim1.size]; simp [hF.len1, hkn]
    have hc1k : c1.instrs[k]? = some c1.instrs[k]! := by
      rw [getElem!_pos c1.instrs _ hks]; exact Array.getElem?_eq_getElem hks
    exact ⟨_, hc1k, rfl, hsim1.ops _ _ _ hc1k hk1⟩
  refine ⟨rfl, rfl, rfl, ⟨hne, hF.r0⟩, by simp [cnt, marks], fun k hk hz => ?_, fun k hk hz => ?_,
    fun k hk hz _ => cnt_next (hkeptT k hk hz), fun j ⟨hjn, hju⟩ _ => ?_, marks_nodup _ _, fun x hx => ?_⟩
  · obtain ⟨hkn, hkr⟩ := hk
    have hkk := hkeptT k ⟨hkn, hkr⟩ hz
    obtain ⟨ci, hc1k, rfl, hrel⟩ := hc1 k hkn
    obtain ⟨-, hcl, hsl⟩ := hF.emit k hkn hkr hkk
    refine ⟨c1.instrs[k]!, hc1k, cOf_get hkk hkn, fun q hq => ?_, fun j hj => ?_⟩
    · obtain ⟨h1, h2⟩ := hcl q (isucc_succOf hrel hq)
      exact ⟨by rw [hF.rlen'] at h1; exact h1, h2⟩
    · rcases hj with hj | hj <;> rw [hj] at hrel
      · obtain ⟨kk, hkk', rfl⟩ := opRel_setRes_inv hrel
        obtain ⟨h1, h2⟩ := hsl kk (.inl hkk')
        rw [hF.ulen'] at h1
        exact ⟨⟨h1, h2⟩, h1⟩
      · obtain ⟨kk, hkk', rfl⟩ := opRel_setErr_inv hrel
        obtain ⟨h1, h2⟩ := hsl kk (.inr hkk')
        rw [hF.ulen'] at h1
        exact ⟨⟨h1, h2⟩, h1⟩
  · obtain ⟨hkn, hkr, hkf⟩ := hz
    obtain ⟨t, hop, hlt, htn, htr, hcnt, -⟩ := facts_elide hF hkn hkr hkf
    obtain ⟨ci, hc1k, rfl, hrel⟩ := hc1 k hkn
    rw [hop] at hrel
    exact ⟨t.val, by show c1.instrs[k]? = some (Instr.jmp t.val); rw [hc1k, opRel_jmp hrel], ⟨htn, htr⟩, hcnt.symm⟩
  · have hm := marks_get hju hjn
    have hlt := cnt_marks_lt hju hjn
    refine ⟨hlt, ?_⟩
    rw [getElem!_pos (marks used.val effects.length) (cnt used.val j) hlt]
    rw [List.getElem?_eq_getElem hlt] at hm
    exact Option.some.inj hm
  · obtain ⟨h1, h2⟩ := mem_marks.1 hx
    exact ⟨⟨h1, h2⟩, h1⟩

/-- The heights of the copied program at the image of a marked instruction that has a height are
    those of that instruction: for a copied one by `hsE`, for a `jmp` that is not copied through
    its target, which has the same height and the same image. -/
theorem facts_hgt (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank)
    (hwf1 : Heights.WfP { p with ops := ops1 }) :
    ∀ (d t : Nat), p.ops.length - t = d → t < p.ops.length → reach.val[t]! = true →
      Heights.hgt p.heights.val t ≠ Heights.NOH →
      Heights.hgt sp.prog.heights.val (cnt kept.val t) = Heights.hgt p.heights.val t := by
  have hl0 : p.heights.length = p.ops.length := by have := hwf1.len; simpa [hF.len1] using this
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro t hd ht htr hn
    cases hk : kept.val[t]! with
    | true => exact hgt_cnt hF.hsE hl0 hk ht
    | false =>
      obtain ⟨t', hop, hlt, htn, htr', hcnt, -⟩ := facts_elide hF ht htr hk
      have hk1 : ops1.val[t]? = some ops1.val[t]! := getD_of_lt (by rw [hF.len1']; exact ht)
      have hw := hwf1.wfat t (by simp [hF.len1', ht])
      obtain ⟨-, -, -, ⟨a4, -, -⟩, -⟩ := hw _ hk1 hn
      rw [hop] at a4
      simp only [Heights.succN, Heights.effN] at a4
      obtain ⟨b1, b2, b3⟩ := a4 trivial
      have hn' : Heights.hgt p.heights.val t'.val ≠ Heights.NOH := by rw [b3]; exact hn
      rw [← hcnt, ih (p.ops.length - t'.val) (by omega) t'.val rfl htn htr' hn']
      omega

/-- `verify`'s facts hold for the sliced program (`lemma_compact_wf_at` in `slice.rs`). -/
theorem compact_wf (hF : SliceFacts p effects rq0 vars0 pin fx sp ops1 reach used kept newpc rank)
    (hwf1 : Heights.WfP { p with ops := ops1 }) : Heights.WfP sp.prog := by
  have hl0 : p.heights.length = p.ops.length := by have := hwf1.len; simpa [hF.len1] using this
  have hn : p.ops.length > 0 := by have := hwf1.ne; simpa [hF.len1] using this
  have hlen : sp.prog.ops.length = (marks kept.val p.ops.length).length := by
    have := congrArg List.length hF.opsE; simpa using this
  have hhl : sp.prog.heights.length = (marks kept.val p.ops.length).length := by
    have := congrArg List.length hF.hsE; simpa using this
  have hNOH : Heights.NOH = 4294967295 := rfl
  have hcapN : p.cap.val < 4294967295 := hwf1.cap
  -- every marked instruction has an image below the number of copied ones
  have hcntlt : ∀ t, t < p.ops.length → reach.val[t]! = true → cnt kept.val t < sp.prog.ops.length := by
    intro t ht htr
    rw [hlen]
    cases hk : kept.val[t]! with
    | true => exact cnt_marks_lt hk ht
    | false =>
      obtain ⟨-, -, -, -, -, -, h⟩ := facts_elide hF ht htr hk
      exact h
  have hhgt : ∀ t, t < p.ops.length → reach.val[t]! = true → Heights.hgt p.heights.val t ≠ Heights.NOH →
      Heights.hgt sp.prog.heights.val (cnt kept.val t) = Heights.hgt p.heights.val t :=
    fun t ht htr hnt => facts_hgt hF hwf1 _ t rfl ht htr hnt
  have hm0 : 0 < (marks kept.val p.ops.length).length := by
    have := hcntlt 0 hn hF.r0
    have h0 : cnt kept.val 0 = 0 := by simp [cnt, marks]
    rw [hlen] at this; omega
  refine ⟨by rw [hlen]; exact hm0, by rw [hhl, hlen], ?_, by rw [hF.cap]; exact hwf1.cap, fun j hj => ?_⟩
  · have := hhgt 0 hn hF.r0 (by have := hwf1.h0; simp only at this; rw [this]; decide)
    simp only [cnt, marks, List.range_zero, List.filter_nil, List.length_nil] at this
    rw [this]; exact hwf1.h0
  rw [hlen] at hj
  obtain ⟨hcj, hkk, hkr, hkn, hopj, -⟩ := facts_marked hF hj
  set k := (marks kept.val p.ops.length)[j] with hkdef
  intro op hop hnoh
  rw [hopj] at hop; cases hop
  rw [← hcj, hgt_cnt hF.hsE hl0 hkk hkn] at hnoh ⊢
  have hk1 : ops1.val[k]? = some ops1.val[k]! := getD_of_lt (by rw [hF.len1']; exact hkn)
  have hwk := hwf1.wfat k (by simp [hF.len1', hkn])
  obtain ⟨hsup, hcl, -⟩ := hF.emit k hkn hkr hkk
  have hb1 : ops1.val.length = p.ops.length := hF.len1'
  generalize ops1.val[k]! = op1 at hk1 hsup hcl ⊢
  obtain ⟨a1, a2, a3, ⟨a4, a5, a6⟩, a7⟩ := hwk op1 hk1 hnoh
  dsimp only at a3
  simp only [hb1] at a4 a5 a6
  rw [hF.cap]
  obtain ⟨hs1, hs2, hs3⟩ := retR_succ1 newpc.val rank.val op1 hsup
  rw [retR_effN, retR_opOk]
  refine ⟨a1, a2, a3, ⟨fun hj1 => ?_, fun hf => ?_, fun t' ht' => ?_⟩, a7⟩
  · rw [hs1] at hj1
    obtain ⟨b1, b2, b3⟩ := a4 hj1
    have htr := (hcl _ (.inl ⟨hj1, rfl⟩)).2
    rw [hs3 hj1, facts_np hF b2]
    exact ⟨cnt_lt hkk b1, hcntlt _ b2 htr, by rw [hhgt _ b2 htr (by rw [b3, hNOH]; omega), b3]⟩
  · rw [hs2] at hf
    obtain ⟨b1, b2⟩ := a5 hf
    have htr := (hcl (k + 1) (.inr (.inl ⟨hf, rfl⟩))).2
    rw [← cnt_next hkk]
    exact ⟨hcntlt _ b1 htr, by rw [hhgt _ b1 htr (by rw [b2, hNOH]; omega), b2]⟩
  · obtain ⟨t, ht, rfl⟩ := retR_tbl _ _ _ t' ht'
    obtain ⟨b1, b2, b3⟩ := a6 t ht
    have htr := (hcl t (.inr (.inr ht))).2
    rw [facts_np hF b2]
    exact ⟨cnt_lt hkk b1, hcntlt _ b2 htr, by rw [hhgt _ b2 htr (by rw [b3, hNOH]; omega), b3]⟩

end compact

/-! ### The run -/

/-- **The sliced program simulates the original.** `slice_program` on a decoded program `p`
    (paired with the abstract program `c`) and the fixed request `req0` (packed in `rq0`,
    `vars0`) and the pin `pin` returned `sp`. Then the sliced program pairs with an abstract
    program `c'` with the literals of `c` and is `wf`, `keep` lists the kept slots in order
    (`marks` of `used`), the effect bytes are those of the kept slots, and for every request that
    agrees with `req0` on the fixed variables, and whose entities give the entity of each fixed
    variable no ancestor among the UID literals of `c` outside the pinned ones (`PinP`, with `Pv`
    the UIDs at the pinned addresses, `PinR`), a run of `c` that ends within `|c|` steps with the
    slots `r` is a run of `c'` that ends within `|c|` steps with the slots `r'`: `r'[j]` is
    `r[keep[j]]`, and every slot of `r` that `keep` does not list is 0. -/
theorem slice_run (hplat : System.Platform.numBits = 64) {c : Compiled} {p : prog.Program}
    {la : Array UInt32} (hd : DecOK c p la)
    {rq0 : alloc.vec.Vec Std.U8} {req0 : Request} {vars0 : exec.Vars} (hR0 : Pack.ReqR rq0 req0 vars0)
    {pin : slice.Pin} {Pv : prog.Var → List EntityUID} (hpin : pin.hier = true → PinR rq0 pin Pv)
    {effects : alloc.vec.Vec Std.U8} {fx : slice.SliceFix} {sp : slice.Sliced}
    (hsp : slice.slice_program p effects rq0 vars0 pin fx = ok (.Ok sp)) :
    ∃ (c' : Compiled) (used : List Bool), c'.lits = c.lits ∧ ProgSim c' sp.prog la ∧
      Heights.WfP sp.prog ∧ sp.prog.lits = p.lits ∧
      sp.keep.val.map (·.val) = marks used effects.length ∧ used.length = effects.length ∧
      sp.effects.val = sp.keep.val.map (fun x => effects.val[x.val]!) ∧
      ∀ (req : Request) (es : Entities), (∀ v, FixP fx v → varUid req v = varUid req0 v) →
        (∀ v a (l : Nat) u, FixP fx v → varUid req v = some a → c.lits[l]? = some (Lit.uid u) →
          ¬ PinP pin.hier Pv v u → u ∉ es.ancestorsOrEmpty a) →
        ∀ r : Array UInt8, ProgSem.pexec c.instrs.size (InstrSem.Env.of c req es)
            (ProgSem.PState.init effects.length) = .done r →
          ∃ r', ProgSem.pexec c.instrs.size (InstrSem.Env.of c' req es)
              (ProgSem.PState.init sp.keep.length) = .done r' ∧
            r.size = effects.length ∧ r'.size = sp.keep.length ∧
            (∀ j < sp.keep.length, r'[j]! = r[(sp.keep.val[j]!).val]!) ∧
            (∀ k < effects.length, used[k]! = false → r[k]! = 0) := by
  obtain ⟨ops1, reach, used, kept, newpc, rank, hF⟩ := slice_program_facts hsp
  have hsim1 := rewrite_progSim hd.sim hF.len1 hF.rw
  have hwf1 := rewrite_wf hplat hd hR0 hF.len1 hF.rw
  have hne : 0 < p.ops.length := hd.wf.ne
  refine ⟨cOf (c1Of c p.ops.val ops1.val) kept.val used.val p.ops.length, used.val, rfl,
    compact_progSim hF hsim1, compact_wf hF hwf1, hF.lits, hF.keep, hF.ulen', hF.effs,
    fun req es hag hanc r hr => ?_⟩
  have hkl : sp.keep.length = (marks used.val effects.length).length := by
    have := congrArg List.length hF.keep; simpa using this
  have hrw := rewrite_sim (rewrite_abs hplat hd hR0 hpin hF.len1 hF.rw req es) hag rfl hanc
    c.instrs.size _ (by rw [hr]; simp)
  rw [hr] at hrw
  have hc := compact_sim (compact_hyp hF hsim1 hne req es) c.instrs.size _ _
    (compact_init (compact_hyp hF hsim1 hne req es)) (by rw [hrw]; simp)
  rw [hrw] at hc
  revert hc
  rw [hkl]
  generalize ProgSem.pexec c.instrs.size _ _ = o
  intro hc
  cases o with
  | done r' =>
    obtain ⟨h1, h2, h3, h4⟩ := hc
    refine ⟨r', rfl, h1, h2, fun j hj => ?_, fun k hk hku => h4 k hk (by simp [hku])⟩
    rw [h3 j hj]
    congr 2
    have := congrArg (fun l => l[j]?) hF.keep
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hj] at this
    have hjk : j < sp.keep.val.length := by have : sp.keep.val.length = _ := hkl; rw [this]; exact hj
    rw [List.getElem?_eq_getElem hjk] at this
    simp only [Option.map_some, Option.some.injEq] at this
    rw [getElem!_pos _ j hj, getElem!_pos _ j hjk, ← this]
  | _ => exact absurd hc (by simp [ORel])

end KernelProofs.SliceLink
