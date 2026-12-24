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

import CedarxKernel
import CedarxProofs.Readers
import CedarxSpec.Semantics.InstrSem

/-!
# The load-time check `prog.verify`

The Lean counterpart of the Verus proof of `verify` in `kernel/src/prog.rs`.

* `WfAt`/`WfP` restate `wf_at`/`wf`, with `effN` for `spec_effect` and `succN` for the
  `ensures` of `successors`. `verify_wf`: a program `prog.verify` accepts satisfies `WfP`.
  The loop invariant `LInv` of `heights_loop` is the Verus one; `WfAt.mono` is
  `lemma_wf_at_mono`. The generated loop repeats its body for each constructor of `prog.Op`;
  `heights_loop_unfold` folds the copies into `pre` and `body`.
* `reach_instrHeight`: on an `InstrSem` run of a program whose instructions have the stack
  effects and successors of the Rust ones (`EffectRel`), every reachable state has
  `heights[pc]` equal to the height of its stack (`InstrHeight`). `stackFits` is `StackFits` of
  `Run.lean` with `HReach` (the same definition as `Reach`). `EffectRel.of_shape` gives
  `EffectRel` from the instruction pairs of `Shape`, which include those of `OpRel`.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel

namespace CedarxProofs.Heights

/-! ### The body of `heights_loop` -/

/-- The part of an iteration of `heights_loop` after the per-instruction checks, which the
    generated code repeats for each constructor of `prog.Op`. -/
def body (ops : alloc.vec.Vec prog.Op) (hs : alloc.vec.Vec Std.U32) (n : Std.Usize)
    (cap : Std.U32) (pc : Std.Usize) (h : Std.U32) (op : prog.Op) :
    Result ((core.result.Result Std.U32 prog.VerifyError) × (alloc.vec.Vec Std.U32)) := do
  let (pop, push) ← prog.effect op
  if h < pop
  then ok (core.result.Result.Err (prog.VerifyError.Underflow pc), hs)
  else
    let h2 ← h - pop
    let i ← prog.NO_HEIGHT - 1#u32
    if h2 >= i
    then ok (core.result.Result.Err (prog.VerifyError.TooHigh pc), hs)
    else
      let i1 ← i - h2
      if push > i1
      then ok (core.result.Result.Err (prog.VerifyError.TooHigh pc), hs)
      else
        let h21 ← h2 + push
        let (r, hs1) ← prog.join_extra hs n pc op h21
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue _ =>
          let (jumps, t, falls) ← prog.successors op
          if jumps
          then
            let i2 ← lift (UScalar.cast .Usize t)
            let (r1, hs2) ← prog.join hs1 n pc i2 h21
            let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
            match cf1 with
            | core.ops.control_flow.ControlFlow.Continue _ =>
              if falls
              then
                let i3 ← pc + 1#usize
                let (r2, hs3) ← prog.join hs2 n pc i3 h21
                let cf2 ← core.result.Result.Insts.CoreOpsTry.branch r2
                match cf2 with
                | core.ops.control_flow.ControlFlow.Continue _ =>
                  let cap1 ← if h21 > cap
                             then ok h21
                             else ok cap
                  prog.heights_loop ops hs3 n cap1 i3
                | core.ops.control_flow.ControlFlow.Break residual =>
                  let r3 ←
                    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                      Std.U32 (core.convert.FromSame prog.VerifyError)
                      residual
                  ok (r3, hs3)
              else
                let cap1 ← if h21 > cap
                           then ok h21
                           else ok cap
                let pc1 ← pc + 1#usize
                prog.heights_loop ops hs2 n cap1 pc1
            | core.ops.control_flow.ControlFlow.Break residual =>
              let r2 ←
                core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                  Std.U32 (core.convert.FromSame prog.VerifyError)
                  residual
              ok (r2, hs2)
          else
            if falls
            then
              let i2 ← pc + 1#usize
              let (r1, hs2) ← prog.join hs1 n pc i2 h21
              let cf1 ← core.result.Result.Insts.CoreOpsTry.branch r1
              match cf1 with
              | core.ops.control_flow.ControlFlow.Continue _ =>
                let cap1 ← if h21 > cap
                           then ok h21
                           else ok cap
                prog.heights_loop ops hs2 n cap1 i2
              | core.ops.control_flow.ControlFlow.Break residual =>
                let r2 ←
                  core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
                    Std.U32 (core.convert.FromSame prog.VerifyError)
                    residual
                ok (r2, hs2)
            else
              let cap1 ← if h21 > cap
                         then ok h21
                         else ok cap
              let pc1 ← pc + 1#usize
              prog.heights_loop ops hs1 n cap1 pc1
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ←
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual
              Std.U32 (core.convert.FromSame prog.VerifyError) residual
          ok (r1, hs1)

/-- The per-instruction checks of `heights_loop` before `body`. -/
def pre (hs : alloc.vec.Vec Std.U32) (pc : Std.Usize) (h : Std.U32) (op : prog.Op)
    (k : Result ((core.result.Result Std.U32 prog.VerifyError) × (alloc.vec.Vec Std.U32))) :
    Result ((core.result.Result Std.U32 prog.VerifyError) × (alloc.vec.Vec Std.U32)) :=
  match op with
  | .HasAttrs c =>
    if alloc.vec.Vec.len c = 0#usize
    then ok (core.result.Result.Err (prog.VerifyError.EmptyChain pc), hs) else k
  | .MkRec m => do
    let b ← prog.mkrec_ok m
    if b then k else ok (core.result.Result.Err (prog.VerifyError.Record pc), hs)
  | .IpRange i =>
    match i with
    | 0#uscalar => ok (core.result.Result.Err (prog.VerifyError.NoRange pc), hs)
    | _ => k
  | .Pick d => if d >= h then ok (core.result.Result.Err (prog.VerifyError.Pick pc), hs) else k
  | .Dup d => if d >= h then ok (core.result.Result.Err (prog.VerifyError.Dup pc), hs) else k
  | .TryBeg _ => if h != 0#u32 then ok (core.result.Result.Err (prog.VerifyError.Handler pc), hs) else k
  | _ => k

theorem heights_loop_unfold (ops : alloc.vec.Vec prog.Op) (hs : alloc.vec.Vec Std.U32)
    (n : Std.Usize) (cap : Std.U32) (pc : Std.Usize) :
    prog.heights_loop ops hs n cap pc =
      if pc < n then do
        let h ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U32) hs pc
        if h != prog.NO_HEIGHT then do
          let op ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Op) ops pc
          pre hs pc h op (body ops hs n cap pc h op)
        else
          let pc1 ← pc + 1#usize
          prog.heights_loop ops hs n cap pc1
      else ok (core.result.Result.Ok cap, hs) := by
  conv => lhs; rw [prog.heights_loop.eq_1]
  by_cases hpc : pc < n
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hpc), ite_eq_left_of_eq_true _ _ (eq_true hpc)]
    refine congrArg (Bind.bind (m := Result) _) (funext fun h => ?_)
    by_cases hh : (h != prog.NO_HEIGHT) = true
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hh), ite_eq_left_of_eq_true _ _ (eq_true hh)]
      refine congrArg (Bind.bind (m := Result) _) (funext fun op => ?_)
      cases op <;> rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hh), ite_eq_right_of_eq_false _ _ (eq_false hh)]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hpc), ite_eq_right_of_eq_false _ _ (eq_false hpc)]

/-! ### The specification (`wf_at` and `wf` of `prog.rs`) -/

/-- `NO_HEIGHT`. -/
def NOH : Nat := 4294967295

theorem noh_val : prog.NO_HEIGHT.val = NOH := by
  unfold prog.NO_HEIGHT; rfl

theorem eq_noh_iff (x : Std.U32) : x = prog.NO_HEIGHT ↔ x.val = NOH := by
  rw [← noh_val]; exact ⟨fun h => h ▸ rfl, fun h => UScalar.eq_of_val_eq h⟩

/-- The height recorded for instruction `k`, `NO_HEIGHT` past the end. -/
def hgt (hs : List Std.U32) (k : Nat) : Nat :=
  match hs[k]? with
  | some x => x.val
  | none => NOH

theorem hgt_of_lt (hs : List Std.U32) (k : Nat) (h : k < hs.length) : hgt hs k = hs[k].val := by
  simp [hgt, List.getElem?_eq_getElem h]

theorem hgt_of_ge (hs : List Std.U32) (k : Nat) (h : hs.length ≤ k) : hgt hs k = NOH := by
  simp [hgt, List.getElem?_eq_none h]

theorem hgt_set (hs : List Std.U32) (t k : Nat) (x : Std.U32) :
    hgt (hs.set t x) k = if k = t ∧ t < hs.length then x.val else hgt hs k := by
  unfold hgt
  by_cases h1 : k = t
  · subst h1
    by_cases h2 : k < hs.length
    · simp [h2]
    · simp [h2]
  · simp [h1, List.getElem?_set_ne (Ne.symm h1)]

/-- `spec_effect`: (cells popped, cells pushed). -/
def effN : prog.Op → Nat × Nat
  | .PushBool _ | .PushInt _ | .PushNum _ _ | .PushRef _ _ | .LoadVar _ | .Pick _ | .Dup _
  | .VarAttr _ _ _ _ | .VarEqLit _ _ _ _ => (0, 1)
  | .Jmp _ | .JmpAct _ _ | .JmpUid _ _ _ | .Raise _ | .SetErr _ | .TryBeg _ | .TryEnd | .Halt
  | .SetResLit _ _ _ => (0, 0)
  | .JmpFalse _ | .JmpTrue _ | .Ret | .SetRes _ => (1, 0)
  | .MkSet n | .IpRange n => (n.val, 1)
  | .MkRec m => (m.n.val, 1)
  | .Not | .Neg | .IsEmpty | .IsType _ | .Like _ | .GetAttr _ _ | .HasAttr _ | .HasAttrs _
  | .DurMs | .DurSecs | .DurMins | .DurHours | .DurDays | .DtTime | .DtDate | .IpV4 | .IpV6
  | .IpLoopback | .IpMulticast | .EqLit _ _ _ | .LtInt _ _ | .LeInt _ _ => (1, 1)
  | _ => (2, 1)

/-- The postcondition of `successors`: (has a jump target, the target, falls through). -/
def succN : prog.Op → Bool × Nat × Bool
  | .Jmp t | .VarAttr _ _ _ t | .EqLit _ _ t | .LtInt _ t | .LeInt _ t | .SetResLit _ _ t
  | .VarEqLit _ _ _ t => (true, t.val, false)
  | .JmpFalse t | .JmpTrue t | .TryBeg t => (true, t.val, true)
  | .Ret | .Raise _ | .Halt | .JmpAct _ _ | .JmpUid _ _ _ => (false, 0, false)
  | _ => (false, 0, true)

/-- `t` is a target of the table of a `jmpact` or a `jmpuid`: an entry's or the default. -/
def TblTarget : prog.Op → Nat → Prop
  | .JmpAct tbl d, t => t = d.val ∨ ∃ e ∈ tbl.val, t = e.2.1.val
  | .JmpUid _ tbl d, t => t = d.val ∨ ∃ e ∈ tbl.val, t = e.2.1.val
  | _, _ => False

/-- The targets of the table of `op` (if it is a `jmpact`) are later instructions of a program
    of length `n` and have height `h2`. -/
def TblOk (op : prog.Op) (n : Nat) (hs : List Std.U32) (pc h2 : Nat) : Prop :=
  ∀ t, TblTarget op t → pc < t ∧ t < n ∧ hgt hs t = h2

/-- `succ_ok`: the successors of instruction `pc` (with `op`) are later instructions of a
    program of length `n` and have height `h2`. -/
def SuccOk (op : prog.Op) (n : Nat) (hs : List Std.U32) (pc h2 : Nat) : Prop :=
  ((succN op).1 = true → pc < (succN op).2.1 ∧ (succN op).2.1 < n ∧ hgt hs (succN op).2.1 = h2) ∧
  ((succN op).2.2 = true → pc + 1 < n ∧ hgt hs (pc + 1) = h2) ∧
  TblOk op n hs pc h2

/-- `pc'` is a successor of instruction `pc` (with `op`). -/
def SuccOf (op : prog.Op) (pc pc' : Nat) : Prop :=
  ((succN op).1 = true ∧ pc' = (succN op).2.1) ∨ ((succN op).2.2 = true ∧ pc' = pc + 1) ∨
  TblTarget op pc'

/-- `mkrec_wf`. -/
def MkRecWf (m : prog.MkRec) : Prop :=
  m.keys.length = m.idx.length ∧ ∀ i (hi : i < m.idx.length), m.idx.val[i].val < m.n.val

/-- The operand conditions of `wf_at`, at height `h`. -/
def OpOk : prog.Op → Nat → Prop
  | .IpRange n, _ => 1 ≤ n.val
  | .MkRec m, _ => MkRecWf m
  | .HasAttrs c, _ => 0 < c.length
  | .Pick d, h => d.val < h
  | .Dup d, h => d.val < h
  | .TryBeg _, h => h = 0
  | _, _ => True

/-- `wf_at`. -/
def WfAt (ops : List prog.Op) (hs : List Std.U32) (cap pc : Nat) : Prop :=
  ∀ op, ops[pc]? = some op → hgt hs pc ≠ NOH →
    hgt hs pc ≤ cap ∧ (effN op).1 ≤ hgt hs pc ∧ hgt hs pc - (effN op).1 + (effN op).2 ≤ cap ∧
    SuccOk op ops.length hs pc (hgt hs pc - (effN op).1 + (effN op).2) ∧ OpOk op (hgt hs pc)

/-- `wf`. -/
structure WfP (p : prog.Program) : Prop where
  ne : 0 < p.ops.length
  len : p.heights.length = p.ops.length
  h0 : hgt p.heights.val 0 = 0
  cap : p.cap.val < NOH
  wfat : ∀ pc, pc < p.ops.length → WfAt p.ops.val p.heights.val p.cap.val pc

/-- `lemma_wf_at_mono`. -/
theorem WfAt.mono {ops : List prog.Op} {hs1 hs2 : List Std.U32} {cap1 cap2 q : Nat}
    (h : WfAt ops hs1 cap1 q) (hc : cap1 ≤ cap2) (hcap : cap1 < NOH) (hq : hgt hs2 q = hgt hs1 q)
    (hk : ∀ k, hgt hs1 k ≠ NOH → hgt hs2 k = hgt hs1 k) : WfAt ops hs2 cap2 q := by
  intro op hop hn
  rw [hq] at hn ⊢
  obtain ⟨a, b, c, ⟨d1, d2, d3⟩, e⟩ := h op hop hn
  refine ⟨by omega, b, by omega, ⟨fun hj => ?_, fun hf => ?_, fun t ht => ?_⟩, e⟩
  · obtain ⟨x, y, z⟩ := d1 hj
    exact ⟨x, y, by rw [hk _ (by omega), z]⟩
  · obtain ⟨x, z⟩ := d2 hf
    exact ⟨x, by rw [hk _ (by omega), z]⟩
  · obtain ⟨x, y, z⟩ := d3 t ht
    exact ⟨x, y, by rw [hk _ (by omega), z]⟩

/-! ### The functions `verify` calls -/

@[step]
theorem effect_spec (op : prog.Op) :
    prog.effect op ⦃ pop push => pop.val = (effN op).1 ∧ push.val = (effN op).2 ⦄ := by
  cases op <;> simp [prog.effect, effN]

@[step]
theorem successors_spec (op : prog.Op) :
    prog.successors op ⦃ j t f => j = (succN op).1 ∧ t.val = (succN op).2.1 ∧ f = (succN op).2.2 ⦄ := by
  cases op <;> simp [prog.successors, succN]

theorem effect_eq (op : prog.Op) : ∃ pop push : Std.U32, prog.effect op = ok (pop, push) ∧
    pop.val = (effN op).1 ∧ push.val = (effN op).2 := by
  cases op <;> simp [prog.effect, effN]

/-- `join`: on success the target `t` is a later instruction with height `h`; only a
    `NO_HEIGHT` entry at `t` is written. -/
@[step]
theorem join_spec (hs : alloc.vec.Vec Std.U32) (n pc t : Std.Usize) (h : Std.U32)
    (hl : hs.length = n.val) :
    prog.join hs n pc t h ⦃ r hs' => hs'.length = n.val ∧
      (∀ k, hgt hs.val k ≠ NOH → hgt hs'.val k = hgt hs.val k) ∧
      (∀ k, k ≠ t.val → hgt hs'.val k = hgt hs.val k) ∧
      (r = .Ok () → pc.val < t.val ∧ t.val < n.val ∧ hgt hs'.val t.val = h.val) ⦄ := by
  unfold prog.join
  split
  · simp only [WP.spec_ok]; refine ⟨hl, fun _ _ => rfl, fun _ _ => rfl, fun h => by cases h⟩
  split
  · simp only [WP.spec_ok]; refine ⟨hl, fun _ _ => rfl, fun _ _ => rfl, fun h => by cases h⟩
  step as ⟨cur, hcur⟩
  have hcur' : hgt hs.val t.val = cur.val := by rw [hgt_of_lt _ _ (by scalar_tac), hcur]
  split
  next he =>
    step as ⟨x, back, hx, hback⟩
    simp only [hback, alloc.vec.Vec.set_length]
    refine ⟨hl, fun k hk => ?_, fun k hk => ?_, fun _ => ⟨by scalar_tac, by scalar_tac, ?_⟩⟩
    · simp only [alloc.vec.Vec.set_val_eq, hgt_set]
      split
      · next hh => obtain ⟨rfl, _⟩ := hh; rw [hcur'] at hk; exact absurd ((eq_noh_iff _).mp he) hk
      · rfl
    · simp only [alloc.vec.Vec.set_val_eq, hgt_set]; simp [hk]
    · simp only [alloc.vec.Vec.set_val_eq, hgt_set]; simp; scalar_tac
  split
  next _ he =>
    simp only [WP.spec_ok]
    refine ⟨hl, fun _ _ => rfl, fun _ _ => rfl, fun _ => ⟨by scalar_tac, by scalar_tac, ?_⟩⟩
    rw [hcur', he]
  · simp only [WP.spec_ok]; refine ⟨hl, fun _ _ => rfl, fun _ _ => rfl, fun h => by cases h⟩

/-- `hs'` extends `hs` by filling in `NO_HEIGHT` entries after `pc` with `h2`. -/
structure Grow (hs hs' : List Std.U32) (pc h2 : Nat) : Prop where
  len : hs'.length = hs.length
  keep : ∀ k, hgt hs k ≠ NOH → hgt hs' k = hgt hs k
  wr : ∀ k, hgt hs' k ≠ hgt hs k → pc < k ∧ hgt hs' k = h2

theorem Grow.refl (hs : List Std.U32) (pc h2 : Nat) : Grow hs hs pc h2 :=
  ⟨rfl, fun _ _ => rfl, fun _ h => absurd rfl h⟩

theorem Grow.trans {hs hs1 hs2 : List Std.U32} {pc h2 : Nat}
    (g1 : Grow hs hs1 pc h2) (g2 : Grow hs1 hs2 pc h2) : Grow hs hs2 pc h2 := by
  refine ⟨g2.len.trans g1.len, fun k hk => ?_, fun k hk => ?_⟩
  · rw [g2.keep k (by rw [g1.keep k hk]; exact hk), g1.keep k hk]
  · by_cases e : hgt hs2 k = hgt hs1 k
    · rw [e] at hk ⊢; exact g1.wr k hk
    · exact g2.wr k e

theorem Grow.join {hs hs' : List Std.U32} {pc t h2 : Nat} (hl : hs'.length = hs.length)
    (hk : ∀ k, hgt hs k ≠ NOH → hgt hs' k = hgt hs k) (hu : ∀ k, k ≠ t → hgt hs' k = hgt hs k)
    (ho : pc < t ∧ hgt hs' t = h2) : Grow hs hs' pc h2 := by
  refine ⟨hl, hk, fun k hne => ?_⟩
  by_cases e : k = t
  · subst e; exact ho
  · exact absurd (hu k e) hne

/-- What `join_table_loop` and `join_extra` leave: on success, `hs'` grows `hs` and gives the
    targets of the table their height. -/
def JoinPost (op : prog.Op) (hs : alloc.vec.Vec Std.U32) (n pc h : Nat)
    (r : core.result.Result Unit prog.VerifyError) (hs' : alloc.vec.Vec Std.U32) : Prop :=
  r = .Ok () → hs'.length = n ∧ Grow hs.val hs'.val pc h ∧ TblOk op n hs'.val pc h

theorem join_table_loop_spec (op : prog.Op) (hs : alloc.vec.Vec Std.U32) (n pc : Std.Usize)
    (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (d h : Std.U32) (i : Std.Usize)
    (hop : ∀ t, TblTarget op t ↔ (t = d.val ∨ ∃ e ∈ tbl.val, t = e.2.1.val))
    (hl : hs.length = n.val) (hh : h.val ≠ NOH)
    (hi : ∀ j (hj : j < tbl.val.length), j < i.val →
      pc.val < (tbl.val[j]).2.1.val ∧ (tbl.val[j]).2.1.val < n.val ∧ hgt hs.val (tbl.val[j]).2.1.val = h.val) :
    prog.join_table_loop hs n pc tbl d h i ⦃ r hs' =>
      JoinPost op hs n.val pc.val h.val r hs' ⦄ := by
  have hlv : hs.val.length = n.val := by simpa [alloc.vec.Vec.length] using hl
  rw [prog.join_table_loop.eq_1]
  split
  · next hlt =>
    have hil : i.val < tbl.val.length := by simpa [alloc.vec.Vec.len] using hlt
    step as ⟨e1, e2, e3, he⟩
    step as ⟨i2, hi2⟩
    step with join_spec hs n pc i2 h hl as ⟨r, hs1, hl1, hk1, hu1, ho1⟩
    cases r with
    | Err _ =>
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, JoinPost]
    | Ok u =>
      obtain ⟨o1, o2, o3⟩ := ho1 rfl
      have hl1v : hs1.val.length = hs.val.length := by
        simp only [alloc.vec.Vec.length] at hl1; omega
      have g1 : Grow hs.val hs1.val pc.val h.val := Grow.join hl1v hk1 hu1 ⟨o1, o3⟩
      have hev : (tbl.val[i.val]).2.1 = e2 := by
        rw [← he]
      have hi2v : i2.val = e2.val := by rw [hi2]; scalar_tac
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step as ⟨i3, hi3⟩
      apply WP.spec_mono (join_table_loop_spec op hs1 n pc tbl d h i3 hop hl1 hh ?_)
      · rintro ⟨r, hs'⟩ hp hr
        obtain ⟨a, g2, c⟩ := hp hr
        exact ⟨a, Grow.trans g1 g2, c⟩
      · intro j hj hji
        by_cases hji' : j < i.val
        · obtain ⟨b1, b2, b3⟩ := hi j hj hji'
          exact ⟨b1, b2, by rw [hk1 _ (by rw [b3]; exact hh), b3]⟩
        · have : j = i.val := by scalar_tac
          subst this
          rw [hev, ← hi2v]
          exact ⟨o1, o2, o3⟩
  · next hge =>
    have hil : tbl.val.length ≤ i.val := by simp [alloc.vec.Vec.len] at hge; scalar_tac
    step as ⟨i2, hi2⟩
    step with join_spec hs n pc i2 h hl as ⟨r, hs1, hl1, hk1, hu1, ho1⟩
    intro hr
    subst hr
    obtain ⟨o1, o2, o3⟩ := ho1 rfl
    have hl1v : hs1.val.length = hs.val.length := by
      simp only [alloc.vec.Vec.length] at hl1; omega
    have hi2v : i2.val = d.val := by rw [hi2]; scalar_tac
    refine ⟨hl1, Grow.join hl1v hk1 hu1 ⟨o1, o3⟩, fun t ht => ?_⟩
    rcases (hop t).1 ht with rfl | ⟨e, hem, rfl⟩
    · rw [← hi2v]; exact ⟨o1, o2, o3⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hem
      obtain ⟨b1, b2, b3⟩ := hi j hj (by omega)
      exact ⟨b1, b2, by rw [hk1 _ (by rw [b3]; exact hh), b3]⟩
termination_by tbl.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem join_extra_spec (hs : alloc.vec.Vec Std.U32) (n pc : Std.Usize) (op : prog.Op)
    (h : Std.U32) (hl : hs.length = n.val) (hh : h.val ≠ NOH) :
    prog.join_extra hs n pc op h ⦃ r hs' => JoinPost op hs n.val pc.val h.val r hs' ⦄ := by
  unfold prog.join_extra
  cases op
  case JmpAct tbl d =>
    simp only [prog.join_table]
    exact join_table_loop_spec _ hs n pc tbl d h 0#usize (fun t => Iff.rfl) hl hh
      (by intro j _ hj; simp at hj)
  case JmpUid v tbl d =>
    simp only [prog.join_table]
    exact join_table_loop_spec _ hs n pc tbl d h 0#usize (fun t => Iff.rfl) hl hh
      (by intro j _ hj; simp at hj)
  all_goals
    simp only [WP.spec_ok, JoinPost]
    intro _
    exact ⟨hl, Grow.refl _ _ _, fun t ht => by simp [TblTarget] at ht⟩

theorem TblOk.grow {op : prog.Op} {n : Nat} {hs hs' : List Std.U32} {pc h : Nat}
    (ht : TblOk op n hs pc h) (hh : h ≠ NOH) (g : Grow hs hs' pc h) : TblOk op n hs' pc h := by
  intro t htt
  obtain ⟨a, b, c⟩ := ht t htt
  exact ⟨a, b, by rw [g.keep t (by rw [c]; exact hh), c]⟩

theorem mkrec_ok_loop_spec (m : Std.U32) (v : alloc.vec.Vec Std.U32) (i : Std.Usize)
    (hi : ∀ k (hk : k < v.val.length), k < i.val → v.val[k].val < m.val) :
    prog.mkrec_ok_loop m v i ⦃ b => b = true → ∀ k (hk : k < v.val.length), v.val[k].val < m.val ⦄ := by
  rw [prog.mkrec_ok_loop.eq_1]
  split
  · step as ⟨x, hx⟩
    split
    · simp
    · step as ⟨i1, hi1⟩
      apply mkrec_ok_loop_spec m v i1
      intro k hkl hk
      by_cases hki : k < i.val
      · exact hi k hkl hki
      · have : k = i.val := by scalar_tac
        subst this
        rw [← hx]; scalar_tac
  · simp only [WP.spec_ok]
    intro _ k hk
    exact hi k hk (by scalar_tac)
termination_by v.length - i.val
decreasing_by scalar_decr_tac

@[step]
theorem mkrec_ok_spec (m : prog.MkRec) : prog.mkrec_ok m ⦃ b => b = true → MkRecWf m ⦄ := by
  unfold prog.mkrec_ok
  simp only
  split
  · simp
  · apply WP.spec_mono (mkrec_ok_loop_spec m.n m.idx 0#usize (by intro k _ hk; simp at hk))
    intro b hb hbt
    refine ⟨by simp_all [alloc.vec.Vec.len], fun k hk => hb hbt k hk⟩

@[step]
theorem no_heights_spec (n : Std.Usize) :
    prog.no_heights n ⦃ r => r.length = n.val ∧ ∀ j, j < n.val → hgt r.val j = NOH ⦄ := by
  unfold prog.no_heights
  apply WP.spec_mono (alloc.vec.from_elem_spec core.clone.CloneU32 prog.NO_HEIGHT n rfl)
  rintro r ⟨hr, hl⟩
  refine ⟨hl, fun j hj => ?_⟩
  rw [hgt, hr, List.getElem?_replicate_of_lt hj]; exact noh_val

/-! ### The loop invariant of `heights_loop` -/

/-- The invariant of `heights_loop` at `pc` (the Verus loop invariant of `heights`). -/
structure LInv (ops : List prog.Op) (hs : List Std.U32) (cap pc : Nat) : Prop where
  len : hs.length = ops.length
  nlt : ops.length < NOH
  h0 : hgt hs 0 = 0
  capl : cap < NOH
  pcle : pc ≤ ops.length
  done : ∀ q, q < pc → WfAt ops hs cap q
  todo : ∀ q, pc ≤ q → hgt hs q ≠ NOH → hgt hs q ≤ cap

/-- The postcondition of `heights_loop`. -/
def Post (ops : List prog.Op)
    (r : core.result.Result Std.U32 prog.VerifyError × alloc.vec.Vec Std.U32) : Prop :=
  ∀ c, r.1 = .Ok c → r.2.length = ops.length ∧ hgt r.2.val 0 = 0 ∧ c.val < NOH ∧
    ∀ q, q < ops.length → WfAt ops r.2.val c.val q

theorem post_err (ops : List prog.Op) (e : prog.VerifyError) (hs : alloc.vec.Vec Std.U32) :
    Post ops (.Err e, hs) := fun _ h => by cases h

/-- One iteration on a reachable instruction preserves the invariant, for any `hs'` that only
    fills in `NO_HEIGHT` entries after `pc` with the height `h2` after the instruction, and
    gives its successors that height. -/
theorem inv_next {ops : List prog.Op} {hs hs' : List Std.U32} {cap pc h2 : Nat} {op : prog.Op}
    (hI : LInv ops hs cap pc) (hpc : pc < ops.length) (hop : ops[pc]? = some op)
    (hn : hgt hs pc ≠ NOH) (hok : OpOk op (hgt hs pc)) (hpop : (effN op).1 ≤ hgt hs pc)
    (hh2 : hgt hs pc - (effN op).1 + (effN op).2 = h2) (hlt : h2 < NOH)
    (hl : hs'.length = hs.length)
    (hkeep : ∀ k, hgt hs k ≠ NOH → hgt hs' k = hgt hs k)
    (hw : ∀ k, hgt hs' k ≠ hgt hs k → pc < k ∧ hgt hs' k = h2)
    (hsucc : SuccOk op ops.length hs' pc h2) :
    LInv ops hs' (max cap h2) (pc + 1) := by
  have heq : ∀ k, k ≤ pc → hgt hs' k = hgt hs k := fun k hk =>
    Classical.byContradiction fun h => by have := (hw k h).1; omega
  refine ⟨hl.trans hI.len, hI.nlt, (heq 0 (Nat.zero_le _)).trans hI.h0, by have := hI.capl; omega,
    by omega, fun q hq => ?_, fun q hq hqn => ?_⟩
  · rcases Nat.lt_or_ge q pc with hq' | hq'
    · exact (hI.done q hq').mono (Nat.le_max_left _ _) hI.capl (heq q (by omega)) hkeep
    · have : q = pc := by omega
      subst this
      intro op' hop' hn'
      rw [hop] at hop'; cases hop'
      rw [heq q (Nat.le_refl _)] at hn' ⊢
      have := hI.todo q (Nat.le_refl _) hn'
      refine ⟨by omega, hpop, by omega, ?_, hok⟩
      rw [hh2]; exact hsucc
  · by_cases e : hgt hs' q = hgt hs q
    · rw [e] at hqn ⊢; have := hI.todo q (by omega) hqn; omega
    · have := (hw q e).2; omega

theorem cap_spec (h21 cap : Std.U32) :
    (if h21 > cap then ok h21 else ok cap : Result Std.U32) ⦃ c => c.val = max cap.val h21.val ⦄ := by
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem body_spec (ops : alloc.vec.Vec prog.Op) (hs : alloc.vec.Vec Std.U32) (n : Std.Usize)
    (cap : Std.U32) (pc : Std.Usize) (h : Std.U32) (op : prog.Op)
    (hI : LInv ops.val hs.val cap.val pc.val) (hnl : n.val = ops.length) (hpc : pc.val < n.val)
    (hop : ops.val[pc.val]? = some op) (hh : hgt hs.val pc.val = h.val) (hnoh : h.val ≠ NOH)
    (hok : OpOk op h.val)
    (IH : ∀ (hs' : alloc.vec.Vec Std.U32) (cap' : Std.U32) (pc1 : Std.Usize),
      pc1.val = pc.val + 1 → LInv ops.val hs'.val cap'.val pc1.val →
      prog.heights_loop ops hs' n cap' pc1 ⦃ r => Post ops.val r ⦄) :
    body ops hs n cap pc h op ⦃ r => Post ops.val r ⦄ := by
  have hNO : prog.NO_HEIGHT.val = 4294967295 := noh_val
  have hNO' : NOH = 4294967295 := rfl
  have hlen : hs.length = n.val := by have := hI.len; simp_all [alloc.vec.Vec.length]
  unfold body
  step as ⟨pop, push, hpop, hpush⟩
  split
  · exact (WP.spec_ok _).mpr (post_err _ _ _)
  step as ⟨h2, hh2⟩
  step as ⟨i, hi⟩
  split
  · exact (WP.spec_ok _).mpr (post_err _ _ _)
  step as ⟨i1, hi1⟩
  split
  · exact (WP.spec_ok _).mpr (post_err _ _ _)
  step as ⟨h21, hh21⟩
  have hlt : h21.val < NOH := by scalar_tac
  have hnoh21 : h21.val ≠ NOH := by omega
  have hh2' : hgt hs.val pc.val - (effN op).1 + (effN op).2 = h21.val := by rw [hh]; scalar_tac
  have hpop' : (effN op).1 ≤ hgt hs.val pc.val := by rw [hh]; scalar_tac
  have hnoh' : hgt hs.val pc.val ≠ NOH := by rw [hh]; exact hnoh
  have hpcl : pc.val < ops.length := by omega
  have next : ∀ (hs' : alloc.vec.Vec Std.U32) (pc1 : Std.Usize), pc1.val = pc.val + 1 →
      Grow hs.val hs'.val pc.val h21.val → SuccOk op ops.length hs'.val pc.val h21.val →
      ∀ cap1 : Std.U32, cap1.val = max cap.val h21.val →
      prog.heights_loop ops hs' n cap1 pc1 ⦃ r => Post ops.val r ⦄ := by
    intro hs' pc1 hp g hsu cap1 hc
    apply IH hs' cap1 pc1 hp
    rw [hc, hp]
    exact inv_next hI hpcl hop hnoh' (hh ▸ hok) hpop' hh2' hlt g.len g.keep g.wr hsu
  have hlen' : ∀ hs' : alloc.vec.Vec Std.U32, hs'.length = n.val → hs'.val.length = hs.val.length := by
    intro hs' h; simp only [alloc.vec.Vec.length] at h hlen; omega
  step with join_extra_spec hs n pc op h21 hlen hnoh21 as ⟨r0, hs0, hp0⟩
  cases r0 with
  | Err e => simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Post]
  | Ok u0 =>
  obtain ⟨hl0, g0, ht0⟩ := hp0 rfl
  have hn : n.val = ops.length := hnl
  rw [hn] at ht0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step as ⟨j, t, f, hj, ht, hf⟩
  split
  · next hjt =>
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = t.val := by rw [hi2]; scalar_tac
    step with join_spec hs0 n pc i2 h21 hl0 as ⟨r, hs1, hl1, hk1, hu1, ho1⟩
    cases r with
    | Err e => simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Post]
    | Ok u =>
      obtain ⟨o1, o2, o3⟩ := ho1 rfl
      have g1 : Grow hs0.val hs1.val pc.val h21.val :=
        Grow.join ((hlen' hs1 hl1).trans g0.len.symm) hk1 hu1 ⟨o1, o3⟩
      simp only [bind_ok]
      split
      · next hft =>
        step as ⟨i3, hi3⟩
        step with join_spec hs1 n pc i3 h21 hl1 as ⟨r1, hs2, hl2, hk2, hu2, ho2⟩
        cases r1 with
        | Err e => simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          Post]
        | Ok u =>
          obtain ⟨p1, p2, p3⟩ := ho2 rfl
          have g2 : Grow hs1.val hs2.val pc.val h21.val :=
            Grow.join (by have := hlen' hs2 hl2; have := hlen' hs1 hl1; omega) hk2 hu2 ⟨p1, p3⟩
          simp only [bind_ok]
          step with cap_spec h21 cap as ⟨cap1, hc1⟩
          refine next hs2 i3 hi3 (Grow.trans g0 (Grow.trans g1 g2))
            ⟨fun _ => ?_, fun _ => ?_, ht0.grow hnoh21 (Grow.trans g1 g2)⟩ cap1 hc1
          · refine ⟨by omega, by omega, ?_⟩
            rw [← ht, ← hi2v, hk2 _ (by omega), o3]
          · refine ⟨by omega, ?_⟩
            rw [← hi3, p3]
      · next hft =>
        step with cap_spec h21 cap as ⟨cap1, hc1⟩
        step as ⟨pc1, hpc1⟩
        refine next hs1 pc1 hpc1 (Grow.trans g0 g1)
          ⟨fun _ => ?_, fun hf' => ?_, ht0.grow hnoh21 g1⟩ cap1 hc1
        · refine ⟨by omega, by omega, ?_⟩
          rw [← ht, ← hi2v, o3]
        · simp_all
  · next hjt =>
    split
    · next hft =>
      step as ⟨i2, hi2⟩
      step with join_spec hs0 n pc i2 h21 hl0 as ⟨r, hs1, hl1, hk1, hu1, ho1⟩
      cases r with
      | Err e => simp [
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, Post]
      | Ok u =>
        obtain ⟨o1, o2, o3⟩ := ho1 rfl
        have g1 : Grow hs0.val hs1.val pc.val h21.val :=
          Grow.join ((hlen' hs1 hl1).trans g0.len.symm) hk1 hu1 ⟨o1, o3⟩
        simp only [bind_ok]
        step with cap_spec h21 cap as ⟨cap1, hc1⟩
        refine next hs1 i2 hi2 (Grow.trans g0 g1)
          ⟨fun hj' => ?_, fun _ => ?_, ht0.grow hnoh21 g1⟩ cap1 hc1
        · simp_all
        · refine ⟨by omega, ?_⟩
          rw [← hi2, o3]
    · next hft =>
      step with cap_spec h21 cap as ⟨cap1, hc1⟩
      step as ⟨pc1, hpc1⟩
      refine next hs0 pc1 hpc1 g0 ⟨fun hj' => ?_, fun hf' => ?_, ht0⟩ cap1 hc1
      · simp_all
      · simp_all

theorem pre_spec (ops : List prog.Op) (hs : alloc.vec.Vec Std.U32) (pc : Std.Usize) (h : Std.U32)
    (op : prog.Op) (k : Result ((core.result.Result Std.U32 prog.VerifyError) × (alloc.vec.Vec Std.U32)))
    (hk : OpOk op h.val → k ⦃ r => Post ops r ⦄) : pre hs pc h op k ⦃ r => Post ops r ⦄ := by
  cases op
  case HasAttrs c =>
    simp only [pre]
    split
    · exact (WP.spec_ok _).mpr (post_err _ _ _)
    · apply hk; simp only [OpOk]; simp only [alloc.vec.Vec.len] at *; scalar_tac
  case MkRec m =>
    simp only [pre]
    step as ⟨b, hb⟩
    split
    · exact hk (hb ‹_›)
    · exact (WP.spec_ok _).mpr (post_err _ _ _)
  case IpRange i =>
    simp only [pre]
    split
    · exact (WP.spec_ok _).mpr (post_err _ _ _)
    · next hi =>
      apply hk; simp only [OpOk]
      apply Nat.one_le_iff_ne_zero.mpr
      intro h0; exact hi (UScalar.eq_of_val_eq (by rw [h0]; rfl))
  case Pick d =>
    simp only [pre]
    split
    · exact (WP.spec_ok _).mpr (post_err _ _ _)
    · apply hk; simp only [OpOk]; scalar_tac
  case Dup d =>
    simp only [pre]
    split
    · exact (WP.spec_ok _).mpr (post_err _ _ _)
    · apply hk; simp only [OpOk]; scalar_tac
  case TryBeg t =>
    simp only [pre]
    split
    · exact (WP.spec_ok _).mpr (post_err _ _ _)
    · apply hk; simp only [OpOk]; simp_all
  all_goals exact hk trivial

theorem inv_skip {ops : List prog.Op} {hs : List Std.U32} {cap pc : Nat}
    (hI : LInv ops hs cap pc) (hpc : pc < ops.length) (hn : hgt hs pc = NOH) :
    LInv ops hs cap (pc + 1) := by
  refine ⟨hI.len, hI.nlt, hI.h0, hI.capl, by omega, fun q hq => ?_, fun q hq => hI.todo q (by omega)⟩
  rcases Nat.lt_or_ge q pc with hq' | hq'
  · exact hI.done q hq'
  · have : q = pc := by omega
    subst this
    intro _ _ h; exact absurd hn h

theorem heights_loop_spec (ops : alloc.vec.Vec prog.Op) (n : Std.Usize) (hn : n.val = ops.length)
    (hs : alloc.vec.Vec Std.U32) (cap : Std.U32) (pc : Std.Usize)
    (hI : LInv ops.val hs.val cap.val pc.val) :
    prog.heights_loop ops hs n cap pc ⦃ r => Post ops.val r ⦄ := by
  have hNO : prog.NO_HEIGHT.val = 4294967295 := noh_val
  have hNO' : NOH = 4294967295 := rfl
  have hlen : hs.val.length = n.val := by have := hI.len; simp_all [alloc.vec.Vec.length]
  rw [heights_loop_unfold]
  split
  · next hpc =>
    step as ⟨h, hh⟩
    have hgh : hgt hs.val pc.val = h.val := by rw [hgt_of_lt _ _ (by scalar_tac), hh]
    split
    · next hne =>
      have hnoh : h.val ≠ NOH := by
        intro e; apply (bne_iff_ne.mp hne); exact (eq_noh_iff h).mpr e
      step as ⟨op, hop⟩
      apply pre_spec; intro hok
      refine body_spec ops hs n cap pc h op hI hn hpc ?_ hgh hnoh hok
        (fun hs' cap' pc1 hp hI' => heights_loop_spec ops n hn hs' cap' pc1 hI')
      rw [hop]; exact List.getElem?_eq_getElem (by scalar_tac)
    · next hne =>
      have hnoh : h.val = NOH := by
        have : h.val = prog.NO_HEIGHT.val := by simpa using hne
        rw [this, noh_val]
      step as ⟨pc1, hpc1⟩
      apply heights_loop_spec ops n hn hs cap pc1
      rw [hpc1]; exact inv_skip hI (by scalar_tac) (hgh.trans hnoh)
  · next hpc =>
    simp only [WP.spec_ok]
    intro c hc
    cases hc
    refine ⟨hI.len, hI.h0, hI.capl, fun q hq => hI.done q ?_⟩
    have := hI.pcle; scalar_tac
termination_by n.val - pc.val
decreasing_by all_goals scalar_decr_tac

/-! ### `verify` -/

/-- `uses_entities` (the lookup flags of a program) returns. Its value only affects speed. -/
theorem uses_entities_loop_ok (ops : alloc.vec.Vec prog.Op) (a b c : Bool)
    (i : Std.Usize) : prog.uses_entities_loop ops a b c i ⦃ _ => True ⦄ := by
  rw [prog.uses_entities_loop.eq_1]
  split
  · rename_i hc
    have hlt : i.val < ops.length := by
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc; scalar_tac
    step as ⟨o, ho⟩
    have e1 : ∃ r, prog.reads_entity o = ok r := by unfold prog.reads_entity; split <;> simp
    have e2 : ∀ v, ∃ l, prog.loads_var o v = ok l := by
      intro v
      unfold prog.loads_var
      split <;> try simp
      all_goals first
        | (rename_i w _ _ _; cases w <;> cases v <;> simp [prog.var_eq])
        | (rename_i w; cases w <;> cases v <;> simp [prog.var_eq])
    obtain ⟨r, hr⟩ := e1
    obtain ⟨p, hp⟩ := e2 prog.Var.Principal
    obtain ⟨q, hq⟩ := e2 prog.Var.Resource
    have : i.val + 1 ≤ Usize.max := by
      have := ops.property; simp only [alloc.vec.Vec.length] at hlt ⊢; scalar_tac
    simp only [hr, hp, hq, bind_ok]
    step as ⟨i2, hi2⟩
    exact uses_entities_loop_ok ops _ _ _ i2
  · simp
termination_by ops.length - i.val
decreasing_by all_goals scalar_decr_tac

theorem uses_entities_ok (ops : alloc.vec.Vec prog.Op) :
    prog.uses_entities ops ⦃ _ => True ⦄ := by
  unfold prog.uses_entities
  step with uses_entities_loop_ok ops false false false 0#usize as ⟨r, l⟩

/-- What Verus proves of `verify` (`ensures r matches Ok(p) ==> wf(&p)`), plus that the program
    holds the given instructions and literals. -/
theorem verify_wf (ops : alloc.vec.Vec prog.Op) (lits : alloc.vec.Vec Std.U8) :
    prog.verify ops lits ⦃ r => ∀ p, r = .Ok p → WfP p ∧ p.ops = ops ∧ p.lits = lits ⦄ := by
  have hNO : prog.NO_HEIGHT.val = 4294967295 := noh_val
  have hNO' : NOH = 4294967295 := rfl
  unfold prog.verify
  simp only
  split
  · simp
  step as ⟨i, hi⟩
  split
  · simp
  next hn0 hnn =>
  step as ⟨hs, hl, hv⟩
  step as ⟨x, back, hx, hback⟩
  have hn : (alloc.vec.Vec.len ops).val = ops.length := by simp [alloc.vec.Vec.len]
  have hiv : i.val = 4294967295 := by rw [hi]; scalar_tac
  have hI : LInv ops.val (back 0#u32).val (0#u32 : Std.U32).val (0#usize : Std.Usize).val := by
    have hl' : hs.val.length = ops.val.length := by
      rw [hn] at hl; exact hl
    refine ⟨?_, ?_, ?_, ?_, ?_, fun q hq => by simp at hq, fun q _ hq => ?_⟩
    · simp [hback, hl']
    · simp only [alloc.vec.Vec.len] at hnn; scalar_tac
    · rw [hback, alloc.vec.Vec.set_val_eq, hgt_set]; simp; scalar_tac
    · simp [hNO']
    · simp
    · rw [hback, alloc.vec.Vec.set_val_eq, hgt_set] at hq ⊢
      split
      · simp
      · next hq0 =>
        exfalso; apply hq
        simp only [hq0, ↓reduceIte]
        by_cases hqn : q < hs.val.length
        · exact hv q (by rw [hn]; simp only [alloc.vec.Vec.length]; omega)
        · exact hgt_of_ge _ _ (by omega)
  unfold prog.heights
  step with heights_loop_spec ops _ hn _ _ _ hI as ⟨r, hs2, hpost⟩
  cases r with
  | Err e =>
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
  | Ok c =>
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step with uses_entities_ok ops as ⟨fp, fr⟩
    rintro p ⟨⟩
    obtain ⟨h1, h2, h3, h4⟩ := hpost c rfl
    refine ⟨⟨?_, h1, h2, h3, h4⟩, rfl, rfl⟩
    have : ops.len.val ≠ 0 := fun h => hn0 (UScalar.eq_of_val_eq (by rw [h]; rfl))
    show 0 < ops.val.length
    simp only [alloc.vec.Vec.length] at hn; omega

/-! ### Stack heights along an `InstrSem` run -/

section Run

open Cedarx

/-- The states the abstract machine reaches from `s0`; the same definition as `Reach` in
    `Run.lean`, restated here because this file does not import `Run.lean`. -/
inductive HReach (env : InstrSem.Env) (s0 : InstrSem.State) : InstrSem.State → Prop
  | start : HReach env s0 s0
  | step {s s' : InstrSem.State} : HReach env s0 s → InstrSem.step env s = .next s' →
      HReach env s0 s'

/-- The abstract instruction `i` has the stack effect and the successors of the Rust `op`:
    when it continues, it continues at a successor of `op`, and it popped `(effN op).1` cells and
    pushed `(effN op).2`. -/
def InstrEffect (env : InstrSem.Env) (i : Instr) (op : prog.Op) : Prop :=
  ∀ s s', InstrSem.exec1 env s i = .next s' →
    SuccOf op s.pc s'.pc ∧ (effN op).1 ≤ s.stack.length ∧
    s'.stack.length = s.stack.length - (effN op).1 + (effN op).2

/-- The abstract program of `env` and the Rust `p` agree on stack effects and successors at
    every `pc` where both have an instruction. -/
def EffectRel (env : InstrSem.Env) (p : prog.Program) : Prop :=
  ∀ (pc : Nat) (i : Instr) (op : prog.Op), env.prog[pc]? = some i → p.ops.val[pc]? = some op → InstrEffect env i op

/-- At state `s`, the Rust heights give the height of the stack: `s.pc` is an instruction,
    `heights[s.pc]` is the height of the stack (in particular not `NO_HEIGHT`), and that is at
    most `cap`. -/
def InstrHeight (p : prog.Program) (s : InstrSem.State) : Prop :=
  s.pc < p.ops.length ∧ hgt p.heights.val s.pc = s.stack.length ∧ s.stack.length ≤ p.cap.val

theorem instrHeight_start {p : prog.Program} (hwf : WfP p) : InstrHeight p ⟨0, []⟩ :=
  ⟨hwf.ne, hwf.h0, Nat.zero_le _⟩

theorem instrHeight_step {env : InstrSem.Env} {p : prog.Program} (hwf : WfP p)
    (heff : EffectRel env p) {s s' : InstrSem.State} (hs : InstrHeight p s)
    (hst : InstrSem.step env s = .next s') : InstrHeight p s' := by
  obtain ⟨hpc, hh, hcap⟩ := hs
  unfold InstrSem.step at hst
  split at hst
  · next i hi =>
    have hop : p.ops.val[s.pc]? = some p.ops.val[s.pc] := List.getElem?_eq_getElem hpc
    obtain ⟨hsucc, hpop, hlen⟩ := heff s.pc i _ hi hop s s' hst
    have hn : hgt p.heights.val s.pc ≠ NOH := by have := hwf.cap; omega
    obtain ⟨_, _, h3, ⟨hj, hf, htb⟩, _⟩ := hwf.wfat s.pc hpc _ hop hn
    rw [hh, ← hlen] at h3 hj hf htb
    rcases hsucc with ⟨hj', e⟩ | ⟨hf', e⟩ | htt
    · obtain ⟨_, a2, a3⟩ := hj hj'
      exact ⟨e ▸ a2, e ▸ a3, h3⟩
    · obtain ⟨a2, a3⟩ := hf hf'
      exact ⟨e ▸ a2, e ▸ a3, h3⟩
    · obtain ⟨_, a2, a3⟩ := htb _ htt
      exact ⟨a2, a3, h3⟩
  · cases hst

/-- Every state an `InstrSem` run of a well-formed program reaches satisfies `InstrHeight`. -/
theorem reach_instrHeight {env : InstrSem.Env} {p : prog.Program} (hwf : WfP p)
    (heff : EffectRel env p) {s0 s : InstrSem.State} (h0 : InstrHeight p s0)
    (hr : HReach env s0 s) : InstrHeight p s := by
  induction hr with
  | start => exact h0
  | step _ hst ih => exact instrHeight_step hwf heff ih hst

/-- `InstrHeight` in terms of the vector of heights. -/
theorem InstrHeight.heights {p : prog.Program} {s : InstrSem.State} (h : InstrHeight p s)
    (hwf : WfP p) : ∃ x : Std.U32, p.heights.val[s.pc]? = some x ∧ x.val = s.stack.length ∧
      x ≠ prog.NO_HEIGHT := by
  obtain ⟨hpc, hh, hcap⟩ := h
  have hl : s.pc < p.heights.val.length := by have := hwf.len; simp_all [alloc.vec.Vec.length]
  refine ⟨_, List.getElem?_eq_getElem hl, by rw [← hgt_of_lt _ _ hl, hh], fun e => ?_⟩
  have := (eq_noh_iff _).mp e
  rw [← hgt_of_lt _ _ hl, hh] at this
  have := hwf.cap; omega

/-- The conclusion of `StackFits` (`Run.lean`) at a state with `InstrHeight`. -/
theorem InstrHeight.fits {p : prog.Program} {s : InstrSem.State} (h : InstrHeight p s)
    (hwf : WfP p) (op : prog.Op) (hop : p.ops.val[s.pc]? = some op) :
    ∃ pop push : Std.U32, prog.effect op = ok (pop, push) ∧ pop.val ≤ s.stack.length ∧
      s.stack.length - pop.val + push.val ≤ p.cap.val := by
  obtain ⟨hpc, hh, hcap⟩ := h
  have hn : hgt p.heights.val s.pc ≠ NOH := by have := hwf.cap; omega
  obtain ⟨_, h2, h3, _, _⟩ := hwf.wfat s.pc hpc op hop hn
  rw [hh] at h2 h3
  obtain ⟨pop, push, he, h1, h2'⟩ := effect_eq op
  exact ⟨pop, push, he, by omega, by omega⟩

/-- `StackFits` of `Run.lean`, with `HReach` for `Reach`, from `WfP` and `EffectRel` (the
    non-fault hypothesis of `StackFits` is not needed). -/
theorem stackFits (env : InstrSem.Env) (p : prog.Program) (hwf : WfP p) (heff : EffectRel env p)
    (s0 : InstrSem.State) (h0 : InstrHeight p s0) :
    ∀ s, HReach env s0 s → InstrSem.step env s ≠ .halt .fault →
    ∀ op, p.ops.val[s.pc]? = some op →
    ∃ pop push : Std.U32, prog.effect op = ok (pop, push) ∧ pop.val ≤ s.stack.length ∧
      s.stack.length - pop.val + push.val ≤ p.cap.val :=
  fun _ hr _ op hop => (reach_instrHeight hwf heff h0 hr).fits hwf op hop

/-! ### `InstrEffect` for the instruction pairs -/

/-- The pairs of an abstract and a Rust instruction with the same stack effect and successors.
    This covers every pair of `OpRel` (`Run.lean`) and also the pairs without a simulation
    theorem yet; the operands that do not affect the stack (literals, names, patterns) are
    unconstrained. -/
inductive Shape : Instr → prog.Op → Prop
  | pushBool (b : Bool) (b' : Bool) : Shape (.pushBool b) (.PushBool b')
  | pushInt (i : Int64) (k : Std.I64) : Shape (.pushInt i) (.PushInt k)
  | pushNum (kd : Cedarx.NumKind) (i : Int64) (t : Std.U8) (k : Std.I64) :
      Shape (.pushNum kd i) (.PushNum t k)
  | pushStr (l : Nat) (g : Std.U8) (a : Std.U32) : Shape (.pushStr l) (.PushRef g a)
  | pushUid (l : Nat) (g : Std.U8) (a : Std.U32) : Shape (.pushUid l) (.PushRef g a)
  | pushIp (l : Nat) (g : Std.U8) (a : Std.U32) : Shape (.pushIp l) (.PushRef g a)
  | loadVar (v : Cedar.Spec.Var) (v' : prog.Var) : Shape (.loadVar v) (.LoadVar v')
  | jmp (t : Std.U32) : Shape (.jmp t.val) (.Jmp t)
  | jmpIfFalse (t : Std.U32) : Shape (.jmpIfFalse t.val) (.JmpFalse t)
  | jmpIfTrue (t : Std.U32) : Shape (.jmpIfTrue t.val) (.JmpTrue t)
  | jmpAct (v : Cedar.Spec.Var) (tbl : List (Nat × Nat)) (d : Std.U32)
      (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) :
      tbl.map (·.2) = rt.val.map (·.2.1.val) → Shape (.jmpAct v tbl d.val) (.JmpAct rt d)
  | jmpUid (v : Cedar.Spec.Var) (v' : prog.Var) (tbl : List (Nat × Nat)) (d : Std.U32)
      (rt : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) :
      tbl.map (·.2) = rt.val.map (·.2.1.val) → Shape (.jmpAct v tbl d.val) (.JmpUid v' rt d)
  | ret : Shape .ret .Ret
  | raise (e : Cedar.Spec.Error) (e' : prog.CedarError) : Shape (.raise e) (.Raise e')
  | not : Shape .not .Not
  | neg : Shape .neg .Neg
  | isEmpty : Shape .isEmpty .IsEmpty
  | isType (ety : Cedar.Spec.EntityType) (bs : alloc.vec.Vec Std.U8) : Shape (.isType ety) (.IsType bs)
  | like (pt : Cedar.Spec.Pattern) (ps : alloc.vec.Vec prog.PatElem) : Shape (.like pt) (.Like ps)
  | eq : Shape .eq .Eq
  | less : Shape .less .Lt
  | lessEq : Shape .lessEq .Le
  | add : Shape .add .Add
  | sub : Shape .sub .Sub
  | mul : Shape .mul .Mul
  | mem : Shape .mem .In
  | contains : Shape .contains .Contains
  | containsAll : Shape .containsAll .ContainsAll
  | containsAny : Shape .containsAny .ContainsAny
  | hasTag : Shape .hasTag .HasTag
  | getTag : Shape .getTag .GetTag
  | getAttr (a : Cedar.Spec.Attr) (h : Cedarx.AttrHint) (bs : alloc.vec.Vec Std.U8) (g : Std.U32) :
      Shape (.getAttr a h) (.GetAttr bs g)
  | hasAttr (a : Cedar.Spec.Attr) (bs : alloc.vec.Vec Std.U8) : Shape (.hasAttr a) (.HasAttr bs)
  | hasAttrs (a : Cedar.Spec.Attr) (as_ : List Cedar.Spec.Attr) (c : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
      Shape (.hasAttrs a as_) (.HasAttrs c)
  | mkSet (n : Std.U32) : Shape (.mkSet n.val) (.MkSet n)
  | mkRecord (ks : List Cedar.Spec.Attr) (m : prog.MkRec) : ks.length = m.n.val →
      Shape (.mkRecord ks) (.MkRec m)
  | decimalLt : Shape (.ext .decimalLt) .DecLt
  | decimalLe : Shape (.ext .decimalLe) .DecLe
  | decimalGt : Shape (.ext .decimalGt) .DecGt
  | decimalGe : Shape (.ext .decimalGe) .DecGe
  | offset : Shape (.ext .offset) .DtOffset
  | durationSince : Shape (.ext .durationSince) .DtSince
  | toMilliseconds : Shape (.ext .toMilliseconds) .DurMs
  | toSeconds : Shape (.ext .toSeconds) .DurSecs
  | toMinutes : Shape (.ext .toMinutes) .DurMins
  | toHours : Shape (.ext .toHours) .DurHours
  | toDays : Shape (.ext .toDays) .DurDays
  | toTime : Shape (.ext .toTime) .DtTime
  | toDate : Shape (.ext .toDate) .DtDate
  | isIpv4 : Shape (.ext .isIpv4) .IpV4
  | isIpv6 : Shape (.ext .isIpv6) .IpV6
  | isLoopback : Shape (.ext .isLoopback) .IpLoopback
  | isMulticast : Shape (.ext .isMulticast) .IpMulticast
  | isInRange (n : Std.U32) : Shape (.ext (.isInRange n.val)) (.IpRange n)
  | setRes (k : Std.U32) : Shape (.setRes k.val) (.SetRes k)
  | setErr (k : Std.U32) : Shape (.setErr k.val) (.SetErr k)
  | tryBeg (t : Std.U32) : Shape (.tryBeg t.val) (.TryBeg t)
  | tryEnd : Shape .tryEnd .TryEnd
  | pick (d : Std.U32) : Shape (.pick d.val) (.Pick d)
  | dup (k : Std.U32) : Shape (.dup k.val) (.Dup k)
  | nip : Shape .nip .Nip
  | halt : Shape .halt .Halt

theorem push_next {s s' : InstrSem.State} {v : Cedar.Spec.Value} (h : InstrSem.push s v = .next s') :
    s'.pc = s.pc + 1 ∧ s'.stack.length = s.stack.length + 1 := by
  simp only [InstrSem.push, InstrSem.StepResult.next.injEq] at h; subst h; simp

theorem pushLit_next {s s' : InstrSem.State} {v : Option Cedar.Spec.Value}
    (h : InstrSem.pushLit s v = .next s') :
    s'.pc = s.pc + 1 ∧ s'.stack.length = s.stack.length + 1 := by
  cases v with
  | none => simp [InstrSem.pushLit] at h
  | some v => exact push_next h

theorem finish_next {s s' : InstrSem.State} {rest : List Cedar.Spec.Value}
    {r : Cedar.Spec.Result Cedar.Spec.Value} (h : InstrSem.finish s rest r = .next s') :
    s'.pc = s.pc + 1 ∧ s'.stack.length = rest.length + 1 := by
  unfold InstrSem.finish at h
  split at h
  · simp only [InstrSem.StepResult.next.injEq] at h; subst h; simp
  · cases h
  · cases h

theorem popN_some {n : Nat} {st vs rest : List Cedar.Spec.Value}
    (h : InstrSem.popN n st = some (vs, rest)) : n ≤ st.length ∧ rest.length = st.length - n := by
  unfold InstrSem.popN at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨_, rfl⟩ := h
    exact ⟨‹_›, by simp⟩
  · cases h

/-- The common shape of the instructions that pop `k` cells, push one, and fall through. -/
theorem fall_effect {s s' : InstrSem.State} {op : prog.Op} (hs : (succN op).2.2 = true)
    (hpc : s'.pc = s.pc + 1) (hk : (effN op).1 ≤ s.stack.length) (hp : (effN op).2 = 1)
    (hl : s'.stack.length = s.stack.length - (effN op).1 + 1) :
    SuccOf op s.pc s'.pc ∧ (effN op).1 ≤ s.stack.length ∧
      s'.stack.length = s.stack.length - (effN op).1 + (effN op).2 :=
  ⟨.inr (.inl ⟨hs, hpc⟩), hk, by rw [hp]; exact hl⟩

/-- The target `actTarget` finds is the default or the target of an entry. -/
theorem actTarget_mem {lits : Array Lit} {a : Cedar.Spec.EntityUID} :
    ∀ {tbl : List (Nat × Nat)} {d t : Nat}, InstrSem.actTarget lits a tbl d = some t →
      t = d ∨ ∃ e ∈ tbl, t = e.2
  | [], d, t, h => by simp [InstrSem.actTarget] at h; exact .inl h.symm
  | (l, t') :: tbl, d, t, h => by
    simp only [InstrSem.actTarget] at h
    split at h
    · split at h
      · simp only [Option.some.injEq] at h; subst h; exact .inr ⟨(l, t'), by simp, rfl⟩
      · rcases actTarget_mem h with h | ⟨e, he, rfl⟩
        · exact .inl h
        · exact .inr ⟨e, List.mem_cons_of_mem _ he, rfl⟩
    · cases h

theorem Shape.effect {i : Instr} {op : prog.Op} (h : Shape i op) (env : InstrSem.Env) :
    InstrEffect env i op := by
  intro s s' hs
  cases h
  all_goals simp only [InstrSem.exec1] at hs
  -- push
  case pushBool | pushInt | pushNum | loadVar =>
    obtain ⟨h1, h2⟩ := push_next hs
    exact fall_effect rfl h1 (by simp [effN]) rfl (by simp [effN, h2])
  case pushStr | pushUid | pushIp =>
    obtain ⟨h1, h2⟩ := pushLit_next hs
    exact fall_effect rfl h1 (by simp [effN]) rfl (by simp [effN, h2])
  case jmp t =>
    simp only [InstrSem.StepResult.next.injEq] at hs; subst hs
    exact ⟨.inl ⟨rfl, rfl⟩, by simp [effN], by simp [effN]⟩
  case jmpAct v tbl d rt hm =>
    split at hs
    · split at hs
      · next t ht =>
        simp only [InstrSem.StepResult.next.injEq] at hs; subst hs
        refine ⟨.inr (.inr ?_), by simp [effN], by simp [effN]⟩
        rcases actTarget_mem ht with h | ⟨e, he, h⟩
        · exact .inl h
        · have : e.2 ∈ tbl.map (·.2) := List.mem_map_of_mem he
          rw [hm] at this
          obtain ⟨e', he', hee⟩ := List.mem_map.1 this
          exact .inr ⟨e', he', by simp [h, ← hee]⟩
      · cases hs
    · cases hs
  case jmpUid v v' tbl d rt hm =>
    split at hs
    · split at hs
      · next t ht =>
        simp only [InstrSem.StepResult.next.injEq] at hs; subst hs
        refine ⟨.inr (.inr ?_), by simp [effN], by simp [effN]⟩
        rcases actTarget_mem ht with h | ⟨e, he, h⟩
        · exact .inl h
        · have : e.2 ∈ tbl.map (·.2) := List.mem_map_of_mem he
          rw [hm] at this
          obtain ⟨e', he', hee⟩ := List.mem_map.1 this
          exact .inr ⟨e', he', by simp [h, ← hee]⟩
      · cases hs
    · cases hs
  case jmpIfFalse t | jmpIfTrue t =>
    unfold InstrSem.jumpIf at hs
    split at hs
    · simp only [InstrSem.StepResult.next.injEq] at hs; subst hs
      refine ⟨?_, by simp_all [effN], by simp_all [effN]⟩
      split
      · exact .inl ⟨rfl, rfl⟩
      · exact .inr (.inl ⟨rfl, rfl⟩)
    · cases hs
  case ret =>
    split at hs <;> cases hs
  case raise | setRes | setErr | tryBeg | tryEnd | pick | halt => cases hs
  case dup k =>
    split at hs
    · obtain ⟨h1, h2⟩ := push_next hs
      exact fall_effect rfl h1 (by simp [effN]) rfl (by simp [effN, h2])
    · cases hs
  case nip =>
    split at hs
    · simp only [InstrSem.StepResult.next.injEq] at hs; subst hs
      exact fall_effect rfl rfl (by simp_all [effN]) rfl (by simp_all [effN])
    · cases hs
  case not | neg | isEmpty | isType | like =>
    unfold InstrSem.unary at hs
    split at hs
    · obtain ⟨h1, h2⟩ := finish_next hs
      exact fall_effect rfl h1 (by simp_all [effN]) rfl (by simp_all [effN])
    · cases hs
  case getAttr | hasAttr | hasAttrs =>
    split at hs
    · obtain ⟨h1, h2⟩ := finish_next hs
      exact fall_effect rfl h1 (by simp_all [effN]) rfl (by simp_all [effN])
    · cases hs
  case eq | less | lessEq | add | sub | mul | mem | contains | containsAll | containsAny
      | hasTag | getTag =>
    unfold InstrSem.binary at hs
    split at hs
    · obtain ⟨h1, h2⟩ := finish_next hs
      exact fall_effect rfl h1 (by simp_all [effN]) rfl (by simp_all [effN])
    · cases hs
  case mkSet n =>
    split at hs
    · next vs rest hp =>
      obtain ⟨h1, h2⟩ := popN_some hp
      simp only [InstrSem.StepResult.next.injEq] at hs; subst hs
      exact fall_effect rfl rfl (by simp [effN, h1]) rfl (by simp [effN, h2])
    · cases hs
  case mkRecord ks m hk =>
    split at hs
    · next vs rest hp =>
      obtain ⟨h1, h2⟩ := popN_some hp
      simp only [InstrSem.StepResult.next.injEq] at hs; subst hs
      exact fall_effect rfl rfl (by simp [effN, ← hk, h1]) rfl (by simp [effN, ← hk, h2])
    · cases hs
  all_goals
    split at hs
    · next vs rest hp =>
      obtain ⟨h1, h2⟩ := popN_some hp
      obtain ⟨h3, h4⟩ := finish_next hs
      exact fall_effect rfl h3 (by simp_all [effN, InstrSem.extArity]) rfl
        (by simp_all [effN, InstrSem.extArity])
    · cases hs

/-- `EffectRel` from `Shape` at every `pc`. -/
theorem EffectRel.of_shape {env : InstrSem.Env} {p : prog.Program}
    (h : ∀ (pc : Nat) (i : Instr) (op : prog.Op), env.prog[pc]? = some i →
      p.ops.val[pc]? = some op → Shape i op) : EffectRel env p :=
  fun pc i op hi hop => (h pc i op hi hop).effect env

end Run

end CedarxProofs.Heights
