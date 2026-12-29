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
import CedarcProofs.Complete.Encoder.CompLean
import CedarcProofs.Complete.Encoder.Asm

/-!
# Completeness of the expression compiler: `compile_at_acc` and `bind_then_acc`

The statements of completeness of the mutual recursion `compile_at_acc`, `cond_at`,
`bind_then_acc`, `compile_node_acc` (`compiler.rs`), and the proofs of `compile_at_acc` from
`bind_then_acc` and of `bind_then_acc` from `compile_node_acc` on the same expression.

The size hypotheses (`CFit`) are on the Lean call: its base `B` and the code it returns end at
most at `Usize.max`, its final literal table has fewer than `Usize.max` literals, the shared
values `ctx'` number at most `B` and have depths at most `B` (each shared value is one cell
pushed by an earlier instruction), and the depth `mdepth m'` (which bounds the leftmost path of
`m'`) is at most `Usize.max`.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

/-- The size hypotheses of a call of the expression compiler from the base `B` returning `n`
    instructions and the literal table `L`, with the shared values `ctx'`, on `m'`. -/
def CFit (B n : Nat) (L : Array Cedarx.Lit) (ctx' : Compiler.SCtx) (m' : MX) : Prop :=
  B + n ≤ Usize.max ∧ L.size < Usize.max ∧ ctx'.length ≤ B ∧ (∀ p ∈ ctx', p.2 ≤ B) ∧
    mdepth m' ≤ Usize.max

theorem cfit_mono {B B' n n' : Nat} {L L' : Array Cedarx.Lit} {ctx' : Compiler.SCtx} {m m' : MX}
    (h : CFit B n L ctx' m) (hB : B ≤ B') (hn : B' + n' ≤ B + n) (hL : L'.toList <+: L.toList)
    (hm : mdepth m' ≤ mdepth m) : CFit B' n' L' ctx' m' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have := prefix_size hL
  exact ⟨by omega, by omega, by omega, fun p hp => by have := h4 p hp; omega, by omega⟩

/-- `compile_at_acc` returns `Ok` on arguments related to those of a `compileAt` that returns. -/
def CAt (m' : MX) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize) ctx ctx' out q, RMExpr m m' → RCtx c c' →
    RSCtx ctx ctx' → Compiler.compileAt c' (off.val + out.val.length) m' ctx' = .ok q →
    CFit (off.val + out.val.length) q.2.length q.1.lits ctx' m' →
    ∃ r, cedarc_kernel.compiler.compile_at_acc c off m ctx out = ok (.Ok r)

/-- `compile_node_acc` returns `Ok` on arguments related to those of a `compileNode` that
    returns. -/
def CNode (m' : MX) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize) ctx ctx' out q, RMExpr m m' → RCtx c c' →
    RSCtx ctx ctx' → Compiler.compileNode c' (off.val + out.val.length) m' ctx' = .ok q →
    CFit (off.val + out.val.length) q.2.length q.1.lits ctx' m' →
    ∃ r, cedarc_kernel.compiler.compile_node_acc c off m ctx out = ok (.Ok r)

/-- `cond_at` returns `Ok` on arguments related to those of a `condAt` that returns. -/
def CCond (m' : MX) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (base : Usize) ctx ctx' on q, RMExpr m m' → RCtx c c' →
    RSCtx ctx ctx' → Compiler.condAt c' base.val m' ctx' on = .ok q →
    CFit base.val q.2.length q.1.lits ctx' m' →
    ∃ r, cedarc_kernel.compiler.cond_at c base m ctx on = ok (.Ok r)

/-- `bind_then_acc` returns `Ok` on arguments related to those of a `bindThen` that returns. -/
def CBind (m' : MX) : Prop :=
  ∀ (L : List { s // s ∈ Compiler.leftPath m' }) (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize)
    ctx ctx' (cs : alloc.vec.Vec Usize) (j : Usize) out q, RMExpr m m' → RCtx c c' → RSCtx ctx ctx' →
    List.Forall₂ (fun (k : Usize) (s : { s // s ∈ Compiler.leftPath m' }) =>
      (Compiler.leftPath m')[k.val]? = some s.1) (cs.val.drop j.val) L →
    Compiler.bindThen c' (off.val + out.val.length) m' ctx' L = .ok q →
    CFit (off.val + out.val.length) q.2.length q.1.lits ctx' m' →
    ∃ r, cedarc_kernel.compiler.bind_then_acc c off m ctx cs j out = ok (.Ok r)

theorem rsctx_len {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (h : RSCtx ctx ctx') : ctx.val.length = ctx'.length := List.Forall₂.length_eq h

theorem rsctx_depth {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (h : RSCtx ctx ctx') {B : Nat} (hd : ∀ p ∈ ctx', p.2 ≤ B) : ∀ s ∈ ctx.val, s.depth.val ≤ B := by
  intro s hs
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hs
  have hl := h.length_eq
  have := h.get hi (by omega)
  simp only [List.get_eq_getElem] at this
  rw [this.2]
  exact hd _ (List.getElem_mem _)

theorem at_fwd (m' : MX) (hbind : CBind m') : CAt m' := by
  intro m c c' off ctx ctx' out q hm hc hctx hq hf
  have hf1 := hf.1
  rw [cedarc_kernel.compiler.compile_at_acc.eq_1]
  rw [Compiler.compileAt] at hq
  obtain ⟨d, hd, -⟩ := spec_ok_exists (dead_everywhere_spec m)
  have ed := dead_everywhere_rel hm hd
  rw [hd, Std.bind_ok]
  cases d
  · have hd' : m'.deadEverywhere = false := ed.symm
    simp only [hd', Bool.false_eq_true, ↓reduceIte] at hq
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨o, ho, -⟩ := spec_ok_exists (fold_b_spec m)
    have eo := fold_b_rel hm ho
    rw [ho, Std.bind_ok]
    rw [← eo] at hq
    cases o with
    | some b =>
      simp only [Except.ok.injEq] at hq; subst hq
      simp only [List.length_cons, List.length_nil] at hf1
      obtain ⟨v, hv, -⟩ := push_instr_fwd out (.PushBool b) (by omega)
      simp only [hv, Std.bind_ok]; exact ⟨_, rfl⟩
    | none =>
      simp only at hq
      obtain ⟨l, hl, -⟩ := spec_ok_exists (lookup_m_spec ctx m)
      have el := lookup_m_rel hctx hm hl
      rw [hl, Std.bind_ok]
      rw [← el] at hq
      cases l with
      | some k =>
        simp only [Option.map_some, Except.ok.injEq] at hq; subst hq
        simp only [List.length_cons, List.length_nil] at hf1
        obtain ⟨v, hv, -⟩ := push_instr_fwd out (.Dup k) (by omega)
        simp only [hv, Std.bind_ok]; exact ⟨_, rfl⟩
      | none =>
        simp only [Option.map_none] at hq
        obtain ⟨cs, hcs⟩ := cands_fwd hm ctx (by
          have := leftPath_len_le_mdepth _ m' rfl; have := hf.2.2.2.2; omega)
        rw [hcs, Std.bind_ok]
        exact hbind _ m c c' off ctx ctx' cs 0#usize out q hm hc hctx
          (by simpa using cands_rel hctx hm hcs) hq hf
  · have hd' : m'.deadEverywhere = true := ed.symm
    simp only [hd', ↓reduceIte, Except.ok.injEq] at hq; subst hq
    simp only [List.length_cons, List.length_nil] at hf1
    obtain ⟨v, hv, -⟩ := push_instr_fwd out (.Raise .TypeError) (by omega)
    simp only [↓reduceIte, hv, Std.bind_ok]; exact ⟨_, rfl⟩

theorem bind_fwd (m' : MX) (IH : ∀ x : MX, sizeOf x < sizeOf m' → CAt x) (hnode : CNode m') :
    CBind m' := by
  intro L
  induction L with
  | nil =>
    intro m c c' off ctx ctx' cs j out q hm hc hctx hL hq hf
    have hd : cs.val.drop j.val = [] := List.forall₂_nil_right_iff.mp hL
    rw [cedarc_kernel.compiler.bind_then_acc.eq_1]
    have hj : ¬ j < alloc.vec.Vec.len cs := by
      rw [usize_lt_len]; rw [List.drop_eq_nil_iff] at hd; omega
    simp only [hj, ↓reduceIte]
    rw [Compiler.bindThen] at hq
    exact hnode m c c' off ctx ctx' out q hm hc hctx hq hf
  | cons s ss ih =>
    intro m c c' off ctx ctx' cs j out q hm hc hctx hL hq hf
    have hj : j.val < cs.val.length := by
      by_contra hn; rw [List.drop_eq_nil_of_le (by omega)] at hL; cases hL
    rw [List.drop_eq_getElem_cons hj] at hL
    obtain ⟨hk, hL'⟩ := List.forall₂_cons.mp hL
    rw [Compiler.bindThen] at hq
    obtain ⟨⟨c1', si⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    obtain ⟨⟨c2', ri⟩, hq2, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hf
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1 hf2
    have hp2 := bindThen_prefix ss hq2
    have hp1 := compileAt_prefix hq1
    have hpos := compileAt_pos hq1
    simp only at hpos hp2 hp1
    have hsz2 := prefix_size hp2
    rw [cedarc_kernel.compiler.bind_then_acc.eq_1]
    have hj' : j < alloc.vec.Vec.len cs := by rw [usize_lt_len]; exact hj
    simp only [hj', ↓reduceIte]
    have hidx := index_ok cs j hj
    generalize (cs.val[j.val]'hj) = k at hidx hk
    rw [hidx, Std.bind_ok]
    obtain ⟨o, ho, -⟩ := spec_ok_exists (left_at_spec m k)
    have eo := left_at_rel _ rfl hm ho
    rw [hk] at eo
    rw [ho, Std.bind_ok]
    cases o with
    | none => simp [ROpt] at eo
    | some sR =>
    simp only [ROpt] at eo
    simp only
    have hss : sizeOf s.1 < sizeOf m' := Compiler.leftPath_lt s.2
    have hsd : mdepth s.1 < mdepth m' := leftPath_mdepth s.2
    obtain ⟨r1, hr1⟩ := IH s.1 hss sR c c' off ctx ctx' out _ eo hc hctx hq1
      ⟨by simp only; omega, by simp only; omega, hf3, hf4, by omega⟩
    obtain ⟨⟨c1'', si'⟩, hq1', hc1, L1, hL1, hLq1⟩ :=
      (compiler_all_rel _ s.1 rfl).1 _ _ _ _ _ _ _ _ eo hc hctx hr1
    rw [hq1] at hq1'
    cases eok_inj hq1'
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hc1 hL1 hLq1; up
    have nL1 := hLq1.length_eq
    obtain ⟨e, he, -⟩ := spec_ok_exists (untyped_spec sR)
    rw [he, Std.bind_ok]
    simp only [rc_new_bind]
    have hlc := rsctx_len hctx
    have hdc := rsctx_depth hctx hf4
    obtain ⟨ctx1, hctx1⟩ := bind_ctx_fwd e ctx (fun s hs => by have := hdc s hs; omega) (by omega)
    have hrctx1 := bind_ctx_rel hctx (untyped_rel eo he) hctx1
    rw [hctx1, Std.bind_ok]
    simp only
    obtain ⟨j1, hj1, ej1⟩ := add1_ok j (by have := vec_len_le cs; omega)
    rw [hj1, Std.bind_ok]
    have e1 : off.val + out1.val.length = off.val + out.val.length + si.length := by
      rw [hL1, List.length_append]; omega
    have hL2 : List.Forall₂ (fun (k : Usize) (s : { s // s ∈ Compiler.leftPath m' }) =>
        (Compiler.leftPath m')[k.val]? = some s.1) (cs.val.drop j1.val) ss := by
      rw [ej1]; exact hL'
    obtain ⟨r2, hr2⟩ := ih m c1 c1' off ctx1 _ cs j1 out1 (c2', ri) hm hc1 hrctx1 hL2
      (by rw [e1]; exact hq2)
      ⟨by rw [e1]; simp only; omega, by simp only; omega,
       by simp only [List.length_cons, Compiler.shift, List.length_map]; omega,
       by
        intro p hp
        simp only [Compiler.shift, List.mem_cons, List.mem_map] at hp
        rcases hp with rfl | ⟨p0, hp0, rfl⟩
        · simp
        · have := hf4 p0 hp0; simp only; omega,
       hf5⟩
    obtain ⟨⟨c2'', ri'⟩, hq2', hc2, L2, hL2', hLq2⟩ :=
      bind_acc_rel m' (fun x _ => compiler_all_rel _ x rfl) (node_acc_rel m' (fun x _ => compiler_all_rel _ x rfl))
        ss m c1 c1' off ctx1 _ cs j1 out1 _ hm hc1 hrctx1 hL2 hr2
    rw [e1, hq2] at hq2'
    cases eok_inj hq2'
    rw [hr2, Std.bind_ok]
    obtain ⟨c2, out2⟩ := r2
    dsimp only at hL2'; up
    have nL2 := hLq2.length_eq
    obtain ⟨v, hv, -⟩ := push_instr_fwd out2 .Nip (by rw [hL2', hL1]; simp; om)
    rw [hv, Std.bind_ok]
    exact ⟨_, rfl⟩

theorem fill_len_L (l : Nat) : ∀ xs : List Compiler.Slot, (Compiler.fill l xs).length = xs.length
  | [] => rfl
  | .ins _ :: xs => by simp [Compiler.fill, fill_len_L l xs]
  | .jf :: xs => by simp [Compiler.fill, fill_len_L l xs]
  | .jt :: xs => by simp [Compiler.fill, fill_len_L l xs]

/-- The value case of `cond_at`: the code of `m` and one jump. -/
theorem cond_value {m' : MX} (hat : CAt m') {m : cedarc_kernel.types.MTypedExpr} (hm : RMExpr m m')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (base : Usize) (on : Bool) {c1' : Compiler.Ctx} {mi' : List Cedarx.Instr}
    (hq : Compiler.compileAt c' base.val m' ctx' = .ok (c1', mi'))
    (hf : CFit base.val (mi'.length + 1) c1'.lits ctx' m') :
    ∃ r, (do
      let r ← cedarc_kernel.compiler.compile_at_acc c base m ctx (alloc.vec.Vec.new cedarc_kernel.bytecode.Instr)
      match r with
      | core.result.Result.Ok p =>
        let (c1, mi) := p
        let v ← cedarc_kernel.compiler.value_slots mi on
        ok (core.result.Result.Ok (c1, v))
      | core.result.Result.Err r1 => ok (core.result.Result.Err r1) :
        Std.Result (core.result.Result (cedarc_kernel.compiler.Ctx × alloc.vec.Vec cedarc_kernel.compiler.Slot)
          cedarc_kernel.err.CompileErr)) = ok (.Ok r) := by
  have e0 : base.val + (alloc.vec.Vec.new cedarc_kernel.bytecode.Instr).val.length = base.val := by simp
  obtain ⟨r1, hr1⟩ := hat m c c' base ctx ctx' (alloc.vec.Vec.new _) (c1', mi') hm hc hctx
    (by rw [e0]; exact hq) (cfit_mono hf (by rw [e0]) (by simp only [e0]; omega) (List.prefix_refl _) (Nat.le_refl _))
  obtain ⟨⟨c1'', mi''⟩, hq', -, hmi⟩ := at_nil (compiler_all_rel _ m' rfl).1 hm hc hctx hr1
  rw [hq] at hq'
  cases eok_inj hq'
  rw [hr1, Std.bind_ok]
  obtain ⟨c1, mi⟩ := r1
  dsimp only at hmi; up
  have := hmi.length_eq
  obtain ⟨v, hv⟩ := value_slots_fwd mi on (by have := hf.1; omega)
  rw [hv, Std.bind_ok]
  exact ⟨_, rfl⟩

theorem c_cond_fwd (m' : MX) (IH : ∀ x : MX, sizeOf x < sizeOf m' → CCond x) (hat : CAt m') :
    CCond m' := by
  intro m c c' base ctx ctx' on q hm hc hctx hq hf
  have hm0 := hm
  have hlp : (Compiler.leftPath m').length ≤ Usize.max := by
    have := leftPath_len_le_mdepth _ m' rfl; have := hf.2.2.2.2; omega
  rw [cedarc_kernel.compiler.cond_at.eq_def]
  cases m <;> cases m' <;> simp only [RMExpr] at hm
  case And.and x y a x' y' a' =>
    obtain ⟨hx, hy, -⟩ := hm
    dsimp only
    obtain ⟨b1, hb1⟩ := splits_fwd hm0 ctx hlp
    have eb := splits_rel hctx hm0 hb1
    rw [hb1, Std.bind_ok]
    dsimp only
    rw [Compiler.condAt] at hq
    rw [← eb] at hq
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
      obtain ⟨⟨c1', mi'⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
      simp only [Except.ok.injEq] at hq; subst hq
      exact cond_value hat hm0 hc hctx base on hq1 (by simpa using hf)
    · simp only [↓reduceIte] at hq ⊢
      obtain ⟨⟨c1', ai⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
      obtain ⟨⟨c2', bi⟩, hq2, hq⟩ := except_bind_ok_iff.1 hq
      have hlen : q.2.length = ai.length + bi.length ∧ q.1 = c2' := by
        cases on <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hq <;> subst hq <;>
          simp
      obtain ⟨hl, hq1e⟩ := hlen
      obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hf
      rw [hl] at hf1
      rw [hq1e] at hf2
      have hp2 := condAt_prefix hq2
      simp only at hp2
      have hsz2 := prefix_size hp2
      obtain ⟨r1, hr1⟩ := IH x' (by simp; omega) x c c' base ctx ctx' false (c1', ai) hx hc hctx hq1
        ⟨by simp only; omega, by simp only; omega, hf3, hf4, by simp only [mdepth] at hf5; omega⟩
      obtain ⟨⟨c1'', ai'⟩, hq1', hc1, hai⟩ := (compiler_all_rel _ x' rfl).2.1 _ _ _ _ _ _ false _ hx hc hctx hr1
      rw [hq1] at hq1'
      cases eok_inj hq1'
      rw [hr1, Std.bind_ok]
      obtain ⟨c1, ai_r⟩ := r1
      dsimp only at hai hc1; up
      have nai := hai.length_eq
      obtain ⟨b11, hb11, eb11⟩ := add_nat_fwd base (alloc.vec.Vec.len ai_r) (by rw [len_val]; omega)
      rw [hb11, Std.bind_ok]
      up
      have e1 : b11.val = base.val + ai.length := by rw [eb11, len_val, nai]
      obtain ⟨r3, hr3⟩ := IH y' (by simp; omega) y c1 c1' b11 ctx ctx' on (c2', bi) hy hc1 hctx
        (by rw [e1]; exact hq2)
        ⟨by simp only; omega, by simp only; omega, by omega,
         fun p hp => by have := hf4 p hp; omega, by simp only [mdepth] at hf5; omega⟩
      obtain ⟨⟨c2'', bi'⟩, hq2', hc2, hbi⟩ := (compiler_all_rel _ y' rfl).2.1 _ _ _ _ _ _ on _ hy hc1 hctx hr3
      rw [e1, hq2] at hq2'
      cases eok_inj hq2'
      rw [hr3, Std.bind_ok]
      obtain ⟨c2, bi_r⟩ := r3
      dsimp only at hbi; up
      have nbi := hbi.length_eq
      obtain ⟨l, hl', -⟩ := add_nat_fwd b11 (alloc.vec.Vec.len bi_r) (by rw [len_val]; omega)
      rw [hl', Std.bind_ok]
      up
      obtain ⟨v, hv⟩ := and_slots_fwd on l ai_r bi_r (by omega)
      rw [hv, Std.bind_ok]
      exact ⟨_, rfl⟩
  case Or.or x y a x' y' a' =>
    obtain ⟨hx, hy, -⟩ := hm
    dsimp only
    obtain ⟨b1, hb1⟩ := splits_fwd hm0 ctx hlp
    have eb := splits_rel hctx hm0 hb1
    rw [hb1, Std.bind_ok]
    dsimp only
    rw [Compiler.condAt] at hq
    rw [← eb] at hq
    cases b1
    · simp only [Bool.false_eq_true, ↓reduceIte] at hq ⊢
      obtain ⟨⟨c1', mi'⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
      simp only [Except.ok.injEq] at hq; subst hq
      exact cond_value hat hm0 hc hctx base on hq1 (by simpa using hf)
    · simp only [↓reduceIte] at hq ⊢
      obtain ⟨⟨c1', ai⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
      obtain ⟨⟨c2', bi⟩, hq2, hq⟩ := except_bind_ok_iff.1 hq
      have hlen : q.2.length = ai.length + bi.length ∧ q.1 = c2' := by
        cases on <;> simp only [Bool.false_eq_true, ↓reduceIte, Except.ok.injEq] at hq <;> subst hq <;>
          simp
      obtain ⟨hl, hq1e⟩ := hlen
      obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hf
      rw [hl] at hf1
      rw [hq1e] at hf2
      have hp2 := condAt_prefix hq2
      simp only at hp2
      have hsz2 := prefix_size hp2
      obtain ⟨r1, hr1⟩ := IH x' (by simp; omega) x c c' base ctx ctx' true (c1', ai) hx hc hctx hq1
        ⟨by simp only; omega, by simp only; omega, hf3, hf4, by simp only [mdepth] at hf5; omega⟩
      obtain ⟨⟨c1'', ai'⟩, hq1', hc1, hai⟩ := (compiler_all_rel _ x' rfl).2.1 _ _ _ _ _ _ true _ hx hc hctx hr1
      rw [hq1] at hq1'
      cases eok_inj hq1'
      rw [hr1, Std.bind_ok]
      obtain ⟨c1, ai_r⟩ := r1
      dsimp only at hai hc1; up
      have nai := hai.length_eq
      obtain ⟨b11, hb11, eb11⟩ := add_nat_fwd base (alloc.vec.Vec.len ai_r) (by rw [len_val]; omega)
      rw [hb11, Std.bind_ok]
      up
      have e1 : b11.val = base.val + ai.length := by rw [eb11, len_val, nai]
      obtain ⟨r3, hr3⟩ := IH y' (by simp; omega) y c1 c1' b11 ctx ctx' on (c2', bi) hy hc1 hctx
        (by rw [e1]; exact hq2)
        ⟨by simp only; omega, by simp only; omega, by omega,
         fun p hp => by have := hf4 p hp; omega, by simp only [mdepth] at hf5; omega⟩
      obtain ⟨⟨c2'', bi'⟩, hq2', hc2, hbi⟩ := (compiler_all_rel _ y' rfl).2.1 _ _ _ _ _ _ on _ hy hc1 hctx hr3
      rw [e1, hq2] at hq2'
      cases eok_inj hq2'
      rw [hr3, Std.bind_ok]
      obtain ⟨c2, bi_r⟩ := r3
      dsimp only at hbi; up
      have nbi := hbi.length_eq
      obtain ⟨l, hl', -⟩ := add_nat_fwd b11 (alloc.vec.Vec.len bi_r) (by rw [len_val]; omega)
      rw [hl', Std.bind_ok]
      up
      obtain ⟨v, hv⟩ := or_slots_fwd on l ai_r bi_r (by omega)
      rw [hv, Std.bind_ok]
      exact ⟨_, rfl⟩
  all_goals
    dsimp only
    rw [condAt_val _ _ _ _ _ (fun _ _ _ e => by cases e) (fun _ _ _ e => by cases e)] at hq
    obtain ⟨⟨c1', mi'⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    exact cond_value hat hm0 hc hctx base on hq1 (by simpa using hf)

end CedarcProofs
