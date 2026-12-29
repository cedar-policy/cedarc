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
import CedarcProofs.Complete.Encoder.CompNode
import CedarcProofs.Complete.Encoder.Prog

/-!
# Completeness of the expression compiler: the nodes with jumps, and the result

The `ite`, `and` and `or` cases of `compile_node_acc`, and the completeness of
`compile_expr_acc` (`compile_expr_acc_complete`) and of the assembler (`asm_complete`).
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

/-- The jumping code of a condition at `base`, its holes as `fill 0` pushed after `out`. -/
theorem cond_push_fwd {x' m' : MX} (ICx : CCond x') {x : cedarc_kernel.types.MTypedExpr} (hx : RMExpr x x')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (off : Usize) (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (on : Bool) {c1' : Compiler.Ctx}
    {ci : List Compiler.Slot}
    (hq : Compiler.condAt c' (off.val + out.val.length) x' ctx' on = .ok (c1', ci)) {k : Nat}
    {L : Array Cedarx.Lit} (hL : c1'.lits.toList <+: L.toList)
    (hf : CFit (off.val + out.val.length) (ci.length + k) L ctx' m') (hs : mdepth x' ≤ mdepth m') :
    ∃ base, cedarc_kernel.compiler.add_nat off (alloc.vec.Vec.len out) = ok (.Ok base) ∧
      base.val = off.val + out.val.length ∧
      ∃ r, cedarc_kernel.compiler.cond_at c base x ctx on = ok (.Ok r) ∧ RCtx r.1 c1' ∧
        List.Forall₂ RSlot r.2.val ci := by
  obtain ⟨base, hb, eb⟩ := add_nat_fwd off (alloc.vec.Vec.len out) (by rw [len_val]; have := hf.1; omega)
  rw [len_val] at eb
  obtain ⟨r1, hr1⟩ := ICx x c c' base ctx ctx' on (c1', ci) hx hc hctx (by rw [eb]; exact hq)
    (by rw [eb]; exact cfit_mono hf (Nat.le_refl _) (by simp only; omega) hL hs)
  obtain ⟨q', hq', hc1, hci⟩ := (compiler_all_rel _ x' rfl).2.1 _ _ _ _ _ _ on _ hx hc hctx hr1
  rw [eb, hq] at hq'
  cases eok_inj hq'
  exact ⟨base, hb, eb, r1, hr1, hc1, hci⟩

theorem node_branch (m' : MX) (IH : ∀ x : MX, sizeOf x < sizeOf m' → CAt x)
    (IC : ∀ x : MX, sizeOf x < sizeOf m' → CCond x) :
    ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize) ctx ctx' out q, RMExpr m m' → RCtx c c' →
      RSCtx ctx ctx' → Compiler.compileNode c' (off.val + out.val.length) m' ctx' = .ok q →
      CFit (off.val + out.val.length) q.2.length q.1.lits ctx' m' →
      (∃ x y z a, m' = .ite x y z a) ∨ (∃ x y a, m' = .and x y a) ∨ (∃ x y a, m' = .or x y a) →
      ∃ r, cedarc_kernel.compiler.compile_node_acc c off m ctx out = ok (.Ok r) := by
  intro m c c' off ctx ctx' out q hm hc hctx hq hf hshape
  have hf0 := hf
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hf
  rw [cedarc_kernel.compiler.compile_node_acc.eq_def]
  rcases hshape with ⟨x', y', z', a', rfl⟩ | ⟨x', y', a', rfl⟩ | ⟨x', y', a', rfl⟩
  · cases m <;> simp only [RMExpr] at hm
    rename_i x y z a
    obtain ⟨hx, hy, hz, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨b, hb, -⟩ := spec_ok_exists (is_true_spec x)
    have eb := is_true_rel hx hb
    rw [hb, Std.bind_ok]
    split at hq
    · rename_i ht
      have : b = true := by rw [eb]; exact ht
      simp only [this, ↓reduceIte]
      exact IH y' (by simp; omega) y c c' off ctx ctx' out q hy hc hctx hq
        (cfit_mono hf0 (Nat.le_refl _) (Nat.le_refl _) (List.prefix_refl _) (by simp only [mdepth]; omega))
    rename_i ht
    have : b = false := by rw [eb]; simpa using ht
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists (is_false_spec x)
    have eb1 := is_false_rel hx hb1
    rw [hb1, Std.bind_ok]
    split at hq
    · rename_i hfl
      have : b1 = true := by rw [eb1]; exact hfl
      simp only [this, ↓reduceIte]
      exact IH z' (by simp; omega) z c c' off ctx ctx' out q hz hc hctx hq
        (cfit_mono hf0 (Nat.le_refl _) (Nat.le_refl _) (List.prefix_refl _) (by simp only [mdepth]; omega))
    rename_i hfl
    have : b1 = false := by rw [eb1]; simpa using hfl
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨c1', ci⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    obtain ⟨⟨c2', ti⟩, hq2, hq⟩ := except_bind_ok_iff.1 hq
    obtain ⟨⟨c3', ei⟩, hq3, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil, fill_len_L] at hf1 hf2
    have hp2 := compileAt_prefix hq2
    have hp3 := compileAt_prefix hq3
    simp only at hp2 hp3
    obtain ⟨base, hbase, ebase, r1, hr1, hc1, hci⟩ := cond_push_fwd (IC x' (by simp; omega)) hx hc hctx
      off out false hq1 (hp2.trans hp3) (k := ti.length + ei.length + 1)
      ⟨by omega, hf2, hf3, hf4, hf5⟩ (by simp only [mdepth]; omega)
    rw [hbase, Std.bind_ok]
    up
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, ci_r⟩ := r1
    dsimp only at hc1 hci; up
    have nci := hci.length_eq
    obtain ⟨v, hv⟩ := fill_fwd 0#usize ci_r
    have ev := fill_len hv
    rw [hv, Std.bind_ok]
    obtain ⟨out1, ho1⟩ := push_instrs_fwd out v (by omega)
    have eo1 := push_instrs_ok ho1
    rw [ho1, Std.bind_ok]
    have e1 : off.val + out1.val.length = off.val + out.val.length + ci.length := by
      rw [eo1, List.length_append]; omega
    obtain ⟨r2, hr2, hc2, L2, hL2, hLq2⟩ := child_fwd (m' := .ite x' y' z' a') (IH y' (by simp; omega)) hy hc1 hctx
      off out1 (by rw [e1]; exact hq2) hp3 (k := ei.length + 1)
      ⟨by rw [e1]; omega, hf2, by omega, fun p hp => by have := hf4 p hp; omega, hf5⟩ (by simp only [mdepth]; omega)
    rw [hr2, Std.bind_ok]
    obtain ⟨c2, out2⟩ := r2
    dsimp only at hc2 hL2; up
    have nL2 := hLq2.length_eq
    obtain ⟨out3, ho3, eo3⟩ := push_instr_fwd out2 .Halt (by rw [hL2, eo1]; simp; omega)
    rw [ho3, Std.bind_ok]
    obtain ⟨aft, haft, eaft⟩ := add_nat_fwd off (alloc.vec.Vec.len out3) (by
      rw [len_val, eo3, hL2, eo1]; simp; omega)
    rw [haft, Std.bind_ok]
    up
    obtain ⟨out4, ho4⟩ := patch_holes_fwd out3 (alloc.vec.Vec.len out) aft ci_r (by
      rw [len_val, eo3, hL2, eo1]; simp; omega)
    have eo4 := patch_holes_len ho4
    rw [ho4, Std.bind_ok]
    up
    have e4 : off.val + out4.val.length = off.val + out.val.length + ci.length + ti.length + 1 := by
      rw [eo4, eo3, hL2, eo1]; simp; omega
    obtain ⟨r5, hr5, -, L5, hL5, hLq5⟩ := child_fwd (m' := .ite x' y' z' a') (IH z' (by simp; omega)) hz hc2 hctx
      off out4 (by rw [e4]; exact hq3) (List.prefix_refl _) (k := 0)
      ⟨by rw [e4]; omega, hf2, by omega, fun p hp => by have := hf4 p hp; omega, hf5⟩ (by simp only [mdepth]; omega)
    rw [hr5, Std.bind_ok]
    obtain ⟨c3, out5⟩ := r5
    dsimp only at hL5; up
    have nL5 := hLq5.length_eq
    obtain ⟨lend, hlend, -⟩ := add_nat_fwd off (alloc.vec.Vec.len out5) (by
      rw [len_val, hL5]; simp; omega)
    rw [hlend, Std.bind_ok]
    up
    obtain ⟨out6, ho6⟩ := set_instr_fwd out5 (alloc.vec.Vec.len out2) (.Jmp lend) (by
      rw [len_val, hL5, List.length_append, eo4, eo3]; simp; omega)
    rw [ho6, Std.bind_ok]
    exact ⟨_, rfl⟩
  · cases m <;> simp only [RMExpr] at hm
    rename_i x y a
    obtain ⟨hx, hy, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨b, hb, -⟩ := spec_ok_exists (is_true_spec x)
    have eb := is_true_rel hx hb
    rw [hb, Std.bind_ok]
    split at hq
    · rename_i ht
      have : b = true := by rw [eb]; exact ht
      simp only [this, ↓reduceIte]
      exact IH y' (by simp; omega) y c c' off ctx ctx' out q hy hc hctx hq
        (cfit_mono hf0 (Nat.le_refl _) (Nat.le_refl _) (List.prefix_refl _) (by simp only [mdepth]; omega))
    rename_i ht
    have : b = false := by rw [eb]; simpa using ht
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists (is_true_spec y)
    have eb1 := is_true_rel hy hb1
    rw [hb1, Std.bind_ok]
    split at hq
    · rename_i hfl
      have : b1 = true := by rw [eb1]; exact hfl
      simp only [this, ↓reduceIte]
      exact IH x' (by simp; omega) x c c' off ctx ctx' out q hx hc hctx hq
        (cfit_mono hf0 (Nat.le_refl _) (Nat.le_refl _) (List.prefix_refl _) (by simp only [mdepth]; omega))
    rename_i hfl
    have : b1 = false := by rw [eb1]; simpa using hfl
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨c1', ai⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    obtain ⟨⟨c2', bi⟩, hq2, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil, fill_len_L] at hf1 hf2
    have hp2 := compileAt_prefix hq2
    simp only at hp2
    obtain ⟨base, hbase, ebase, r1, hr1, hc1, hai⟩ := cond_push_fwd (IC x' (by simp; omega)) hx hc hctx
      off out false hq1 hp2 (k := bi.length + 2)
      ⟨by omega, hf2, hf3, hf4, hf5⟩ (by simp only [mdepth]; omega)
    rw [hbase, Std.bind_ok]
    up
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, ai_r⟩ := r1
    dsimp only at hc1 hai; up
    have nai := hai.length_eq
    obtain ⟨v, hv⟩ := fill_fwd 0#usize ai_r
    have ev := fill_len hv
    rw [hv, Std.bind_ok]
    obtain ⟨out1, ho1⟩ := push_instrs_fwd out v (by omega)
    have eo1 := push_instrs_ok ho1
    rw [ho1, Std.bind_ok]
    have e1 : off.val + out1.val.length = off.val + out.val.length + ai.length := by
      rw [eo1, List.length_append]; omega
    obtain ⟨r2, hr2, -, L2, hL2, hLq2⟩ := child_fwd (m' := .and x' y' a') (IH y' (by simp; omega)) hy hc1 hctx
      off out1 (by rw [e1]; exact hq2) (List.prefix_refl _) (k := 2)
      ⟨by rw [e1]; omega, hf2, by omega, fun p hp => by have := hf4 p hp; omega, hf5⟩ (by simp only [mdepth]; omega)
    rw [hr2, Std.bind_ok]
    obtain ⟨c2, out2⟩ := r2
    dsimp only at hL2; up
    have nL2 := hLq2.length_eq
    obtain ⟨out3, ho3⟩ := short_end_fwd out2 off (alloc.vec.Vec.len out) ai_r false
      (by rw [hL2, eo1]; simp; omega) (by rw [len_val, hL2, eo1]; simp; omega)
    rw [ho3, Std.bind_ok]
    exact ⟨_, rfl⟩
  · cases m <;> simp only [RMExpr] at hm
    rename_i x y a
    obtain ⟨hx, hy, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨b, hb, -⟩ := spec_ok_exists (is_false_spec x)
    have eb := is_false_rel hx hb
    rw [hb, Std.bind_ok]
    split at hq
    · rename_i ht
      have : b = true := by rw [eb]; exact ht
      simp only [this, ↓reduceIte]
      exact IH y' (by simp; omega) y c c' off ctx ctx' out q hy hc hctx hq
        (cfit_mono hf0 (Nat.le_refl _) (Nat.le_refl _) (List.prefix_refl _) (by simp only [mdepth]; omega))
    rename_i ht
    have : b = false := by rw [eb]; simpa using ht
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨b1, hb1, -⟩ := spec_ok_exists (is_false_spec y)
    have eb1 := is_false_rel hy hb1
    rw [hb1, Std.bind_ok]
    split at hq
    · rename_i hfl
      have : b1 = true := by rw [eb1]; exact hfl
      simp only [this, ↓reduceIte]
      exact IH x' (by simp; omega) x c c' off ctx ctx' out q hx hc hctx hq
        (cfit_mono hf0 (Nat.le_refl _) (Nat.le_refl _) (List.prefix_refl _) (by simp only [mdepth]; omega))
    rename_i hfl
    have : b1 = false := by rw [eb1]; simpa using hfl
    simp only [this, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨⟨c1', ai⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    obtain ⟨⟨c2', bi⟩, hq2, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil, fill_len_L] at hf1 hf2
    have hp2 := compileAt_prefix hq2
    simp only at hp2
    obtain ⟨base, hbase, ebase, r1, hr1, hc1, hai⟩ := cond_push_fwd (IC x' (by simp; omega)) hx hc hctx
      off out true hq1 hp2 (k := bi.length + 2)
      ⟨by omega, hf2, hf3, hf4, hf5⟩ (by simp only [mdepth]; omega)
    rw [hbase, Std.bind_ok]
    up
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, ai_r⟩ := r1
    dsimp only at hc1 hai; up
    have nai := hai.length_eq
    obtain ⟨v, hv⟩ := fill_fwd 0#usize ai_r
    have ev := fill_len hv
    rw [hv, Std.bind_ok]
    obtain ⟨out1, ho1⟩ := push_instrs_fwd out v (by omega)
    have eo1 := push_instrs_ok ho1
    rw [ho1, Std.bind_ok]
    have e1 : off.val + out1.val.length = off.val + out.val.length + ai.length := by
      rw [eo1, List.length_append]; omega
    obtain ⟨r2, hr2, -, L2, hL2, hLq2⟩ := child_fwd (m' := .or x' y' a') (IH y' (by simp; omega)) hy hc1 hctx
      off out1 (by rw [e1]; exact hq2) (List.prefix_refl _) (k := 2)
      ⟨by rw [e1]; omega, hf2, by omega, fun p hp => by have := hf4 p hp; omega, hf5⟩ (by simp only [mdepth]; omega)
    rw [hr2, Std.bind_ok]
    obtain ⟨c2, out2⟩ := r2
    dsimp only at hL2; up
    have nL2 := hLq2.length_eq
    obtain ⟨out3, ho3⟩ := short_end_fwd out2 off (alloc.vec.Vec.len out) ai_r true
      (by rw [hL2, eo1]; simp; omega) (by rw [len_val, hL2, eo1]; simp; omega)
    rw [ho3, Std.bind_ok]
    exact ⟨_, rfl⟩

/-- The four completeness statements hold together for every Lean expression. -/
theorem compiler_all_fwd : ∀ (n : Nat) (m' : MX), sizeOf m' = n → CAt m' ∧ CCond m' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m' hn
    have IH : ∀ x : MX, sizeOf x < sizeOf m' → CAt x := fun x hx => (ih _ (hn ▸ hx) x rfl).1
    have IC : ∀ x : MX, sizeOf x < sizeOf m' → CCond x := fun x hx => (ih _ (hn ▸ hx) x rfl).2
    have hnode := node_simple m' IH (node_branch m' IH IC)
    have hat := at_fwd m' (bind_fwd m' IH hnode)
    exact ⟨hat, c_cond_fwd m' IC hat⟩

/-- **Completeness of `compile_expr_acc`**, with the measure `mdepth`: for every Rust literal
    table `lits`, offset `off`, merged expression `m` and code `out` related to the Lean
    `lits'` and `m'`, if `compileExpr lits' (off + out.len()) m'` returns the table `L` and the
    code `ci`, `off + out.len() + ci.length ≤ Usize.max`, `L` has fewer than `Usize.max`
    literals and the depth `mdepth m'` is at most `Usize.max`, then
    `compile_expr_acc lits off m out` returns `Ok`. -/
theorem compile_expr_acc_complete : CompileExprComplete mdepth := by
  intro lits lits' hl off m m' hm out q hq h1 h2 h3
  unfold compileExpr at hq
  obtain ⟨⟨c1', ci⟩, hq1, hq⟩ := (Cedarc.Compiler.except_map_ok_iff).1 hq
  subst hq
  obtain ⟨r, hr⟩ := (compiler_all_fwd _ m' rfl).1 m ⟨lits⟩ ⟨lits'⟩ off (alloc.vec.Vec.new _) [] out
    (c1', ci) hm hl List.Forall₂.nil hq1 ⟨h1, h2, by simp, by simp, h3⟩
  unfold cedarc_kernel.compiler.compile_expr_acc
  rw [hr, Std.bind_ok]
  exact ⟨_, rfl⟩

/-- Returns the measure of `asm`: `asmMeasOf` with the depth `mdepth` of the expressions. -/
noncomputable def asmMeas : Array Cedarx.Lit → Nat → Code → Nat := asmMeasOf mdepth

/-- **Completeness of `asm`**: for every Rust IR code `c`, literal table `lits` and base related
    to the Lean `c'`, `lits'` and base, if `IR.asm lits' base c'` returns and
    `asmMeas lits' base c'` is at most `Usize.max`, then `asm lits base c` returns `Ok`. -/
theorem asm_complete : AsmComplete asmMeas := asm_complete_of compile_expr_acc_complete

/-- Returns the measure of `compile_prog`: `progMeasOf` with the measure `asmMeas` of the
    assembler. -/
noncomputable def progMeas : Cedar.Validation.EntitySchema → Nat → Code → Nat := progMeasOf asmMeas

/-- **Completeness of `compile_prog`**: for every Rust entity schema `ets` and IR code `c`
    related to the Lean `ets'` and `c'`, if `compileProg ets' nres c'` returns and
    `progMeas ets' nres c'` is at most `Usize.max`, then `compile_prog ets nres c` returns
    `Ok`. -/
theorem compile_prog_complete : CompileProgComplete progMeas := compile_prog_complete_of asm_complete

end CedarcProofs
