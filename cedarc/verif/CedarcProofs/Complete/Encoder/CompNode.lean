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
import CedarcProofs.Complete.Encoder.Comp

/-!
# Completeness of the expression compiler: the lists and the nodes without jumps

`compile_list_acc` and `compile_rec_acc`: the elements one after the other, each with the
shared values shifted by one for every element before it.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

theorem shift_fit {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hctx : RSCtx ctx ctx') {B : Nat} (hd : ∀ p ∈ ctx', p.2 ≤ B) (hB : B < Usize.max) :
    ∃ r, cedarc_kernel.compiler.shift ctx = ok (.Ok r) :=
  shift_fwd ctx (fun s hs => by have := rsctx_depth hctx hd s hs; omega)

theorem shift_depth {ctx' : Compiler.SCtx} {B B' : Nat} (hd : ∀ p ∈ ctx', p.2 ≤ B) (hB : B + 1 ≤ B') :
    ∀ p ∈ Compiler.shift ctx', p.2 ≤ B' := by
  intro p hp
  simp only [Compiler.shift, List.mem_map] at hp
  obtain ⟨p0, hp0, rfl⟩ := hp
  have := hd p0 hp0; simp only; omega

theorem shift_length (ctx' : Compiler.SCtx) : (Compiler.shift ctx').length = ctx'.length := by
  simp [Compiler.shift]

/-- `compile_list_acc_loop` returns `Ok` on elements related to those of a Lean `mapM` of
    `compileOne` that returns, when the code fits. -/
theorem list_fwd {es : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {es' : List MX}
    (hes : List.Forall₂ RMExpr es.val es') (hat : ∀ x ∈ es', CAt x) (off : Usize) (E : Nat)
    (hE : E ≤ Usize.max) (Lf : Array Cedarx.Lit) (hLf : Lf.size < Usize.max)
    (hsz : ∀ x ∈ es', mdepth x ≤ Usize.max) :
    ∀ n c c' ctx ctx' out (i : Usize) bs s2, es.val.length - i.val = n → RCtx c c' → RSCtx ctx ctx' →
      ((es'.drop i.val).mapM Compiler.compileOne).run (off.val + out.val.length, c', ctx') = .ok (bs, s2) →
      off.val + out.val.length + bs.flatten.length ≤ E → s2.2.1.lits.toList <+: Lf.toList →
      ctx'.length ≤ off.val + out.val.length → (∀ p ∈ ctx', p.2 ≤ off.val + out.val.length) →
      ∃ r, cedarc_kernel.compiler.compile_list_acc_loop es off c ctx out i = ok (.Ok r) := by
  have hlen := hes.length_eq
  intro n
  induction n with
  | zero =>
    intro c c' ctx ctx' out i bs s2 hn hc hctx hq hE' hp hl hd
    rw [cedarc_kernel.compiler.compile_list_acc_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len es := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro c c' ctx ctx' out i bs s2 hn hc hctx hq hE' hp hl hd
    have hi : i.val < es.val.length := by omega
    rw [cedarc_kernel.compiler.compile_list_acc_loop.eq_1]
    have hi1 : i < alloc.vec.Vec.len es := by rw [usize_lt_len]; exact hi
    simp only [hi1, ↓reduceIte]
    have hidx := index_ok es i hi
    have hil : i.val < es'.length := by omega
    have ex := hes.get hi hil
    simp only [List.get_eq_getElem] at ex
    generalize (es.val[i.val]'hi) = x at hidx ex
    rw [hidx, Std.bind_ok]
    rw [List.drop_eq_getElem_cons hil] at hq
    obtain ⟨ei, s1, bs', h1, h2, rfl⟩ := mapM_cons_run_inv _ _ _ _ _ _ hq
    obtain ⟨c1', hq1, rfl⟩ := compileOne_run_inv h1
    have hmem : es'[i.val] ∈ es' := List.getElem_mem _
    have hpos := compileAt_pos hq1
    have hp2 := mapM_compileOne_prefix (fun x => x) _ _ h2
    simp only at hp2 hpos
    simp only [List.flatten_cons, List.length_append] at hE'
    have hsz1 := prefix_size (hp2.trans hp)
    obtain ⟨r1, hr1⟩ := hat _ hmem x c c' off ctx ctx' out _ ex hc hctx hq1
      ⟨by simp only; omega, by simp only; omega, hl, hd, hsz _ hmem⟩
    obtain ⟨⟨c1'', ei'⟩, hq1', hc1, L1, hL1, hLq1⟩ :=
      (compiler_all_rel _ _ rfl).1 _ _ _ _ _ _ _ _ ex hc hctx hr1
    rw [hq1] at hq1'
    cases eok_inj hq1'
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hc1 hL1 hLq1; up
    have nL1 := hLq1.length_eq
    obtain ⟨ctx1, hctx1⟩ := shift_fit hctx hd (by omega)
    have hrctx1 := shift_rel hctx hctx1
    rw [hctx1, Std.bind_ok]
    simp only
    obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by have := vec_len_le es; omega)
    rw [hi1', Std.bind_ok]
    have e1 : off.val + out1.val.length = off.val + out.val.length + ei.length := by
      rw [hL1, List.length_append]; omega
    exact ih c1 c1' ctx1 _ out1 i1 bs' s2 (by omega) hc1 hrctx1 (by rw [ei1, e1]; exact h2)
      (by rw [e1]; omega) hp (by rw [shift_length]; omega) (shift_depth hd (by omega))

/-- `compile_rec_acc_loop` returns `Ok` on elements related to those of a Lean `mapM` of
    `compileOne` on the values that returns, when the code fits. -/
theorem rec_fwd {es : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr)}
    {es' : List (Attr × MX)}
    (hes : List.Forall₂ RAttrMExpr es.val es') (hat : ∀ x ∈ es', CAt x.2) (off : Usize) (E : Nat)
    (hE : E ≤ Usize.max) (Lf : Array Cedarx.Lit) (hLf : Lf.size < Usize.max)
    (hsz : ∀ x ∈ es', mdepth x.2 ≤ Usize.max) :
    ∀ n c c' ctx ctx' out (i : Usize) bs s2, es.val.length - i.val = n → RCtx c c' → RSCtx ctx ctx' →
      ((es'.drop i.val).mapM (fun x => Compiler.compileOne x.2)).run (off.val + out.val.length, c', ctx') =
        .ok (bs, s2) →
      off.val + out.val.length + bs.flatten.length ≤ E → s2.2.1.lits.toList <+: Lf.toList →
      ctx'.length ≤ off.val + out.val.length → (∀ p ∈ ctx', p.2 ≤ off.val + out.val.length) →
      ∃ r, cedarc_kernel.compiler.compile_rec_acc_loop es off c ctx out i = ok (.Ok r) := by
  have hlen := hes.length_eq
  intro n
  induction n with
  | zero =>
    intro c c' ctx ctx' out i bs s2 hn hc hctx hq hE' hp hl hd
    rw [cedarc_kernel.compiler.compile_rec_acc_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len es := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro c c' ctx ctx' out i bs s2 hn hc hctx hq hE' hp hl hd
    have hi : i.val < es.val.length := by omega
    rw [cedarc_kernel.compiler.compile_rec_acc_loop.eq_1]
    have hi1 : i < alloc.vec.Vec.len es := by rw [usize_lt_len]; exact hi
    simp only [hi1, ↓reduceIte]
    have hidx := index_ok es i hi
    have hil : i.val < es'.length := by omega
    have ex := hes.get hi hil
    simp only [List.get_eq_getElem] at ex
    generalize (es.val[i.val]'hi) = x at hidx ex
    obtain ⟨xa, xm⟩ := x
    rw [hidx, Std.bind_ok]
    simp only [Std.uncurry_apply_pair]
    rw [List.drop_eq_getElem_cons hil] at hq
    obtain ⟨ei, s1, bs', h1, h2, rfl⟩ := mapM_cons_run_inv _ _ _ _ _ _ hq
    obtain ⟨c1', hq1, rfl⟩ := compileOne_run_inv h1
    have hmem : es'[i.val] ∈ es' := List.getElem_mem _
    have hpos := compileAt_pos hq1
    have hp2 := mapM_compileOne_prefix (fun x : Attr × MX => x.2) _ _ h2
    simp only at hp2 hpos
    simp only [List.flatten_cons, List.length_append] at hE'
    have hsz1 := prefix_size (hp2.trans hp)
    obtain ⟨r1, hr1⟩ := hat _ hmem xm c c' off ctx ctx' out _ ex.2 hc hctx hq1
      ⟨by simp only; omega, by simp only; omega, hl, hd, hsz _ hmem⟩
    obtain ⟨⟨c1'', ei'⟩, hq1', hc1, L1, hL1, hLq1⟩ :=
      (compiler_all_rel _ _ rfl).1 _ _ _ _ _ _ _ _ ex.2 hc hctx hr1
    rw [hq1] at hq1'
    cases eok_inj hq1'
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hc1 hL1 hLq1; up
    have nL1 := hLq1.length_eq
    obtain ⟨ctx1, hctx1⟩ := shift_fit hctx hd (by omega)
    have hrctx1 := shift_rel hctx hctx1
    rw [hctx1, Std.bind_ok]
    simp only
    obtain ⟨i1, hi1', ei1⟩ := add1_ok i (by have := vec_len_le es; omega)
    rw [hi1', Std.bind_ok]
    have e1 : off.val + out1.val.length = off.val + out.val.length + ei.length := by
      rw [hL1, List.length_append]; omega
    exact ih c1 c1' ctx1 _ out1 i1 bs' s2 (by omega) hc1 hrctx1 (by rw [ei1, e1]; exact h2)
      (by rw [e1]; omega) hp (by rw [shift_length]; omega) (shift_depth hd (by omega))

end CedarcProofs

/-!
## Nodes without jumps

The cases of `compile_node_acc` other than `ite`, `and` and `or`: literals, variables, the
unary and binary operators, the attribute accesses, sets, records and extension calls. The
`CtorNeedsLiteral`, `InvalidDecimal`, `InvalidDatetime`, `InvalidDuration` and `InvalidIp`
of an extension constructor are excluded by the success of the Lean `compileNode`, which
rejects the same calls.
-/
open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff internLitL_spec)

namespace CedarcProofs

/-- A child compiled into `out` from the same base and shared values, then a continuation that
    returns when `out` has room for one more instruction. -/
theorem child_fwd {e' m' : MX} (IHe : CAt e') {e : cedarc_kernel.types.MTypedExpr} (he : RMExpr e e')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (off : Usize) (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) {c1' : Compiler.Ctx} {ei : List Cedarx.Instr}
    (hq : Compiler.compileAt c' (off.val + out.val.length) e' ctx' = .ok (c1', ei)) {k : Nat}
    {L : Array Cedarx.Lit} (hL : c1'.lits.toList <+: L.toList)
    (hf : CFit (off.val + out.val.length) (ei.length + k) L ctx' m') (hs : mdepth e' ≤ mdepth m') :
    ∃ r, cedarc_kernel.compiler.compile_at_acc c off e ctx out = ok (.Ok r) ∧ RCtx r.1 c1' ∧
      ∃ L1, r.2.val = out.val ++ L1 ∧ List.Forall₂ RInstr L1 ei := by
  obtain ⟨r1, hr1⟩ := IHe e c c' off ctx ctx' out _ he hc hctx hq
    (cfit_mono hf (Nat.le_refl _) (by simp only; omega) hL hs)
  obtain ⟨⟨c1'', ei'⟩, hq', hc1, L1, hL1, hLq1⟩ := (compiler_all_rel _ e' rfl).1 _ _ _ _ _ _ _ _ he hc hctx hr1
  rw [hq] at hq'
  cases eok_inj hq'
  exact ⟨r1, hr1, hc1, L1, hL1, hLq1⟩

theorem node_simple (m' : MX) (IH : ∀ x : MX, sizeOf x < sizeOf m' → CAt x)
    (hbranch : ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize) ctx ctx' out q, RMExpr m m' → RCtx c c' →
      RSCtx ctx ctx' → Compiler.compileNode c' (off.val + out.val.length) m' ctx' = .ok q →
      CFit (off.val + out.val.length) q.2.length q.1.lits ctx' m' →
      (∃ x y z a, m' = .ite x y z a) ∨ (∃ x y a, m' = .and x y a) ∨ (∃ x y a, m' = .or x y a) →
      ∃ r, cedarc_kernel.compiler.compile_node_acc c off m ctx out = ok (.Ok r)) :
    CNode m' := by
  intro m c c' off ctx ctx' out q hm hc hctx hq hf
  have hm0 := hm
  have hq0 := hq
  have hf0 := hf
  obtain ⟨hf1, hf2, hf3, hf4, hf5⟩ := hf
  cases m <;> cases m' <;> simp only [RMExpr] at hm
  case Ite.ite => exact hbranch _ c c' off ctx ctx' out q hm0 hc hctx hq0 hf0 (Or.inl ⟨_, _, _, _, rfl⟩)
  case And.and => exact hbranch _ c c' off ctx ctx' out q hm0 hc hctx hq0 hf0 (Or.inr (Or.inl ⟨_, _, _, rfl⟩))
  case Or.or => exact hbranch _ c c' off ctx ctx' out q hm0 hc hctx hq0 hf0 (Or.inr (Or.inr ⟨_, _, _, rfl⟩))
  all_goals rw [cedarc_kernel.compiler.compile_node_acc.eq_def]
  case Lit.lit p a p' a' =>
    obtain ⟨hp, -⟩ := hm
    cases p <;> cases p' <;> simp only [RPrim] at hp <;> dsimp only
    · rw [Compiler.compileNode] at hq
      simp only [Except.ok.injEq] at hq; subst hq
      simp only [List.length_cons, List.length_nil] at hf1
      obtain ⟨v, hv, -⟩ := push_instr_fwd out (.PushBool _) (by omega)
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
    · rw [Compiler.compileNode] at hq
      simp only [Except.ok.injEq] at hq; subst hq
      simp only [List.length_cons, List.length_nil] at hf1
      obtain ⟨v, hv, -⟩ := push_instr_fwd out (.PushInt _) (by omega)
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
    · rename_i sR sL
      rw [Compiler.compileNode] at hq
      simp only [Except.ok.injEq] at hq; subst hq
      simp only [List.length_cons, List.length_nil] at hf1
      simp only [deref_bind, clone_bytes_total, Std.bind_ok]
      have hp2 := (internLitL_spec (lits := c'.lits) (l := .str sL)
        (lits' := (Compiler.internLit c' (.str sL)).1.lits) (r := (Compiler.internLit c' (.str sL)).2) rfl).2
      obtain ⟨⟨c1, k⟩, hk⟩ := intern_lit_fwd hc (by have := prefix_size hp2; simp only at hf2; omega) (.Str sR)
      rw [hk, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      obtain ⟨v, hv, -⟩ := push_instr_fwd out (.PushStr k) (by omega)
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
    · rename_i uR uL
      rw [Compiler.compileNode] at hq
      simp only [Except.ok.injEq] at hq; subst hq
      simp only [List.length_cons, List.length_nil] at hf1
      simp only [clone_uid_total, Std.bind_ok]
      have hp2 := (internLitL_spec (lits := c'.lits) (l := .uid uL)
        (lits' := (Compiler.internLit c' (.uid uL)).1.lits) (r := (Compiler.internLit c' (.uid uL)).2) rfl).2
      obtain ⟨⟨c1, k⟩, hk⟩ := intern_lit_fwd hc (by have := prefix_size hp2; simp only at hf2; omega) (.Uid uR)
      rw [hk, Std.bind_ok]
      simp only [Std.uncurry_apply_pair]
      obtain ⟨v, hv, -⟩ := push_instr_fwd out (.PushUid k) (by omega)
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case Var.var v a v' a' =>
    dsimp only
    rw [Compiler.compileNode] at hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_cons, List.length_nil] at hf1
    simp only [clone_var_total, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := push_instr_fwd out (.LoadVar _) (by omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case UnaryApp.unaryApp op e a op' e' a' =>
    obtain ⟨-, he, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨⟨c1', ei⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1
    obtain ⟨r1, hr1, -, L1, hL1, hLq1⟩ := child_fwd (IH e' (by (simp; omega))) he hc hctx off out hq1
      (List.prefix_refl _) (k := 1) (by simpa using hf0) (by (simp only [mdepth]; omega))
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hL1; up
    have := hLq1.length_eq
    obtain ⟨i, hi⟩ := unary_instr_ex op
    rw [hi, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := push_instr_fwd out1 i (by rw [hL1]; simp; omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case GetAttr.getAttr e at1 a e' at1' a' =>
    obtain ⟨he, -, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨⟨c1', ei⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1
    obtain ⟨r1, hr1, -, L1, hL1, hLq1⟩ := child_fwd (IH e' (by (simp; omega))) he hc hctx off out hq1
      (List.prefix_refl _) (k := 1) (by simpa using hf0) (by (simp only [mdepth]; omega))
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hL1; up
    have := hLq1.length_eq
    simp only [clone_bytes_total, Std.bind_ok]
    obtain ⟨ah, hah⟩ := attr_hint_ex e at1
    rw [hah, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := push_instr_fwd out1 (.GetAttr at1 ah) (by rw [hL1]; simp; omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case HasAttr.hasAttr e at1 a e' at1' a' =>
    obtain ⟨he, -, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨⟨c1', ei⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1
    obtain ⟨r1, hr1, -, L1, hL1, hLq1⟩ := child_fwd (IH e' (by (simp; omega))) he hc hctx off out hq1
      (List.prefix_refl _) (k := 1) (by simpa using hf0) (by (simp only [mdepth]; omega))
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hL1; up
    have := hLq1.length_eq
    simp only [clone_bytes_total, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := push_instr_fwd out1 (.HasAttr at1) (by rw [hL1]; simp; omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case ExtHasAttr.extHasAttr e at1 rest a e' at1' rest' a' =>
    obtain ⟨he, -, -, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨⟨c1', ei⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1
    obtain ⟨r1, hr1, -, L1, hL1, hLq1⟩ := child_fwd (IH e' (by (simp; omega))) he hc hctx off out hq1
      (List.prefix_refl _) (k := 1) (by simpa using hf0) (by (simp only [mdepth]; omega))
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hL1; up
    have := hLq1.length_eq
    simp only [clone_bytes_total, clone_path_total, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := push_instr_fwd out1 (.HasAttrs at1 rest) (by rw [hL1]; simp; omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case BinaryApp.binaryApp op x y a op' x' y' a' =>
    obtain ⟨-, hx, hy, -⟩ := hm
    dsimp only
    rw [Compiler.compileNode] at hq
    obtain ⟨⟨c1', ai⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    obtain ⟨⟨c2', bi⟩, hq2, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1 hf2
    have hp2 := compileAt_prefix hq2
    have hpos := compileAt_pos hq1
    simp only at hp2 hpos
    obtain ⟨r1, hr1, hc1, L1, hL1, hLq1⟩ := child_fwd (IH x' (by (simp; omega))) hx hc hctx off out hq1
      hp2 (k := bi.length + 1) (cfit_mono hf0 (Nat.le_refl _) (by simp) (List.prefix_refl _)
        (Nat.le_refl _)) (by (simp only [mdepth]; omega))
    rw [hr1, Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    dsimp only at hL1 hc1; up
    have nL1 := hLq1.length_eq
    obtain ⟨ctx1, hctx1⟩ := shift_fit hctx hf4 (by omega)
    have hrctx1 := shift_rel hctx hctx1
    rw [hctx1, Std.bind_ok]
    simp only
    have e1 : off.val + out1.val.length = off.val + out.val.length + ai.length := by
      rw [hL1, List.length_append]; omega
    obtain ⟨r2, hr2, -, L2, hL2, hLq2⟩ := child_fwd (m' := .binaryApp op' x' y' a') (IH y' (by (simp; omega)))
      hy hc1 hrctx1 off out1 (by rw [e1]; exact hq2) (List.prefix_refl _) (k := 1)
      ⟨by rw [e1]; omega, by omega, by rw [shift_length]; omega, shift_depth hf4 (by omega), hf5⟩
      (by (simp only [mdepth]; omega))
    rw [hr2, Std.bind_ok]
    obtain ⟨c2, out2⟩ := r2
    dsimp only at hL2; up
    have nL2 := hLq2.length_eq
    obtain ⟨i, hi⟩ := binary_instr_ex op
    rw [hi, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := push_instr_fwd out2 i (by rw [hL2, hL1]; simp; omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case Set.set xs a xs' a' =>
    obtain ⟨hx, -⟩ := hm
    have hx' := (RMExprs_iff _ _).mp hx
    dsimp only
    rw [Compiler.compileNode, List.mapM₁_eq_mapM Compiler.compileOne] at hq
    obtain ⟨⟨bs, b2, c2, x2⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1 hf2
    obtain ⟨ctxc, hctxc⟩ := clone_sctx_ex ctx
    have hrc := clone_sctx_rel hctx hctxc
    rw [hctxc, Std.bind_ok]
    obtain ⟨r1, hr1⟩ := list_fwd hx' (fun x hxm => IH x (by
        have := List.sizeOf_lt_of_mem hxm; simp; omega)) off (off.val + out.val.length + bs.flatten.length)
      (by omega) c2.lits hf2 (fun x hxm => by have := mdepthL_mem hxm; simp only [mdepth] at hf5; omega)
      _ c c' ctxc ctx' out 0#usize bs (b2, c2, x2) rfl hc hrc (by simpa using hq1) (Nat.le_refl _)
      (List.prefix_refl _) hf3 hf4
    have hr1' : cedarc_kernel.compiler.compile_list_acc xs off c ctxc out = ok (.Ok r1) := by
      rw [cedarc_kernel.compiler.compile_list_acc.eq_1]; exact hr1
    obtain ⟨bs', ⟨b2', c2', x2'⟩, hq1', -, X, hX, hXq⟩ :=
      compile_list_acc_rel hx' (fun x _ => (compiler_all_rel _ x rfl).1) hc hrc hr1'
    rw [hq1] at hq1'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hq1'
    obtain ⟨rfl, -⟩ := hq1'
    have nX := hXq.length_eq
    rw [hr1', Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    up
    obtain ⟨v, hv, -⟩ := push_instr_fwd out1 (.MkSet (alloc.vec.Vec.len xs)) (by rw [hX]; simp; omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case Record.record axs a axs' a' =>
    obtain ⟨hx, -⟩ := hm
    have hx' := (RAttrMExprs_iff _ _).mp hx
    dsimp only
    have eM := List.mapM₁_eq_mapM (m := StateT (Nat × Compiler.Ctx × Compiler.SCtx) CompileM)
      (fun y : Attr × Merged.MTypedExpr => Compiler.compileOne y.2) axs'
    rw [Compiler.compileNode, eM] at hq
    obtain ⟨⟨bs, b2, c2, x2⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
    simp only [Except.ok.injEq] at hq; subst hq
    simp only [List.length_append, List.length_cons, List.length_nil] at hf1 hf2
    obtain ⟨ctxc, hctxc⟩ := clone_sctx_ex ctx
    have hrc := clone_sctx_rel hctx hctxc
    rw [hctxc, Std.bind_ok]
    obtain ⟨r1, hr1⟩ := rec_fwd hx' (fun x hxm => IH x.2 (by
        have := List.sizeOf_lt_of_mem hxm
        obtain ⟨k, w⟩ := x
        simp only [Prod.mk.sizeOf_spec] at this
        simp; omega)) off (off.val + out.val.length + bs.flatten.length)
      (by omega) c2.lits hf2 (fun x hxm => by
        have := mdepthR_mem hxm
        simp only [mdepth] at hf5; omega)
      _ c c' ctxc ctx' out 0#usize bs (b2, c2, x2) rfl hc hrc (by simpa using hq1) (Nat.le_refl _)
      (List.prefix_refl _) hf3 hf4
    have hr1' : cedarc_kernel.compiler.compile_rec_acc axs off c ctxc out = ok (.Ok r1) := by
      rw [cedarc_kernel.compiler.compile_rec_acc.eq_1]; exact hr1
    obtain ⟨bs', ⟨b2', c2', x2'⟩, hq1', -, X, hX, hXq⟩ :=
      compile_rec_acc_rel hx' (fun x _ => (compiler_all_rel _ x.2 rfl).1) hc hrc hr1'
    rw [hq1] at hq1'
    simp only [Except.ok.injEq, Prod.mk.injEq] at hq1'
    obtain ⟨rfl, -⟩ := hq1'
    have nX := hXq.length_eq
    rw [hr1', Std.bind_ok]
    obtain ⟨c1, out1⟩ := r1
    up
    obtain ⟨ks, hks⟩ := rec_keys_ex axs
    rw [hks, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := push_instr_fwd out1 (.MkRecord ks) (by rw [hX]; simp; omega)
    rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
  case Call.call f xs a f' xs' a' =>
    obtain ⟨hf, hx, -⟩ := hm
    have hx' := (RMExprs_iff _ _).mp hx
    subst hf
    dsimp only
    rw [Compiler.compileNode.eq_def] at hq
    simp only at hq
    obtain ⟨o, ho⟩ := ext_op_of_ex f (alloc.vec.Vec.len xs)
    have eo := ext_op_of_rel f _ ho
    rw [len_val, hx'.length_eq] at eo
    rw [ho, Std.bind_ok]
    cases o with
    | none =>
      dsimp only
      rcases eL : Compiler.extOpOf (absExtFun f) xs'.length with _ | ops'
      swap; · rw [eL] at eo; simp [ROpt] at eo
      rw [eL] at hq
      simp only at hq
      have hct : ∃ s' a'', xs' = [.lit (.string s') a''] ∧ ctorL c' (absExtFun f) s' = .ok q := by
        split at hq
        all_goals first
          | (simp at hq; done)
          | exact ⟨_, _, rfl, by
              rename_i a b c
              rw [c]; exact hq⟩
      obtain ⟨s', a'', hxs, hct⟩ := hct
      obtain ⟨s, hs, hrs⟩ := ctor_arg_fwd hx' hxs
      rw [hs, Std.bind_ok]
      simp only
      obtain ⟨r1, hr1⟩ := fold_ctor_fwd hc (by
        have : c'.lits.toList <+: q.1.lits.toList := by
          have := compileNode_prefix hq0; simpa using this
        have := prefix_size this; omega) f hrs ⟨q, hct⟩
      obtain ⟨q', hq', hr⟩ := fold_ctor_rel hc f hrs hr1
      rw [hct] at hq'
      cases eok_inj hq'
      rw [hr1, Std.bind_ok]
      obtain ⟨c1, ci⟩ := r1
      up
      have nci := hr.2.length_eq
      obtain ⟨v, hv⟩ := push_instrs_fwd out ci (by simp only at nci; omega)
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩
    | some ops =>
      dsimp only
      rcases eL : Compiler.extOpOf (absExtFun f) xs'.length with _ | ops'
      · rw [eL] at eo; simp [ROpt] at eo
      rw [eL] at eo; simp only [ROpt] at eo
      rw [eL] at hq
      simp only at hq
      rw [List.mapM₁_eq_mapM Compiler.compileOne] at hq
      obtain ⟨⟨bs, b2, c2, x2⟩, hq1, hq⟩ := except_bind_ok_iff.1 hq
      simp only [Except.ok.injEq] at hq; subst hq
      simp only [List.length_append] at hf1 hf2
      have nops := eo.length_eq
      obtain ⟨ctxc, hctxc⟩ := clone_sctx_ex ctx
      have hrc := clone_sctx_rel hctx hctxc
      rw [hctxc, Std.bind_ok]
      obtain ⟨r1, hr1⟩ := list_fwd hx' (fun x hxm => IH x (by
          have := List.sizeOf_lt_of_mem hxm; simp; omega)) off (off.val + out.val.length + bs.flatten.length)
        (by omega) c2.lits hf2 (fun x hxm => by have := mdepthL_mem hxm; simp only [mdepth] at hf5; omega)
        _ c c' ctxc ctx' out 0#usize bs (b2, c2, x2) rfl hc hrc (by simpa using hq1) (Nat.le_refl _)
        (List.prefix_refl _) hf3 hf4
      have hr1' : cedarc_kernel.compiler.compile_list_acc xs off c ctxc out = ok (.Ok r1) := by
        rw [cedarc_kernel.compiler.compile_list_acc.eq_1]; exact hr1
      obtain ⟨bs', ⟨b2', c2', x2'⟩, hq1', -, X, hX, hXq⟩ :=
        compile_list_acc_rel hx' (fun x _ => (compiler_all_rel _ x rfl).1) hc hrc hr1'
      rw [hq1] at hq1'
      simp only [Except.ok.injEq, Prod.mk.injEq] at hq1'
      obtain ⟨rfl, -⟩ := hq1'
      have nX := hXq.length_eq
      rw [hr1', Std.bind_ok]
      obtain ⟨c1, out1⟩ := r1
      up
      obtain ⟨v, hv⟩ := push_instrs_fwd out1 ops (by rw [hX]; simp; omega)
      rw [hv, Std.bind_ok]; exact ⟨_, rfl⟩

end CedarcProofs
