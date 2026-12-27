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
import CedarcProofs.CompleteEncoderComp

/-!
# Completeness of the expression compiler: the lists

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
