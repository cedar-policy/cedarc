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

import KernelProofs.CompilerBasic
import CommonProofs.Decimal
import CommonProofs.IpAddr
import CommonProofs.Duration
import CommonProofs.DatetimeFmt

/-!
# The recursion of the expression compiler

Refinement of the mutual recursion of `kernel/src/compiler.rs` (`compile_at`, `cond_at`,
`bind_then`, `compile_node`, `compile_one` with the loops `compile_list` and `compile_rec`)
against `compileAt`, `condAt`, `bindThen`, `compileNode`, `compileOne`
(`CedarcSpec/Exec/Compiler.lean:365-528`), and of `compile_expr` against `compileExpr` (519).

The proof is by strong induction on `sizeOf` of the Lean `MTypedExpr`, the first component of the
lexicographic measure of the Lean definitions. For one `m`, `PNode m` uses the induction
hypothesis on the children of `m`; `PBind m` uses it on the candidates (`leftPath_lt`) and
`PNode m`, by induction on the remaining candidates; `PAt m` uses `PBind m`; `PCond m` uses
`PAt m` and the hypothesis on the children; `POne m` uses `PAt m`. This is the order of the
second component of the Lean measure (`compileNode` 0, `bindThen` 1, `compileAt` 2,
`compileOne` 3, `condAt` 4).

The Rust `bind_then c base m ctx cs j` takes the candidates as indices into `leftPath m`
(`cands`); `cands_rel` relates them to the Lean subtypes, and `left_at_rel` gets each
node. A state of `compileOne` is related by `RSt`.
-/

open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarc

theorem eok_bind {ε α β : Type} (a : α) (f : α → Except ε β) : (Except.ok a >>= f) = f a := rfl

/-! ### Vector helpers -/

/-- A loop that appends `G xs[i]` for each index `i` from `i` computes
    `out ++ (xs.drop i).flatMap G`. -/
theorem push_loop {α β : Type} (xs : List α) (G : α → List β)
    (L : alloc.vec.Vec β → Usize → Aeneas.Std.Result (alloc.vec.Vec β))
    (step : ∀ out i r, L out i = ok r →
      (∃ hi : i.val < xs.length, ∃ out1 i1, out1.val = out.val ++ G xs[i.val] ∧
          i1.val = i.val + 1 ∧ L out1 i1 = ok r) ∨
      (xs.length ≤ i.val ∧ r = out)) :
    ∀ n out i r, xs.length - i.val = n → L out i = ok r →
      r.val = out.val ++ (xs.drop i.val).flatMap G := by
  intro n
  induction n with
  | zero =>
    intro out i r hn h
    rcases step out i r h with ⟨hi, _⟩ | ⟨hle, rfl⟩
    · omega
    · simp [List.drop_eq_nil_of_le hle]
  | succ n ih =>
    intro out i r hn h
    rcases step out i r h with ⟨hi, out1, i1, ho, hi1, h1⟩ | ⟨hle, rfl⟩
    · rw [ih out1 i1 r (by omega) h1, ho, hi1]
      conv_rhs => rw [List.drop_eq_getElem_cons hi]
      rw [List.flatMap_cons, List.append_assoc]
    · omega

theorem flatMap_one_map {α β : Type} (f : α → β) :
    ∀ l : List α, l.flatMap (fun x => [f x]) = l.map f
  | [] => rfl
  | x :: xs => by simp [flatMap_one_map f xs]

theorem push_instrs_ok {out xs : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (h : cedarc_kernel.compiler.push_instrs out xs = ok r) : r.val = out.val ++ xs.val := by
  unfold cedarc_kernel.compiler.push_instrs at h
  obtain ⟨⟨o1, x1⟩, ha, h1⟩ := bind_eq_ok h
  obtain rfl : o1 = r := by simpa using h1
  exact (append_eq_ok ha).1

theorem push_instr_ok {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {i} {r}
    (h : cedarc_kernel.compiler.push_instr out i = ok r) : r.val = out.val ++ [i] := by
  unfold cedarc_kernel.compiler.push_instr at h
  exact push_eq_ok h

theorem set_instr_ok {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {p : Usize} {i} {r}
    (h : cedarc_kernel.compiler.set_instr out p i = ok (.Ok r)) : r.val = out.val.set p.val i := by
  unfold cedarc_kernel.compiler.set_instr at h
  simp only at h
  split at h
  · obtain ⟨⟨x, back⟩, hm, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl, hback⟩ := index_mut_eq_ok hm
    change ok (core.result.Result.Ok (back i)) = ok (core.result.Result.Ok r) at h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1
    rw [← h1, hback]
  · simp at h

/-- Setting the placeholder `x` pushed after `A`. -/
theorem set_after {α : Type} (A L : List α) (x y : α) :
    (A ++ [x] ++ L).set A.length y = A ++ [y] ++ L := by
  simp [List.append_assoc, List.set_append_right]

theorem set_instr_at {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {A L x} {p : Usize} {i} {r}
    (hout : out.val = A ++ [x] ++ L) (hp : p.val = A.length)
    (h : cedarc_kernel.compiler.set_instr out p i = ok (.Ok r)) : r.val = A ++ [i] ++ L := by
  rw [set_instr_ok h, hout, hp, set_after]

theorem clone_slot_ok (s : cedarc_kernel.compiler.Slot) (r)
    (h : cedarc_kernel.compiler.clone_slot s = ok r) : r = s := by
  unfold cedarc_kernel.compiler.clone_slot at h
  cases s with
  | Ins i =>
    obtain ⟨j, hj, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_instr_ok _ _ hj]
  | Jf => simp only [Result.ok.injEq] at h; exact h.symm
  | Jt => simp only [Result.ok.injEq] at h; exact h.symm

theorem push_slots_ok {out xs : alloc.vec.Vec cedarc_kernel.compiler.Slot} {r}
    (h : cedarc_kernel.compiler.push_slots out xs = ok r) : r.val = out.val ++ xs.val := by
  have := push_loop xs.val (fun x => [x]) (fun o i => cedarc_kernel.compiler.push_slots_loop o xs i)
    (by
      intro out i r h
      rw [cedarc_kernel.compiler.push_slots_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_slot_ok _ _ hy] at ho
        exact Or.inl ⟨hi, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ out 0#usize r rfl h
  simpa using this

theorem ins_slots_ok {xs : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {r}
    (h : cedarc_kernel.compiler.ins_slots xs = ok r) :
    r.val = xs.val.map cedarc_kernel.compiler.Slot.Ins := by
  have := push_loop xs.val (fun x => [cedarc_kernel.compiler.Slot.Ins x])
    (fun o i => cedarc_kernel.compiler.ins_slots_loop xs o i)
    (by
      intro out i r h
      rw [cedarc_kernel.compiler.ins_slots_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_instr_ok _ _ hy] at ho
        exact Or.inl ⟨hi, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ 0#usize r rfl h
  simpa [alloc.vec.Vec.new, flatMap_one_map] using this

theorem rec_keys_ok {axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr)} {r}
    (h : cedarc_kernel.compiler.rec_keys axs = ok r) : r.val = axs.val.map (·.1) := by
  have := push_loop axs.val (fun x => [x.1]) (fun o i => cedarc_kernel.compiler.rec_keys_loop axs o i)
    (by
      intro out i r h
      rw [cedarc_kernel.compiler.rec_keys_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        obtain ⟨a, b⟩ := x
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_bytes_ok _ _ hy] at ho
        refine Or.inl ⟨hi, out1, i1, ?_, add1_eq_ok hi1, h4⟩
        rw [push_eq_ok ho, ← hxe]
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ 0#usize r rfl h
  simpa [alloc.vec.Vec.new, flatMap_one_map] using this

theorem clone_sctx_ok {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {r}
    (h : cedarc_kernel.compiler.clone_sctx ctx = ok r) : r.val = ctx.val := by
  have := push_loop ctx.val (fun x => [x]) (fun o i => cedarc_kernel.compiler.clone_sctx_loop ctx o i)
    (by
      intro out i r h
      rw [cedarc_kernel.compiler.clone_sctx_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        rw [clone_expr_ok _ _ hy] at ho
        exact Or.inl ⟨hi, out1, i1, push_eq_ok ho, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ _ 0#usize r rfl h
  simpa [alloc.vec.Vec.new] using this

/-! ### Binding a shared value -/

theorem bind_ctx_loop_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') (p : Expr × Nat) :
    ∀ (n : Nat) (out : alloc.vec.Vec cedarc_kernel.compiler.Shared) (i : Usize) r,
      ctx.val.length - i.val = n → i.val ≤ ctx.val.length →
      List.Forall₂ RShared out.val (p :: Compiler.shift (ctx'.take i.val)) →
      cedarc_kernel.compiler.bind_ctx_loop ctx out i = ok (.Ok r) →
      RSCtx r (p :: Compiler.shift ctx') := by
  have hlen := List.Forall₂.length_eq hc
  intro n
  induction n with
  | zero =>
    intro out i r hm hle ho h
    rw [cedarc_kernel.compiler.bind_ctx_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.take_of_length_le (by omega)] at ho; exact ho
  | succ n ih =>
    intro out i r hm hle ho h
    rw [cedarc_kernel.compiler.bind_ctx_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨q, hq, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hq
      obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
      have hil : i.val < ctx'.length := by omega
      have ec := hc.get hi hil
      simp only [List.get_eq_getElem] at ec
      rcases add_nat_ok hd with ⟨k, rfl, hk⟩ | rfl
      · obtain ⟨e, he, h3⟩ := bind_eq_ok h2
        obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        have hi1' := add1_eq_ok hi1
        refine ih out1 i1 r (by omega) (by omega) ?_ h5
        rw [push_eq_ok ho1, hi1', List.take_succ_eq_append_getElem hil]
        simp only [Compiler.shift, List.map_append, List.map_cons, List.map_nil] at ho ⊢
        rw [← List.cons_append]
        refine List.rel_append ho (List.Forall₂.cons ?_ List.Forall₂.nil)
        rw [clone_expr_ok _ _ he]
        exact ⟨ec.1, by simp [hk, ec.2]⟩
      · simp at h2
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem bind_ctx_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {e : cedarc_kernel.types.Expr} {e' : Expr} (he : RExpr e e') {r}
    (h : cedarc_kernel.compiler.bind_ctx e ctx = ok (.Ok r)) :
    RSCtx r ((e', 0) :: Compiler.shift ctx') := by
  unfold cedarc_kernel.compiler.bind_ctx at h
  obtain ⟨out, ho, h1⟩ := bind_eq_ok h
  refine bind_ctx_loop_rel hc (e', 0) _ out 0#usize r rfl (Nat.zero_le _) ?_ h1
  rw [push_eq_ok ho]
  simp only [alloc.vec.Vec.new, show (0#usize : Usize).val = 0 from rfl,
    List.take_zero, Compiler.shift, List.map_nil]
  exact List.Forall₂.cons ⟨he, rfl⟩ List.Forall₂.nil

theorem clone_sctx_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {r} (h : cedarc_kernel.compiler.clone_sctx ctx = ok r) : RSCtx r ctx' := by
  unfold RSCtx; rw [clone_sctx_ok h]; exact hc

/-! ### Code shapes -/

def jumpL (on : Bool) : Compiler.Slot := if on then .jt else .jf

theorem ins_rel {xs : List cedarc_kernel.bytecode.Instr} {L : List Cedarx.Instr}
    (h : List.Forall₂ RInstr xs L) :
    List.Forall₂ RSlot (xs.map cedarc_kernel.compiler.Slot.Ins) (L.map Compiler.Slot.ins) := by
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  exact h.imp (fun a b hab => hab)

theorem ins_slots_rel {xs : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {L : List Cedarx.Instr}
    (hx : List.Forall₂ RInstr xs.val L) {r} (h : cedarc_kernel.compiler.ins_slots xs = ok r) :
    List.Forall₂ RSlot r.val (L.map Compiler.Slot.ins) := by
  rw [ins_slots_ok h]; exact ins_rel hx

theorem value_slots_rel {mi : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {L : List Cedarx.Instr}
    (hx : List.Forall₂ RInstr mi.val L) (on : Bool) {r}
    (h : cedarc_kernel.compiler.value_slots mi on = ok r) :
    List.Forall₂ RSlot r.val (L.map Compiler.Slot.ins ++ [jumpL on]) := by
  unfold cedarc_kernel.compiler.value_slots at h
  obtain ⟨out, ho, h1⟩ := bind_eq_ok h
  obtain ⟨s, hs, h2⟩ := bind_eq_ok h1
  rw [push_eq_ok h2]
  refine List.rel_append (ins_slots_rel hx ho) (List.Forall₂.cons ?_ List.Forall₂.nil)
  unfold cedarc_kernel.compiler.jump_slot at hs
  cases on <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hs <;> subst hs <;>
    simp [RSlot, jumpL]

theorem and_slots_rel {ai bi : alloc.vec.Vec cedarc_kernel.compiler.Slot} {ai' bi' : List Compiler.Slot}
    (ha : List.Forall₂ RSlot ai.val ai') (hb : List.Forall₂ RSlot bi.val bi') (on : Bool) (l : Usize)
    {r} (h : cedarc_kernel.compiler.and_slots on l ai bi = ok r) :
    List.Forall₂ RSlot r.val
      (if on then (Compiler.fill l.val ai').map Compiler.Slot.ins ++ bi' else ai' ++ bi') := by
  unfold cedarc_kernel.compiler.and_slots at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    rw [push_slots_ok h]; exact List.rel_append ha hb
  · simp only [↓reduceIte] at h ⊢
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    rw [push_slots_ok h2]
    exact List.rel_append (ins_slots_rel (fill_rel ha hv) hv1) hb

theorem or_slots_rel {ai bi : alloc.vec.Vec cedarc_kernel.compiler.Slot} {ai' bi' : List Compiler.Slot}
    (ha : List.Forall₂ RSlot ai.val ai') (hb : List.Forall₂ RSlot bi.val bi') (on : Bool) (l : Usize)
    {r} (h : cedarc_kernel.compiler.or_slots on l ai bi = ok r) :
    List.Forall₂ RSlot r.val
      (if on then ai' ++ bi' else (Compiler.fill l.val ai').map Compiler.Slot.ins ++ bi') := by
  unfold cedarc_kernel.compiler.or_slots at h
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    rw [push_slots_ok h2]
    exact List.rel_append (ins_slots_rel (fill_rel ha hv) hv1) hb
  · simp only [↓reduceIte] at h ⊢
    rw [push_slots_ok h]; exact List.rel_append ha hb

/-! ### Lean-side equations -/

theorem compileOne_run (m : Merged.MTypedExpr) (base : Nat) (c : Compiler.Ctx) (ctx : Compiler.SCtx)
    {c1 : Compiler.Ctx} {ei : List Cedarx.Instr} (h : Compiler.compileAt c base m ctx = .ok (c1, ei)) :
    (Compiler.compileOne m).run (base, c, ctx) = .ok (ei, (base + ei.length, c1, Compiler.shift ctx)) := by
  rw [Compiler.compileOne]
  simp [StateT.run_bind, h, liftM, monadLift, MonadLift.monadLift]

theorem mapM_cons_run {γ σ β ε : Type} (f : γ → StateT σ (Except ε) β) (a : γ) (xs : List γ)
    (s s1 s2 : σ) (b : β) (bs : List β) (h1 : (f a).run s = .ok (b, s1))
    (h2 : (xs.mapM f).run s1 = .ok (bs, s2)) :
    ((a :: xs).mapM f).run s = .ok (b :: bs, s2) := by
  simp [List.mapM_cons, StateT.run_bind, h1, h2]

theorem condAt_val (c : Compiler.Ctx) (base : Nat) (m : Merged.MTypedExpr) (ctx : Compiler.SCtx) (on : Bool)
    (h1 : ∀ a b n, m ≠ .and a b n) (h2 : ∀ a b n, m ≠ .or a b n) :
    Compiler.condAt c base m ctx on = (do
      let (c, mi) ← Compiler.compileAt c base m ctx
      .ok (c, mi.map .ins ++ [jumpL on])) := by
  rw [Compiler.condAt]
  · rfl
  · intro a b n e; exact h1 a b n e
  · intro a b n e; exact h2 a b n e

/-! ### Parsed constructor arguments -/

theorem ropt_i64_of_map {o : Option Std.I64} {d : Option Int64}
    (h : o.map (·.val) = d.map Int64.toInt) : ROpt RI64 o d := by
  cases o with
  | none => cases d with
    | none => exact trivial
    | some _ => simp at h
  | some x => cases d with
    | none => simp at h
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at h
      show x.bv = y.toBitVec
      exact BitVec.eq_of_toInt_eq h

theorem ropt_ip_of_map {o : Option cedar_common_kernel.ext.ipaddr.IpNet} {d : Option Ext.IPAddr.IPNet}
    (h : o.map absIp = d.map absIP) : ROpt RIp o d := by
  cases o with
  | none => cases d with
    | none => exact trivial
    | some _ => simp at h
  | some x => cases d with
    | none => simp at h
    | some y =>
      simp only [Option.map_some, Option.some.injEq] at h
      exact h

theorem ctor_arg_rel {args : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {args' : List Merged.MTypedExpr}
    (ha : List.Forall₂ RMExpr args.val args') {s}
    (h : cedarc_kernel.compiler.ctor_arg args = ok (some s)) :
    ∃ s' a', args' = [.lit (.string s') a'] ∧ RStr s s' := by
  unfold cedarc_kernel.compiler.ctor_arg at h
  simp only at h
  split at h
  · rename_i h1
    have hl : args.val.length = 1 := by
      have := congrArg UScalar.val h1; simpa [alloc.vec.Vec.len] using this
    obtain ⟨x, hx, h2⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    match hv : args.val, args', ha with
    | [x], [x'], .cons hxx .nil =>
      simp only [hv, show (0#usize : Usize).val = 0 from rfl, List.getElem_cons_zero] at h2
      cases x <;> simp only [Result.ok.injEq, reduceCtorEq] at h2
      rename_i p a
      cases p <;> simp at h2
      subst h2
      cases x' <;> simp only [RMExpr] at hxx
      rename_i p' a'
      cases p' <;> simp only [RPrim, false_and] at hxx
      exact ⟨_, a', rfl, hxx.1⟩
    | [], _, _ => simp [hv] at hl
    | _ :: _ :: _, _, _ => simp [hv] at hl
  · simp at h

/-- The constructor cases of `compileNode`'s `.call` (`Compiler.lean:497-502`) on the argument
    list `[.lit (.string s) _]`. -/
def ctorL (c : Compiler.Ctx) : ExtFun → String → CompileM (Compiler.Ctx × List Cedarx.Instr)
  | .decimal, s => Compiler.foldParsed c (Ext.Decimal.parse s)
  | .datetime, s => Compiler.foldParsedDt c (Ext.Datetime.parse s)
  | .duration, s => Compiler.foldParsedDur c (Ext.Datetime.Duration.parse s)
  | .ip, s => Compiler.foldParsedIp c (Ext.IPAddr.ip s)
  | _, _ => .error "extension constructor requires a literal string argument"

theorem fold_ctor_rel {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    (f : cedarc_kernel.types.ExtFun) {s : alloc.vec.Vec Std.U8} {s' : String} (hs : RStr s s') {r}
    (h : cedarc_kernel.compiler.fold_ctor c f s = ok (.Ok r)) :
    ∃ q, ctorL c' (absExtFun f) s' = .ok q ∧ RCode2 r q := by
  unfold cedarc_kernel.compiler.fold_ctor at h
  cases f <;> simp only [Result.ok.injEq, reduceCtorEq] at h
  · obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    exact fold_parsed_rel hc (ropt_i64_of_map (decimal_parse_rel (rstr_entry hs) ho)) h1
  · obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    exact fold_parsed_ip_rel hc (ropt_ip_of_map (ip_rel (rstr_entry hs) ho)) h1
  · obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    refine fold_parsed_dt_rel hc (ropt_i64_of_map ?_) h1
    rw [Option.map_map]; exact datetime_parse_rel (rstr_entry hs) ho
  · obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    refine fold_parsed_dur_rel hc (ropt_i64_of_map ?_) h1
    rw [Option.map_map]; exact duration_parse_rel (rstr_entry hs) ho

/-- `sizeOf` of a child of an `MTypedExpr` node is below that of the node. -/
macro "szt" : tactic => `(tactic| (simp only [Merged.MTypedExpr.ite.sizeOf_spec, Merged.MTypedExpr.and.sizeOf_spec,
  Merged.MTypedExpr.or.sizeOf_spec, Merged.MTypedExpr.unaryApp.sizeOf_spec, Merged.MTypedExpr.binaryApp.sizeOf_spec,
  Merged.MTypedExpr.getAttr.sizeOf_spec, Merged.MTypedExpr.hasAttr.sizeOf_spec,
  Merged.MTypedExpr.extHasAttr.sizeOf_spec]; omega))

/-- Reduce the `match` or `let` of a hypothesis, if any. -/
macro "zs" h:ident : tactic => `(tactic| (try simp only at $h:ident))

/-! ### The mutual recursion -/

/-- A result of `condAt`: the context and the jumping code. -/
def RCodeS (p : cedarc_kernel.compiler.Ctx × alloc.vec.Vec cedarc_kernel.compiler.Slot)
    (q : Compiler.Ctx × List Compiler.Slot) : Prop :=
  RCtx p.1 q.1 ∧ List.Forall₂ RSlot p.2.val q.2

/-- A state of `compileOne`: the next index, the literal table and the shared values. -/
def RSt (st : cedarc_kernel.compiler.St) (s : Nat × Compiler.Ctx × Compiler.SCtx) : Prop :=
  st.base.val = s.1 ∧ RCtx st.c s.2.1 ∧ RSCtx st.ctx s.2.2

/-- The code of the elements of a list case. -/
abbrev RBodies (v : List (alloc.vec.Vec cedarc_kernel.bytecode.Instr)) (l : List (List Cedarx.Instr)) :
    Prop :=
  List.Forall₂ (fun x y => List.Forall₂ RInstr x.val y) v l

/-- A result of an `_acc` function of the compiler: the context, and `out` followed by the code. -/
def RAcc (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr)
    (p : cedarc_kernel.compiler.Ctx × alloc.vec.Vec cedarc_kernel.bytecode.Instr)
    (q : Compiler.Ctx × List Cedarx.Instr) : Prop :=
  RCtx p.1 q.1 ∧ ∃ L, p.2.val = out.val ++ L ∧ List.Forall₂ RInstr L q.2

def PAt (m' : Merged.MTypedExpr) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (base : Usize) ctx ctx' r, RMExpr m m' → RCtx c c' →
    RSCtx ctx ctx' → cedarc_kernel.compiler.compile_at c base m ctx = ok (.Ok r) →
    ∃ q, Compiler.compileAt c' base.val m' ctx' = .ok q ∧ RCode2 r q

/-- `compile_at_acc` appends `compileAt` from `off + out.len()` to `out`. -/
def PAtA (m' : Merged.MTypedExpr) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize) ctx ctx' out r, RMExpr m m' → RCtx c c' →
    RSCtx ctx ctx' → cedarc_kernel.compiler.compile_at_acc c off m ctx out = ok (.Ok r) →
    ∃ q, Compiler.compileAt c' (off.val + out.val.length) m' ctx' = .ok q ∧ RAcc out r q

def PCond (m' : Merged.MTypedExpr) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (base : Usize) ctx ctx' on r, RMExpr m m' → RCtx c c' →
    RSCtx ctx ctx' → cedarc_kernel.compiler.cond_at c base m ctx on = ok (.Ok r) →
    ∃ q, Compiler.condAt c' base.val m' ctx' on = .ok q ∧ RCodeS r q

/-- `compile_node_acc` appends `compileNode` from `off + out.len()` to `out`. -/
def PNodeA (m' : Merged.MTypedExpr) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize) ctx ctx' out r, RMExpr m m' → RCtx c c' →
    RSCtx ctx ctx' → cedarc_kernel.compiler.compile_node_acc c off m ctx out = ok (.Ok r) →
    ∃ q, Compiler.compileNode c' (off.val + out.val.length) m' ctx' = .ok q ∧ RAcc out r q

/-- `bind_then_acc` appends `bindThen` from `off + out.len()` to `out`. -/
def PBindA (m' : Merged.MTypedExpr) : Prop :=
  ∀ (L : List { s // s ∈ Compiler.leftPath m' }) (m : cedarc_kernel.types.MTypedExpr) c c' (off : Usize)
    ctx ctx' (cs : alloc.vec.Vec Usize) (j : Usize) out r, RMExpr m m' → RCtx c c' → RSCtx ctx ctx' →
    List.Forall₂ (fun (k : Usize) (s : { s // s ∈ Compiler.leftPath m' }) =>
      (Compiler.leftPath m')[k.val]? = some s.1) (cs.val.drop j.val) L →
    cedarc_kernel.compiler.bind_then_acc c off m ctx cs j out = ok (.Ok r) →
    ∃ q, Compiler.bindThen c' (off.val + out.val.length) m' ctx' L = .ok q ∧ RAcc out r q

def POne (m' : Merged.MTypedExpr) : Prop :=
  ∀ (m : cedarc_kernel.types.MTypedExpr) st s r, RMExpr m m' → RSt st s →
    cedarc_kernel.compiler.compile_one m st = ok (.Ok r) →
    ∃ q, (Compiler.compileOne m').run s = .ok q ∧ List.Forall₂ RInstr r.1.val q.1 ∧ RSt r.2 q.2

def PAll (m' : Merged.MTypedExpr) : Prop := PAtA m' ∧ PCond m' ∧ PNodeA m'

theorem one_val : (1#usize : Usize).val = 1 := rfl

theorem len_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.len v).val = v.val.length := by
  simp [alloc.vec.Vec.len]

theorem new_len {α : Type} : (alloc.vec.Vec.new α).val.length = 0 := by
  simp [alloc.vec.Vec.new]

theorem racc_nil {r q} (h : RAcc (alloc.vec.Vec.new cedarc_kernel.bytecode.Instr) r q) : RCode2 r q := by
  obtain ⟨hc, L, hL, hLq⟩ := h
  refine ⟨hc, ?_⟩
  rw [hL]; simpa [alloc.vec.Vec.new] using hLq

/-- `compile_at_acc` on an empty `out` is `compileAt`. -/
theorem at_nil {m' : Merged.MTypedExpr} (hat : PAtA m') {m : cedarc_kernel.types.MTypedExpr} (hm : RMExpr m m')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    {base : Usize} {r}
    (h : cedarc_kernel.compiler.compile_at_acc c base m ctx (alloc.vec.Vec.new _) = ok (.Ok r)) :
    ∃ q, Compiler.compileAt c' base.val m' ctx' = .ok q ∧ RCode2 r q := by
  obtain ⟨q, hq, hr⟩ := hat m c c' base ctx ctx' _ r hm hc hctx h
  rw [new_len, Nat.add_zero] at hq
  exact ⟨q, hq, racc_nil hr⟩

theorem at_wrap {m' : Merged.MTypedExpr} (hat : PAtA m') : PAt m' := by
  intro m c c' base ctx ctx' r hm hc hctx h
  unfold cedarc_kernel.compiler.compile_at at h
  exact at_nil hat hm hc hctx h

/-- The loop of `patch_holes`: from index `k`, `M1` holds the slots before `k` with their
    target, `M2` the slots from `k` still with target `0`. -/
theorem patch_holes_loop_ok {p l : Usize} {xs : alloc.vec.Vec cedarc_kernel.compiler.Slot}
    {L : List Compiler.Slot} (hx : List.Forall₂ RSlot xs.val L)
    {A B : List cedarc_kernel.bytecode.Instr} (hA : A.length = p.val) :
    ∀ n (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (k : Usize) r M1 M2,
      xs.val.length - k.val = n → k.val ≤ xs.val.length →
      out.val = A ++ M1 ++ M2 ++ B → M1.length = k.val →
      List.Forall₂ RInstr M1 ((L.take k.val).map (slotI l.val)) →
      List.Forall₂ RInstr M2 ((L.drop k.val).map (slotI 0)) →
      cedarc_kernel.compiler.patch_holes_loop p l xs out k = ok (.Ok r) →
      ∃ M, r.val = A ++ M ++ B ∧ List.Forall₂ RInstr M (L.map (slotI l.val)) := by
  have hlen := hx.length_eq
  intro n
  induction n with
  | zero =>
    intro out k r M1 M2 hn hk hout hM1 h1 h2 h
    rw [cedarc_kernel.compiler.patch_holes_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      have hk' : k.val = L.length := by omega
      rw [hk', List.drop_length, List.map_nil] at h2
      cases h2
      rw [hk', List.take_length] at h1
      exact ⟨M1, by rw [hout]; simp, h1⟩
  | succ n ih =>
    intro out k r M1 M2 hn hk hout hM1 h1 h2 h
    rw [cedarc_kernel.compiler.patch_holes_loop.eq_1] at h
    split at h
    swap; · rename_i hi; rw [usize_lt_len] at hi; omega
    rename_i hi; rw [usize_lt_len] at hi
    have hil : k.val < L.length := by omega
    obtain ⟨s, hs, h3⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hs
    have ec := hx.get hi hil
    simp only [List.get_eq_getElem] at ec
    rw [List.drop_eq_getElem_cons hil, List.map_cons] at h2
    obtain ⟨m, M2', hm, h2', rfl⟩ : ∃ m M2', RInstr m (slotI 0 L[k.val]) ∧
        List.Forall₂ RInstr M2' ((L.drop (k.val + 1)).map (slotI 0)) ∧ M2 = m :: M2' := by
      cases h2 with | cons a b => exact ⟨_, _, a, b, rfl⟩
    have htake : (L.take (k.val + 1)).map (slotI l.val) =
        (L.take k.val).map (slotI l.val) ++ [slotI l.val L[k.val]] := by
      rw [List.take_succ_eq_append_getElem hil, List.map_append, List.map_singleton]
    obtain ⟨x, hx1, h4⟩ := bind_eq_ok h3
    split at hx1
    · rename_i y heq; rw [heq] at ec
      rcases hB : L[k.val] with y' | _ | _ <;> rw [hB] at ec <;> simp only [RSlot] at ec
      simp only [Result.ok.injEq] at hx1; subst hx1
      zs h4
      obtain ⟨k1, hk1, h5⟩ := bind_eq_ok h4
      rw [hB] at hm htake
      refine ih out k1 r (M1 ++ [m]) M2' (by rw [add1_eq_ok hk1]; omega) (by rw [add1_eq_ok hk1]; omega)
        (by rw [hout]; simp) (by rw [add1_eq_ok hk1]; simp [hM1]) ?_ (by rw [add1_eq_ok hk1]; exact h2') h5
      rw [add1_eq_ok hk1, htake]
      exact List.rel_append h1 (.cons (by simpa only [slotI] using hm) .nil)
    · rename_i heq; rw [heq] at ec
      rcases hB : L[k.val] with y' | _ | _ <;> rw [hB] at ec <;> simp only [RSlot] at ec
      simp only [Result.ok.injEq] at hx1; subst hx1
      zs h4
      obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
      rcases add_nat_ok hr1 with ⟨pk, rfl, hpk⟩ | rfl
      swap; · simp at h5
      zs h5
      obtain ⟨r2, hr2, h6⟩ := bind_eq_ok h5
      cases r2 with
      | Err _ => simp at h6
      | Ok o =>
      zs h6
      obtain ⟨k1, hk1, h7⟩ := bind_eq_ok h6
      have ho := set_instr_at (A := A ++ M1) (L := M2' ++ B) (x := m) (by rw [hout]; simp)
        (by simp [hpk, hA, hM1]) hr2
      rw [hB] at htake
      refine ih o k1 r (M1 ++ [.JmpIfFalse l]) M2' (by rw [add1_eq_ok hk1]; omega)
        (by rw [add1_eq_ok hk1]; omega) (by rw [ho]; simp) (by rw [add1_eq_ok hk1]; simp [hM1]) ?_
        (by rw [add1_eq_ok hk1]; exact h2') h7
      rw [add1_eq_ok hk1, htake]
      exact List.rel_append h1 (.cons (by simp [slotI, RInstr]) .nil)
    · rename_i heq; rw [heq] at ec
      rcases hB : L[k.val] with y' | _ | _ <;> rw [hB] at ec <;> simp only [RSlot] at ec
      simp only [Result.ok.injEq] at hx1; subst hx1
      zs h4
      obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
      rcases add_nat_ok hr1 with ⟨pk, rfl, hpk⟩ | rfl
      swap; · simp at h5
      zs h5
      obtain ⟨r2, hr2, h6⟩ := bind_eq_ok h5
      cases r2 with
      | Err _ => simp at h6
      | Ok o =>
      zs h6
      obtain ⟨k1, hk1, h7⟩ := bind_eq_ok h6
      have ho := set_instr_at (A := A ++ M1) (L := M2' ++ B) (x := m) (by rw [hout]; simp)
        (by simp [hpk, hA, hM1]) hr2
      rw [hB] at htake
      refine ih o k1 r (M1 ++ [.JmpIfTrue l]) M2' (by rw [add1_eq_ok hk1]; omega)
        (by rw [add1_eq_ok hk1]; omega) (by rw [ho]; simp) (by rw [add1_eq_ok hk1]; simp [hM1]) ?_
        (by rw [add1_eq_ok hk1]; exact h2') h7
      rw [add1_eq_ok hk1, htake]
      exact List.rel_append h1 (.cons (by simp [slotI, RInstr]) .nil)

/-- `patch_holes` sets the holes of the jumping code pushed at `p` as `fill 0` to `l`. -/
theorem patch_holes_ok {p l : Usize} {xs : alloc.vec.Vec cedarc_kernel.compiler.Slot}
    {L : List Compiler.Slot} (hx : List.Forall₂ RSlot xs.val L)
    {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {A M B : List cedarc_kernel.bytecode.Instr}
    (hout : out.val = A ++ M ++ B) (hA : A.length = p.val)
    (hM : List.Forall₂ RInstr M (Compiler.fill 0 L)) {r}
    (h : cedarc_kernel.compiler.patch_holes out p l xs = ok (.Ok r)) :
    ∃ M', r.val = A ++ M' ++ B ∧ List.Forall₂ RInstr M' (Compiler.fill l.val L) := by
  unfold cedarc_kernel.compiler.patch_holes at h
  rw [fill_eq_map] at hM ⊢
  exact patch_holes_loop_ok hx hA _ out 0#usize r [] M rfl (Nat.zero_le _) (by simpa using hout) rfl
    (by simp) (by simpa using hM) h

/-- `short_end`: the end of the code of a `&&` or `||` whose right side is in `out`. -/
theorem short_end_ok {ai : alloc.vec.Vec cedarc_kernel.compiler.Slot} {ai' : List Compiler.Slot}
    (ha : List.Forall₂ RSlot ai.val ai') {out : alloc.vec.Vec cedarc_kernel.bytecode.Instr}
    {off p : Usize} {A F Lb : List cedarc_kernel.bytecode.Instr} {bi' : List Cedarx.Instr}
    (hout : out.val = A ++ F ++ Lb) (hA : A.length = p.val)
    (hF : List.Forall₂ RInstr F (Compiler.fill 0 ai')) (hb : List.Forall₂ RInstr Lb bi') (v : Bool) {r}
    (h : cedarc_kernel.compiler.short_end out off p ai v = ok (.Ok r)) :
    ∃ L, r.val = A ++ L ∧ List.Forall₂ RInstr L (Compiler.fill (off.val + out.val.length + 1) ai' ++ bi' ++
      [.jmp (off.val + out.val.length + 1 + 1)] ++ [.pushBool v]) := by
  unfold cedarc_kernel.compiler.short_end at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  rcases add_nat_ok hr1 with ⟨a1, rfl, ha1⟩ | rfl
  swap; · simp at h1
  zs h1
  obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
  rcases add_nat_ok hr2 with ⟨l, rfl, hl⟩ | rfl
  swap; · simp at h2
  zs h2
  obtain ⟨r3, hr3, h3⟩ := bind_eq_ok h2
  rcases add_nat_ok hr3 with ⟨lend, rfl, hlend⟩ | rfl
  swap; · simp at h3
  zs h3
  obtain ⟨r4, hr4, h4⟩ := bind_eq_ok h3
  cases r4 with
  | Err _ => simp at h4
  | Ok out1 =>
  zs h4
  obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
  obtain ⟨o2, ho2, h6⟩ := bind_eq_ok h5
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h6; subst h6
  obtain ⟨M, hM, hMq⟩ := patch_holes_ok ha hout hA hF hr4
  have el : l.val = off.val + out.val.length + 1 := by
    simp only [len_val, one_val] at ha1 hl; omega
  have elend : lend.val = off.val + out.val.length + 1 + 1 := by
    simp only [one_val] at hlend; omega
  rw [← elend, ← el]
  refine ⟨M ++ Lb ++ [.Jmp lend] ++ [.PushBool v], by rw [push_instr_ok ho2, push_instr_ok ho1, hM]; simp, ?_⟩
  exact List.rel_append (List.rel_append (List.rel_append hMq hb)
    (List.Forall₂.cons (by simp [RInstr]) List.Forall₂.nil))
    (List.Forall₂.cons (by simp [RInstr]) List.Forall₂.nil)

/-- The loop of `compile_list` and `compile_rec`: `L bodies st i` compiles the elements from
    index `i`, the Lean `g` one element. -/
theorem mapM_loop_rel {γ : Type} (xs : List γ)
    (g : γ → StateT (Nat × Compiler.Ctx × Compiler.SCtx) CompileM (List Cedarx.Instr))
    (L : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.bytecode.Instr) → cedarc_kernel.compiler.St →
      Usize → Aeneas.Std.Result (core.result.Result
        (alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.bytecode.Instr) × cedarc_kernel.compiler.St)
        cedarc_kernel.err.CompileErr))
    (step : ∀ bodies st i r, L bodies st i = ok (.Ok r) →
      (∃ hi : i.val < xs.length, ∀ s, RSt st s → ∃ ei st1 bodies1 i1 q,
          (g xs[i.val]).run s = .ok q ∧ List.Forall₂ RInstr ei.val q.1 ∧ RSt st1 q.2 ∧
          bodies1.val = bodies.val ++ [ei] ∧ i1.val = i.val + 1 ∧ L bodies1 st1 i1 = ok (.Ok r)) ∨
      (xs.length ≤ i.val ∧ r = (bodies, st))) :
    ∀ n bodies st (i : Usize) s B r, xs.length - i.val = n → RBodies bodies.val B → RSt st s →
      L bodies st i = ok (.Ok r) →
      ∃ bs s2, ((xs.drop i.val).mapM g).run s = .ok (bs, s2) ∧ RBodies r.1.val (B ++ bs) ∧
        RSt r.2 s2 := by
  intro n
  induction n with
  | zero =>
    intro bodies st i s B r hn hB hs h
    rcases step bodies st i r h with ⟨hi, _⟩ | ⟨hle, rfl⟩
    · omega
    · refine ⟨[], s, ?_, by simpa using hB, hs⟩
      rw [List.drop_eq_nil_of_le hle]; rfl
  | succ n ih =>
    intro bodies st i s B r hn hB hs h
    rcases step bodies st i r h with ⟨hi, hst⟩ | ⟨hle, rfl⟩
    · obtain ⟨ei, st1, bodies1, i1, ⟨q1, s1⟩, hq, hei, hs1, hb1, hi1, h1⟩ := hst s hs
      obtain ⟨bs, s2, hr, hB2, hs2⟩ :=
        ih bodies1 st1 i1 s1 (B ++ [q1]) r (by omega)
          (by rw [hb1]; exact List.rel_append hB (List.Forall₂.cons hei List.Forall₂.nil)) hs1 h1
      refine ⟨q1 :: bs, s2, ?_, by simpa using hB2, hs2⟩
      rw [List.drop_eq_getElem_cons hi]
      rw [hi1] at hr
      exact mapM_cons_run g _ _ s s1 s2 q1 bs hq hr
    · omega

theorem compile_list_rel {es : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {es' : List Merged.MTypedExpr}
    (hes : List.Forall₂ RMExpr es.val es') (hone : ∀ x ∈ es', POne x) {st s r}
    (hs : RSt st s) (h : cedarc_kernel.compiler.compile_list es st = ok (.Ok r)) :
    ∃ bs s2, (es'.mapM Compiler.compileOne).run s = .ok (bs, s2) ∧ RBodies r.1.val bs ∧ RSt r.2 s2 := by
  have hlen := hes.length_eq
  rw [cedarc_kernel.compiler.compile_list.eq_1] at h
  have := mapM_loop_rel es' Compiler.compileOne (cedarc_kernel.compiler.compile_list_loop es) (by
    intro bodies st i r h
    rw [cedarc_kernel.compiler.compile_list_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
      cases r1 with
      | Err _ => simp at h2
      | Ok p =>
        obtain ⟨ei, st1⟩ := p
        simp only at h2
        obtain ⟨bodies1, hb1, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hil : i.val < es'.length := by omega
        refine Or.inl ⟨hil, fun s hs => ?_⟩
        have ec := hes.get hi hil
        simp only [List.get_eq_getElem] at ec
        obtain ⟨q, hq, hei, hst⟩ := hone _ (List.getElem_mem hil) _ st s _ ec hs hr1
        exact ⟨ei, st1, bodies1, i1, q, hq, hei, hst, push_eq_ok hb1, add1_eq_ok hi1, h4⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ st 0#usize s [] r rfl List.Forall₂.nil hs h
  simpa using this

theorem compile_rec_rel {axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr)}
    {axs' : List (Attr × Merged.MTypedExpr)} (hes : List.Forall₂ RAttrMExpr axs.val axs')
    (hone : ∀ x ∈ axs', POne x.2) {st s r}
    (hs : RSt st s) (h : cedarc_kernel.compiler.compile_rec axs st = ok (.Ok r)) :
    ∃ bs s2, (axs'.mapM (fun x => Compiler.compileOne x.2)).run s = .ok (bs, s2) ∧
      RBodies r.1.val bs ∧ RSt r.2 s2 := by
  have hlen := hes.length_eq
  rw [cedarc_kernel.compiler.compile_rec.eq_1] at h
  have := mapM_loop_rel axs' (fun x => Compiler.compileOne x.2)
    (cedarc_kernel.compiler.compile_rec_loop axs) (by
    intro bodies st i r h
    rw [cedarc_kernel.compiler.compile_rec_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, hxe⟩ := index_eq_ok hx
      obtain ⟨a, m⟩ := x
      obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
      cases r1 with
      | Err _ => simp at h2
      | Ok p =>
        obtain ⟨ei, st1⟩ := p
        simp only at h2
        obtain ⟨bodies1, hb1, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hil : i.val < axs'.length := by omega
        refine Or.inl ⟨hil, fun s hs => ?_⟩
        have ec := hes.get hi hil
        simp only [List.get_eq_getElem] at ec
        rw [← hxe] at ec
        obtain ⟨q, hq, hei, hst⟩ := hone _ (List.getElem_mem hil) _ st s _ ec.2 hs hr1
        exact ⟨ei, st1, bodies1, i1, q, hq, hei, hst, push_eq_ok hb1, add1_eq_ok hi1, h4⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ st 0#usize s [] r rfl List.Forall₂.nil hs h
  simpa using this

/-- The loop of `compile_list_acc` and `compile_rec_acc`: `L c ctx out i` appends the code of
    the elements from index `i` to `out`, the Lean `g` compiles one element. -/
theorem mapM_acc_rel {γ : Type} (xs : List γ)
    (g : γ → StateT (Nat × Compiler.Ctx × Compiler.SCtx) CompileM (List Cedarx.Instr)) (off : Usize)
    (L : cedarc_kernel.compiler.Ctx → alloc.vec.Vec cedarc_kernel.compiler.Shared →
      alloc.vec.Vec cedarc_kernel.bytecode.Instr → Usize → Aeneas.Std.Result (core.result.Result
        (cedarc_kernel.compiler.Ctx × alloc.vec.Vec cedarc_kernel.bytecode.Instr)
        cedarc_kernel.err.CompileErr))
    (step : ∀ c ctx out i r, L c ctx out i = ok (.Ok r) →
      (∃ hi : i.val < xs.length, ∀ c' ctx', RCtx c c' → RSCtx ctx ctx' →
        ∃ c1 ctx1 out1 i1 ei c1' ctx1',
          (g xs[i.val]).run (off.val + out.val.length, c', ctx') =
            .ok (ei, (off.val + out1.val.length, c1', ctx1')) ∧
          RCtx c1 c1' ∧ RSCtx ctx1 ctx1' ∧ (∃ M, out1.val = out.val ++ M ∧ List.Forall₂ RInstr M ei) ∧
          i1.val = i.val + 1 ∧ L c1 ctx1 out1 i1 = ok (.Ok r)) ∨
      (xs.length ≤ i.val ∧ r = (c, out))) :
    ∀ n c ctx out (i : Usize) c' ctx' r, xs.length - i.val = n → RCtx c c' → RSCtx ctx ctx' →
      L c ctx out i = ok (.Ok r) →
      ∃ bs s2, ((xs.drop i.val).mapM g).run (off.val + out.val.length, c', ctx') = .ok (bs, s2) ∧
        RCtx r.1 s2.2.1 ∧ ∃ X, r.2.val = out.val ++ X ∧ List.Forall₂ RInstr X bs.flatten := by
  intro n
  induction n with
  | zero =>
    intro c ctx out i c' ctx' r hn hc hctx h
    rcases step c ctx out i r h with ⟨hi, _⟩ | ⟨hle, rfl⟩
    · omega
    · refine ⟨[], (off.val + out.val.length, c', ctx'), ?_, hc, [], by simp, .nil⟩
      rw [List.drop_eq_nil_of_le hle]; rfl
  | succ n ih =>
    intro c ctx out i c' ctx' r hn hc hctx h
    rcases step c ctx out i r h with ⟨hi, hst⟩ | ⟨hle, rfl⟩
    · obtain ⟨c1, ctx1, out1, i1, ei, c1', ctx1', hq, hc1, hctx1, ⟨M, hM, hMq⟩, hi1, h1⟩ :=
        hst c' ctx' hc hctx
      obtain ⟨bs, s2, hr, hc2, X, hX, hXq⟩ := ih c1 ctx1 out1 i1 c1' ctx1' r (by omega) hc1 hctx1 h1
      refine ⟨ei :: bs, s2, ?_, hc2, M ++ X, by rw [hX, hM, List.append_assoc], ?_⟩
      · rw [List.drop_eq_getElem_cons hi]
        rw [hi1] at hr
        exact mapM_cons_run g _ _ _ _ s2 ei bs hq hr
      · rw [List.flatten_cons]; exact List.rel_append hMq hXq
    · omega

theorem compile_list_acc_rel {es : alloc.vec.Vec cedarc_kernel.types.MTypedExpr} {es' : List Merged.MTypedExpr}
    (hes : List.Forall₂ RMExpr es.val es') (hat : ∀ x ∈ es', PAtA x) {off : Usize}
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    {out r} (h : cedarc_kernel.compiler.compile_list_acc es off c ctx out = ok (.Ok r)) :
    ∃ bs s2, (es'.mapM Compiler.compileOne).run (off.val + out.val.length, c', ctx') = .ok (bs, s2) ∧
      RCtx r.1 s2.2.1 ∧ ∃ X, r.2.val = out.val ++ X ∧ List.Forall₂ RInstr X bs.flatten := by
  have hlen := hes.length_eq
  rw [cedarc_kernel.compiler.compile_list_acc.eq_1] at h
  have := mapM_acc_rel es' Compiler.compileOne off (cedarc_kernel.compiler.compile_list_acc_loop es off) (by
    intro c ctx out i r h
    rw [cedarc_kernel.compiler.compile_list_acc_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
      cases r1 with
      | Err _ => simp at h2
      | Ok p =>
        obtain ⟨c1, out1⟩ := p
        zs h2
        obtain ⟨r2, hr2, h3⟩ := bind_eq_ok h2
        cases r2 with
        | Err _ => simp at h3
        | Ok ctx1 =>
        zs h3
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hil : i.val < es'.length := by omega
        refine Or.inl ⟨hil, fun c' ctx' hc hctx => ?_⟩
        have ec := hes.get hi hil
        simp only [List.get_eq_getElem] at ec
        obtain ⟨⟨c1', ei'⟩, hq, hc1, M, hM, hMq⟩ :=
          hat _ (List.getElem_mem hil) _ c c' off ctx ctx' out _ ec hc hctx hr1
        dsimp only at hM hMq
        have hrun := compileOne_run _ _ _ _ hq
        have e : off.val + out.val.length + ei'.length = off.val + out1.val.length := by
          rw [hM, List.length_append, hMq.length_eq]; omega
        rw [e] at hrun
        exact ⟨c1, ctx1, out1, i1, ei', c1', _, hrun, hc1, shift_rel hctx hr2, ⟨M, hM, hMq⟩,
          add1_eq_ok hi1, h4⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ c ctx out 0#usize c' ctx' r rfl hc hctx h
  simpa using this

theorem compile_rec_acc_rel {axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr)}
    {axs' : List (Attr × Merged.MTypedExpr)} (hes : List.Forall₂ RAttrMExpr axs.val axs')
    (hat : ∀ x ∈ axs', PAtA x.2) {off : Usize}
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    {out r} (h : cedarc_kernel.compiler.compile_rec_acc axs off c ctx out = ok (.Ok r)) :
    ∃ bs s2, (axs'.mapM (fun x => Compiler.compileOne x.2)).run (off.val + out.val.length, c', ctx') =
      .ok (bs, s2) ∧ RCtx r.1 s2.2.1 ∧ ∃ X, r.2.val = out.val ++ X ∧ List.Forall₂ RInstr X bs.flatten := by
  have hlen := hes.length_eq
  rw [cedarc_kernel.compiler.compile_rec_acc.eq_1] at h
  have := mapM_acc_rel axs' (fun x => Compiler.compileOne x.2) off
    (cedarc_kernel.compiler.compile_rec_acc_loop axs off) (by
    intro c ctx out i r h
    rw [cedarc_kernel.compiler.compile_rec_acc_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, hxe⟩ := index_eq_ok hx
      obtain ⟨a, m⟩ := x
      obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
      cases r1 with
      | Err _ => simp at h2
      | Ok p =>
        obtain ⟨c1, out1⟩ := p
        zs h2
        obtain ⟨r2, hr2, h3⟩ := bind_eq_ok h2
        cases r2 with
        | Err _ => simp at h3
        | Ok ctx1 =>
        zs h3
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hil : i.val < axs'.length := by omega
        refine Or.inl ⟨hil, fun c' ctx' hc hctx => ?_⟩
        have ec := hes.get hi hil
        simp only [List.get_eq_getElem] at ec
        rw [← hxe] at ec
        obtain ⟨⟨c1', ei'⟩, hq, hc1, M, hM, hMq⟩ :=
          hat _ (List.getElem_mem hil) _ c c' off ctx ctx' out _ ec.2 hc hctx hr1
        dsimp only at hM hMq
        have hrun := compileOne_run _ _ _ _ hq
        have e : off.val + out.val.length + ei'.length = off.val + out1.val.length := by
          rw [hM, List.length_append, hMq.length_eq]; omega
        rw [e] at hrun
        exact ⟨c1, ctx1, out1, i1, ei', c1', _, hrun, hc1, shift_rel hctx hr2, ⟨M, hM, hMq⟩,
          add1_eq_ok hi1, h4⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ c ctx out 0#usize c' ctx' r rfl hc hctx h
  simpa using this

theorem node_acc_rel (m' : Merged.MTypedExpr) (IH : ∀ x, sizeOf x < sizeOf m' → PAll x) : PNodeA m' := by
  intro m c c' off ctx ctx' out r hm hc hctx h
  rw [cedarc_kernel.compiler.compile_node_acc.eq_def] at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm
  case Lit.lit p a p' a' =>
    obtain ⟨hp, _⟩ := hm
    cases p <;> cases p' <;> simp only [RPrim] at hp <;> zs h
    · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
      rw [Compiler.compileNode]
      exact ⟨_, rfl, hc, [_], push_instr_ok hv, .cons (by simp [RInstr, hp]) .nil⟩
    · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
      rw [Compiler.compileNode]
      exact ⟨_, rfl, hc, [_], push_instr_ok hv, .cons (by simp only [RInstr, RI64]; exact hp) .nil⟩
    · rename_i sR sL
      simp only [deref_bind] at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      rw [clone_bytes_ok _ _ hv] at h1
      obtain ⟨⟨c1, k⟩, hk, h2⟩ := bind_eq_ok h1
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      obtain ⟨e1, e2⟩ := intern_lit_rel hc (l' := .str sL) (by exact hp) hk
      rw [Compiler.compileNode]
      rcases eI : Compiler.internLit c' (.str sL) with ⟨c1', k'⟩
      rw [eI] at e1 e2
      exact ⟨_, rfl, e1, [_], push_instr_ok hv1, .cons (by simp only [RInstr]; exact e2) .nil⟩
    · rename_i uR uL
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      rw [clone_uid_ok _ _ hv] at h1
      obtain ⟨⟨c1, k⟩, hk, h2⟩ := bind_eq_ok h1
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      obtain ⟨e1, e2⟩ := intern_lit_rel hc (l' := .uid uL) (by exact hp) hk
      rw [Compiler.compileNode]
      rcases eI : Compiler.internLit c' (.uid uL) with ⟨c1', k'⟩
      rw [eI] at e1 e2
      exact ⟨_, rfl, e1, [_], push_instr_ok hv1, .cons (by simp only [RInstr]; exact e2) .nil⟩
  case Var.var v a v' a' =>
    obtain ⟨hv, _⟩ := hm
    zs h
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    rw [clone_var_ok _ _ hv1] at h1
    obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
    rw [Compiler.compileNode]
    exact ⟨_, rfl, hc, [_], push_instr_ok hv2, .cons (by simp only [RInstr]; exact hv) .nil⟩
  case Ite.ite x y z a x' y' z' a' =>
    obtain ⟨hx, hy, hz, _⟩ := hm
    zs h
    rw [Compiler.compileNode]
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    rw [is_true_rel hx hb] at h1
    split at h1
    · rename_i ht; simp only [ht, ↓reduceIte]; exact (IH y' (by szt)).1 _ _ _ _ _ _ _ _ hy hc hctx h1
    · rename_i ht; simp only [ht]
      obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
      rw [is_false_rel hx hb1] at h2
      split at h2
      · rename_i hf; simp only [hf, ↓reduceIte]; exact (IH z' (by szt)).1 _ _ _ _ _ _ _ _ hz hc hctx h2
      · rename_i hf; simp only [hf]
        obtain ⟨r0, hr0, h3⟩ := bind_eq_ok h2
        rcases add_nat_ok hr0 with ⟨base, rfl, hbase⟩ | rfl
        swap; · simp at h3
        zs h3
        rw [len_val] at hbase
        obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
        cases r1 with
        | Err _ => simp at h4
        | Ok p =>
        obtain ⟨c1, ci⟩ := p
        obtain ⟨⟨c1', ci'⟩, hq1, hc1, hci⟩ := (IH x' (by szt)).2.1 _ _ _ _ _ _ false _ hx hc hctx hr1
        dsimp only at hci
        rw [hbase] at hq1
        zs h4
        obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
        obtain ⟨r2, hr2, h7⟩ := bind_eq_ok h6
        cases r2 with
        | Err _ => simp at h7
        | Ok p =>
        obtain ⟨c2, out2⟩ := p
        obtain ⟨⟨c2', ti'⟩, hq2, hc2, Lt, hLt, hti⟩ := (IH y' (by szt)).1 _ _ _ _ _ _ _ _ hy hc1 hctx hr2
        dsimp only at hLt hti
        zs h7
        obtain ⟨out3, ho3, h8⟩ := bind_eq_ok h7
        obtain ⟨r3, hr3, h9⟩ := bind_eq_ok h8
        rcases add_nat_ok hr3 with ⟨aft, rfl, haft⟩ | rfl
        swap; · simp at h9
        zs h9
        obtain ⟨r4, hr4, h10⟩ := bind_eq_ok h9
        cases r4 with
        | Err _ => simp at h10
        | Ok out4 =>
        zs h10
        obtain ⟨r5, hr5, h11⟩ := bind_eq_ok h10
        cases r5 with
        | Err _ => simp at h11
        | Ok p =>
        obtain ⟨c3, out5⟩ := p
        obtain ⟨⟨c3', ei'⟩, hq3, hc3, Le, hLe, hei⟩ := (IH z' (by szt)).1 _ _ _ _ _ _ _ _ hz hc2 hctx hr5
        dsimp only at hLe hei
        zs h11
        obtain ⟨r6, hr6, h12⟩ := bind_eq_ok h11
        rcases add_nat_ok hr6 with ⟨lend, rfl, hlend⟩ | rfl
        swap; · simp at h12
        zs h12
        obtain ⟨r7, hr7, h13⟩ := bind_eq_ok h12
        cases r7 with
        | Err _ => simp at h13
        | Ok out6 =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h13; subst h13
        have hF := fill_rel hci hv
        rw [show (0#usize : Usize).val = 0 from rfl] at hF
        have nv : v.val.length = ci'.length := by rw [hF.length_eq, fill_eq_map, List.length_map]
        have ho1v : out1.val = out.val ++ v.val := push_instrs_ok ho1
        have ho3v : out3.val = out.val ++ v.val ++ (Lt ++ [.Halt]) := by
          rw [push_instr_ok ho3, hLt, ho1v]; simp
        obtain ⟨F1, ho4, hF1⟩ := patch_holes_ok hci ho3v (len_val out).symm hF hr4
        have n1 : F1.length = ci'.length := by rw [hF1.length_eq, fill_eq_map, List.length_map]
        have ho5 : out5.val = (out.val ++ F1 ++ Lt) ++ [.Halt] ++ Le := by rw [hLe, ho4]; simp
        have ho6 := set_instr_at ho5 (by rw [len_val, hLt, ho1v]; simp [nv, n1]) hr7
        have nt := hti.length_eq
        have ne := hei.length_eq
        rw [len_val, push_instr_ok ho3, hLt, ho1v] at haft
        rw [len_val, hLe, ho4] at hlend
        simp only [List.length_append, List.length_singleton] at haft hlend
        have e1 : off.val + out.val.length + ci'.length = off.val + out1.val.length := by
          rw [ho1v, List.length_append, nv]; omega
        have e2 : off.val + out1.val.length + ti'.length + 1 = aft.val := by
          rw [ho1v, List.length_append]; omega
        have e3 : off.val + out4.val.length = aft.val := by
          rw [ho4]; simp only [List.length_append, List.length_singleton]; omega
        have e4 : aft.val + ei'.length = lend.val := by omega
        rw [e3] at hq3
        simp only [hq1, eok_bind]
        rw [e1, hq2]
        simp only [eok_bind]
        rw [e2, hq3]
        simp only [eok_bind]
        rw [e4]
        refine ⟨_, rfl, hc3, F1 ++ Lt ++ [.Jmp lend] ++ Le, by rw [ho6]; simp, ?_⟩
        exact List.rel_append (List.rel_append (List.rel_append hF1 hti)
          (List.Forall₂.cons (by simp [RInstr]) List.Forall₂.nil)) hei
  case And.and x y a x' y' a' =>
    obtain ⟨hx, hy, _⟩ := hm
    zs h
    rw [Compiler.compileNode]
    obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
    rw [is_true_rel hx hb1] at h1
    split at h1
    · rename_i ht; simp only [ht, ↓reduceIte]; exact (IH y' (by szt)).1 _ _ _ _ _ _ _ _ hy hc hctx h1
    · rename_i ht; simp only [ht]
      obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
      rw [is_true_rel hy hb2] at h2
      split at h2
      · rename_i ht2; simp only [ht2, ↓reduceIte]; exact (IH x' (by szt)).1 _ _ _ _ _ _ _ _ hx hc hctx h2
      · rename_i ht2; simp only [ht2]
        obtain ⟨r0, hr0, h3⟩ := bind_eq_ok h2
        rcases add_nat_ok hr0 with ⟨base, rfl, hbase⟩ | rfl
        swap; · simp at h3
        zs h3
        rw [len_val] at hbase
        obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
        cases r1 with
        | Err _ => simp at h4
        | Ok p =>
        obtain ⟨c1, ai⟩ := p
        obtain ⟨⟨c1', ai'⟩, hq1, hc1, hai⟩ := (IH x' (by szt)).2.1 _ _ _ _ _ _ false _ hx hc hctx hr1
        dsimp only at hai
        rw [hbase] at hq1
        zs h4
        obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
        obtain ⟨r2, hr2, h7⟩ := bind_eq_ok h6
        cases r2 with
        | Err _ => simp at h7
        | Ok p =>
        obtain ⟨c2, out2⟩ := p
        obtain ⟨⟨c2', bi'⟩, hq2, hc2, Lb, hLb, hbi⟩ := (IH y' (by szt)).1 _ _ _ _ _ _ _ _ hy hc1 hctx hr2
        dsimp only at hLb hbi
        zs h7
        obtain ⟨r3, hr3, h8⟩ := bind_eq_ok h7
        cases r3 with
        | Err _ => simp at h8
        | Ok out3 =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h8; subst h8
        have hF := fill_rel hai hv
        rw [show (0#usize : Usize).val = 0 from rfl] at hF
        have nv : v.val.length = ai'.length := by rw [hF.length_eq, fill_eq_map, List.length_map]
        have ho1v : out1.val = out.val ++ v.val := push_instrs_ok ho1
        obtain ⟨L, hL, hLq⟩ := short_end_ok hai (A := out.val) (F := v.val) (Lb := Lb)
          (by rw [hLb, ho1v]) (len_val out).symm hF hbi false hr3
        have e1 : off.val + out.val.length + ai'.length = off.val + out1.val.length := by
          rw [ho1v, List.length_append, nv]; omega
        have e2 : off.val + out1.val.length + bi'.length = off.val + out2.val.length := by
          rw [hLb, List.length_append, hbi.length_eq]; omega
        simp only [hq1, eok_bind]
        rw [e1, hq2]
        simp only [eok_bind]
        rw [e2]
        exact ⟨_, rfl, hc2, L, hL, hLq⟩
  case Or.or x y a x' y' a' =>
    obtain ⟨hx, hy, _⟩ := hm
    zs h
    rw [Compiler.compileNode]
    obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
    rw [is_false_rel hx hb1] at h1
    split at h1
    · rename_i ht; simp only [ht, ↓reduceIte]; exact (IH y' (by szt)).1 _ _ _ _ _ _ _ _ hy hc hctx h1
    · rename_i ht; simp only [ht]
      obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
      rw [is_false_rel hy hb2] at h2
      split at h2
      · rename_i ht2; simp only [ht2, ↓reduceIte]; exact (IH x' (by szt)).1 _ _ _ _ _ _ _ _ hx hc hctx h2
      · rename_i ht2; simp only [ht2]
        obtain ⟨r0, hr0, h3⟩ := bind_eq_ok h2
        rcases add_nat_ok hr0 with ⟨base, rfl, hbase⟩ | rfl
        swap; · simp at h3
        zs h3
        rw [len_val] at hbase
        obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
        cases r1 with
        | Err _ => simp at h4
        | Ok p =>
        obtain ⟨c1, ai⟩ := p
        obtain ⟨⟨c1', ai'⟩, hq1, hc1, hai⟩ := (IH x' (by szt)).2.1 _ _ _ _ _ _ true _ hx hc hctx hr1
        dsimp only at hai
        rw [hbase] at hq1
        zs h4
        obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
        obtain ⟨out1, ho1, h6⟩ := bind_eq_ok h5
        obtain ⟨r2, hr2, h7⟩ := bind_eq_ok h6
        cases r2 with
        | Err _ => simp at h7
        | Ok p =>
        obtain ⟨c2, out2⟩ := p
        obtain ⟨⟨c2', bi'⟩, hq2, hc2, Lb, hLb, hbi⟩ := (IH y' (by szt)).1 _ _ _ _ _ _ _ _ hy hc1 hctx hr2
        dsimp only at hLb hbi
        zs h7
        obtain ⟨r3, hr3, h8⟩ := bind_eq_ok h7
        cases r3 with
        | Err _ => simp at h8
        | Ok out3 =>
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h8; subst h8
        have hF := fill_rel hai hv
        rw [show (0#usize : Usize).val = 0 from rfl] at hF
        have nv : v.val.length = ai'.length := by rw [hF.length_eq, fill_eq_map, List.length_map]
        have ho1v : out1.val = out.val ++ v.val := push_instrs_ok ho1
        obtain ⟨L, hL, hLq⟩ := short_end_ok hai (A := out.val) (F := v.val) (Lb := Lb)
          (by rw [hLb, ho1v]) (len_val out).symm hF hbi true hr3
        have e1 : off.val + out.val.length + ai'.length = off.val + out1.val.length := by
          rw [ho1v, List.length_append, nv]; omega
        have e2 : off.val + out1.val.length + bi'.length = off.val + out2.val.length := by
          rw [hLb, List.length_append, hbi.length_eq]; omega
        simp only [hq1, eok_bind]
        rw [e1, hq2]
        simp only [eok_bind]
        rw [e2]
        exact ⟨_, rfl, hc2, L, hL, hLq⟩
  case UnaryApp.unaryApp op x a op' x' a' =>
    obtain ⟨ho, hx, _⟩ := hm
    zs h
    rw [Compiler.compileNode]
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨⟨c1', ei'⟩, hq1, hc1, L1, hL1, hLq1⟩ := (IH x' (by szt)).1 _ _ _ _ _ _ _ _ hx hc hctx hr1
    dsimp only at hL1 hLq1
    zs h1
    obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
    simp only [hq1, eok_bind]
    refine ⟨_, rfl, hc1, L1 ++ [_], by rw [push_instr_ok hv, hL1, List.append_assoc], ?_⟩
    exact List.rel_append hLq1 (List.Forall₂.cons (unary_instr_rel ho hi) List.Forall₂.nil)
  case BinaryApp.binaryApp op x y a op' x' y' a' =>
    obtain ⟨ho, hx, hy, _⟩ := hm
    subst ho
    zs h
    rw [Compiler.compileNode]
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨⟨c1', ai'⟩, hq1, hc1, L1, hL1, hLq1⟩ := (IH x' (by szt)).1 _ _ _ _ _ _ _ _ hx hc hctx hr1
    dsimp only at hL1 hLq1
    zs h1
    obtain ⟨r3, hr3, h3⟩ := bind_eq_ok h1
    cases r3 with
    | Err _ => simp at h3
    | Ok ctx1 =>
    have hctx1 := shift_rel hctx hr3
    zs h3
    obtain ⟨r4, hr4, h4⟩ := bind_eq_ok h3
    cases r4 with
    | Err _ => simp at h4
    | Ok p =>
    obtain ⟨c2, out2⟩ := p
    obtain ⟨⟨c2', bi'⟩, hq2, hc2, L2, hL2, hLq2⟩ := (IH y' (by szt)).1 _ _ _ _ _ _ _ _ hy hc1 hctx1 hr4
    dsimp only at hL2 hLq2
    zs h4
    obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
    obtain ⟨v1, hv1, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h6; subst h6
    have e1 : off.val + out.val.length + ai'.length = off.val + out1.val.length := by
      rw [hL1, List.length_append, hLq1.length_eq]; omega
    simp only [hq1, eok_bind]
    rw [e1, hq2]
    simp only [eok_bind]
    refine ⟨_, rfl, hc2, L1 ++ L2 ++ [i1], by rw [push_instr_ok hv1, hL2, hL1]; simp, ?_⟩
    exact List.rel_append (List.rel_append hLq1 hLq2)
      (List.Forall₂.cons (binary_instr_rel op hi1) List.Forall₂.nil)
  case GetAttr.getAttr x s a x' s' a' =>
    obtain ⟨hx, hs, _⟩ := hm
    zs h
    rw [Compiler.compileNode]
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨⟨c1', ei'⟩, hq1, hc1, L1, hL1, hLq1⟩ := (IH x' (by szt)).1 _ _ _ _ _ _ _ _ hx hc hctx hr1
    dsimp only at hL1 hLq1
    zs h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    rw [clone_bytes_ok _ _ hv] at h2
    obtain ⟨ah, hah, h3⟩ := bind_eq_ok h2
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
    simp only [hq1, eok_bind]
    refine ⟨_, rfl, hc1, L1 ++ [_], by rw [push_instr_ok hv1, hL1, List.append_assoc], ?_⟩
    exact List.rel_append hLq1
      (List.Forall₂.cons ⟨hs, attr_hint_rel hx hs hah⟩ List.Forall₂.nil)
  case HasAttr.hasAttr x s a x' s' a' =>
    obtain ⟨hx, hs, _⟩ := hm
    zs h
    rw [Compiler.compileNode]
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨⟨c1', ei'⟩, hq1, hc1, L1, hL1, hLq1⟩ := (IH x' (by szt)).1 _ _ _ _ _ _ _ _ hx hc hctx hr1
    dsimp only at hL1 hLq1
    zs h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    rw [clone_bytes_ok _ _ hv] at h2
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
    simp only [hq1, eok_bind]
    refine ⟨_, rfl, hc1, L1 ++ [_], by rw [push_instr_ok hv1, hL1, List.append_assoc], ?_⟩
    exact List.rel_append hLq1 (List.Forall₂.cons hs List.Forall₂.nil)
  case ExtHasAttr.extHasAttr x s l a x' s' l' a' =>
    obtain ⟨hx, hs, hl, _⟩ := hm
    zs h
    rw [Compiler.compileNode]
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨⟨c1', ei'⟩, hq1, hc1, L1, hL1, hLq1⟩ := (IH x' (by szt)).1 _ _ _ _ _ _ _ _ hx hc hctx hr1
    dsimp only at hL1 hLq1
    zs h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    rw [clone_bytes_ok _ _ hv] at h2
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    rw [clone_path_ok _ _ hv1] at h3
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
    simp only [hq1, eok_bind]
    refine ⟨_, rfl, hc1, L1 ++ [_], by rw [push_instr_ok hv2, hL1, List.append_assoc], ?_⟩
    exact List.rel_append hLq1 (List.Forall₂.cons ⟨hs, hl⟩ List.Forall₂.nil)
  case Set.set xs a xs' a' =>
    obtain ⟨hx, _⟩ := hm
    have hx' := (RMExprs_iff _ _).mp hx
    zs h
    rw [Compiler.compileNode, List.mapM₁_eq_mapM Compiler.compileOne]
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    cases r1 with
    | Err _ => simp at h2
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨bs, ⟨b2, c2, x2⟩, hq, hc2, X, hX, hXq⟩ := compile_list_acc_rel hx'
      (fun x hxm => (IH x (by
        have := List.sizeOf_lt_of_mem hxm; simp only [Merged.MTypedExpr.set.sizeOf_spec]; omega)).1)
      hc (clone_sctx_rel hctx hv) hr1
    zs h2
    obtain ⟨v2, hv2, h4⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
    simp only [hq, eok_bind]
    refine ⟨_, rfl, hc2, X ++ [_], by rw [push_instr_ok hv2, hX, List.append_assoc], ?_⟩
    exact List.rel_append hXq
      (List.Forall₂.cons (by simp only [RInstr, len_val, hx'.length_eq]) List.Forall₂.nil)
  case Record.record axs a axs' a' =>
    obtain ⟨hx, _⟩ := hm
    have hx' := (RAttrMExprs_iff _ _).mp hx
    zs h
    have eM := List.mapM₁_eq_mapM (m := StateT (Nat × Compiler.Ctx × Compiler.SCtx) CompileM)
      (fun y : Attr × Merged.MTypedExpr => Compiler.compileOne y.2) axs'
    rw [Compiler.compileNode, eM]
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    cases r1 with
    | Err _ => simp at h2
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨bs, ⟨b2, c2, x2⟩, hq, hc2, X, hX, hXq⟩ := compile_rec_acc_rel hx'
      (fun x hxm => (IH x.2 (by
        have := List.sizeOf_lt_of_mem hxm
        obtain ⟨k, w⟩ := x
        simp only [Prod.mk.sizeOf_spec] at this
        simp only [Merged.MTypedExpr.record.sizeOf_spec]; omega)).1)
      hc (clone_sctx_rel hctx hv) hr1
    zs h2
    obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
    obtain ⟨v3, hv3, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
    simp only [hq, eok_bind]
    refine ⟨_, rfl, hc2, X ++ [_], by rw [push_instr_ok hv3, hX, List.append_assoc], ?_⟩
    refine List.rel_append hXq (List.Forall₂.cons ?_ List.Forall₂.nil)
    simp only [RInstr]
    rw [rec_keys_ok hv2, List.forall₂_map_left_iff, List.forall₂_map_right_iff]
    exact hx'.imp (fun _ _ h => h.1)
  case Call.call f xs a f' xs' a' =>
    obtain ⟨hf, hx, _⟩ := hm
    have hx' := (RMExprs_iff _ _).mp hx
    subst hf
    zs h
    rw [Compiler.compileNode.eq_def]
    simp only
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have eo := ext_op_of_rel f _ ho
    rw [len_val, hx'.length_eq] at eo
    cases o with
    | none =>
      rcases eL : Compiler.extOpOf (absExtFun f) xs'.length with _ | ops'
      swap; · rw [eL] at eo; simp [ROpt] at eo
      simp only
      obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
      cases o1 with
      | none => simp at h2
      | some s =>
        obtain ⟨s', a'', rfl, hs⟩ := ctor_arg_rel hx' ho1
        zs h2
        obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
        cases r1 with
        | Err _ => simp at h3
        | Ok p =>
        obtain ⟨c1, ci⟩ := p
        obtain ⟨q, hq, hr⟩ := fold_ctor_rel hc f hs hr1
        zs h3
        obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
        refine ⟨q, ?_, hr.1, ci.val, push_instrs_ok hv, hr.2⟩
        rw [← hq]
        cases f <;> rfl
    | some ops =>
      rcases eL : Compiler.extOpOf (absExtFun f) xs'.length with _ | ops'
      · rw [eL] at eo; simp [ROpt] at eo
      rw [eL] at eo; simp only [ROpt] at eo
      simp only
      rw [List.mapM₁_eq_mapM Compiler.compileOne]
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
      cases r1 with
      | Err _ => simp at h3
      | Ok p =>
      obtain ⟨c1, out1⟩ := p
      obtain ⟨bs, ⟨b2, c2, x2⟩, hq, hc2, X, hX, hXq⟩ := compile_list_acc_rel hx'
        (fun x hxm => (IH x (by
          have := List.sizeOf_lt_of_mem hxm; simp only [Merged.MTypedExpr.call.sizeOf_spec]; omega)).1)
        hc (clone_sctx_rel hctx hv) hr1
      zs h3
      obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
      simp only [hq, eok_bind]
      refine ⟨_, rfl, hc2, X ++ ops.val, by rw [push_instrs_ok hv2, hX, List.append_assoc], ?_⟩
      exact List.rel_append hXq eo

theorem bind_acc_rel (m' : Merged.MTypedExpr) (IH : ∀ x, sizeOf x < sizeOf m' → PAll x) (hnode : PNodeA m') :
    PBindA m' := by
  intro L
  induction L with
  | nil =>
    intro m c c' off ctx ctx' cs j out r hm hc hctx hL h
    have hd : cs.val.drop j.val = [] := List.forall₂_nil_right_iff.mp hL
    rw [cedarc_kernel.compiler.bind_then_acc.eq_1] at h
    split at h
    · rename_i hj; rw [usize_lt_len] at hj; rw [List.drop_eq_nil_iff] at hd; omega
    · rw [Compiler.bindThen]; exact hnode _ _ _ _ _ _ _ _ hm hc hctx h
  | cons s ss ih =>
    intro m c c' off ctx ctx' cs j out r hm hc hctx hL h
    rw [cedarc_kernel.compiler.bind_then_acc.eq_1] at h
    have hj : j.val < cs.val.length := by
      by_contra hn; rw [List.drop_eq_nil_of_le (by omega)] at hL; cases hL
    rw [List.drop_eq_getElem_cons hj] at hL
    obtain ⟨hk, hL'⟩ := List.forall₂_cons.mp hL
    split at h
    swap; · rename_i hn; exact absurd ((usize_lt_len _ _).mpr hj) hn
    obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hi1
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    have eo := left_at_rel _ rfl hm ho
    rw [hk] at eo
    cases o with
    | none => simp [ROpt] at eo
    | some sR =>
    simp only [ROpt] at eo
    zs h2
    obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
    cases r1 with
    | Err _ => simp at h3
    | Ok p =>
    obtain ⟨c1, out1⟩ := p
    obtain ⟨⟨c1', si'⟩, hq1, hc1, L1, hL1, hLq1⟩ :=
      (IH s.1 (Compiler.leftPath_lt s.2)).1 _ _ _ _ _ _ _ _ eo hc hctx hr1
    dsimp only at hL1 hLq1
    zs h3
    obtain ⟨e, he, h5⟩ := bind_eq_ok h3
    obtain ⟨r3, hr3, h6⟩ := bind_eq_ok h5
    cases r3 with
    | Err _ => simp at h6
    | Ok ctx1 =>
    have hctx1 := bind_ctx_rel hctx (untyped_rel eo he) hr3
    zs h6
    obtain ⟨i3, hi3, h7⟩ := bind_eq_ok h6
    obtain ⟨r4, hr4, h8⟩ := bind_eq_ok h7
    cases r4 with
    | Err _ => simp at h8
    | Ok p =>
    obtain ⟨c2, out2⟩ := p
    have hL2 : List.Forall₂ (fun (k : Usize) (s : { s // s ∈ Compiler.leftPath m' }) =>
        (Compiler.leftPath m')[k.val]? = some s.1) (cs.val.drop i3.val) ss := by
      rw [add1_eq_ok hi3]; exact hL'
    obtain ⟨⟨c2', ri'⟩, hq2, hc2, L2, hL2', hLq2⟩ := ih m c1 c1' off ctx1 _ cs i3 out1 _ hm hc1 hctx1 hL2 hr4
    dsimp only at hL2' hLq2
    zs h8
    obtain ⟨v1, hv1, h10⟩ := bind_eq_ok h8
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h10; subst h10
    rw [Compiler.bindThen]
    simp only [hq1, eok_bind]
    have e1 : off.val + out.val.length + si'.length = off.val + out1.val.length := by
      rw [hL1, List.length_append, hLq1.length_eq]; omega
    rw [e1, hq2]
    simp only [eok_bind]
    refine ⟨_, rfl, hc2, L1 ++ L2 ++ [.Nip], by rw [push_instr_ok hv1, hL2', hL1]; simp, ?_⟩
    exact List.rel_append (List.rel_append hLq1 hLq2) (List.Forall₂.cons (by simp [RInstr]) .nil)

theorem at_acc_rel (m' : Merged.MTypedExpr) (hbind : PBindA m') : PAtA m' := by
  intro m c c' off ctx ctx' out r hm hc hctx h
  rw [cedarc_kernel.compiler.compile_at_acc.eq_1] at h
  rw [Compiler.compileAt]
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [dead_everywhere_rel hm hb] at h1
  split at h1
  · rename_i hd; simp only [hd, ↓reduceIte]
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
    exact ⟨_, rfl, hc, [_], push_instr_ok hv, .cons (by simp [RInstr, absError]) .nil⟩
  · rename_i hd; simp only [hd]
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    rw [fold_b_rel hm ho] at h2
    cases eB : Compiler.foldB m' with
    | some bb =>
      rw [eB] at h2; zs h2
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      exact ⟨_, rfl, hc, [_], push_instr_ok hv, .cons (by simp [RInstr]) .nil⟩
    | none =>
      rw [eB] at h2; zs h2
      obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
      have el := lookup_m_rel hctx hm ho1
      cases o1 with
      | some k =>
        simp only [Option.map_some] at el; rw [← el]
        zs h3
        obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
        exact ⟨_, rfl, hc, [_], push_instr_ok hv, .cons (by simp [RInstr]) .nil⟩
      | none =>
        simp only [Option.map_none] at el; rw [← el]
        zs h3
        obtain ⟨rc, hrc, h4⟩ := bind_eq_ok h3
        cases rc with
        | Err _ => simp at h4
        | Ok cs =>
          zs h4
          exact hbind _ m c c' off ctx ctx' cs 0#usize out r hm hc hctx
            (by simpa using cands_rel hctx hm hrc) h4

theorem cond_rel (m' : Merged.MTypedExpr) (IH : ∀ x, sizeOf x < sizeOf m' → PAll x) (hat : PAtA m') :
    PCond m' := by
  intro m c c' base ctx ctx' on r hm hc hctx h
  have hm0 := hm
  rw [cedarc_kernel.compiler.cond_at.eq_def] at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm
  case And.and x y a x' y' a' =>
    obtain ⟨hx, hy, _⟩ := hm
    zs h
    rw [Compiler.condAt]
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    cases r0 with
    | Err _ => simp at h0
    | Ok b1 =>
    rw [splits_rel hctx hm0 hr0] at h0
    zs h0
    split at h0
    · rename_i hs; simp only [hs, ↓reduceIte]
      obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h0
      cases r1 with
      | Err _ => simp at h1
      | Ok p =>
      obtain ⟨c1, ai⟩ := p
      obtain ⟨⟨c1', ai'⟩, hq1, hc1, hai⟩ := (IH x' (by szt)).2.1 _ _ _ _ _ _ false _ hx hc hctx hr1
      zs h1
      obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
      rcases add_nat_ok hr2 with ⟨b11, rfl, hb11⟩ | rfl
      swap; · simp at h2
      zs h2
      obtain ⟨r3, hr3, h3⟩ := bind_eq_ok h2
      cases r3 with
      | Err _ => simp at h3
      | Ok p =>
      obtain ⟨c2, bi⟩ := p
      obtain ⟨⟨c2', bi'⟩, hq2, hc2, hbi⟩ := (IH y' (by szt)).2.1 _ _ _ _ _ _ on _ hy hc1 hctx hr3
      zs h3
      obtain ⟨r4, hr4, h4⟩ := bind_eq_ok h3
      rcases add_nat_ok hr4 with ⟨l, rfl, hl⟩ | rfl
      swap; · simp at h4
      zs h4
      obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
      have e1 : base.val + ai'.length = b11.val := by
        have := hai.length_eq; simp only [len_val] at *; omega
      have e2 : b11.val + bi'.length = l.val := by
        have := hbi.length_eq; simp only [len_val] at *; omega
      simp only [hq1, eok_bind]
      rw [e1, hq2]
      simp only [eok_bind]
      rw [e2]
      have := and_slots_rel hai hbi on l hv
      cases on <;> exact ⟨_, rfl, hc2, by simpa using this⟩
    · rename_i hs; simp only [hs]
      obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h0
      cases r1 with
      | Err _ => simp at h1
      | Ok p =>
      obtain ⟨c1, mi⟩ := p
      obtain ⟨⟨c1', mi'⟩, hq, hc1, hmi⟩ := at_nil hat hm0 hc hctx hr1
      zs h1
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      simp only [hq, eok_bind]
      exact ⟨_, rfl, hc1, value_slots_rel hmi on hv⟩
  case Or.or x y a x' y' a' =>
    obtain ⟨hx, hy, _⟩ := hm
    zs h
    rw [Compiler.condAt]
    obtain ⟨r0, hr0, h0⟩ := bind_eq_ok h
    cases r0 with
    | Err _ => simp at h0
    | Ok b1 =>
    rw [splits_rel hctx hm0 hr0] at h0
    zs h0
    split at h0
    · rename_i hs; simp only [hs, ↓reduceIte]
      obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h0
      cases r1 with
      | Err _ => simp at h1
      | Ok p =>
      obtain ⟨c1, ai⟩ := p
      obtain ⟨⟨c1', ai'⟩, hq1, hc1, hai⟩ := (IH x' (by szt)).2.1 _ _ _ _ _ _ true _ hx hc hctx hr1
      zs h1
      obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
      rcases add_nat_ok hr2 with ⟨b11, rfl, hb11⟩ | rfl
      swap; · simp at h2
      zs h2
      obtain ⟨r3, hr3, h3⟩ := bind_eq_ok h2
      cases r3 with
      | Err _ => simp at h3
      | Ok p =>
      obtain ⟨c2, bi⟩ := p
      obtain ⟨⟨c2', bi'⟩, hq2, hc2, hbi⟩ := (IH y' (by szt)).2.1 _ _ _ _ _ _ on _ hy hc1 hctx hr3
      zs h3
      obtain ⟨r4, hr4, h4⟩ := bind_eq_ok h3
      rcases add_nat_ok hr4 with ⟨l, rfl, hl⟩ | rfl
      swap; · simp at h4
      zs h4
      obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
      have e1 : base.val + ai'.length = b11.val := by
        have := hai.length_eq; simp only [len_val] at *; omega
      have e2 : b11.val + bi'.length = l.val := by
        have := hbi.length_eq; simp only [len_val] at *; omega
      simp only [hq1, eok_bind]
      rw [e1, hq2]
      simp only [eok_bind]
      rw [e2]
      have := or_slots_rel hai hbi on l hv
      cases on <;> exact ⟨_, rfl, hc2, by simpa using this⟩
    · rename_i hs; simp only [hs]
      obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h0
      cases r1 with
      | Err _ => simp at h1
      | Ok p =>
      obtain ⟨c1, mi⟩ := p
      obtain ⟨⟨c1', mi'⟩, hq, hc1, hmi⟩ := at_nil hat hm0 hc hctx hr1
      zs h1
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      simp only [hq, eok_bind]
      exact ⟨_, rfl, hc1, value_slots_rel hmi on hv⟩
  all_goals
    zs h
    obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
    cases r1 with
    | Err _ => simp at h1
    | Ok p =>
      obtain ⟨c1, mi⟩ := p
      obtain ⟨⟨c1', mi'⟩, hq, hc1, hmi⟩ := at_nil hat hm0 hc hctx hr1
      zs h1
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      rw [condAt_val _ _ _ _ _ (fun _ _ _ e => by cases e) (fun _ _ _ e => by cases e)]
      simp only [hq, eok_bind]
      exact ⟨_, rfl, hc1, value_slots_rel hmi on hv⟩

theorem compile_one_step_rel (m' : Merged.MTypedExpr) (hat : PAt m') : POne m' := by
  intro m st s r hm hs h
  obtain ⟨base', c', ctx'⟩ := s
  obtain ⟨hb, hc, hctx⟩ := hs
  simp only at hb hc hctx
  subst hb
  rw [cedarc_kernel.compiler.compile_one.eq_1] at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h1
  | Ok p =>
  obtain ⟨c1, ei⟩ := p
  obtain ⟨⟨c1', ei'⟩, hq, hc1, hei⟩ := hat _ _ _ _ _ _ _ hm hc hctx hr1
  dsimp only at hei
  zs h1
  obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
  rcases add_nat_ok hr2 with ⟨b1, rfl, hb1⟩ | rfl
  swap; · simp at h2
  zs h2
  obtain ⟨r3, hr3, h3⟩ := bind_eq_ok h2
  cases r3 with
  | Err _ => simp at h3
  | Ok ctx1 =>
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
  refine ⟨_, compileOne_run m' _ c' ctx' hq, hei, ?_, hc1, shift_rel hctx hr3⟩
  have := hei.length_eq; simp only [len_val] at *; omega

theorem compiler_all_rel : ∀ (n : Nat) (m' : Merged.MTypedExpr), sizeOf m' = n → PAll m' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m' hn
    have IH : ∀ x, sizeOf x < sizeOf m' → PAll x := fun x hx => ih _ (hn ▸ hx) x rfl
    have hnode := node_acc_rel m' IH
    have hat := at_acc_rel m' (bind_acc_rel m' IH hnode)
    exact ⟨hat, cond_rel m' IH hat, hnode⟩

/-! ### The top-level theorems -/

theorem compile_at_acc_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (off : Usize) (out : alloc.vec.Vec cedarc_kernel.bytecode.Instr) {r}
    (h : cedarc_kernel.compiler.compile_at_acc c off m ctx out = ok (.Ok r)) :
    ∃ q, Compiler.compileAt c' (off.val + out.val.length) m' ctx' = .ok q ∧ RAcc out r q :=
  (compiler_all_rel _ m' rfl).1 m c c' off ctx ctx' out r hm hc hctx h

theorem compile_at_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (base : Usize) {r} (h : cedarc_kernel.compiler.compile_at c base m ctx = ok (.Ok r)) :
    ∃ q, Compiler.compileAt c' base.val m' ctx' = .ok q ∧ RCode2 r q :=
  at_wrap (compiler_all_rel _ m' rfl).1 m c c' base ctx ctx' r hm hc hctx h

theorem cond_at_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (base : Usize) (on : Bool) {r} (h : cedarc_kernel.compiler.cond_at c base m ctx on = ok (.Ok r)) :
    ∃ q, Compiler.condAt c' base.val m' ctx' on = .ok q ∧ RCodeS r q :=
  (compiler_all_rel _ m' rfl).2.1 m c c' base ctx ctx' on r hm hc hctx h

theorem compile_node_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (base : Usize) {r} (h : cedarc_kernel.compiler.compile_node c base m ctx = ok (.Ok r)) :
    ∃ q, Compiler.compileNode c' base.val m' ctx' = .ok q ∧ RCode2 r q := by
  unfold cedarc_kernel.compiler.compile_node at h
  obtain ⟨q, hq, hr⟩ := (compiler_all_rel _ m' rfl).2.2 m c c' base ctx ctx' _ r hm hc hctx h
  rw [new_len, Nat.add_zero] at hq
  exact ⟨q, hq, racc_nil hr⟩

theorem bind_then_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx} (hctx : RSCtx ctx ctx')
    (base : Usize) {cs : alloc.vec.Vec Usize} {L : List { s // s ∈ Compiler.leftPath m' }}
    (hL : List.Forall₂ (fun (k : Usize) (s : { s // s ∈ Compiler.leftPath m' }) =>
      (Compiler.leftPath m')[k.val]? = some s.1) cs.val L) {r}
    (h : cedarc_kernel.compiler.bind_then c base m ctx cs 0#usize = ok (.Ok r)) :
    ∃ q, Compiler.bindThen c' base.val m' ctx' L = .ok q ∧ RCode2 r q := by
  have IH : ∀ x, sizeOf x < sizeOf m' → PAll x := fun x _ => compiler_all_rel _ x rfl
  unfold cedarc_kernel.compiler.bind_then at h
  obtain ⟨q, hq, hr⟩ := bind_acc_rel m' IH (node_acc_rel m' IH) L m c c' base ctx ctx' cs 0#usize _ r
    hm hc hctx (by simpa using hL) h
  rw [new_len, Nat.add_zero] at hq
  exact ⟨q, hq, racc_nil hr⟩

theorem compile_one_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {st : cedarc_kernel.compiler.St} {s : Nat × Compiler.Ctx × Compiler.SCtx} (hs : RSt st s) {r}
    (h : cedarc_kernel.compiler.compile_one m st = ok (.Ok r)) :
    ∃ q, (Compiler.compileOne m').run s = .ok q ∧ List.Forall₂ RInstr r.1.val q.1 ∧ RSt r.2 q.2 :=
  compile_one_step_rel m' (at_wrap (compiler_all_rel _ m' rfl).1) m st s r hm hs h

/-- `compile_expr_acc` appends `compileExpr` (`Compiler.lean:535`) from `off + out.len()` to
    `out`. -/
theorem compile_expr_acc_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : List.Forall₂ RLit lits.val lits'.toList) (off : Usize) {m : cedarc_kernel.types.MTypedExpr}
    {m' : Merged.MTypedExpr} (hm : RMExpr m m') {out r}
    (h : cedarc_kernel.compiler.compile_expr_acc lits off m out = ok (.Ok r)) :
    ∃ q, compileExpr lits' (off.val + out.val.length) m' = .ok q ∧
      List.Forall₂ RLit r.1.val q.1.toList ∧ ∃ L, r.2.val = out.val ++ L ∧ List.Forall₂ RInstr L q.2 := by
  unfold cedarc_kernel.compiler.compile_expr_acc at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h1
  | Ok p =>
  obtain ⟨c1, is⟩ := p
  change ok (core.result.Result.Ok (c1.lits, is)) = _ at h1
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
  obtain ⟨⟨c1', is'⟩, hq, hc1, L, hL, hLq⟩ :=
    compile_at_acc_rel hm (c' := ⟨lits'⟩) hl (ctx' := [])
      (show RSCtx (alloc.vec.Vec.new cedarc_kernel.compiler.Shared) [] from List.Forall₂.nil) off out hr1
  dsimp only at hL hLq
  unfold compileExpr
  rw [hq]
  exact ⟨_, rfl, hc1, L, hL, hLq⟩

/-- `compile_expr` is `compileExpr` (`Compiler.lean:535`): the literal table and the code. -/
theorem compile_expr_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit}
    (hl : List.Forall₂ RLit lits.val lits'.toList) (base : Usize) {m : cedarc_kernel.types.MTypedExpr}
    {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.compile_expr lits base m = ok (.Ok r)) :
    ∃ q, compileExpr lits' base.val m' = .ok q ∧
      List.Forall₂ RLit r.1.val q.1.toList ∧ List.Forall₂ RInstr r.2.val q.2 := by
  unfold cedarc_kernel.compiler.compile_expr at h
  obtain ⟨q, hq, hl1, L, hL, hLq⟩ := compile_expr_acc_rel hl base hm h
  rw [new_len, Nat.add_zero] at hq
  refine ⟨q, hq, hl1, ?_⟩
  rw [hL]; simpa [alloc.vec.Vec.new] using hLq

end KernelProofs
