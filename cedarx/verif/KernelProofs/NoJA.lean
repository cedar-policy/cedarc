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
import KernelProofs.Decode
import KernelProofs.JmpActSortedOK

/-!
# Compiled expressions have no `jmpact`

`NoJA i`: the instruction is not a `jmpAct`. Every instruction that `compileAtL` writes satisfies
it (`compileAtL_noJA` and the lemmas of the mutual induction), so every `jmpact` of an assembled
program comes from the head of a `uidIn` (`withHead`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec

namespace KernelProofs.NoJA

open KernelProofs KernelProofs.Decode

/-- The instruction is not a `jmpAct`. -/
def NoJA : Instr → Prop
  | .jmpAct .. => False
  | _ => True

theorem extOps_noJA' {xfn : ExtFun} {n : Nat} {ops : List Instr}
    (h : Cedarc.Compiler.extOps xfn n = some ops) : ∀ i ∈ ops, NoJA i := by
  cases xfn <;> simp only [Cedarc.Compiler.extOps, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [NoJA]

open Cedar.Validation in
theorem compileListL_noJA :
    ∀ {xs : List Merged.MTypedExpr} {base : Nat} {lits : Array Lit} {ctx : Compiler.SCtx}
      {bodies : List (List Instr)} {base' : Nat} {lits' : Array Lit},
      (∀ x ∈ xs, ∀ (lits : Array Lit) base ctx lits' code,
        Cedarc.Compiler.compileAtL lits base x ctx = .ok (lits', code) → ∀ i ∈ code, NoJA i) →
      Cedarc.Compiler.compileListL xs base lits ctx = .ok (bodies, base', lits') →
      ∀ i ∈ bodies.flatten, NoJA i
  | [], base, lits, ctx, bodies, base', lits', _, h => by
    rw [Cedarc.Compiler.compileListL_nil] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    simp
  | x :: xs, base, lits, ctx, bodies, base', lits', hx, h => by
    obtain ⟨l₁, b, h₁, bs, h₂, rfl⟩ := Cedarc.Compiler.compileListL_cons_ok.1 h
    have p₂ := (Cedarc.Compiler.compileListL_state h₂).2.1
    intro i hi
    rw [List.flatten_cons, List.mem_append] at hi
    rcases hi with hi | hi
    · exact (hx x (by simp) _ _ _ _ _ h₁ i hi)
    · exact compileListL_noJA (fun y hy => hx y (by simp [hy])) h₂ i hi

theorem extOps_noJA {lits : Array Lit} {xfn : ExtFun} {n : Nat} {ops : List Instr}
    (h : Cedarc.Compiler.extOps xfn n = some ops) : ∀ i ∈ ops, NoJA i := by
  cases xfn <;> simp only [Cedarc.Compiler.extOps, Option.some.injEq, reduceCtorEq] at h <;> subst h <;>
    simp [NoJA]

section
open Cedar.Validation

mutual

theorem compileAtL_noJA :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : Compiler.SCtx} {lits' : Array Lit}
      {code : List Instr},
      Cedarc.Compiler.compileAtL lits base m ctx = .ok (lits', code) → ∀ i ∈ code, NoJA i
  | m, lits, base, ctx, lits', code, h => by
    by_cases hd : m.deadEverywhere = true
    · rw [Cedarc.Compiler.compileAtL_dead hd] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [NoJA]
    replace hd : m.deadEverywhere = false := by simpa using hd
    cases hf : Compiler.foldB m with
    | some b =>
      rw [Cedarc.Compiler.compileAtL_fold hd hf] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [NoJA]
    | none =>
    cases hl : Compiler.lookupS ctx (Merged.MTypedExpr.untyped m) with
    | some k =>
      rw [Cedarc.Compiler.compileAtL_hit hd hf hl] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [NoJA]
    | none =>
      rw [Cedarc.Compiler.compileAtL_miss hd hf hl] at h
      exact bindThenL_noJA (fun s hs => Compiler.leftPath_lt (Cedarc.Compiler.candsL_sub hs)) h
  termination_by m => (sizeOf m, 2, 0)

/-- The jumping code of a condition (`condAtL`), with any jump target, holds literals of their
    kind: it is value code and jumps. -/
theorem condAtL_noJA :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : Compiler.SCtx} {on : Bool}
      {lits' : Array Lit} {code : List Compiler.Slot},
      Cedarc.Compiler.condAtL lits base m ctx on = .ok (lits', code) →
        ∀ l, ∀ i ∈ Compiler.fill l code, NoJA i
  | m, lits, base, ctx, on, lits', code, h => by
    match m, h with
    | .and a b _, h =>
      rcases Cedarc.Compiler.condAtL_and_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have p₂ := Cedarc.Compiler.condAtL_lits_prefix h₂
        intro l i hi
        have hfill : Compiler.fill l (if on then (Compiler.fill (base + ai.length + bi.length) ai).map
              .ins ++ bi else ai ++ bi) =
            Compiler.fill (if on then base + ai.length + bi.length else l) ai ++ Compiler.fill l bi := by
          cases on <;> simp [Cedarc.Compiler.fill_append, Cedarc.Compiler.fill_ins]
        rw [hfill, List.mem_append] at hi
        rcases hi with hi | hi
        · exact (condAtL_noJA h₁ _ i hi)
        · exact condAtL_noJA h₂ l i hi
      · intro l i hi
        rw [Cedarc.Compiler.fill_condLeaf, List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact compileAtL_noJA h₁ i hi
        · cases on <;> trivial
    | .or a b _, h =>
      rcases Cedarc.Compiler.condAtL_or_ok.1 h with ⟨-, _, ai, h₁, bi, h₂, rfl⟩ | ⟨-, mi, h₁, rfl⟩
      · have p₂ := Cedarc.Compiler.condAtL_lits_prefix h₂
        intro l i hi
        have hfill : Compiler.fill l (if on then ai ++ bi else
              (Compiler.fill (base + ai.length + bi.length) ai).map .ins ++ bi) =
            Compiler.fill (if on then l else base + ai.length + bi.length) ai ++ Compiler.fill l bi := by
          cases on <;> simp [Cedarc.Compiler.fill_append, Cedarc.Compiler.fill_ins]
        rw [hfill, List.mem_append] at hi
        rcases hi with hi | hi
        · exact (condAtL_noJA h₁ _ i hi)
        · exact condAtL_noJA h₂ l i hi
      · intro l i hi
        rw [Cedarc.Compiler.fill_condLeaf, List.mem_append, List.mem_singleton] at hi
        rcases hi with hi | rfl
        · exact compileAtL_noJA h₁ i hi
        · cases on <;> trivial
    | .lit _ _, h | .var _ _, h | .ite _ _ _ _, h | .unaryApp _ _ _, h | .binaryApp _ _ _ _, h
    | .getAttr _ _ _, h | .hasAttr _ _ _, h | .extHasAttr _ _ _ _, h | .set _ _, h
    | .record _ _, h | .call _ _ _, h =>
      obtain ⟨mi, h₁, rfl⟩ := (Cedarc.Compiler.condAtL_leaf_ok
        (fun _ _ _ => ⟨by simp, by simp⟩)).1 h
      intro l i hi
      rw [Cedarc.Compiler.fill_condLeaf, List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_noJA h₁ i hi
      · cases on <;> trivial
  termination_by m => (sizeOf m, 4, 0)
  decreasing_by
    all_goals first
      | (apply Prod.Lex.right; apply Prod.Lex.left; decide)
      | (apply Prod.Lex.left; simp; omega)

theorem bindThenL_noJA :
    ∀ {cs : List Merged.MTypedExpr} {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat}
      {ctx : Compiler.SCtx} {lits' : Array Lit} {code : List Instr}, (∀ s ∈ cs, sizeOf s < sizeOf m) →
      Cedarc.Compiler.bindThenL cs lits base m ctx = .ok (lits', code) → ∀ i ∈ code, NoJA i
  | [], m, lits, base, ctx, lits', code, _, h => by
    rw [Cedarc.Compiler.bindThenL_nil] at h
    exact nodeL_noJA h
  | s :: ss, m, lits, base, ctx, lits', code, hcs, h => by
    obtain ⟨_, _, h₁, _, h₂, rfl⟩ := Cedarc.Compiler.bindThenL_cons_ok.1 h
    have p₂ := Cedarc.Compiler.bindThenL_lits_prefix (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂
    intro i hi
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with (hi | hi) | rfl
    · exact (compileAtL_noJA h₁ i hi)
    · exact bindThenL_noJA (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) h₂ i hi
    · trivial
  termination_by cs m => (sizeOf m, 1, cs.length)
  decreasing_by
    · apply Prod.Lex.right; apply Prod.Lex.left; decide
    · apply Prod.Lex.left; exact hcs s (by simp)
    · apply Prod.Lex.right; apply Prod.Lex.right; simp

theorem nodeL_noJA :
    ∀ {m : Merged.MTypedExpr} {lits : Array Lit} {base : Nat} {ctx : Compiler.SCtx} {lits' : Array Lit}
      {code : List Instr},
      Cedarc.Compiler.nodeL lits base m ctx = .ok (lits', code) → ∀ i ∈ code, NoJA i
  | m, lits, base, ctx, lits', code, h => by
    match m, h with
    | .lit (.bool _) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_bool] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [NoJA]
    | .lit (.int _) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_int] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [NoJA]
    | .lit (.string s) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_string] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.mem_singleton, forall_eq, NoJA]
    | .lit (.entityUID u) _, h =>
      rw [Cedarc.Compiler.nodeL_lit_entityUID] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      simp only [List.mem_singleton, forall_eq, NoJA]
    | .var _ _, h =>
      rw [Cedarc.Compiler.nodeL_var] at h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h; simp [NoJA]
    | .ite a b d _, h =>
      rcases Cedarc.Compiler.nodeL_ite_ok.1 h with ⟨-, h₁⟩ | ⟨-, -, h₁⟩ |
        ⟨-, -, _, _, h₁, _, _, h₂, _, h₃, rfl⟩
      · exact compileAtL_noJA h₁
      · exact compileAtL_noJA h₁
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      have p₃ := Cedarc.Compiler.compileAtL_lits_prefix h₃
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | rfl) | hi
      · exact (condAtL_noJA h₁ _ i hi)
      · exact (compileAtL_noJA h₂ i hi)
      · trivial
      · exact compileAtL_noJA h₃ i hi
    | .and a b _, h =>
      rcases Cedarc.Compiler.nodeL_and_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ | ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact compileAtL_noJA h₂
      · exact compileAtL_noJA h₁
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | rfl) | rfl
      · exact (condAtL_noJA h₁ _ i hi)
      · exact compileAtL_noJA h₂ i hi
      · trivial
      · trivial
    | .or a b _, h =>
      rcases Cedarc.Compiler.nodeL_or_ok.1 h with ⟨-, h₂⟩ | ⟨-, -, h₁⟩ |
        ⟨-, -, _, _, h₁, _, h₂, rfl⟩
      · exact compileAtL_noJA h₂
      · exact compileAtL_noJA h₁
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with ((hi | hi) | rfl) | rfl
      · exact (condAtL_noJA h₁ _ i hi)
      · exact compileAtL_noJA h₂ i hi
      · trivial
      · trivial
    | .unaryApp op e _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_unaryApp_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_noJA h₁ i hi
      · cases op <;> simp [Cedarc.Compiler.unaryOp, NoJA]
    | .binaryApp op a b _, h =>
      obtain ⟨_, _, h₁, _, h₂, rfl⟩ := Cedarc.Compiler.nodeL_binaryApp_ok.1 h
      have p₂ := Cedarc.Compiler.compileAtL_lits_prefix h₂
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with (hi | hi) | rfl
      · exact (compileAtL_noJA h₁ i hi)
      · exact compileAtL_noJA h₂ i hi
      · cases op <;> simp [Cedarc.Compiler.binaryOp, NoJA]
    | .getAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_getAttr_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_noJA h₁ i hi
      · trivial
    | .hasAttr e _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_hasAttr_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_noJA h₁ i hi
      · trivial
    | .extHasAttr e _ _ _, h =>
      obtain ⟨_, h₁, rfl⟩ := Cedarc.Compiler.nodeL_extHasAttr_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileAtL_noJA h₁ i hi
      · trivial
    | .set xs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := Cedarc.Compiler.nodeL_set_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · exact compileListL_noJA (fun x hx _ _ _ _ _ hc => compileAtL_noJA hc) h₁ i hi
      · trivial
    | .record axs _, h =>
      obtain ⟨_, _, h₁, rfl⟩ := Cedarc.Compiler.nodeL_record_ok.1 h
      intro i hi
      simp only [List.mem_append, List.mem_singleton] at hi
      rcases hi with hi | rfl
      · refine compileListL_noJA (fun x hx _ _ _ _ _ hc => ?_) h₁ i hi
        obtain ⟨⟨a, x⟩, hp, rfl⟩ := List.mem_map.1 hx
        exact compileAtL_noJA hc
      · trivial
    | .call xfn args _, h =>
      cases hops : Cedarc.Compiler.extOps xfn args.length with
      | some ops =>
        obtain ⟨_, _, h₁, rfl⟩ := (Cedarc.Compiler.nodeL_call_ext_ok hops).1 h
        intro i hi
        rw [List.mem_append] at hi
        rcases hi with hi | hi
        · exact compileListL_noJA (fun x hx _ _ _ _ _ hc => compileAtL_noJA hc) h₁ i hi
        · exact extOps_noJA' hops i hi
      | none =>
        obtain ⟨s, ty', rfl⟩ := Cedarc.Compiler.nodeL_call_ctor_args hops h
        cases xfn <;> simp only [Cedarc.Compiler.extOps, reduceCtorEq] at hops <;>
          first
          | (obtain ⟨_, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_decimal_ok.1 h; simp [NoJA])
          | (obtain ⟨_, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_datetime_ok.1 h; simp [NoJA])
          | (obtain ⟨_, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_duration_ok.1 h; simp [NoJA])
          | (obtain ⟨ip, _, rfl, rfl⟩ := Cedarc.Compiler.nodeL_ip_ok.1 h
             simp only [List.mem_singleton, forall_eq, NoJA])
  termination_by m => (sizeOf m, 0, 0)
  decreasing_by
    all_goals simp_wf
    all_goals
      first
      | omega
      | (have := List.sizeOf_lt_of_mem hx; omega)
      | (have := List.sizeOf_lt_of_mem hp
         simp only [Prod.mk.sizeOf_spec] at this
         omega)

end

end


end KernelProofs.NoJA
