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
import CedarcProofs.Complete.Encoder.CompNodeHelpers
import CedarcSpec.Thm.Compiler.CompileRun

/-!
# Facts about the Lean expression compiler used by its completeness proof

The literal table only grows (`compileAt_prefix`, `condAt_prefix`, `compileNode_prefix`,
`bindThen_prefix`, `mapM_compileOne_prefix`), the code of `compileAt` has at least one
instruction (`compileAt_pos`), and the inverse of the equations of `compileOne` and of
`List.mapM` in `StateT`.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedarc Cedarc.IR
open Cedarc.Compiler (except_bind_ok_iff compileAtL condAtL nodeL compileAtL_lits_prefix
  condAtL_lits_prefix nodeL_lits_prefix)

namespace CedarcProofs

abbrev MX := Merged.MTypedExpr

theorem compileAt_prefix {c : Compiler.Ctx} {base : Nat} {m : MX} {ctx : Compiler.SCtx} {q}
    (h : Compiler.compileAt c base m ctx = .ok q) : c.lits.toList <+: q.1.lits.toList :=
  compileAtL_lits_prefix (lits := c.lits) (base := base) (m := m) (ctx := ctx) (lits' := q.1.lits)
    (code := q.2) (by unfold compileAtL; rw [show (⟨c.lits⟩ : Compiler.Ctx) = c from rfl, h]; rfl)

theorem condAt_prefix {c : Compiler.Ctx} {base : Nat} {m : MX} {ctx : Compiler.SCtx} {on : Bool} {q}
    (h : Compiler.condAt c base m ctx on = .ok q) : c.lits.toList <+: q.1.lits.toList :=
  condAtL_lits_prefix (lits := c.lits) (base := base) (m := m) (ctx := ctx) (on := on)
    (lits' := q.1.lits) (code := q.2)
    (by unfold condAtL; rw [show (⟨c.lits⟩ : Compiler.Ctx) = c from rfl, h]; rfl)

theorem compileNode_prefix {c : Compiler.Ctx} {base : Nat} {m : MX} {ctx : Compiler.SCtx} {q}
    (h : Compiler.compileNode c base m ctx = .ok q) : c.lits.toList <+: q.1.lits.toList :=
  nodeL_lits_prefix (lits := c.lits) (base := base) (m := m) (ctx := ctx) (lits' := q.1.lits)
    (code := q.2) (by unfold nodeL; rw [show (⟨c.lits⟩ : Compiler.Ctx) = c from rfl, h]; rfl)

theorem bindThen_prefix {m : MX} : ∀ (L : List { s // s ∈ Compiler.leftPath m }) {c : Compiler.Ctx}
    {base : Nat} {ctx : Compiler.SCtx} {q}, Compiler.bindThen c base m ctx L = .ok q →
    c.lits.toList <+: q.1.lits.toList
  | [], c, base, ctx, q, h => by
    rw [Compiler.bindThen] at h; exact compileNode_prefix h
  | s :: ss, c, base, ctx, q, h => by
    rw [Compiler.bindThen] at h
    obtain ⟨⟨c1, si⟩, h1, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨c2, ri⟩, h2, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h
    have p1 := compileAt_prefix h1
    have p2 := bindThen_prefix ss h2
    exact p1.trans p2

theorem compileOne_run_inv {m : MX} {base : Nat} {c : Compiler.Ctx} {ctx : Compiler.SCtx} {ei s1}
    (h : (Compiler.compileOne m).run (base, c, ctx) = .ok (ei, s1)) :
    ∃ c1, Compiler.compileAt c base m ctx = .ok (c1, ei) ∧ s1 = (base + ei.length, c1, Compiler.shift ctx) := by
  rw [Compiler.compileOne] at h
  cases hq : Compiler.compileAt c base m ctx with
  | error e =>
    simp [StateT.run_bind, hq, liftM, monadLift, MonadLift.monadLift, StateT.run_get] at h
  | ok q =>
    obtain ⟨c1, ei'⟩ := q
    have := compileOne_run m base c ctx hq
    rw [Compiler.compileOne] at this
    rw [this] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨c1, rfl, rfl⟩

theorem mapM_cons_run_inv {γ σ β ε : Type} (f : γ → StateT σ (Except ε) β) (a : γ) (xs : List γ)
    (s s2 : σ) (bs : List β) (h : ((a :: xs).mapM f).run s = .ok (bs, s2)) :
    ∃ b s1 bs', (f a).run s = .ok (b, s1) ∧ (xs.mapM f).run s1 = .ok (bs', s2) ∧ bs = b :: bs' := by
  simp only [List.mapM_cons, StateT.run_bind, StateT.run_pure] at h
  obtain ⟨⟨b, s1⟩, h1, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨⟨bs', s2'⟩, h2, h⟩ := except_bind_ok_iff.1 h
  simp only at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨b, s1, bs', h1, h2, rfl⟩

theorem mapM_compileOne_prefix {γ : Type} (g : γ → MX) :
    ∀ (xs : List γ) (s : Nat × Compiler.Ctx × Compiler.SCtx) {bs s2},
      (xs.mapM (fun x => Compiler.compileOne (g x))).run s = .ok (bs, s2) →
      s.2.1.lits.toList <+: s2.2.1.lits.toList
  | [], s, bs, s2, h => by
    simp [pure] at h
    obtain ⟨-, rfl⟩ := h; exact List.prefix_refl _
  | x :: xs, s, bs, s2, h => by
    obtain ⟨b, s1, bs', h1, h2, -⟩ := mapM_cons_run_inv _ x xs s s2 bs h
    obtain ⟨base, c, ctx⟩ := s
    obtain ⟨c1, hc1, rfl⟩ := compileOne_run_inv h1
    exact (compileAt_prefix hc1).trans (mapM_compileOne_prefix g xs _ h2)

theorem extOpOf_ne_nil {f : ExtFun} {n : Nat} {ops : List Cedarx.Instr} (h : Compiler.extOpOf f n = some ops) :
    0 < ops.length := by
  cases f <;> simp [Compiler.extOpOf] at h <;> subst h <;> simp

theorem fold_len_dec {c : Compiler.Ctx} {d} {q} (h : Compiler.foldParsed c d = .ok q) : 0 < q.2.length := by
  unfold Compiler.foldParsed at h; split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
  subst h; simp
theorem fold_len_dt {c : Compiler.Ctx} {d} {q} (h : Compiler.foldParsedDt c d = .ok q) : 0 < q.2.length := by
  unfold Compiler.foldParsedDt at h; split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
  subst h; simp
theorem fold_len_dur {c : Compiler.Ctx} {d} {q} (h : Compiler.foldParsedDur c d = .ok q) : 0 < q.2.length := by
  unfold Compiler.foldParsedDur at h; split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
  subst h; simp
theorem fold_len_ip {c : Compiler.Ctx} {d} {q} (h : Compiler.foldParsedIp c d = .ok q) : 0 < q.2.length := by
  unfold Compiler.foldParsedIp at h; split at h <;> simp only [Except.ok.injEq, reduceCtorEq] at h
  subst h; simp

/-- The code of `compileNode` and of `compileAt` has at least one instruction. -/
theorem compile_pos : ∀ (n : Nat) (m : MX), sizeOf m = n →
    (∀ c base ctx q, Compiler.compileNode c base m ctx = .ok q → 0 < q.2.length) ∧
    (∀ c base ctx q, Compiler.compileAt c base m ctx = .ok q → 0 < q.2.length) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro m hn
    have IH : ∀ x : MX, sizeOf x < sizeOf m →
        ∀ c base ctx q, Compiler.compileAt c base x ctx = .ok q → 0 < q.2.length :=
      fun x hx => (ih _ (hn ▸ hx) x rfl).2
    have hnode : ∀ c base ctx q, Compiler.compileNode c base m ctx = .ok q → 0 < q.2.length := by
      intro c base ctx q h
      cases m with
      | lit p a =>
        cases p <;> rw [Compiler.compileNode] at h <;> simp only [Except.ok.injEq] at h <;> subst h <;> simp
      | var v a => rw [Compiler.compileNode] at h; simp only [Except.ok.injEq] at h; subst h; simp
      | ite x y z a =>
        rw [Compiler.compileNode] at h
        split at h
        · exact IH y (by simp; omega) _ _ _ _ h
        split at h
        · exact IH z (by simp; omega) _ _ _ _ h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | and x y a =>
        rw [Compiler.compileNode] at h
        split at h
        · exact IH y (by simp; omega) _ _ _ _ h
        split at h
        · exact IH x (by simp; omega) _ _ _ _ h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | or x y a =>
        rw [Compiler.compileNode] at h
        split at h
        · exact IH y (by simp; omega) _ _ _ _ h
        split at h
        · exact IH x (by simp; omega) _ _ _ _ h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | unaryApp op x a =>
        rw [Compiler.compileNode] at h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | getAttr x a1 a =>
        rw [Compiler.compileNode] at h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | hasAttr x a1 a =>
        rw [Compiler.compileNode] at h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | extHasAttr x a1 a2 a =>
        rw [Compiler.compileNode] at h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | binaryApp op x y a =>
        rw [Compiler.compileNode] at h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | set xs a =>
        rw [Compiler.compileNode] at h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | record axs a =>
        rw [Compiler.compileNode] at h
        obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; simp
      | call f xs a =>
        rw [Compiler.compileNode.eq_def] at h
        simp only at h
        split at h
        · rename_i ops hops
          obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
          simp only [Except.ok.injEq] at h; subst h
          have := extOpOf_ne_nil hops
          simp; omega
        · split at h
          · exact fold_len_dec h
          · exact fold_len_dt h
          · exact fold_len_dur h
          · exact fold_len_ip h
          · simp at h
    refine ⟨hnode, ?_⟩
    intro c base ctx q h
    rw [Compiler.compileAt] at h
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp
    split at h
    · simp only [Except.ok.injEq] at h; subst h; simp
    generalize Compiler.cands ctx m = L at h
    cases L with
    | nil => rw [Compiler.bindThen] at h; exact hnode _ _ _ _ h
    | cons s ss =>
      rw [Compiler.bindThen] at h
      obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
      obtain ⟨_, -, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h; simp

theorem compileAt_pos {c : Compiler.Ctx} {base : Nat} {m : MX} {ctx : Compiler.SCtx} {q}
    (h : Compiler.compileAt c base m ctx = .ok q) : 0 < q.2.length :=
  (compile_pos _ m rfl).2 c base ctx q h

end CedarcProofs
