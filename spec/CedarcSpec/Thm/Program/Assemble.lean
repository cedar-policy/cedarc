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

/-
  CedarcSpec.Thm.Program.Assemble — the assembler is correct: the
  program machine runs the instructions `asm` produces for a `Code` as
  `Code.exec` says.

  `asm_correct`: for code whose expressions are compiled correctly (`LeavesOK`:
  the code `compileExpr` produces for `expr m` simulates `evaluate m.untyped`, which
  is what `Thm/Compiler/CompileCorrect.lean` proves from typing), placed at
  `base` in the program, the program machine from `pc = base` with the frame's
  stack, slots and error status, and the handler `H` (installed exactly when
  `inTry`), within at most as many steps as there are instructions:

  * reaches the end of the code with the final frame, if `Code.exec` ends
    normally;
  * raises the error at a state whose stack is something on top of the
    frame's stack at the error, if `Code.exec` exits with `err`;
  * halts with the slots, if `Code.exec` exits with `halt`.

  Nothing is claimed when `Code.exec` faults.

  `assemble_correct` is the whole-program form: a code whose run halts gives a
  program whose run, from the initial state, halts with the same slots.

  The proof is by induction on the code. The expressions go through the
  lifting lemmas of `CedarxSpec/Thm/Semantics/Lift.lean`; the other cases are one or two
  steps of the machine.
-/
module

public import CedarxSpec.Thm.Semantics.Lift
public import CedarcSpec.Exec.Assemble
public import CedarcSpec.Semantics.IRSem
import all CedarcSpec.Exec.Compiler
import all CedarcSpec.Exec.Assemble
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.ProgSem
import all CedarcSpec.Semantics.IRSem
import all CedarcSpec.Thm.Compiler.CompileRun
import all CedarxSpec.Thm.Semantics.Lift

open Cedarx

namespace Cedarc.IR
open Cedar.Spec
open Cedarx.InstrSem Cedarc.Compiler Cedarx.ProgSem

/-! ### What the expressions must satisfy -/

/-- The code compiled from `m`, placed anywhere in the program of `E` with its
    literals, simulates `evaluate x` from an empty stack. -/
public def LeafOK (E : Env) (x : Expr) (m : Merged.MTypedExpr) : Prop :=
  ∀ {lits : Array Lit} {base : Nat} {lits' : Array Lit} {body : List Instr},
    compileAtL lits base m = .ok (lits', body) → CodeAt E.prog base body →
    lits'.toList <+: E.lits.toList →
    (∀ v, evaluate x E.req E.es = .ok v →
      ∃ n ≤ body.length, stepsTo E n ⟨base, []⟩ = .next ⟨base + body.length, [erase v]⟩) ∧
    (∀ e, evaluate x E.req E.es = .error e → e ≠ .typeError →
      ∃ n ≤ body.length, stepsTo E n ⟨base, []⟩ = .halt (.err e))

/-- Every expression of `c` satisfies `LeafOK`. -/
public def LeavesOK (E : Env) : Code → Prop
  | .expr m       => LeafOK E m.untyped m
  | .seq a b      => LeavesOK E a ∧ LeavesOK E b
  | .uidIn v us t e => (∀ u, entityVar E.req v = some u → u ∈ us → LeavesOK E t) ∧
      (∀ u, entityVar E.req v = some u → u ∉ us → LeavesOK E e)
  | .typeIs v ety t e => (∀ u, entityVar E.req v = some u → ety = u.ty → LeavesOK E t) ∧
      (∀ u, entityVar E.req v = some u → ety ≠ u.ty → LeavesOK E e)
  | .cond t e     => LeavesOK E t ∧ LeavesOK E e
  | .guard m t    => LeafOK E m.untyped m ∧
      (evaluate m.untyped E.req E.es = .ok (.prim (.bool true)) → LeavesOK E t)
  | .handle b h   => LeavesOK E b ∧ LeavesOK E h
  | _             => True

/-! ### The literal table only grows -/

/-- `internUids` extends the table, and returns one reference per UID, to that
    UID. -/
public theorem internUids_spec :
    ∀ (us : List EntityUID) {lits lits' : Array Lit} {rs : List Nat},
      internUids lits us = (lits', rs) →
      lits.toList <+: lits'.toList ∧ List.Forall₂ (fun r u => lits'[r]? = some (.uid u)) rs us
  | [], lits, lits', rs, h => by
    simp only [internUids, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨List.prefix_refl _, .nil⟩
  | u :: us, lits, lits', rs, h => by
    simp only [internUids] at h
    have h₁ := internLitL_spec (lits' := (internLitL lits (.uid u)).1)
      (r := (internLitL lits (.uid u)).2) rfl
    obtain ⟨hp, hF⟩ := internUids_spec us (lits := (internLitA lits (.uid u)).1)
      (lits' := (internUids (internLitA lits (.uid u)).1 us).1)
      (rs := (internUids (internLitA lits (.uid u)).1 us).2) rfl
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨h₁.2.trans hp, .cons (lit_of_prefix h₁.1 hp) hF⟩

/-- Every reference `internUids` returns is to a UID. -/
public theorem internUids_mem {us : List EntityUID} {lits lits' : Array Lit} {rs : List Nat}
    (h : internUids lits us = (lits', rs)) {r : Nat} (hr : r ∈ rs) :
    ∃ u, lits'[r]? = some (.uid u) := by
  have hF := (internUids_spec us h).2
  clear h
  induction hF with
  | nil => simp at hr
  | cons h _ ih =>
    rcases List.mem_cons.1 hr with rfl | hr
    · exact ⟨_, h⟩
    · exact ih hr

/-! ### Tables of `jmpAct` -/

/-- Refs to the UIDs `us`, all with target `lt`, in front of `B`: `lt` if the
    action is one of `us`, else the target in `B`. -/
public theorem actTarget_uids {L : Array Lit} {a : EntityUID} {lt d : Nat} {B : List (Nat × Nat)} :
    ∀ {rs : List Nat} {us : List EntityUID}, List.Forall₂ (fun r u => L[r]? = some (.uid u)) rs us →
      actTarget L a (rs.map (·, lt) ++ B) d = if us.contains a then some lt else actTarget L a B d
  | [], [], .nil => by simp
  | _ :: _, u :: us, .cons h hF => by
    simp only [List.map_cons, List.cons_append, actTarget, h]
    by_cases hu : u = a
    · subst hu; simp
    · rw [ite_eq_right hu, actTarget_uids hF]
      have : (u :: us).contains a = us.contains a := by
        simp only [List.contains_cons, Bool.or_eq_right_iff_imp, beq_iff_eq]
        intro h; exact absurd h.symm hu
      rw [this]

/-- On a table of UID literals, `actTarget` is the target of the first entry
    whose UID is the action. -/
theorem actTarget_find {L : Array Lit} {a : EntityUID} {d : Nat} :
    ∀ {T : List (Nat × Nat)}, (∀ e ∈ T, (entryUid L e).isSome) →
      actTarget L a T d = some ((T.find? (fun e => entryUid L e == some a)).elim d (·.2))
  | [], _ => by simp [actTarget]
  | (l, t) :: T, h => by
    have he := h (l, t) (by simp)
    have ih := actTarget_find (a := a) (d := d) (T := T) (fun e he => h e (List.mem_cons_of_mem _ he))
    cases hl : L[l]? with
    | none => simp [entryUid, hl] at he
    | some lit =>
      cases lit with
      | uid u =>
        by_cases hu : u = a
        · subst hu; simp [actTarget, entryUid, hl]
        · simp [actTarget, entryUid, hl, hu, ih]
      | str _ => simp [entryUid, hl] at he
      | ip _ => simp [entryUid, hl] at he

theorem find?_congr {α : Type} {p q : α → Bool} :
    ∀ {l : List α}, (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | x :: l, h => by
    simp only [List.find?_cons, h x (by simp), find?_congr (fun y hy => h y (List.mem_cons_of_mem _ hy))]

/-- `find?` on two permutations of a list with at most one element that
    satisfies `p`. -/
theorem find?_perm_unique {α : Type} {p : α → Bool} {l l' : List α} (h : l.Perm l')
    (hu : ∀ x ∈ l, ∀ y ∈ l, p x → p y → x = y) : l.find? p = l'.find? p := by
  cases hf : l.find? p with
  | none =>
    symm; rw [List.find?_eq_none] at hf ⊢
    exact fun x hx => hf x (h.mem_iff.2 hx)
  | some x =>
    have hx := List.mem_of_find?_eq_some hf
    have hpx := List.find?_some hf
    cases hf' : l'.find? p with
    | none => exact absurd hpx (List.find?_eq_none.1 hf' x (h.mem_iff.1 hx))
    | some y =>
      have hy := h.mem_iff.2 (List.mem_of_find?_eq_some hf')
      rw [hu x hx y hy hpx (List.find?_some hf')]

public theorem mem_firstEntries {lits : Array Lit} :
    ∀ {seen : List EntityUID} {es : List (Nat × Nat)} {e : Nat × Nat},
      e ∈ firstEntries lits seen es → e ∈ es
  | _, [], _, h => by simp [firstEntries] at h
  | seen, x :: es, e, h => by
    simp only [firstEntries] at h
    split at h
    · split at h
      · exact List.mem_cons_of_mem _ (mem_firstEntries h)
      · rcases List.mem_cons.1 h with rfl | h
        · simp
        · exact List.mem_cons_of_mem _ (mem_firstEntries h)
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (mem_firstEntries h)

theorem find?_firstEntries {lits : Array Lit} {a : EntityUID} :
    ∀ {seen : List EntityUID} {es : List (Nat × Nat)}, a ∉ seen →
      (firstEntries lits seen es).find? (fun e => entryUid lits e == some a) =
        es.find? (fun e => entryUid lits e == some a)
  | _, [], _ => rfl
  | seen, x :: es, ha => by
    simp only [firstEntries]
    cases hx : entryUid lits x with
    | none => simp [hx, find?_firstEntries (es := es) ha]
    | some u =>
      by_cases hu : u ∈ seen
      · have hne : u ≠ a := fun h => ha (h ▸ hu)
        simp [hx, hu, hne, find?_firstEntries (es := es) ha]
      · by_cases hua : u = a
        · subst hua; simp [hx, hu]
        · have ha' : a ∉ u :: seen := by simp [ha, Ne.symm hua]
          simp [hx, hu, hua, find?_firstEntries (es := es) ha']

theorem firstEntries_not_seen {lits : Array Lit} :
    ∀ {seen : List EntityUID} {es : List (Nat × Nat)} {x : Nat × Nat} {u : EntityUID},
      x ∈ firstEntries lits seen es → entryUid lits x = some u → u ∉ seen
  | _, [], _, _, h, _ => by simp [firstEntries] at h
  | seen, y :: es, x, u, h, hx => by
    simp only [firstEntries] at h
    split at h
    · rename_i w hw
      split at h
      · exact firstEntries_not_seen h hx
      · rename_i hws
        rcases List.mem_cons.1 h with rfl | h
        · rw [hx] at hw; cases hw; exact hws
        · exact fun hs => firstEntries_not_seen h hx (List.mem_cons_of_mem _ hs)
    · rename_i hw
      rcases List.mem_cons.1 h with rfl | h
      · rw [hx] at hw; cases hw
      · exact firstEntries_not_seen h hx

theorem firstEntries_pairwise {lits : Array Lit} :
    ∀ {seen : List EntityUID} {es : List (Nat × Nat)},
      (firstEntries lits seen es).Pairwise
        (fun x y => ∀ u, entryUid lits x = some u → entryUid lits y ≠ some u)
  | _, [] => by simp [firstEntries]
  | seen, y :: es => by
    simp only [firstEntries]
    split
    · rename_i w hw
      split
      · exact firstEntries_pairwise
      · refine List.Pairwise.cons ?_ firstEntries_pairwise
        intro z hz u hu hzu
        rw [hw] at hu; cases hu
        exact firstEntries_not_seen hz hzu (List.mem_cons_self ..)
    · rename_i hw
      refine List.Pairwise.cons ?_ firstEntries_pairwise
      intro z _ u hu; rw [hw] at hu; cases hu

theorem pairwise_mem {α : Type} {R : α → α → Prop} (hs : ∀ {x y}, R x y → R y x) :
    ∀ {l : List α}, l.Pairwise R → ∀ {x y : α}, x ∈ l → y ∈ l → x ≠ y → R x y
  | _ :: _, .cons h hl, x, y, hx, hy, hne => by
    rcases List.mem_cons.1 hx with rfl | hx' <;> rcases List.mem_cons.1 hy with rfl | hy'
    · exact absurd rfl hne
    · exact h _ hy'
    · exact hs (h _ hx')
    · exact pairwise_mem hs hl hx' hy' hne

/-- `canonTbl` keeps the target of every action. -/
public theorem actTarget_canonTbl {lits L : Array Lit} (hpre : lits.toList <+: L.toList)
    (a : EntityUID) (d : Nat) (tbl : List (Nat × Nat)) :
    actTarget L a (canonTbl lits tbl) d = actTarget L a tbl d := by
  unfold canonTbl
  split
  · rename_i hall
    have hall' : ∀ e ∈ tbl, (entryUid lits e).isSome := by simpa using hall
    have hagree : ∀ e, (entryUid lits e).isSome → entryUid L e = entryUid lits e := by
      intro e he
      unfold entryUid at he ⊢
      cases hl : lits[e.1]? with
      | none => simp [hl] at he
      | some x => rw [lit_of_prefix hl hpre]
    let S := (firstEntries lits [] tbl).mergeSort
      fun x y => natsLe (keyView (entryKey lits x)) (keyView (entryKey lits y))
    have hperm : S.Perm (firstEntries lits [] tbl) := List.mergeSort_perm _ _
    have hmem : ∀ e ∈ S, e ∈ tbl := fun e he => mem_firstEntries (hperm.mem_iff.1 he)
    rw [actTarget_find (T := S) (fun e he => by rw [hagree e (hall' e (hmem e he))]; exact hall' e (hmem e he)),
      actTarget_find (T := tbl) (fun e he => by rw [hagree e (hall' e he)]; exact hall' e he),
      find?_congr (l := S) (q := fun e => entryUid lits e == some a)
        (fun e he => by rw [hagree _ (hall' e (hmem e he))]),
      find?_congr (l := tbl) (q := fun e => entryUid lits e == some a)
        (fun e he => by rw [hagree _ (hall' e he)]),
      ← find?_firstEntries (seen := []) (es := tbl) (by simp),
      find?_perm_unique hperm]
    intro x hx y hy hpx hpy
    have hpw := (hperm.pairwise_iff (fun {x y} h u hy hx => h u hx hy)).2 firstEntries_pairwise
    by_contra hne
    simp only [beq_iff_eq] at hpx hpy
    exact pairwise_mem (fun {x y} h u hy hx => h u hx hy) hpw hx hy hne a hpx hpy
  · rfl

/-- Every entry of `canonTbl` is an entry of the table. -/
public theorem mem_canonTbl {lits : Array Lit} {tbl : List (Nat × Nat)} {e : Nat × Nat}
    (h : e ∈ canonTbl lits tbl) : e ∈ tbl := by
  unfold canonTbl at h
  split at h
  · exact mem_firstEntries ((List.mergeSort_perm _ _).mem_iff.1 h)
  · exact h

public theorem asmX_lits_prefix :
    ∀ (c : Code) {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      asmX lits b c = .ok (lits', tbl, d, body) → lits.toList <+: lits'.toList
  | .expr m, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact compileAtL_lits_prefix (m := m) h₁
  | .actionEq uid, lits, b, lits', tbl, d, body, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (internLitL_spec (lits' := (internLitL lits (.uid uid)).1) (r := (internLitL lits (.uid uid)).2) rfl).2
  | .guard m t, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (compileAtL_lits_prefix (m := m) h₁).trans (asmX_lits_prefix t h₂)
  | .lit _, _, _, _, _, _, _, h | .pick _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, h | .skip, _, _, _, _, _, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h; exact List.prefix_refl _
  | .seq x y, lits, b, lits', tbl, d, body, h | .cond x y, lits, b, lits', tbl, d, body, h
  | .handle x y, lits, b, lits', tbl, d, body, h | .typeIs _ _ x y, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact (asmX_lits_prefix x h₁).trans (asmX_lits_prefix y h₂)
  | .uidIn v us t e, lits, b, lits', tbl, d, body, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, h⟩ := except_bind_ok_iff.1 h
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ((internUids_spec us (lits' := (internUids lits us).1) (rs := (internUids lits us).2)
        rfl).1.trans (asmX_lits_prefix t h₁)).trans (asmX_lits_prefix e h₂)
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact ((internUids_spec us (lits' := (internUids lits us).1) (rs := (internUids lits us).2)
        rfl).1.trans (asmX_lits_prefix t h₁)).trans (asmX_lits_prefix e h₂)

public theorem asm_lits_prefix (c : Code) {lits : Array Lit} {base : Nat} {lits' : Array Lit}
    {code : List Instr} (h : asm lits base c = .ok (lits', code)) : lits.toList <+: lits'.toList := by
  simp only [asm] at h
  obtain ⟨⟨l, tbl, d, body⟩, h₁, h⟩ := except_bind_ok_iff.1 h
  simp only [Except.ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, -⟩ := h
  exact asmX_lits_prefix c h₁

/-- Code that is not a `uidIn` has no table, and its default is its start. -/
public theorem asmX_plain :
    ∀ {c : Code} {lits : Array Lit} {b : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)}
      {d : Nat} {body : List Instr},
      headLen c = 0 → asmX lits b c = .ok (lits', tbl, d, body) → tbl = [] ∧ d = b
  | .uidIn .., _, _, _, _, _, _, hc, _ => by simp [headLen] at hc
  | .expr m, _, _, _, _, _, _, _, h => by
    simp only [asmX] at h
    obtain ⟨⟨l, ci⟩, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.1.symm, h.2.2.1.symm⟩
  | .actionEq _, _, _, _, _, _, _, _, h | .lit _, _, _, _, _, _, _, _, h
  | .pick _, _, _, _, _, _, _, _, h | .setRes _, _, _, _, _, _, _, _, h
  | .setErr _, _, _, _, _, _, _, _, h | .halt, _, _, _, _, _, _, _, h
  | .skip, _, _, _, _, _, _, _, h => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.1.symm, h.2.2.1.symm⟩
  | .guard _ _, _, _, _, _, _, _, _, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, ci⟩, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, tt, td, tb⟩, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.1.symm, h.2.2.1.symm⟩
  | .seq _ _, _, _, _, _, _, _, _, h | .cond _ _, _, _, _, _, _, _, _, h
  | .handle _ _, _, _, _, _, _, _, _, h | .typeIs _ _ _ _, _, _, _, _, _, _, _, h => by
    simp only [asmX] at h
    obtain ⟨⟨l₁, xt, xd, xb⟩, -, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨⟨l₂, yt, yd, yb⟩, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    exact ⟨h.2.1.symm, h.2.2.1.symm⟩

/-! ### One instruction -/

/-- The state of frame `f` at `pc` with handler `H`. -/
@[expose] public def Frame.state (f : Frame) (pc : Nat) (H : Option (Nat × Nat)) : PState :=
  { pc, stack := f.stack, res := f.res, hnd := H, err := f.err }

/-- An expression-level instruction, as one program step. -/
theorem step1 {E : Env} {s : PState} {i : Instr}
    (hi : E.prog[s.pc]? = some i) (hns : exec1_stuck i = false) :
    pstepsTo E 1 s = lift s (exec1 E ⟨s.pc, s.stack⟩ i) := by
  rw [pstepsTo_one hi, pstepI_core hns]

/-! ### The correctness of the assembler -/

/-- What the machine does for a run of `Code.exec` that ends in `r`, from the
    frame `f` at `base` with handler `H`, within `len` steps. -/
@[expose] public def AsmPost (E : Env) (base len : Nat) (H : Option (Nat × Nat)) (f : Frame) :
    Except Exit Frame → Prop
  | .ok f' => ∃ n ≤ len, pstepsTo E n (f.state base H) = .next (f'.state (base + len) H)
  | .error (.err e fe) => ∃ n ≤ len, ∃ s' A, s'.stack = A ++ fe.stack ∧ s'.res = fe.res ∧
      s'.hnd = H ∧ pstepsTo E n (f.state base H) = raise s' e
  | .error (.halt r) => ∃ n ≤ len, pstepsTo E n (f.state base H) = .halt (.done r)
  | .error .fault => True

/-- `k ≤ la` steps from `f` at `base` to `g` at `base + la`, then the code of
    length `lb` from there. -/
theorem asmPost_after {E : Env} {base la lb k : Nat} {H : Option (Nat × Nat)} {f g : Frame}
    {r : Except Exit Frame} (hk : pstepsTo E k (f.state base H) = .next (g.state (base + la) H))
    (hkl : k ≤ la) (hp : AsmPost E (base + la) lb H g r) : AsmPost E base (la + lb) H f r := by
  match r, hp with
  | .ok f', ⟨n, hn, h⟩ =>
    exact ⟨k + n, by omega, by rw [pstepsTo_trans hk h, Nat.add_assoc]⟩
  | .error (.err e fe), ⟨n, hn, s', A, h₁, h₂, h₃, h⟩ =>
    exact ⟨k + n, by omega, s', A, h₁, h₂, h₃, pstepsTo_trans hk h⟩
  | .error (.halt r), ⟨n, hn, h⟩ => exact ⟨k + n, by omega, pstepsTo_trans hk h⟩
  | .error .fault, _ => trivial

/-- The code of length `len`, then `j` steps from its end to `base + len'`
    when it ends normally. -/
theorem asmPost_cont {E : Env} {base len len' j : Nat} {H : Option (Nat × Nat)} {f : Frame}
    {r : Except Exit Frame} (hp : AsmPost E base len H f r)
    (hj : ∀ f', r = .ok f' → pstepsTo E j (f'.state (base + len) H) = .next (f'.state (base + len') H))
    (hl : len + j ≤ len') : AsmPost E base len' H f r := by
  match r, hp with
  | .ok f', ⟨n, hn, h⟩ => exact ⟨n + j, by omega, pstepsTo_trans h (hj f' rfl)⟩
  | .error (.err e fe), ⟨n, hn, h⟩ => exact ⟨n, by omega, h⟩
  | .error (.halt r), ⟨n, hn, h⟩ => exact ⟨n, by omega, h⟩
  | .error .fault, _ => trivial

/-- One instruction that ends the code normally. -/
theorem asmPost_one {E : Env} {base : Nat} {H : Option (Nat × Nat)} {f f' : Frame}
    (h : pstepsTo E 1 (f.state base H) = .next (f'.state (base + 1) H)) :
    AsmPost E base 1 H f (.ok f') := ⟨1, Nat.le_refl _, h⟩

/-- Value equality of entity uids. -/
theorem uid_beq (a b : EntityUID) :
    (Value.prim (.entityUID a) == Value.prim (.entityUID b)) = (a == b) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
  simp

/-- `AsmPost` for a length equal to another. -/
theorem asmPost_len_eq {E : Env} {t n m : Nat} {H : Option (Nat × Nat)} {f : Frame}
    {r : Except Exit Frame} (h : AsmPost E t n H f r) (he : n = m) : AsmPost E t m H f r :=
  he ▸ h

/-- The step of `jmpAct v tbl d` at `pc`, when `v` holds the UID `a`: to
    `actTarget`'s target. -/
theorem pstep_jmpAct {E : Env} {pc : Nat} {v : Var} {a : EntityUID} {tbl : List (Nat × Nat)}
    {d : Nat} {H : Option (Nat × Nat)} {f : Frame} (h : E.prog[pc]? = some (.jmpAct v tbl d))
    (hv : varUid E.req v = some a) :
    pstep E (f.state pc H) =
      match actTarget E.lits a tbl d with
      | some t => .next (f.state t H)
      | none => .halt .fault := by
  simp only [pstep, Frame.state, h, pstepI, exec1, hv]
  split <;> simp [lift, *]

/-- What the machine does for the body of a code that `asmX` assembled from
    `b`, of length `len`, with table `tbl` and default `d`: the head's target
    `t` (`actTarget`) is in the body or at its end, and from `t` the machine
    does what `Code.exec` says, ending at `b + len`. `a` is the UID the head
    of the code dispatches on. -/
@[expose] public def XPost (E : Env) (a : EntityUID) (b len : Nat) (tbl : List (Nat × Nat))
    (d : Nat) (H : Option (Nat × Nat)) (f : Frame) (r : Except Exit Frame) : Prop :=
  ∃ t, actTarget E.lits a tbl d = some t ∧ b ≤ t ∧ t ≤ b + len ∧
    AsmPost E t (b + len - t) H f r

/-- No table: the target is the start. -/
theorem xpost_plain {E : Env} {a : EntityUID} {b len : Nat} {H : Option (Nat × Nat)} {f : Frame}
    {r : Except Exit Frame} (h : AsmPost E b len H f r) : XPost E a b len [] b H f r :=
  ⟨b, rfl, Nat.le_refl _, Nat.le_add_right _ _, asmPost_len_eq h (by omega)⟩

/-- The whole code from the body: a code that is not a `uidIn` is its body;
    a `uidIn` is a `jmpAct` on its table, whose target the body's `XPost`
    gives. -/
theorem asm_of_X {E : Env} {c : Code} {lits : Array Lit} {base : Nat} {lits' : Array Lit}
    {tbl : List (Nat × Nat)} {d : Nat} {body : List Instr}
    (ha : asmX lits (base + headLen c) c = .ok (lits', tbl, d, body))
    (hcode : CodeAt E.prog base (withHead lits' c tbl d body))
    (hpre : lits'.toList <+: E.lits.toList)
    (hX : CodeAt E.prog (base + headLen c) body → ∀ (inTry : Bool) (H : Option (Nat × Nat)),
      H.isSome = inTry → ∀ (f : Frame) (ua : EntityUID),
        (∀ v, headVar c = some v → varUid E.req v = some ua) →
        XPost E ua (base + headLen c) body.length tbl d H f (c.exec E.req E.es inTry f))
    (inTry : Bool) (H : Option (Nat × Nat)) (hH : H.isSome = inTry) (f : Frame) :
    AsmPost E base (withHead lits' c tbl d body).length H f (c.exec E.req E.es inTry f) := by
  by_cases hc : headLen c = 0
  · obtain ⟨rfl, rfl⟩ := asmX_plain hc ha
    have hw : withHead lits' c [] (base + headLen c) body = body := by
      cases c <;> simp_all [headLen, withHead]
    rw [hw] at hcode ⊢
    rw [hc, Nat.add_zero] at hX
    obtain ⟨t, ht, -, -, hp⟩ := hX hcode inTry H hH f E.req.principal
      (by
        intro v hv
        cases c
        case uidIn => simp [headLen] at hc
        all_goals simp [headVar] at hv)
    simp only [actTarget, Option.some.injEq] at ht
    subst ht
    exact asmPost_len_eq hp (by omega)
  · cases c
    case uidIn v us t e =>
      simp only [headLen] at hX
      simp only [withHead] at hcode ⊢
      obtain ⟨h0, hb⟩ := CodeAt_cons.1 hcode
      cases hv : varUid E.req v with
      | none => simp [Code.exec, hv, AsmPost]
      | some ua =>
      obtain ⟨t', ht, hb1, hb2, hp⟩ := hX hb inTry H hH f ua (by intro v' hv'; simp_all [headVar])
      have hs0 := pstep_jmpAct (f := f) (H := H) h0 hv
      rw [actTarget_canonTbl hpre, ht] at hs0
      simp only at hs0
      have s1 : pstepsTo E 1 (f.state base H) = .next (f.state (base + (t' - base)) H) := by
        rw [show base + (t' - base) = t' by omega]; simp only [pstepsTo, hs0]
      have := asmPost_after (la := t' - base) (k := 1) s1 (by omega)
        (by rw [show base + (t' - base) = t' by omega]; exact hp)
      exact asmPost_len_eq this (by simp only [List.length_cons]; omega)
    all_goals simp [headLen] at hc

/-- The assembler's correctness, on the body `asmX` writes (`XPost`). -/
public theorem asmX_correct {E : Env} :
    ∀ (c : Code), LeavesOK E c →
    ∀ {lits : Array Lit} {base : Nat} {lits' : Array Lit} {tbl : List (Nat × Nat)} {d : Nat}
      {body : List Instr},
      asmX lits base c = .ok (lits', tbl, d, body) → CodeAt E.prog base body →
      lits'.toList <+: E.lits.toList →
      ∀ (inTry : Bool) (H : Option (Nat × Nat)), H.isSome = inTry → ∀ (f : Frame) (ua : EntityUID),
        (∀ v, headVar c = some v → varUid E.req v = some ua) →
        XPost E ua base body.length tbl d H f (c.exec E.req E.es inTry f)
  | .expr m, hl, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX] at ha
    obtain ⟨⟨l, ci⟩, hc, ha⟩ := except_bind_ok_iff.1 ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have hc : compileAtL lits base m = .ok (l, ci) := hc
    obtain ⟨hok, herr⟩ := hl hc hcode hpre
    simp only [Code.exec]
    cases hx : evaluate m.untyped E.req E.es with
    | ok v =>
      obtain ⟨n, hn, hst⟩ := hok v hx
      refine ⟨n, hn, ?_⟩
      have := lift_next (env := E) f.stack (f.state base H) rfl (by simp [Frame.state]) hst
      rw [this]; rfl
    | error e =>
      by_cases he : e = .typeError
      · subst he; trivial
      · obtain ⟨n, hn, hst⟩ := herr e hx he
        obtain ⟨m', hm, s', A, h₁, h₂, h₃, h₄⟩ :=
          lift_err (env := E) f.stack (f.state base H) rfl (by simp [Frame.state]) hst
        simp only
        exact ⟨m', by omega, s', A, h₁, h₂, h₃, h₄⟩
  | .actionEq uid, _, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have hlit := (internLitL_spec (lits' := (internLitL lits (.uid uid)).1)
      (r := (internLitL lits (.uid uid)).2) rfl).1
    have hlit' : E.lits[(internLitA lits (.uid uid)).2]? = some (.uid uid) := lit_of_prefix hlit hpre
    have h0 := CodeAt.get hcode (i := 0) rfl
    have h1 := CodeAt.get hcode (i := 1) rfl
    have h2 := CodeAt.get hcode (i := 2) rfl
    simp only [Nat.add_zero] at h0
    have s1 : pstepsTo E 1 (f.state base H) =
        .next ((f.push (varValue E.req .action)).state (base + 1) H) := by
      rw [step1 (s := f.state base H) h0 rfl]; simp [exec1, push, lift, Frame.state, Frame.push]
    have s2 : pstepsTo E 1 ((f.push (varValue E.req .action)).state (base + 1) H) =
        .next (((f.push (varValue E.req .action)).push (.prim (.entityUID uid))).state (base + 1 + 1) H) := by
      rw [step1 (s := (f.push (varValue E.req .action)).state (base + 1) H) h1 rfl]
      simp [exec1, pushLit, uidLit, hlit', push, lift, Frame.state, Frame.push]
    have s3 : pstepsTo E 1
        (((f.push (varValue E.req .action)).push (.prim (.entityUID uid))).state (base + 1 + 1) H) =
        .next ((f.push (.prim (.bool (E.req.action == uid)))).state (base + 3) H) := by
      rw [step1 (by simpa [Frame.state, Nat.add_assoc] using h2) rfl]
      simp [exec1, binary, apply₂, finish, lift, Frame.state, Frame.push, varValue, uid_beq, erase]
    exact ⟨3, Nat.le_refl _, pstepsTo_trans s1 (pstepsTo_trans s2 s3)⟩
  | .lit b, _, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have h0 := CodeAt.get hcode (i := 0) rfl
    simp only [Nat.add_zero] at h0
    refine asmPost_one ?_
    rw [step1 (s := f.state base H) h0 rfl]; simp [exec1, push, lift, Frame.state, Frame.push]
  | .pick dd, _, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have h0 := CodeAt.get hcode (i := 0) rfl
    simp only [Nat.add_zero] at h0
    simp only [Code.exec]
    cases hd : f.stack.reverse[dd]? with
    | none => trivial
    | some v =>
      refine ⟨1, Nat.le_refl _, ?_⟩
      rw [pstepsTo_one h0]
      simp [pstepI, Frame.state, hd, Frame.push]
  | .setRes k, _, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have h0 := CodeAt.get hcode (i := 0) rfl
    simp only [Nat.add_zero] at h0
    simp only [Code.exec]
    rcases hs : f.stack with _ | ⟨v, rest⟩
    · trivial
    · rcases v with ⟨⟨b⟩ | _ | _ | _⟩ | _ | _ | _
      all_goals try trivial
      by_cases hk : k < f.res.size
      · simp only [hk, ↓reduceIte]
        refine ⟨1, Nat.le_refl _, ?_⟩
        rw [pstepsTo_one h0]
        simp [pstepI, Frame.state, hs, hk]
      · simp [hk, AsmPost]
  | .setErr k, _, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have h0 := CodeAt.get hcode (i := 0) rfl
    simp only [Nat.add_zero] at h0
    simp only [Code.exec]
    by_cases hk : k < f.res.size
    · simp only [hk, ↓reduceIte]
      refine ⟨1, Nat.le_refl _, ?_⟩
      rw [pstepsTo_one h0]
      simp [pstepI, Frame.state, hk]
    · simp [hk, AsmPost]
  | .halt, _, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have h0 := CodeAt.get hcode (i := 0) rfl
    simp only [Nat.add_zero] at h0
    refine ⟨1, Nat.le_refl _, ?_⟩
    rw [pstepsTo_one h0]
    simp [pstepI, Frame.state]
  | .skip, _, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX, Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    exact ⟨0, Nat.le_refl _, by simp [pstepsTo, Frame.state]⟩
  | .seq a b, ⟨hla, hlb⟩, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX] at ha
    obtain ⟨⟨l₁, at', ad, ab⟩, h₁, ha⟩ := except_bind_ok_iff.1 ha
    obtain ⟨⟨l₂, bt, bd, bb⟩, h₂, ha⟩ := except_bind_ok_iff.1 ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    obtain ⟨hca, hcb⟩ := CodeAt_append.1 hcode
    have hpb := (asmX_lits_prefix b h₂).trans hpre
    have iha := asm_of_X h₁ hca hpb (fun hc => asmX_correct a hla h₁ hc hpb) inTry H hH f
    have IHb := asm_of_X h₂ hcb hpre (fun hc => asmX_correct b hlb h₂ hc hpre)
    simp only [Code.exec, List.length_append]
    revert iha
    cases a.exec E.req E.es inTry f with
    | ok f₁ =>
      intro ⟨n, hn, hs⟩
      exact asmPost_after hs hn (IHb inTry H hH f₁)
    | error x =>
      intro hp
      match x, hp with
      | .err e fe, ⟨n, hn, h⟩ => exact ⟨n, by omega, h⟩
      | .halt r, ⟨n, hn, h⟩ => exact ⟨n, by omega, h⟩
      | .fault, _ => trivial
  | .guard m t, ⟨hlx, hlt⟩, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX] at ha
    obtain ⟨⟨l₁, ci⟩, hc, ha⟩ := except_bind_ok_iff.1 ha
    obtain ⟨⟨l₂, tt, td, tb⟩, h₂, ha⟩ := except_bind_ok_iff.1 ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have hc : compileAtL lits base m = .ok (l₁, ci) := hc
    have h₂ : asmX l₁ (base + ci.length + 1 + headLen t) t = .ok (l₂, tt, td, tb) := h₂
    have hp1 : l₁.toList <+: E.lits.toList := (asmX_lits_prefix t h₂).trans hpre
    have hcode' := hcode
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hcode'
    obtain ⟨hcci, hcode'⟩ := CodeAt_append.1 hcode'
    obtain ⟨hj0, hct⟩ := CodeAt_cons.1 hcode'
    obtain ⟨hok, herr⟩ := hlx hc hcci hp1
    clear hcode hcode'
    generalize hti : withHead l₂ t tt td tb = ti at hct hj0 ⊢
    simp only [Code.exec, List.length_append, List.length_cons, List.length_nil]
    cases hx : evaluate m.untyped E.req E.es with
    | error e =>
      by_cases he : e = .typeError
      · subst he; simp only [hx]; trivial
      · obtain ⟨n, hn, hst⟩ := herr e hx he
        obtain ⟨m', hm, s', A, h₁, h₂', h₃, h₄⟩ :=
          lift_err (env := E) f.stack (f.state base H) rfl (by simp [Frame.state]) hst
        cases e <;> simp_all <;> exact ⟨m', by omega, s', A, h₁, h₂', h₃, h₄⟩
    | ok v =>
      obtain ⟨n, hn, hst⟩ := hok v hx
      have s0 := lift_next (env := E) f.stack (f.state base H) rfl (by simp [Frame.state]) hst
      rcases v with ⟨⟨b⟩ | _ | _ | _⟩ | _ | _ | _
      all_goals try (simp only [hx]; trivial)
      cases b
      · simp only [hx]
        have s1 : pstepsTo E 1 ((f.push (.prim (.bool false))).state (base + ci.length) H) =
            .next (f.state (base + ci.length + 1 + ti.length) H) := by
          rw [step1 (s := (f.push (.prim (.bool false))).state (base + ci.length) H) hj0 rfl]
          simp [exec1, jumpIf, lift, Frame.state, Frame.push]
        have s0' : pstepsTo E n (f.state base H) =
            .next ((f.push (.prim (.bool false))).state (base + ci.length) H) := by rw [s0]; rfl
        refine ⟨n + 1, by omega, ?_⟩
        rw [pstepsTo_trans s0' s1]
        simp only [Nat.add_assoc, Nat.zero_add]
      · simp only [hx]
        have s1 : pstepsTo E 1 ((f.push (.prim (.bool true))).state (base + ci.length) H) =
            .next (f.state (base + ci.length + 1) H) := by
          rw [step1 (s := (f.push (.prim (.bool true))).state (base + ci.length) H) hj0 rfl]
          simp [exec1, jumpIf, lift, Frame.state, Frame.push]
        have IHt := asm_of_X h₂ (by rw [hti]; exact hct) hpre (fun hc' => asmX_correct t (hlt hx) h₂ hc' hpre)
        have ih := IHt inTry H hH f
        rw [hti] at ih
        have s0' : pstepsTo E n (f.state base H) =
            .next ((f.push (.prim (.bool true))).state (base + ci.length) H) := by rw [s0]; rfl
        have s01 : pstepsTo E (n + 1) (f.state base H) = .next (f.state (base + ci.length + 1) H) :=
          pstepsTo_trans s0' s1
        have key : AsmPost E base (ci.length + 1 + ti.length) H f (t.exec E.req E.es inTry f) :=
          asmPost_after (la := ci.length + 1) (k := n + 1) (g := f) s01 (by omega)
            (by simpa [Nat.add_assoc] using ih)
        exact asmPost_len_eq key (by omega)
  | .cond t e, ⟨hlt, hle⟩, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX] at ha
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, ha⟩ := except_bind_ok_iff.1 ha
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, ha⟩ := except_bind_ok_iff.1 ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have hpt := (asmX_lits_prefix e h₂).trans hpre
    have hc' := hcode
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hc'
    obtain ⟨hj0, hc'⟩ := CodeAt_cons.1 hc'
    obtain ⟨hct, hc'⟩ := CodeAt_append.1 hc'
    obtain ⟨hj1, hce⟩ := CodeAt_cons.1 hc'
    have IHt := asm_of_X h₁ hct hpt (fun hc => asmX_correct t hlt h₁ hc hpt)
    have IHe := asm_of_X h₂ hce hpre (fun hc => asmX_correct e hle h₂ hc hpre)
    clear hcode hc' hct hce h₁ h₂
    generalize withHead l₁ t tt td tb = ti at *
    generalize withHead l₂ e et ed eb = ei at *
    simp only [Code.exec, List.length_append, List.length_cons, List.length_nil]
    rcases hs : f.stack with _ | ⟨v, rest⟩
    · trivial
    rcases v with ⟨⟨b⟩ | _ | _ | _⟩ | _ | _ | _
    all_goals try trivial
    cases b
    · -- false: jump to the else branch
      have s1 : pstepsTo E 1 (f.state base H) =
          .next ({ f with stack := rest }.state (base + 1 + ti.length + 1) H) := by
        rw [step1 (s := f.state base H) hj0 rfl]; simp [exec1, jumpIf, lift, Frame.state, hs]
      have ih := IHe inTry H hH { f with stack := rest }
      have := asmPost_after (la := 1 + ti.length + 1) (k := 1)
        (g := { f with stack := rest }) (by simpa [Nat.add_assoc] using s1) (by omega)
        (by simpa [Nat.add_assoc] using ih)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · -- true: the then branch, then jump over the else branch
      have s1 : pstepsTo E 1 (f.state base H) = .next ({ f with stack := rest }.state (base + 1) H) := by
        rw [step1 (s := f.state base H) hj0 rfl]; simp [exec1, jumpIf, lift, Frame.state, hs]
      have ih := IHt inTry H hH { f with stack := rest }
      have ih' : AsmPost E (base + 1) (ti.length + 1 + ei.length) H { f with stack := rest }
          (t.exec E.req E.es inTry { f with stack := rest }) :=
        asmPost_cont (j := 1) ih (fun f' _ => by
          rw [step1 (s := f'.state (base + 1 + ti.length) H) hj1 rfl]
          simp only [exec1, lift, Frame.state]; congr 2; omega) (by omega)
      have := asmPost_after (la := 1) (k := 1) (g := { f with stack := rest }) s1 (Nat.le_refl _) ih'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | .typeIs v ety t e, ⟨hlt, hle⟩, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX] at ha
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, ha⟩ := except_bind_ok_iff.1 ha
    obtain ⟨⟨l₂, et, ed, eb⟩, h₂, ha⟩ := except_bind_ok_iff.1 ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have hpt := (asmX_lits_prefix e h₂).trans hpre
    have hc' := hcode
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hc'
    obtain ⟨hv0, hc'⟩ := CodeAt_cons.1 hc'
    obtain ⟨hv1, hc'⟩ := CodeAt_cons.1 hc'
    obtain ⟨hj0, hc'⟩ := CodeAt_cons.1 hc'
    obtain ⟨hct, hc'⟩ := CodeAt_append.1 hc'
    obtain ⟨hj1, hce⟩ := CodeAt_cons.1 hc'
    simp only [Code.exec, List.length_append, List.length_cons, List.length_nil]
    cases hu : entityVar E.req v with
    | none => trivial
    | some u =>
    have hvv : varValue E.req v = .prim (.entityUID u) := by
      cases v
      case context => simp [entityVar, varUid] at hu
      all_goals
        simp only [entityVar, varUid, Option.some.injEq] at hu
        subst hu; rfl
    have s1 : pstepsTo E 1 (f.state base H) =
        .next ((f.push (.prim (.entityUID u))).state (base + 1) H) := by
      rw [step1 (s := f.state base H) hv0 rfl]
      simp [exec1, push, lift, Frame.state, Frame.push, hvv]
    have s2 : pstepsTo E 1 ((f.push (.prim (.entityUID u))).state (base + 1) H) =
        .next ((f.push (.prim (.bool (ety == u.ty)))).state (base + 1 + 1) H) := by
      rw [step1 (s := (f.push (.prim (.entityUID u))).state (base + 1) H) hv1 rfl]
      simp [exec1, unary, apply₁, finish, lift, Frame.state, Frame.push, erase]
    have s12 := pstepsTo_trans s1 s2
    by_cases hty : ety = u.ty
    · have IHt := asm_of_X h₁ hct hpt (fun hc => asmX_correct t (hlt u hu hty) h₁ hc hpt)
      generalize withHead l₁ t tt td tb = ti at *
      generalize withHead l₂ e et ed eb = ei at *
      simp only [hty, beq_self_eq_true, ↓reduceIte] at s12 ⊢
      have s3 : pstepsTo E 1 ((f.push (.prim (.bool true))).state (base + 1 + 1) H) =
          .next (f.state (base + 3) H) := by
        rw [step1 (s := (f.push (.prim (.bool true))).state (base + 1 + 1) H) hj0 rfl]
        simp [exec1, jumpIf, lift, Frame.state, Frame.push]
      have ih' : AsmPost E (base + 3) (ti.length + 1 + ei.length) H f
          (t.exec E.req E.es inTry f) :=
        asmPost_cont (j := 1) (IHt inTry H hH f) (fun f' _ => by
          rw [step1 (s := f'.state (base + 3 + ti.length) H) (by simpa [Frame.state, Nat.add_assoc] using hj1) rfl]
          simp only [exec1, lift, Frame.state]; congr 2; omega) (by omega)
      have := asmPost_after (la := 3) (k := 3) (g := f) (pstepsTo_trans s12 s3) (Nat.le_refl _) ih'
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
    · have IHe := asm_of_X h₂ hce hpre (fun hc => asmX_correct e (hle u hu hty) h₂ hc hpre)
      generalize withHead l₁ t tt td tb = ti at *
      generalize withHead l₂ e et ed eb = ei at *
      have hb : (ety == u.ty) = false := by simpa using hty
      simp only [hb, Bool.false_eq_true, ↓reduceIte] at s12 ⊢
      have s3 : pstepsTo E 1 ((f.push (.prim (.bool false))).state (base + 1 + 1) H) =
          .next (f.state (base + 3 + ti.length + 1) H) := by
        rw [step1 (s := (f.push (.prim (.bool false))).state (base + 1 + 1) H) hj0 rfl]
        simp [exec1, jumpIf, lift, Frame.state, Frame.push]
      have := asmPost_after (la := 3 + ti.length + 1) (k := 3) (g := f)
        (by simpa [Nat.add_assoc] using pstepsTo_trans s12 s3) (by omega)
        (by simpa [Nat.add_assoc] using IHe inTry H hH f)
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
  | .uidIn v us t e, ⟨hlt, hle⟩, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    have hv : varUid E.req v = some ua := hva v rfl
    simp only [asmX] at ha
    obtain ⟨⟨l₁, tt, td, tb⟩, h₁, ha⟩ := except_bind_ok_iff.1 ha
    obtain ⟨-, hF⟩ := internUids_spec us (lits' := (internUids lits us).1)
      (rs := (internUids lits us).2) rfl
    by_cases hj : (headVar e == some v) = true
    · simp only [hj, ↓reduceIte] at ha
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, ha⟩ := except_bind_ok_iff.1 ha
      simp only [Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
      try dsimp only at h₁ h₂ hcode
      have hpt := (asmX_lits_prefix e h₂).trans hpre
      have hF' : List.Forall₂ (fun r u => E.lits[r]? = some (.uid u)) (internUids lits us).2 us :=
        Cedar.List.Forall₂.imp (fun _ _ h => lit_of_prefix h ((asmX_lits_prefix t h₁).trans hpt)) hF
      simp only [List.append_assoc, List.singleton_append] at hcode
      obtain ⟨hct, hc'⟩ := CodeAt_append.1 hcode
      obtain ⟨hj1, hce⟩ := CodeAt_cons.1 hc'
      have hje : ∀ v', headVar e = some v' → varUid E.req v' = some ua := by
        intro v' hv'
        have h1 : headVar e = some v := by simpa using hj
        rw [h1] at hv'
        cases hv'; exact hv
      simp only [XPost, Code.exec, entityVar, hv]
      rw [actTarget_uids hF']
      by_cases hact : us.contains ua
      · simp only [hact, ↓reduceIte]
        refine ⟨base, rfl, Nat.le_refl _, Nat.le_add_right _ _, ?_⟩
        have ih := asm_of_X h₁ hct hpt
          (fun hc => asmX_correct t (hlt ua hv (List.contains_iff_mem.1 hact)) h₁ hc hpt) inTry H hH f
        refine asmPost_cont (j := 1) ih (fun f' _ => by
            rw [step1 (s := f'.state (base + (withHead l₁ t tt td tb).length) H) hj1 rfl]
            simp only [exec1, lift, Frame.state]; congr 2
            simp only [List.length_append, List.length_cons, List.length_nil]; omega) ?_
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have hact' : us.contains ua = false := by simpa using hact
        simp only [hact', Bool.false_eq_true, ↓reduceIte]
        obtain ⟨t', ht, h1, h2, hp⟩ :=
          asmX_correct e (hle ua hv fun hm => hact (List.contains_iff_mem.2 hm)) h₂ hce hpre
            inTry H hH f ua hje
        refine ⟨t', ht, by omega, ?_, asmPost_len_eq hp ?_⟩ <;>
          simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    · simp only [hj, Bool.false_eq_true, ↓reduceIte] at ha
      obtain ⟨⟨l₂, et, ed, eb⟩, h₂, ha⟩ := except_bind_ok_iff.1 ha
      simp only [Except.ok.injEq, Prod.mk.injEq] at ha
      obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
      try dsimp only at h₁ h₂ hcode
      have hpt := (asmX_lits_prefix e h₂).trans hpre
      have hF' : List.Forall₂ (fun r u => E.lits[r]? = some (.uid u)) (internUids lits us).2 us :=
        Cedar.List.Forall₂.imp (fun _ _ h => lit_of_prefix h ((asmX_lits_prefix t h₁).trans hpt)) hF
      simp only [List.append_assoc, List.singleton_append] at hcode
      obtain ⟨hct, hc'⟩ := CodeAt_append.1 hcode
      obtain ⟨hj1, hce⟩ := CodeAt_cons.1 hc'
      simp only [XPost, Code.exec, entityVar, hv]
      have hT := actTarget_uids (a := ua) (lt := base) (B := []) (d := base + (withHead l₁ t tt td tb).length + 1) hF'
      rw [List.append_nil] at hT
      rw [hT]
      by_cases hact : us.contains ua
      · simp only [hact, ↓reduceIte]
        refine ⟨base, rfl, Nat.le_refl _, Nat.le_add_right _ _, ?_⟩
        have ih := asm_of_X h₁ hct hpt
          (fun hc => asmX_correct t (hlt ua hv (List.contains_iff_mem.1 hact)) h₁ hc hpt) inTry H hH f
        refine asmPost_cont (j := 1) ih (fun f' _ => by
            rw [step1 (s := f'.state (base + (withHead l₁ t tt td tb).length) H) hj1 rfl]
            simp only [exec1, lift, Frame.state]; congr 2
            simp only [List.length_append, List.length_cons, List.length_nil]; omega) ?_
        simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · have hact' : us.contains ua = false := by simpa using hact
        simp only [hact', Bool.false_eq_true, ↓reduceIte, actTarget, Option.some.injEq,
          exists_eq_left']
        have ih := asm_of_X h₂ hce hpre
          (fun hc => asmX_correct e (hle ua hv fun hm => hact (List.contains_iff_mem.2 hm)) h₂ hc hpre)
          inTry H hH f
        refine ⟨by omega, ?_, asmPost_len_eq ih ?_⟩ <;>
          simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
  | .handle b hd, ⟨hlb, hlh⟩, lits, base, lits', tbl, d, body, ha, hcode, hpre, inTry, H, hH, f, ua, hva => by
    simp only [asmX] at ha
    obtain ⟨⟨l₁, bt, bdf, bb⟩, h₁, ha⟩ := except_bind_ok_iff.1 ha
    obtain ⟨⟨l₂, ht', hdf, hb'⟩, h₂, ha⟩ := except_bind_ok_iff.1 ha
    simp only [Except.ok.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ha
    refine xpost_plain ?_
    have hc' := hcode
    simp only [List.cons_append, List.nil_append, List.append_assoc] at hc'
    obtain ⟨ht0, hc'⟩ := CodeAt_cons.1 hc'
    obtain ⟨hcb, hc'⟩ := CodeAt_append.1 hc'
    obtain ⟨ht1, hc'⟩ := CodeAt_cons.1 hc'
    obtain ⟨ht2, hch⟩ := CodeAt_cons.1 hc'
    have hpb := (asmX_lits_prefix hd h₂).trans hpre
    have IHb := asm_of_X h₁ hcb hpb (fun hc => asmX_correct b hlb h₁ hc hpb)
    have IHh := asm_of_X h₂ hch hpre (fun hc => asmX_correct hd hlh h₂ hc hpre)
    clear hcode hc' hcb hch h₁ h₂
    generalize withHead l₁ b bt bdf bb = bi at *
    generalize withHead l₂ hd ht' hdf hb' = hi at *
    simp only [Code.exec]
    cases inTry
    case true => trivial
    have hHn : H = none := by cases H <;> simp_all
    subst hHn
    simp only [Bool.false_eq_true, ↓reduceIte, List.length_append, List.length_cons,
      List.length_nil]
    let H' : Option (Nat × Nat) := some (base + 1 + bi.length + 2, f.stack.length)
    have s1 : pstepsTo E 1 (f.state base none) = .next (f.state (base + 1) H') := by
      rw [pstepsTo_one ht0]; simp [pstepI, Frame.state, H']
    have ih := IHb true H' rfl f
    revert ih
    cases b.exec E.req E.es true f with
    | ok f' =>
      intro ⟨n, hn, hs⟩
      have s2 : pstepsTo E 1 (f'.state (base + 1 + bi.length) H') =
          .next (f'.state (base + 1 + bi.length + 1) none) := by
        rw [pstepsTo_one ht1]; simp [pstepI, Frame.state]
      have s3 : pstepsTo E 1 (f'.state (base + 1 + bi.length + 1) none) =
          .next (f'.state (base + 1 + bi.length + 2 + hi.length) none) := by
        rw [step1 (s := f'.state (base + 1 + bi.length + 1) none)
          (by simpa [Frame.state, Nat.add_assoc] using ht2) rfl]
        simp only [exec1, lift, Frame.state]; congr 2; omega
      refine ⟨1 + n + 1 + 1, by omega, ?_⟩
      rw [pstepsTo_trans (pstepsTo_trans (pstepsTo_trans s1 hs) s2) s3]
      simp only [Frame.state]; congr 2; omega
    | error x =>
      intro hp
      match x, hp with
      | .err e fe, ⟨n, hn, s', A, k₁, k₂, k₃, k₄⟩ =>
        by_cases hle : f.stack.length ≤ fe.stack.length
        · simp only [hle, ↓reduceIte]
          let g : Frame := { stack := fe.stack.drop (fe.stack.length - f.stack.length),
                             res := fe.res, err := errStatus e }
          have hcatch : pstepsTo E (1 + n) (f.state base none) =
              .next (g.state (base + (1 + bi.length + 2)) none) := by
            rw [pstepsTo_trans s1 k₄, raise_append k₁ k₃ hle]
            simp only [Frame.state, g, k₂]; congr 2; omega
          have ih := IHh false none rfl g
          have := asmPost_after (la := 1 + bi.length + 2) hcatch (by omega)
            (by simpa [Nat.add_assoc] using ih)
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using this
        · simp [hle, AsmPost]
      | .halt r, ⟨n, hn, h⟩ => exact ⟨1 + n, by omega, pstepsTo_trans s1 h⟩
      | .fault, _ => trivial

/-- The assembler's correctness. -/
public theorem asm_correct {E : Env} (c : Code) (hl : LeavesOK E c)
    {lits : Array Lit} {base : Nat} {lits' : Array Lit} {code : List Instr}
    (ha : asm lits base c = .ok (lits', code)) (hcode : CodeAt E.prog base code)
    (hpre : lits'.toList <+: E.lits.toList)
    (inTry : Bool) (H : Option (Nat × Nat)) (hH : H.isSome = inTry) (f : Frame) :
    AsmPost E base code.length H f (c.exec E.req E.es inTry f) := by
  simp only [asm] at ha
  obtain ⟨⟨l, tbl, d, body⟩, h₁, ha⟩ := except_bind_ok_iff.1 ha
  simp only [Except.ok.injEq, Prod.mk.injEq] at ha
  obtain ⟨rfl, rfl⟩ := ha
  exact asm_of_X h₁ hcode hpre (fun hc => asmX_correct c hl h₁ hc hpre) inTry H hH f

/-! ### The assembler succeeds -/

/-- Every expression of `c` compiles, from any literal table and index. -/
public def LeavesCompile : Code → Prop
  | .expr m   => ∀ (lits : Array Lit) (base : Nat), ∃ lits' code, compileAtL lits base m = .ok (lits', code)
  | .seq a b    => LeavesCompile a ∧ LeavesCompile b
  | .cond t e   => LeavesCompile t ∧ LeavesCompile e
  | .guard m t => (∀ (lits : Array Lit) (base : Nat), ∃ lits' code, compileAtL lits base m = .ok (lits', code)) ∧
      LeavesCompile t
  | .typeIs _ _ t e => LeavesCompile t ∧ LeavesCompile e
  | .uidIn _ _ t e => LeavesCompile t ∧ LeavesCompile e
  | .handle b h => LeavesCompile b ∧ LeavesCompile h
  | _           => True

/-- The assembler fails only where an expression does not compile. -/
public theorem asmX_total : ∀ (c : Code), LeavesCompile c →
    ∀ (lits : Array Lit) (b : Nat), ∃ lits' tbl d body, asmX lits b c = .ok (lits', tbl, d, body)
  | .expr m, h, lits, b => by
    obtain ⟨l, ci, hc⟩ := h lits b
    have hc : compileExpr lits b m = .ok (l, ci) := hc
    exact ⟨l, [], b, ci, by simp [asmX, hc, bind, Except.bind]⟩
  | .actionEq _, _, _, _ | .lit _, _, _, _ | .pick _, _, _, _ | .setRes _, _, _, _
  | .setErr _, _, _, _ | .halt, _, _, _ | .skip, _, _, _ => ⟨_, _, _, _, rfl⟩
  | .seq a b, ⟨ha, hb⟩, lits, base => by
    obtain ⟨l₁, t₁, d₁, b₁, h₁⟩ := asmX_total a ha lits (base + headLen a)
    obtain ⟨l₂, t₂, d₂, b₂, h₂⟩ :=
      asmX_total b hb l₁ (base + (withHead l₁ a t₁ d₁ b₁).length + headLen b)
    simp [asmX, h₁, h₂, bind, Except.bind]
  | .guard m t, ⟨hm, ht⟩, lits, base => by
    obtain ⟨l, ci, hc⟩ := hm lits base
    have hc : compileExpr lits base m = .ok (l, ci) := hc
    obtain ⟨l₂, t₂, d₂, b₂, h₂⟩ := asmX_total t ht l (base + ci.length + 1 + headLen t)
    simp [asmX, hc, h₂, bind, Except.bind]
  | .typeIs _ _ t e, ⟨ht, he⟩, lits, base => by
    obtain ⟨l₁, t₁, d₁, b₁, h₁⟩ := asmX_total t ht lits (base + 3 + headLen t)
    obtain ⟨l₂, t₂, d₂, b₂, h₂⟩ :=
      asmX_total e he l₁ (base + 3 + (withHead l₁ t t₁ d₁ b₁).length + 1 + headLen e)
    simp [asmX, h₁, h₂, bind, Except.bind]
  | .cond t e, ⟨ht, he⟩, lits, base => by
    obtain ⟨l₁, t₁, d₁, b₁, h₁⟩ := asmX_total t ht lits (base + 1 + headLen t)
    obtain ⟨l₂, t₂, d₂, b₂, h₂⟩ :=
      asmX_total e he l₁ (base + 1 + (withHead l₁ t t₁ d₁ b₁).length + 1 + headLen e)
    simp [asmX, h₁, h₂, bind, Except.bind]
  | .uidIn v us t e, ⟨ht, he⟩, lits, base => by
    obtain ⟨l₁, t₁, d₁, b₁, h₁⟩ := asmX_total t ht (internUids lits us).1 (base + headLen t)
    by_cases hj : (headVar e == some v) = true
    · obtain ⟨l₂, t₂, d₂, b₂, h₂⟩ :=
        asmX_total e he l₁ (base + (withHead l₁ t t₁ d₁ b₁).length + 1)
      simp [asmX, h₁, h₂, hj, bind, Except.bind]
    · obtain ⟨l₂, t₂, d₂, b₂, h₂⟩ :=
        asmX_total e he l₁ (base + (withHead l₁ t t₁ d₁ b₁).length + 1 + headLen e)
      simp [asmX, h₁, h₂, hj, bind, Except.bind]
  | .handle b hd, ⟨hb, hh⟩, lits, base => by
    obtain ⟨l₁, t₁, d₁, b₁, h₁⟩ := asmX_total b hb lits (base + 1 + headLen b)
    obtain ⟨l₂, t₂, d₂, b₂, h₂⟩ :=
      asmX_total hd hh l₁ (base + 1 + (withHead l₁ b t₁ d₁ b₁).length + 2 + headLen hd)
    simp [asmX, h₁, h₂, bind, Except.bind]

public theorem asm_total (c : Code) (h : LeavesCompile c) (lits : Array Lit) (base : Nat) :
    ∃ lits' code, asm lits base c = .ok (lits', code) := by
  obtain ⟨l, t, d, b, hx⟩ := asmX_total c h lits (base + headLen c)
  exact ⟨l, withHead l c t d b, by simp [asm, hx, bind, Except.bind]⟩

/-- `assemble` succeeds when every expression compiles. -/
public theorem assemble_total {c : Code} (h : LeavesCompile c) (nres : Nat) :
    ∃ cp, assemble nres c = .ok cp := by
  obtain ⟨lits, code, hc⟩ := asm_total c h #[] 0
  exact ⟨{ instrs := code.toArray, lits, nres }, by simp [assemble, hc, bind, Except.bind]⟩

/-- The initial frame of a program with `nres` result slots. -/
@[expose] public def Frame.init (nres : Nat) : Frame := { stack := [], res := Array.replicate nres 0, err := 0 }

/-- A whole program: if the code halts with slots `r` from the initial frame,
    the assembled program halts with `r` from the initial state, within as
    many steps as it has instructions. -/
public theorem assemble_correct {c : Code} {nres : Nat} {cp : CompiledProg}
    (ha : assemble nres c = .ok cp) (req : Request) (es : Entities)
    (hl : LeavesOK (Env.ofProg cp req es) c) {r : Array UInt8}
    (hr : c.exec req es false (Frame.init nres) = .error (.halt r)) (fuel : Nat)
    (hf : cp.instrs.size ≤ fuel) :
    prun fuel cp req es = .done r := by
  simp only [assemble] at ha
  obtain ⟨⟨lits, code⟩, h₁, ha⟩ := except_bind_ok_iff.1 ha
  simp only [Except.ok.injEq] at ha
  subst ha
  have hc := asm_correct (E := Env.ofProg { instrs := code.toArray, lits, nres } req es) c hl h₁
    (CodeAt_toArray code) (List.prefix_refl _) false none rfl (Frame.init nres)
  have he : (Env.ofProg { instrs := code.toArray, lits, nres } req es).req = req := rfl
  have he' : (Env.ofProg { instrs := code.toArray, lits, nres } req es).es = es := rfl
  rw [he, he', hr] at hc
  obtain ⟨n, hn, h⟩ := hc
  have hsz : code.toArray.size = code.length := by simp
  simp only [prun]
  rw [show fuel = n + (fuel - n) by simp at hf; omega]
  exact pexec_of_pstepsTo_halt _ (by simpa [Frame.state, Frame.init, PState.init] using h)

end Cedarc.IR