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

import KernelProofs.ProgRun

/-!
# Slicing: the abstract rewrite step

Design `docs/SLICING_DESIGN.md` §7.3, `SliceAbs`. Statements about
`ProgSem.pexec` only (the program machine of the specification), no Aeneas terms.

* `pexec_mono`: a run that finishes within `n` steps gives the same outcome with more fuel.
* `AbsRewrite fx P req0 E E1`: `E1` is `E` where some instructions are replaced by a `jmp`: a
  window `ldvar v; pshuid l; eq; jmpfal t` on a fixed variable whose fixed UID differs from the
  literal; an `in` window `ldvar v; pshuid l; mem; jmpfal t`, or its set form
  `ldvar v; pshuid l1; ..; pshuid ln; mkset n; mem; jmpfal t`, on a fixed variable where no
  literal is the fixed UID or satisfies `P v`; or a `jmpact` table jump on a fixed variable; in
  each case to the target the unrewritten code reaches; or a constant branch `pushbool c; jmpfal t`
  (or `jmptru t`), to the instruction that the branch goes on to for `c`.
* `rewrite_sim`: on a request that agrees with the fixed one, and whose entities give the entity of
  each fixed variable no ancestor among the literals outside `P v`, a run of `E` that finishes
  within `n` steps is reproduced by `E1` at the same fuel.

`fx` is a predicate on variables (the main crate's `SliceFix` is an instance). `P v` is the set
of pinned ancestors of the fixed variable `v` (`SliceLink.PinP`; every UID when the slice has no
pinned hierarchy, so that no `in` window is rewritten).
-/

open Cedar.Spec
open Cedarx
open Cedarx.InstrSem
open Cedarx.ProgSem

namespace KernelProofs.SliceAbs

/-- More fuel does not change a finished run. -/
theorem pexec_mono (E : Env) :
    ∀ (n k : Nat) (s : PState), pexec n E s ≠ .outOfFuel → pexec (n + k) E s = pexec n E s := by
  intro n
  induction n with
  | zero => intro k s h; simp [pexec] at h
  | succ n ih =>
    intro k s h
    rw [show n + 1 + k = (n + k) + 1 by omega]
    simp only [pexec] at h ⊢
    split
    · next s' hs => rw [hs] at h; simp only at h; exact ih k s' h
    · rfl

theorem pexec_mono' (E : Env) {n m : Nat} (hnm : n ≤ m) (s : PState)
    (h : pexec n E s ≠ .outOfFuel) : pexec m E s = pexec n E s := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hnm
  exact pexec_mono E n k s h

/-- The value of a UID. -/
abbrev uidV (u : EntityUID) : Value := .prim (.entityUID u)

/-- The `in` window at `i` of `E`: `ldvar v`, a push of each UID of `us` (one or more), then
    `mem; jmpfal t` when `us` has one element, or `mkset |us|; mem; jmpfal t`. -/
def InWin (E : Env) (i : Nat) (v : Var) (us : List EntityUID) (t : Nat) : Prop :=
  us ≠ [] ∧ E.prog[i]? = some (.loadVar v) ∧
  (∀ k (hk : k < us.length), ∃ l, E.prog[i + 1 + k]? = some (.pushUid l) ∧
    E.lits[l]? = some (.uid us[k])) ∧
  ((us.length = 1 ∧ E.prog[i + 2]? = some .mem ∧ E.prog[i + 3]? = some (.jmpIfFalse t)) ∨
   (E.prog[i + us.length + 1]? = some (.mkSet us.length) ∧ E.prog[i + us.length + 2]? = some .mem ∧
    E.prog[i + us.length + 3]? = some (.jmpIfFalse t)))

/-- Where `pushbool c; j` at `i` goes on, when `j` is a conditional jump: the target if the branch
    is taken for `c`, otherwise `i + 2`. -/
def foldTo (c : Bool) (i : Nat) : Instr → Option Nat
  | .jmpIfFalse t => some (if c then i + 2 else t)
  | .jmpIfTrue t => some (if c then t else i + 2)
  | _ => none

/-- `E1` is `E` with some instructions replaced by a `jmp`, for the fixed variables `fx` of the
    request `req0` and the pinned ancestors `P`. -/
structure AbsRewrite (fx : Var → Prop) (P : Var → EntityUID → Prop) (req0 : Request) (E E1 : Env) :
    Prop where
  lits : E1.lits = E.lits
  req  : E1.req = E.req
  es   : E1.es = E.es
  size : E1.prog.size = E.prog.size
  at_  : ∀ i, E1.prog[i]? = E.prog[i]? ∨
    (∃ v a0 l u t, fx v ∧ varUid req0 v = some a0 ∧ E.lits[l]? = some (.uid u) ∧ a0 ≠ u ∧
      E.prog[i]? = some (.loadVar v) ∧ E.prog[i + 1]? = some (.pushUid l) ∧
      E.prog[i + 2]? = some .eq ∧ E.prog[i + 3]? = some (.jmpIfFalse t) ∧
      E1.prog[i]? = some (.jmp t)) ∨
    (∃ v a0 tbl d t, fx v ∧ varUid req0 v = some a0 ∧ actTarget E.lits a0 tbl d = some t ∧
      E.prog[i]? = some (.jmpAct v tbl d) ∧ E1.prog[i]? = some (.jmp t)) ∨
    (∃ v a0 us t, fx v ∧ varUid req0 v = some a0 ∧ (∀ u ∈ us, a0 ≠ u ∧ ¬ P v u) ∧
      InWin E i v us t ∧ E1.prog[i]? = some (.jmp t)) ∨
    (∃ c j t, E.prog[i]? = some (.pushBool c) ∧ E.prog[i + 1]? = some j ∧ foldTo c i j = some t ∧
      E1.prog[i]? = some (.jmp t))

/-- The request agrees with the fixed one on the fixed variables. -/
def Agrees (fx : Var → Prop) (req0 req : Request) : Prop :=
  ∀ v, fx v → varUid req v = varUid req0 v

theorem pstepI_prog {E : Env} (q : Array Instr) (s : PState) (i : Instr) :
    pstepI { E with prog := q } s i = pstepI E s i := by
  cases i <;> rfl

theorem varValue_of_uid {req : Request} {v : Var} {a : EntityUID} (h : varUid req v = some a) :
    varValue req v = .prim (.entityUID a) := by
  cases v <;> simp [varUid, varValue] at h ⊢ <;> rw [← h]

theorem pexec_zero (E : Env) (s : PState) : pexec 0 E s = .outOfFuel := rfl

/-- The state after an instruction that pushes `v` and falls through. -/
def pushed (s : PState) (v : Value) : PState :=
  { s with pc := s.pc + 1, stack := v :: s.stack }

theorem pstep_loadVar {E : Env} {s : PState} {v : Var} {a : EntityUID}
    (h : E.prog[s.pc]? = some (.loadVar v)) (hv : varUid E.req v = some a) :
    pstep E s = .next (pushed s (.prim (.entityUID a))) := by
  have := varValue_of_uid hv
  simp [pstep, h, pstepI, lift, exec1, push, this, pushed]

theorem pstep_pushUid {E : Env} {s : PState} {l : Nat} {u : EntityUID}
    (h : E.prog[s.pc]? = some (.pushUid l)) (hl : E.lits[l]? = some (.uid u)) :
    pstep E s = .next (pushed s (.prim (.entityUID u))) := by
  simp [pstep, h, pstepI, lift, exec1, push, pushLit, uidLit, hl, pushed]

theorem pstep_eq_ne {E : Env} {s : PState} {a u : EntityUID} {rest : List Value}
    (h : E.prog[s.pc]? = some .eq) (hs : s.stack = .prim (.entityUID u) :: .prim (.entityUID a) :: rest)
    (hne : a ≠ u) :
    pstep E s = .next { s with pc := s.pc + 1, stack := .prim (.bool false) :: rest } := by
  have hb : (Value.prim (.entityUID a) == Value.prim (.entityUID u)) = false := by simp [hne]
  simp [pstep, h, pstepI, lift, exec1, binary, hs, finish, Cedar.Spec.apply₂, hb, erase]

theorem pstep_jmpIfFalse {E : Env} {s : PState} {t : Nat} {rest : List Value}
    (h : E.prog[s.pc]? = some (.jmpIfFalse t)) (hs : s.stack = .prim (.bool false) :: rest) :
    pstep E s = .next { s with pc := t, stack := rest } := by
  simp [pstep, h, pstepI, lift, exec1, jumpIf, hs]

theorem pstep_jmp {E : Env} {s : PState} {t : Nat} (h : E.prog[s.pc]? = some (.jmp t)) :
    pstep E s = .next { s with pc := t } := by
  simp [pstep, h, pstepI, lift, exec1]

theorem pstep_jmpAct {E : Env} {s : PState} {v : Var} {d t : Nat} {a : EntityUID}
    {tb : List (Nat × Nat)}
    (h : E.prog[s.pc]? = some (.jmpAct v tb d)) (hv : varUid E.req v = some a)
    (ht : actTarget E.lits a tb d = some t) :
    pstep E s = .next { s with pc := t } := by
  simp [pstep, h, pstepI, lift, exec1, hv, ht]

theorem pstep_pushBool {E : Env} {s : PState} {c : Bool}
    (h : E.prog[s.pc]? = some (.pushBool c)) :
    pstep E s = .next (pushed s (.prim (.bool c))) := by
  simp [pstep, h, pstepI, lift, exec1, push, pushed]

/-- The conditional jump after `pushbool c` takes the branch that `foldTo` gives, and leaves the
    stack as it was. -/
theorem pstep_fold_branch {E : Env} {s : PState} {c : Bool} {j : Instr} {t : Nat}
    (h1 : E.prog[s.pc + 1]? = some j) (hf : foldTo c s.pc j = some t) :
    pstep E (pushed s (.prim (.bool c))) = .next { s with pc := t } := by
  cases j <;> simp only [foldTo, reduceCtorEq, Option.some.injEq] at hf
  case jmpIfFalse t' =>
    subst hf
    cases c <;> simp [pstep, pushed, h1, pstepI, lift, exec1, jumpIf]
  case jmpIfTrue t' =>
    subst hf
    cases c <;> simp [pstep, pushed, h1, pstepI, lift, exec1, jumpIf]

/-- `k` steps of `E` from `s`, each falling through to the next state, end in `s'`. -/
inductive Steps (E : Env) : PState → Nat → PState → Prop
  | refl (s : PState) : Steps E s 0 s
  | step {s s1 : PState} {k : Nat} {s2 : PState} : pstep E s = .next s1 → Steps E s1 k s2 →
      Steps E s (k + 1) s2

theorem Steps.pexec {E : Env} {s s' : PState} {k : Nat} (h : Steps E s k s') :
    ∀ m, ProgSem.pexec (k + m) E s = ProgSem.pexec m E s' := by
  induction h with
  | refl => intro m; simp
  | @step s s1 k s2 h1 _ ih =>
    intro m
    rw [show k + 1 + m = (k + m) + 1 by omega]
    simp only [ProgSem.pexec, h1]
    exact ih m

theorem Steps.short {E : Env} {s s' : PState} {k : Nat} (h : Steps E s k s') :
    ∀ n, n ≤ k → ProgSem.pexec n E s = .outOfFuel := by
  induction h with
  | refl => intro n hn; rw [show n = 0 by omega]; rfl
  | step h1 _ ih =>
    intro n hn
    cases n with
    | zero => rfl
    | succ n => simp only [ProgSem.pexec, h1]; exact ih n (by omega)

theorem Steps.trans {E : Env} {s1 s2 s3 : PState} {k1 k2 : Nat} (h1 : Steps E s1 k1 s2)
    (h2 : Steps E s2 k2 s3) : Steps E s1 (k1 + k2) s3 := by
  induction h1 with
  | refl => simpa using h2
  | @step s s1 k s2 h _ ih => rw [show k + 1 + k2 = (k + k2) + 1 by omega]; exact .step h (ih h2)

theorem Steps.one {E : Env} {s s1 : PState} (h : pstep E s = .next s1) : Steps E s 1 s1 :=
  .step h (.refl _)

/-- A run of pushes of the UIDs `us` from `s`. -/
theorem steps_pushes {E : Env} (us : List EntityUID) :
    ∀ (s : PState), (∀ k (hk : k < us.length), ∃ l, E.prog[s.pc + k]? = some (.pushUid l) ∧
      E.lits[l]? = some (.uid us[k])) →
    Steps E s us.length { s with pc := s.pc + us.length, stack := (us.map uidV).reverse ++ s.stack } := by
  induction us with
  | nil => intro s _; simpa using Steps.refl s
  | cons u us ih =>
    intro s h
    obtain ⟨l, hl, hlit⟩ := h 0 (by simp)
    have e0 := pstep_pushUid (E := E) (s := s) (by simpa using hl) (by simpa using hlit)
    have h' := ih (pushed s (.prim (.entityUID u))) (fun k hk => by
      obtain ⟨l', h1, h2⟩ := h (k + 1) (by simp; omega)
      exact ⟨l', by simpa [pushed, Nat.add_assoc, Nat.add_comm 1 k] using h1, by simpa using h2⟩)
    have := Steps.step e0 h'
    simp only [List.length_cons]
    convert this using 2 <;> simp [pushed, Nat.add_assoc, Nat.add_comm 1]

theorem pstep_mkSet {E : Env} {s : PState} {vs rest : List Value}
    (h : E.prog[s.pc]? = some (.mkSet vs.length)) (hs : s.stack = vs.reverse ++ rest) :
    pstep E s = .next { s with pc := s.pc + 1, stack := .set (Cedar.Data.Set.make vs) :: rest } := by
  have hp : popN vs.length s.stack = some (vs, rest) := by
    simp [popN, hs, List.take_append_of_le_length, List.drop_append_of_le_length]
  simp [pstep, h, pstepI, lift, exec1, hp]

/-- `inₑ a u` is false when `u` is not `a` and not an ancestor of `a`. -/
theorem inₑ_false {a u : EntityUID} {es : Entities} (hne : a ≠ u)
    (hna : u ∉ es.ancestorsOrEmpty a) : inₑ a u es = false := by
  have h1 : (a == u) = false := by simp [hne]
  have h2 : (es.ancestorsOrEmpty a).contains u = false := by
    cases h : (es.ancestorsOrEmpty a).contains u
    · rfl
    · exact absurd (Cedar.Data.Set.contains_prop_bool_equiv.1 h) hna
  simp [inₑ, h1, h2]

theorem mapM_uids : ∀ (L : List Value), (∀ v ∈ L, ∃ u, v = uidV u) →
    ∃ ys, L.mapM Value.asEntityUID = .ok ys ∧ ∀ y ∈ ys, uidV y ∈ L
  | [], _ => ⟨[], rfl, by simp⟩
  | v :: L, h => by
    obtain ⟨u, rfl⟩ := h v (by simp)
    obtain ⟨ys, hy, hm⟩ := mapM_uids L (fun w hw => h w (by simp [hw]))
    refine ⟨u :: ys, ?_, ?_⟩
    · simp [List.mapM_cons, Value.asEntityUID, hy]
    · intro y hy'
      simp only [List.mem_cons] at hy' ⊢
      rcases hy' with rfl | hy'
      · exact .inl rfl
      · exact .inr (hm y hy')

/-- `inₛ a` on the set of the UIDs `us` is false when `inₑ a u` is false for each. -/
theorem inₛ_false {a : EntityUID} {es : Entities} {us : List EntityUID}
    (h : ∀ u ∈ us, inₑ a u es = false) :
    inₛ a (Cedar.Data.Set.make (us.map uidV)) es = .ok (.prim (.bool false)) := by
  have hL : ∀ v ∈ (Cedar.Data.Set.make (us.map uidV)).elts, ∃ u, v = uidV u := by
    intro v hv
    have : v ∈ us.map uidV := by
      rw [← Cedar.Data.Set.mem_make, ← Cedar.Data.Set.mem_elts_iff_mem_set]; exact hv
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 this
    exact ⟨u, rfl⟩
  obtain ⟨ys, hy, hm⟩ := mapM_uids _ hL
  have hf : ys.any (inₑ a · es) = false := by
    rw [List.any_eq_false]
    intro y hy'
    have h1 := hm y hy'
    rw [Cedar.Data.Set.mem_elts_iff_mem_set, Cedar.Data.Set.mem_make] at h1
    obtain ⟨u, hu, hu'⟩ := List.mem_map.1 h1
    have : u = y := by simpa [uidV] using hu'
    subst this
    simp [h u hu]
  simp only [inₛ, Cedar.Data.Set.mapOrErr_eq_match, hy]
  simp [Cedar.Data.Set.any_make, hf]

theorem pstep_mem_false {E : Env} {s : PState} {v2 : Value} {a : EntityUID} {rest : List Value}
    (h : E.prog[s.pc]? = some .mem) (hs : s.stack = v2 :: .prim (.entityUID a) :: rest)
    (hv : Cedar.Spec.apply₂ .mem (.prim (.entityUID a)) v2 E.es = .ok (.prim (.bool false))) :
    pstep E s = .next { s with pc := s.pc + 1, stack := .prim (.bool false) :: rest } := by
  simp [pstep, h, pstepI, lift, exec1, binary, hs, finish, hv, erase]

/-- The `in` window runs to its jump target. -/
theorem inWin_steps {E : Env} {s : PState} {v : Var} {a0 : EntityUID} {us : List EntityUID} {t : Nat}
    (hw : InWin E s.pc v us t) (hva : varUid E.req v = some a0)
    (hin : ∀ u ∈ us, inₑ a0 u E.es = false) :
    ∃ k, 0 < k ∧ Steps E s k { s with pc := t } := by
  obtain ⟨hne, h0, hpush, hshape⟩ := hw
  let s1 := pushed s (.prim (.entityUID a0))
  have e0 : Steps E s 1 s1 := Steps.one (pstep_loadVar h0 hva)
  let s2 : PState := { s1 with pc := s1.pc + us.length, stack := (us.map uidV).reverse ++ s1.stack }
  have e1 : Steps E s1 us.length s2 := steps_pushes us s1 (fun k hk => by
    obtain ⟨l, h1, h2⟩ := hpush k hk
    exact ⟨l, by simpa [s1, pushed] using h1, h2⟩)
  rcases hshape with ⟨hl1, h2, h3⟩ | ⟨h2, h3, h4⟩
  · obtain ⟨g, rfl⟩ : ∃ g, us = [g] := by
      match us, hl1 with
      | [g], _ => exact ⟨g, rfl⟩
    have hg := hin g (by simp)
    let s3 : PState := { s2 with pc := s2.pc + 1, stack := .prim (.bool false) :: s.stack }
    have e2 : Steps E s2 1 s3 := Steps.one (pstep_mem_false (a := a0) (v2 := uidV g)
      (by simpa [s2, s1, pushed, Nat.add_assoc] using h2) (by simp [s2, s1, pushed])
      (by simp [Cedar.Spec.apply₂, uidV, hg]))
    have e3 : Steps E s3 1 { s with pc := t } := by
      have := pstep_jmpIfFalse (E := E) (s := s3) (rest := s.stack)
        (by simpa [s3, s2, s1, pushed, Nat.add_assoc] using h3) rfl
      exact Steps.one this
    exact ⟨_, by omega, ((e0.trans e1).trans e2).trans e3⟩
  · let s3 : PState :=
      { s2 with pc := s2.pc + 1, stack := .set (Cedar.Data.Set.make (us.map uidV)) :: .prim (.entityUID a0) :: s.stack }
    have e2 : Steps E s2 1 s3 := Steps.one (by
      have := pstep_mkSet (E := E) (s := s2) (vs := us.map uidV)
        (rest := .prim (.entityUID a0) :: s.stack)
        (by simpa [s2, s1, pushed, Nat.add_assoc, Nat.add_comm 1] using h2) (by simp [s2, s1, pushed])
      exact this)
    let s4 : PState := { s3 with pc := s3.pc + 1, stack := .prim (.bool false) :: s.stack }
    have e3 : Steps E s3 1 s4 := Steps.one (pstep_mem_false (a := a0)
      (by simpa [s3, s2, s1, pushed, Nat.add_assoc, Nat.add_comm 1] using h3) rfl
      (by simp only [Cedar.Spec.apply₂]; exact inₛ_false hin))
    have e4 : Steps E s4 1 { s with pc := t } := by
      have := pstep_jmpIfFalse (E := E) (s := s4) (rest := s.stack)
        (by simpa [s4, s3, s2, s1, pushed, Nat.add_assoc, Nat.add_comm 1] using h4) rfl
      exact Steps.one this
    exact ⟨_, by omega, (((e0.trans e1).trans e2).trans e3).trans e4⟩

/-- On a request that agrees with the fixed one, and whose entities give the entity of a fixed
    variable `v` no ancestor among the UID literals outside `P v`, a run of `E` that finishes within
    `n` steps is reproduced by `E1` with the same fuel. -/
theorem rewrite_sim {fx : Var → Prop} {P : Var → EntityUID → Prop} {req0 : Request} {E E1 : Env}
    (hr : AbsRewrite fx P req0 E E1) {req : Request} (hag : Agrees fx req0 req)
    (hE : E.req = req)
    (hpin : ∀ v a (l : Nat) u, fx v → varUid req v = some a → E.lits[l]? = some (Lit.uid u) → ¬ P v u →
      u ∉ E.es.ancestorsOrEmpty a) :
    ∀ (n : Nat) (s : PState), pexec n E s ≠ .outOfFuel → pexec n E1 s = pexec n E s := by
  have hE1 : E1 = { E with prog := E1.prog } := by
    have h1 := hr.lits; have h2 := hr.req; have h3 := hr.es
    cases E1; cases E; simp_all
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s hn
    cases n with
    | zero => exact absurd rfl hn
    | succ n =>
      rcases hr.at_ s.pc with h | ⟨v, a0, l, u, t, hfx, hv0, hl, hne, h0, h1, h2, h3, h4⟩ |
          ⟨v, a0, tbl, d, t, hfx, hv0, ht, h0, h4⟩ | ⟨v, a0, us, t, hfx, hv0, hus, hw, h4⟩ |
          ⟨c, j, t, h0, h1, hf, h4⟩
      · -- same instruction
        have hs : pstep E1 s = pstep E s := by
          unfold pstep
          rw [h]
          cases E.prog[s.pc]? with
          | none => rfl
          | some i => simp only; rw [hE1, pstepI_prog]
        simp only [pexec] at hn ⊢
        rw [hs]
        split
        · next s' hs' =>
          rw [hs'] at hn; simp only at hn
          exact ih n (by omega) s' hn
        · rfl
      · -- window: four steps of E, one of E1
        have hva : varUid E.req v = some a0 := by rw [hE, hag v hfx]; exact hv0
        let s1 := pushed s (.prim (.entityUID a0))
        let s2 := pushed s1 (.prim (.entityUID u))
        let s3 : PState := { s2 with pc := s2.pc + 1, stack := .prim (.bool false) :: s.stack }
        have e0 : pstep E s = .next s1 := pstep_loadVar h0 hva
        have e1 : pstep E s1 = .next s2 := pstep_pushUid (by simpa [s1, pushed] using h1) hl
        have e2 : pstep E s2 = .next s3 :=
          pstep_eq_ne (by simpa [s2, s1, pushed] using h2) (by simp [s2, s1, pushed]) hne
        have e3 : pstep E s3 = .next { s with pc := t } := by
          have := pstep_jmpIfFalse (E := E) (s := s3) (rest := s.stack)
            (by simpa [s3, s2, s1, pushed, Nat.add_assoc] using h3) rfl
          rw [this]; rfl
        have e4 := pstep_jmp (E := E1) (s := s) h4
        rcases Nat.lt_or_ge n 3 with hlt | hge
        · exfalso; apply hn
          rcases (show n = 0 ∨ n = 1 ∨ n = 2 by omega) with rfl | rfl | rfl <;>
            simp [pexec, e0, e1, e2]
        · obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
          have hE4 : pexec (m + 3 + 1) E s = pexec m E { s with pc := t } := by
            simp only [pexec, e0, e1, e2, e3]
          rw [hE4] at hn ⊢
          rw [show m + 3 + 1 = (m + 3) + 1 from rfl, pexec, e4]
          simp only
          rw [pexec_mono' E1 (by omega : m ≤ m + 3) _ (by rw [ih m (by omega) _ hn]; exact hn)]
          exact ih m (by omega) _ hn
      · -- table jump: one step each
        have hva : varUid E.req v = some a0 := by rw [hE, hag v hfx]; exact hv0
        have e0 := pstep_jmpAct h0 hva ht
        have e1 := pstep_jmp (E := E1) (s := s) h4
        simp only [pexec] at hn ⊢
        rw [e0] at hn ⊢
        rw [e1]
        exact ih n (by omega) _ hn
      · -- `in` window: several steps of E, one of E1
        have hva : varUid E.req v = some a0 := by rw [hE, hag v hfx]; exact hv0
        have hin : ∀ u ∈ us, inₑ a0 u E.es = false := by
          intro u hu
          obtain ⟨hne, hnp⟩ := hus u hu
          obtain ⟨-, -, hpush, -⟩ := hw
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
          obtain ⟨l, -, hl⟩ := hpush k hk
          exact inₑ_false hne (hpin v a0 l _ hfx (by rw [← hE]; exact hva) hl hnp)
        obtain ⟨k, hk0, hk⟩ := inWin_steps hw hva hin
        have e4 := pstep_jmp (E := E1) (s := s) h4
        rcases Nat.lt_or_ge n k with hlt | hge
        · exact absurd (hk.short (n + 1) (by omega)) hn
        · have hm : k + (n + 1 - k) = n + 1 := by omega
          have hE' : pexec (n + 1) E s = pexec (n + 1 - k) E { s with pc := t } := by
            have := hk.pexec (n + 1 - k); rwa [hm] at this
          rw [hE'] at hn ⊢
          simp only [pexec, e4]
          rw [pexec_mono' E1 (by omega : n + 1 - k ≤ n) _
            (by rw [ih (n + 1 - k) (by omega) _ hn]; exact hn)]
          exact ih (n + 1 - k) (by omega) _ hn
      · -- constant branch: two steps of E, one of E1
        have e0 := pstep_pushBool (E := E) (s := s) h0
        have e1 := pstep_fold_branch (E := E) (s := s) h1 hf
        have e4 := pstep_jmp (E := E1) (s := s) h4
        cases n with
        | zero => exfalso; apply hn; simp [pexec, e0]
        | succ m =>
          have hE2 : pexec (m + 1 + 1) E s = pexec m E { s with pc := t } := by
            simp only [pexec, e0, e1]
          rw [hE2] at hn ⊢
          rw [pexec, e4]
          simp only
          rw [pexec_mono' E1 (by omega : m ≤ m + 1) _ (by rw [ih m (by omega) _ hn]; exact hn)]
          exact ih m (by omega) _ hn

/-! ### Compaction -/

/-- An instruction with its jump targets mapped through `nc` and its result slot through `rk`. -/
def retI (nc rk : Nat → Nat) : Instr → Instr
  | .jmp t => .jmp (nc t)
  | .jmpIfFalse t => .jmpIfFalse (nc t)
  | .jmpIfTrue t => .jmpIfTrue (nc t)
  | .tryBeg t => .tryBeg (nc t)
  | .jmpAct v tbl d => .jmpAct v (tbl.map fun e => (e.1, nc e.2)) (nc d)
  | .setRes k => .setRes (rk k)
  | .setErr k => .setErr (rk k)
  | i => i

/-- `q` is a successor of the instruction `i` at `pc`: a jump target, a handler, a table target, or
    the next instruction. -/
def ISucc (pc : Nat) : Instr → Nat → Prop
  | .jmp t, q => q = t
  | .jmpIfFalse t, q => q = t ∨ q = pc + 1
  | .jmpIfTrue t, q => q = t ∨ q = pc + 1
  | .tryBeg t, q => q = t ∨ q = pc + 1
  | .jmpAct _ tbl d, q => q = d ∨ ∃ e ∈ tbl, q = e.2
  | .ret, _ => False
  | .halt, _ => False
  | .raise _, _ => False
  | _, q => q = pc + 1

/-- `E'` is `E1` restricted to the instructions `R`, renumbered by `nc`, with the result slot `j`
    of `E1` at position `rk j` of `E'` for the slots `U` that a kept instruction writes; `keepL`
    lists them in the order of `E'`. The instructions of `R` that are not copied are the set `Z`:
    each is a `jmp` to a later instruction of `R` with the same image `nc` (no copied instruction
    lies between them), so a state of `E1` at it is related to the state of `E'` that the target is
    related to. -/
structure CompactHyp (E1 E' : Env) (R Z : Nat → Prop) (nc rk : Nat → Nat) (U : Nat → Prop)
    (keepL : List Nat) (nres : Nat) : Prop where
  lits : E'.lits = E1.lits
  req  : E'.req = E1.req
  es   : E'.es = E1.es
  r0   : R 0
  nc0  : nc 0 = 0
  at_  : ∀ k, R k → ¬ Z k → ∃ i, E1.prog[k]? = some i ∧ E'.prog[nc k]? = some (retI nc rk i) ∧
    (∀ q, ISucc k i q → R q) ∧ (∀ j, (i = .setRes j ∨ i = .setErr j) → U j ∧ j < nres)
  zjmp : ∀ k, R k → Z k → ∃ t, E1.prog[k]? = some (.jmp t) ∧ R t ∧ nc k = nc t
  next : ∀ k, R k → ¬ Z k → R (k + 1) → nc (k + 1) = nc k + 1
  rk   : ∀ j, U j → j < nres → rk j < keepL.length ∧ keepL[rk j]! = j
  nodup : keepL.Nodup
  keepU : ∀ x ∈ keepL, U x ∧ x < nres

/-- The result slots of a state of `E1` and of `E'`. -/
def ResRel (U : Nat → Prop) (keepL : List Nat) (nres : Nat) (r r' : Array UInt8) : Prop :=
  r.size = nres ∧ r'.size = keepL.length ∧ (∀ j < keepL.length, r'[j]! = r[keepL[j]!]!) ∧
    ∀ k < nres, ¬ U k → r[k]! = 0

/-- A state of `E1` and the state of `E'` it stands for. -/
structure CRel (R : Nat → Prop) (nc : Nat → Nat) (U : Nat → Prop) (keepL : List Nat) (nres : Nat)
    (s s' : PState) : Prop where
  pc    : R s.pc
  pc'   : s'.pc = nc s.pc
  stack : s'.stack = s.stack
  err   : s'.err = s.err
  hnd   : s'.hnd = s.hnd.map (fun x => (nc x.1, x.2))
  hndR  : ∀ t h, s.hnd = some (t, h) → R t
  res   : ResRel U keepL nres s.res s'.res

/-- The outcome of `E1` and the outcome of `E'`. -/
def ORel (U : Nat → Prop) (keepL : List Nat) (nres : Nat) : POut → POut → Prop
  | .done r, .done r' => ResRel U keepL nres r r'
  | .done _, _ => False
  | o, o' => o' = o

theorem actTarget_map (lits : Array Lit) (a : EntityUID) (nc : Nat → Nat) :
    ∀ (tbl : List (Nat × Nat)) (d : Nat),
      actTarget lits a (tbl.map fun e => (e.1, nc e.2)) (nc d) = (actTarget lits a tbl d).map nc
  | [], d => rfl
  | (l, t) :: tbl, d => by
    simp only [List.map_cons, actTarget]
    split
    · split <;> simp [actTarget_map lits a nc tbl d]
    · rfl

theorem actTarget_succ {lits : Array Lit} {a : EntityUID} :
    ∀ {tbl : List (Nat × Nat)} {d t : Nat}, actTarget lits a tbl d = some t →
      t = d ∨ ∃ e ∈ tbl, t = e.2
  | [], d, t, h => by simp [actTarget] at h; exact .inl h.symm
  | (l, t') :: tbl, d, t, h => by
    simp only [actTarget] at h
    split at h
    · split at h
      · cases h; exact .inr ⟨(l, t'), by simp, rfl⟩
      · rcases actTarget_succ h with h | ⟨e, he, h⟩
        · exact .inl h
        · exact .inr ⟨e, by simp [he], h⟩
    · cases h

/-- Two results of an expression-level instruction that does not jump: the same, with the
    program counters `pc` and `q`. -/
def Shift (pc q : Nat) : StepResult → StepResult → Prop
  | .next a, .next b => a.pc = pc + 1 ∧ b.pc = q + 1 ∧ b.stack = a.stack
  | .halt o, .halt o' => o' = o
  | _, _ => False

/-- An instruction that `exec1` executes and that does not jump. -/
def Plain : Instr → Prop
  | .jmp _ | .jmpIfFalse _ | .jmpIfTrue _ | .jmpAct _ _ _ => False
  | .setRes _ | .setErr _ | .tryBeg _ | .tryEnd | .pick _ | .halt => False
  | _ => True

theorem finish_shift (pc q : Nat) (st : List Value) (rest : List Value) (r : Cedar.Spec.Result Value) :
    Shift pc q (finish ⟨pc, st⟩ rest r) (finish ⟨q, st⟩ rest r) := by
  unfold finish; split <;> simp [Shift]

theorem exec1_shift (env env' : Env) (hl : env'.lits = env.lits) (hr : env'.req = env.req)
    (he : env'.es = env.es) (i : Instr) (hp : Plain i) (pc q : Nat) (st : List Value) :
    Shift pc q (exec1 env ⟨pc, st⟩ i) (exec1 env' ⟨q, st⟩ i) := by
  cases i <;> simp only [Plain] at hp <;>
    simp only [exec1, push, pushLit, unary, binary, hl, hr, he]
  all_goals first
    | (simp [Shift]; done)
    | (split <;> simp [Shift]; done)
    | (split <;> first | exact finish_shift .. | simp [Shift]; done)
    | skip

theorem retI_plain (nc rk : Nat → Nat) {i : Instr} (h : Plain i) : retI nc rk i = i := by
  cases i <;> simp_all [Plain, retI]

theorem isucc_plain {pc : Nat} {i : Instr} (h : Plain i) (hr : i ≠ .ret) (hx : ∀ e, i ≠ .raise e) :
    ISucc pc i (pc + 1) := by
  cases i <;> simp_all [Plain, ISucc]

section
variable {E1 E' : Env} {R Z : Nat → Prop} {nc rk : Nat → Nat} {U : Nat → Prop} {keepL : List Nat}
  {nres : Nat}

/-- One step of the result after a related step. -/
def SRel (R : Nat → Prop) (nc : Nat → Nat) (U : Nat → Prop) (keepL : List Nat) (nres : Nat) :
    PStep → PStep → Prop
  | .next t, .next t' => CRel R nc U keepL nres t t'
  | .halt o, .halt o' => ORel U keepL nres o o'
  | _, _ => False

theorem raise_rel {s s' : PState} (hs : CRel R nc U keepL nres s s') (e : Error) :
    SRel R nc U keepL nres (raise s e) (raise s' e) := by
  unfold raise
  rw [hs.hnd]
  cases hh : s.hnd with
  | none => simp [SRel, ORel]
  | some x =>
    obtain ⟨t, h⟩ := x
    simp only [Option.map_some, hs.stack]
    split
    · exact ⟨hs.hndR t h hh, rfl, rfl, by simp [hs.err], rfl, by simp, hs.res⟩
    · simp [SRel, ORel]

theorem set_res_rel {r r' : Array UInt8} (hr : ResRel U keepL nres r r') (hk : CompactHyp E1 E' R Z nc rk U keepL nres)
    {j : Nat} (hu : U j) (hj : j < nres) (b : UInt8) :
    ResRel U keepL nres (r.set! j b) (r'.set! (rk j) b) := by
  obtain ⟨h1, h2, h3, h4⟩ := hr
  obtain ⟨hr1, hr2⟩ := hk.rk j hu hj
  refine ⟨by simp [h1], by simp [h2], fun j' hj' => ?_, fun k hk' hnu => ?_⟩
  · have hkj : keepL[j']! < nres := (hk.keepU _ (by simp [getElem!_pos keepL j' hj'])).2
    by_cases he : j' = rk j
    · subst he
      rw [hr2]
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds,
        Array.getElem?_setIfInBounds_self_of_lt (show rk j < r'.size by omega),
        Array.getElem?_setIfInBounds_self_of_lt (show j < r.size by omega)]
    · have hne : keepL[j']! ≠ j := by
        intro e
        apply he
        rw [getElem!_pos keepL j' hj'] at e
        rw [getElem!_pos keepL (rk j) hr1] at hr2
        exact (List.Nodup.getElem_inj_iff hk.nodup).1 (e.trans hr2.symm)
      have := h3 j' hj'
      simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds] at this ⊢
      rw [Array.getElem?_setIfInBounds_ne (Ne.symm he), Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
      exact this
  · have hne : k ≠ j := fun e => hnu (e ▸ hu)
    have := h4 k hk' hnu
    simp only [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, Array.set!_eq_setIfInBounds] at this ⊢
    rw [Array.getElem?_setIfInBounds_ne (Ne.symm hne)]
    exact this

theorem jumpIf_eq {s : State} {w : Bool} {t : Nat} {b : Bool} {rest : List Value}
    (h : s.stack = .prim (.bool b) :: rest) :
    jumpIf s w t = .next { pc := if b == w then t else s.pc + 1, stack := rest } := by
  simp [jumpIf, h]

theorem jumpIf_cases (s : State) (w : Bool) (t : Nat) : jumpIf s w t = .halt .fault ∨
    ∃ b rest, s.stack = .prim (.bool b) :: rest ∧
      jumpIf s w t = .next { pc := if b == w then t else s.pc + 1, stack := rest } := by
  unfold jumpIf
  split
  · next b rest h => exact .inr ⟨b, rest, h, rfl⟩
  · exact .inl rfl

theorem compact_step (hk : CompactHyp E1 E' R Z nc rk U keepL nres) {s s' : PState}
    (hs : CRel R nc U keepL nres s s') (hz : ¬ Z s.pc) :
    SRel R nc U keepL nres (pstep E1 s) (pstep E' s') := by
  obtain ⟨i, hi, hi', hsucc, hslot⟩ := hk.at_ s.pc hs.pc hz
  have hpc' := hs.pc'
  unfold pstep
  rw [hi, hpc', hi']
  simp only
  have nxt : ∀ (t t' : PState), t.pc = s.pc + 1 → t'.pc = s'.pc + 1 → t'.stack = t.stack →
      t'.err = t.err → t'.hnd = t.hnd.map (fun x => (nc x.1, x.2)) → (∀ a b, t.hnd = some (a, b) → R a) →
      ResRel U keepL nres t.res t'.res → ISucc s.pc i (s.pc + 1) →
      CRel R nc U keepL nres t t' := by
    intro t t' e1 e2 e3 e4 e5 e6 e7 hsc
    have hR1 := hsucc _ hsc
    refine ⟨e1 ▸ hR1, ?_, e3, e4, e5, e6, e7⟩
    rw [e2, e1, hpc', hk.next _ hs.pc hz hR1]
  have hjump : ∀ t, ISucc s.pc i t →
      CRel R nc U keepL nres { s with pc := t } { s' with pc := nc t } :=
    fun t ht => ⟨hsucc t ht, rfl, hs.stack, hs.err, hs.hnd, hs.hndR, hs.res⟩
  have hlift : ∀ (r r' : StepResult), Shift s.pc s'.pc r r' → ISucc s.pc i (s.pc + 1) →
      SRel R nc U keepL nres (lift s r) (lift s' r') := by
    intro r r' hsh hsc
    cases r with
    | next a =>
      cases r' with
      | next b =>
        obtain ⟨e1, e2, e3⟩ := hsh
        exact nxt _ _ e1 e2 (by simp [e3]) hs.err hs.hnd hs.hndR hs.res hsc
      | halt _ => exact hsh.elim
    | halt o =>
      cases r' with
      | next _ => exact hsh.elim
      | halt o' =>
        cases hsh
        cases o with
        | ok v => simp [lift, SRel, ORel]
        | err e => exact raise_rel hs e
        | fault => simp [lift, SRel, ORel]
        | outOfFuel => simp [lift, SRel, ORel]
  have hst := hs.stack
  have hrs := hs.res
  cases i with
  | setRes j =>
    obtain ⟨hu, hj⟩ := hslot j (.inl rfl)
    have e1 : j < s.res.size := by rw [hrs.1]; exact hj
    have e2 : rk j < s'.res.size := by rw [hrs.2.1]; exact (hk.rk j hu hj).1
    simp only [retI, pstepI, hst]
    split
    · simp only [e1, e2, ↓reduceIte, SRel]
      exact nxt _ _ rfl rfl rfl hs.err hs.hnd hs.hndR (set_res_rel hrs hk hu hj _) (by simp [ISucc])
    · simp [SRel, ORel]
  | setErr j =>
    obtain ⟨hu, hj⟩ := hslot j (.inr rfl)
    have e1 : j < s.res.size := by rw [hrs.1]; exact hj
    have e2 : rk j < s'.res.size := by rw [hrs.2.1]; exact (hk.rk j hu hj).1
    simp only [retI, pstepI, e1, e2, ↓reduceIte, SRel, hs.err]
    exact nxt _ _ rfl rfl hst rfl hs.hnd hs.hndR (set_res_rel hrs hk hu hj _) (by simp [ISucc])
  | tryBeg t =>
    simp only [retI, pstepI, hs.hnd]
    cases hh : s.hnd with
    | some _ => simp [SRel, ORel]
    | none =>
      simp only [Option.map_none, SRel]
      refine nxt _ _ rfl rfl hst hs.err (by simp [hst]) (fun a b h => ?_) hs.res (by simp [ISucc])
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact hsucc t (by simp [ISucc])
  | tryEnd =>
    simp only [retI, pstepI, SRel]
    exact nxt _ _ rfl rfl hst hs.err rfl (by simp) hs.res (by simp [ISucc])
  | pick d =>
    simp only [retI, pstepI, hst]
    split
    · simp only [SRel]; exact nxt _ _ rfl rfl rfl hs.err hs.hnd hs.hndR hs.res (by simp [ISucc])
    · simp [SRel, ORel]
  | halt => simp only [retI, pstepI, SRel, ORel]; exact hs.res
  | jmp t =>
    simp only [retI, pstepI, lift, exec1, SRel]
    exact ⟨hsucc t rfl, rfl, hst, hs.err, hs.hnd, hs.hndR, hs.res⟩
  | jmpIfFalse t =>
    simp only [retI, pstepI, lift, exec1]
    rcases jumpIf_cases ⟨s.pc, s.stack⟩ false t with h | ⟨b, rest, hsk, h⟩
    · have h' : jumpIf ⟨s'.pc, s'.stack⟩ false (nc t) = .halt .fault := by
        rw [hst]; revert h; unfold jumpIf; split <;> simp
      rw [h, h']; simp [SRel, ORel]
    · have h' := jumpIf_eq (s := ⟨s'.pc, s'.stack⟩) (w := false) (t := nc t) (by rw [hst]; exact hsk)
      rw [h, h']
      simp only [SRel]
      by_cases hb : (b == false) = true
      · simp only [hb, ↓reduceIte]
        exact ⟨hsucc t (.inl rfl), rfl, rfl, hs.err, hs.hnd, hs.hndR, hs.res⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact nxt _ _ rfl rfl rfl hs.err hs.hnd hs.hndR hs.res (by simp [ISucc])
  | jmpIfTrue t =>
    simp only [retI, pstepI, lift, exec1]
    rcases jumpIf_cases ⟨s.pc, s.stack⟩ true t with h | ⟨b, rest, hsk, h⟩
    · have h' : jumpIf ⟨s'.pc, s'.stack⟩ true (nc t) = .halt .fault := by
        rw [hst]; revert h; unfold jumpIf; split <;> simp
      rw [h, h']; simp [SRel, ORel]
    · have h' := jumpIf_eq (s := ⟨s'.pc, s'.stack⟩) (w := true) (t := nc t) (by rw [hst]; exact hsk)
      rw [h, h']
      simp only [SRel]
      by_cases hb : (b == true) = true
      · simp only [hb, ↓reduceIte]
        exact ⟨hsucc t (.inl rfl), rfl, rfl, hs.err, hs.hnd, hs.hndR, hs.res⟩
      · simp only [hb, Bool.false_eq_true, ↓reduceIte]
        exact nxt _ _ rfl rfl rfl hs.err hs.hnd hs.hndR hs.res (by simp [ISucc])
  | jmpAct v tbl d =>
    simp only [retI, pstepI, lift, exec1, hk.lits, hk.req, actTarget_map]
    cases varUid E1.req v with
    | none => simp [SRel, ORel]
    | some a =>
      simp only
      cases ht : actTarget E1.lits a tbl d with
      | none => simp [SRel, ORel]
      | some t =>
        simp only [Option.map_some, SRel]
        exact ⟨hsucc t (by simpa [ISucc] using actTarget_succ ht), rfl, hst, hs.err, hs.hnd, hs.hndR,
          hs.res⟩
  | ret =>
    simp only [retI, pstepI, lift, exec1]
    rw [hst]
    rcases s.stack with _ | ⟨v, _⟩ <;> simp [SRel, ORel]
  | raise e =>
    simp only [retI, pstepI, lift, exec1]
    exact raise_rel hs e
  | pushBool _ | pushInt _ | pushNum _ _ | pushStr _ | pushUid _ | pushIp _ | loadVar _ | not | neg
  | isEmpty | isType _ | like _ | eq | less | lessEq | add | sub | mul | mem | contains | containsAll
  | containsAny | hasTag | getTag | getAttr _ _ | hasAttr _ | hasAttrs _ _ | mkSet _ | mkRecord _
  | ext _ | dup _ | nip =>
    simp only [retI, pstepI]
    rw [hst]
    exact hlift _ _ (exec1_shift E1 E' hk.lits hk.req hk.es _ (by simp [Plain]) _ _ _)
      (by simp [ISucc])

theorem ORel.ne_fuel {o o' : POut} (h : ORel U keepL nres o o') (ho : o ≠ .outOfFuel) :
    o' ≠ .outOfFuel := by
  cases o <;> cases o' <;> simp_all [ORel]

/-- A run of `E1` from a state related to one of `E'`: `E'` takes the same steps, except at an
    instruction of `Z`, where `E1` takes the `jmp` and `E'` stays (and then has fuel to spare). -/
theorem compact_sim (hk : CompactHyp E1 E' R Z nc rk U keepL nres) :
    ∀ (n : Nat) (s s' : PState), CRel R nc U keepL nres s s' →
      pexec n E1 s ≠ .outOfFuel → ORel U keepL nres (pexec n E1 s) (pexec n E' s') := by
  intro n
  induction n with
  | zero => intro s s' _ h; exact absurd rfl h
  | succ n ih =>
    intro s s' hs hn
    by_cases hz : Z s.pc
    · obtain ⟨t, h1, hRt, hnc⟩ := hk.zjmp s.pc hs.pc hz
      have e := pstep_jmp (E := E1) (s := s) h1
      have hE : pexec (n + 1) E1 s = pexec n E1 { s with pc := t } := by simp only [pexec, e]
      have hs' : CRel R nc U keepL nres { s with pc := t } s' :=
        ⟨hRt, by simp only [hs.pc', hnc], hs.stack, hs.err, hs.hnd, hs.hndR, hs.res⟩
      rw [hE] at hn ⊢
      have hih := ih _ _ hs' hn
      rw [pexec_mono' E' (Nat.le_succ n) s' (hih.ne_fuel hn)]
      exact hih
    · have hst := compact_step hk hs hz
      simp only [pexec] at hn ⊢
      cases h1 : pstep E1 s <;> cases h2 : pstep E' s' <;> rw [h1, h2] at hst <;>
        simp only [h1] at hn <;> simp only [SRel] at hst
      all_goals first | exact ih _ _ hst hn | exact hst | exact hst.elim

/-- The initial states are related. -/
theorem compact_init (hk : CompactHyp E1 E' R Z nc rk U keepL nres) :
    CRel R nc U keepL nres (PState.init nres) (PState.init keepL.length) := by
  refine ⟨hk.r0, by simp [PState.init, hk.nc0], rfl, rfl, rfl, by simp [PState.init], ?_⟩
  refine ⟨by simp [PState.init], by simp [PState.init], fun j hj => ?_, fun k hk' _ => ?_⟩
  · have := (hk.keepU keepL[j]! (by rw [getElem!_pos keepL j hj]; exact List.getElem_mem _)).2
    simp only [PState.init]
    rw [getElem!_pos _ j (by simp [hj]), getElem!_pos _ keepL[j]! (by simpa using this)]
    simp
  · simp only [PState.init]
    rw [getElem!_pos _ k (by simp [hk'])]
    simp

end

end KernelProofs.SliceAbs
