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
  CedarzSpec.Thm.Sound — the symbolic VM computes the outcome of the program
  machine on every input the partial input describes
  (docs/symbolic-vm-design.md §10).

  A partial input is a request `preq` and a store `pst` in which values may be
  unknowns: holes, numbered terms. `σ` gives the value of each hole, and
  `Consistent σ es preq pst req` says that the partial input describes the
  concrete input `(req, es)` under `σ`, and that `es` passes the checks of the
  compiled schema the store carries, if any. A run of the symbolic VM ends with leaves, each a
  guard and an outcome, terms over the holes.

  `runSym_sound`: for an assembled program `c`, a partial input and a concrete
  input consistent with it, if the symbolic VM on the packed form of `c` ends
  with the leaves `ls`, and the program machine (`prun`) ends with an outcome
  `o` that is neither a fault nor out of fuel, then some leaf's guard holds on
  the concrete input, and every leaf whose guard holds evaluates to `o`.

  The proof is an invariant of the worklist (`Inv`): every state whose guard
  holds evaluates to a state the program machine reaches (`Reach`), every
  leaf whose guard holds to the outcome of such a state, and some state or
  leaf has a guard that holds. One step of a state (`step_ok`) and the merges
  (`mergeAll_sound`, `mergeAll_complete`) preserve it.
-/
module

public import CedarzSpec.Thm.Defs
public import CedarzSpec.Thm.Step
public import CedarzSpec.Thm.Merge
import all CedarzSpec.Thm.Defs
import all CedarzSpec.Exec.VM
import all CedarzSpec.Exec.Term
import all CedarzSpec.Exec.Reduce
import all CedarxSpec.Semantics.ProgSem
import all CedarxSpec.Exec.Load

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.InstrSem Cedarx.ProgSem
open Cedarz

variable {σ : Nat → Value} {es : Entities}

/-! ### The program machine from a reachable state -/

theorem reach_pexec {env : Env} {s₀ cs : PState} (hr : Reach env s₀ cs) :
    ∀ {fuel o}, pexec fuel env s₀ = o → o ≠ .outOfFuel → ∃ k, pexec k env cs = o := by
  induction hr with
  | refl => intro fuel o h _; exact ⟨fuel, h⟩
  | step _ hs ih =>
    intro fuel o h ho
    obtain ⟨k, hk⟩ := ih h ho
    match k, hk with
    | 0, hk => simp [ProgSem.pexec] at hk; exact absurd hk.symm ho
    | k + 1, hk =>
      simp only [ProgSem.pexec, hs] at hk
      exact ⟨k, hk⟩

/-- A reachable state that halts halts with the outcome of the run. -/
theorem reach_halt {env : Env} {s₀ cs : PState} (hr : Reach env s₀ cs) {fuel o o'}
    (h : pexec fuel env s₀ = o) (ho : o ≠ .outOfFuel) (hh : ProgSem.pstep env cs = .halt o') : o' = o := by
  obtain ⟨k, hk⟩ := reach_pexec hr h ho
  match k, hk with
  | 0, hk => simp [ProgSem.pexec] at hk; exact absurd hk.symm ho
  | k + 1, hk => simpa [ProgSem.pexec, hh] using hk

/-- A reachable state does not fault when the run does not. -/
theorem reach_nofault {env : Env} {s₀ cs : PState} (hr : Reach env s₀ cs) {fuel o}
    (h : pexec fuel env s₀ = o) (ho : o ≠ .outOfFuel) (hf : o ≠ .fault) :
    ProgSem.pstep env cs ≠ .halt .fault := by
  intro hh
  exact hf (reach_halt hr h ho hh).symm

/-! ### The worklist invariant -/

public structure Inv (σ : Nat → Value) (es : Entities) (env : Env) (s₀ : PState)
    (wl : List SState) (leaves : List Leaf) : Prop where
  states : ∀ s ∈ wl, Holds σ es s → ∃ cs, Reach env s₀ cs ∧ Rep σ es s cs
  outs : ∀ l ∈ leaves, l.Holds σ es → ∃ cs, Reach env s₀ cs ∧ ProgSem.pstep env cs = .halt (l.evalOut σ es)
  live : (∃ s ∈ wl, Holds σ es s) ∨ (∃ l ∈ leaves, l.Holds σ es)

theorem mem_part₁ {p : SState → Bool} {l : List SState} {x : SState}
    (h : x ∈ (l.partition p).1) : x ∈ l := by
  rw [List.partition_eq_filter_filter] at h
  exact (List.mem_filter.mp h).1

theorem mem_part₂ {p : SState → Bool} {l : List SState} {x : SState}
    (h : x ∈ (l.partition p).2) : x ∈ l := by
  rw [List.partition_eq_filter_filter] at h
  exact (List.mem_filter.mp h).1

theorem Inv.reverse {env : Env} {s₀ : PState} {wl : List SState} {ls : List Leaf}
    (h : Inv σ es env s₀ wl ls) : Inv σ es env s₀ wl ls.reverse :=
  ⟨h.states, fun l hl => h.outs l (List.mem_reverse.mp hl),
   by rcases h.live with h | ⟨l, hl, hh⟩
      · exact .inl h
      · exact .inr ⟨l, List.mem_reverse.mpr hl, hh⟩⟩

theorem mem_insertByPc {s x : SState} : ∀ {wl : List SState}, x ∈ insertByPc s wl ↔ x = s ∨ x ∈ wl
  | [] => by simp [insertByPc]
  | t :: ts => by
    unfold insertByPc
    split
    · simp
    · simp only [List.mem_cons, mem_insertByPc]
      constructor
      · rintro (h | h | h) <;> simp_all
      · rintro (h | h | h) <;> simp_all

/-- What the inner folds of `loop` collect. -/
theorem fold_succs (ctx : Ctx) :
    ∀ (ms : List SState) (wl : List SState) (ls : List Leaf) (st : Stats),
      let r := ms.foldl (init := (wl, ls, st)) fun (wl, ls, st) m =>
        (step ctx m).foldl (init := (wl, ls, st)) fun (wl, ls, st) r =>
          match r with
          | .next n => (insertByPc n wl, ls, st)
          | .leaf l => (wl, l :: ls, st)
          | .drop => (wl, ls, { st with drops := st.drops + 1 })
      (∀ x, x ∈ r.1 ↔ x ∈ wl ∨ ∃ m ∈ ms, .next x ∈ step ctx m) ∧
      (∀ l, l ∈ r.2.1 ↔ l ∈ ls ∨ ∃ m ∈ ms, .leaf l ∈ step ctx m) := by
  intro ms
  induction ms with
  | nil => intro wl ls st; simp
  | cons m ms ih =>
    intro wl ls st
    simp only [List.foldl_cons]
    -- the inner fold over the successors of `m`
    have inner : ∀ (rs : List Succ) (wl : List SState) (ls : List Leaf) (st : Stats),
        let r := rs.foldl (init := (wl, ls, st)) fun (wl, ls, st) r =>
          match r with
          | .next n => (insertByPc n wl, ls, st)
          | .leaf l => (wl, l :: ls, st)
          | .drop => (wl, ls, { st with drops := st.drops + 1 })
        (∀ x, x ∈ r.1 ↔ x ∈ wl ∨ .next x ∈ rs) ∧ (∀ l, l ∈ r.2.1 ↔ l ∈ ls ∨ .leaf l ∈ rs) := by
      intro rs
      induction rs with
      | nil => intro wl ls st; simp
      | cons r rs ih' =>
        intro wl ls st
        cases r with
        | next n =>
          obtain ⟨h1, h2⟩ := ih' (insertByPc n wl) ls st
          refine ⟨fun x => ?_, fun l => ?_⟩
          · simp only [List.foldl_cons] at h1 ⊢
            rw [h1, mem_insertByPc]
            simp only [List.mem_cons, Succ.next.injEq]
            constructor
            · rintro ((h | h) | h) <;> simp_all
            · rintro (h | h | h) <;> simp_all
          · simp only [List.foldl_cons] at h2 ⊢
            rw [h2]; simp
        | leaf l' =>
          obtain ⟨h1, h2⟩ := ih' wl (l' :: ls) st
          refine ⟨fun x => ?_, fun l => ?_⟩
          · simp only [List.foldl_cons] at h1 ⊢
            rw [h1]; simp
          · simp only [List.foldl_cons] at h2 ⊢
            rw [h2]
            simp only [List.mem_cons, Succ.leaf.injEq]
            constructor
            · rintro ((h | h) | h) <;> simp_all
            · rintro (h | h | h) <;> simp_all
        | drop =>
          obtain ⟨h1, h2⟩ := ih' wl ls { st with drops := st.drops + 1 }
          refine ⟨fun x => ?_, fun l => ?_⟩
          · simp only [List.foldl_cons] at h1 ⊢
            rw [h1]; simp
          · simp only [List.foldl_cons] at h2 ⊢
            rw [h2]; simp
    obtain ⟨i1, i2⟩ := inner (step ctx m) wl ls st
    generalize hR : (step ctx m).foldl _ (wl, ls, st) = R at i1 i2
    obtain ⟨wl', ls', st'⟩ := R
    obtain ⟨h1, h2⟩ := ih wl' ls' st'
    refine ⟨fun x => ?_, fun l => ?_⟩
    · rw [h1, i1]; simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨m', hm', h⟩)
        · exact .inl h
        · exact .inr ⟨m, .inl rfl, h⟩
        · exact .inr ⟨m', .inr hm', h⟩
      · rintro (h | ⟨m', (rfl | hm'), h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨m', hm', h⟩
    · rw [h2, i2]; simp only [List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨m', hm', h⟩)
        · exact .inl h
        · exact .inr ⟨m, .inl rfl, h⟩
        · exact .inr ⟨m', .inr hm', h⟩
      · rintro (h | ⟨m', (rfl | hm'), h⟩)
        · exact .inl (.inl h)
        · exact .inl (.inr h)
        · exact .inr ⟨m', hm', h⟩

/-- One round of the worklist preserves the invariant. -/
theorem round_inv {c : CompiledProg} {req : Request} {ctx : Ctx} (hctx : CtxOK σ c req es ctx)
    {s₀ : PState} {fuel o} (hexec : pexec fuel (Env.ofProg c req es) s₀ = o)
    (ho : o ≠ .outOfFuel) (hf : o ≠ .fault)
    {wl : List SState} {leaves : List Leaf} (hinv : Inv σ es (Env.ofProg c req es) s₀ wl leaves)
    (p : Nat) {ls' : List Leaf} {wl' : List SState}
    (h1 : ∀ x, x ∈ wl' ↔ x ∈ (wl.partition (·.pc == p)).2 ∨
      ∃ m ∈ mergeAll (wl.partition (·.pc == p)).1, .next x ∈ step ctx m)
    (h2 : ∀ l, l ∈ ls' ↔ l ∈ leaves ∨
      ∃ m ∈ mergeAll (wl.partition (·.pc == p)).1, .leaf l ∈ step ctx m) :
    Inv σ es (Env.ofProg c req es) s₀ wl' ls' := by
  -- a merged state whose guard holds evaluates to a reachable state
  have hm : ∀ m ∈ mergeAll (wl.partition (·.pc == p)).1, Holds σ es m →
      ∃ cs, Reach (Env.ofProg c req es) s₀ cs ∧ Rep σ es m cs := by
    intro m hm hh
    obtain ⟨s, hs, hhs, htr⟩ := mergeAll_sound hm hh
    obtain ⟨cs, hr, hrep⟩ := hinv.states s (mem_part₁ hs) hhs
    exact ⟨cs, hr, htr cs hrep⟩
  refine ⟨fun x hx hhx => ?_, fun l hl hhl => ?_, ?_⟩
  · rcases (h1 x).1 hx with hx | ⟨m, hmm, hstep⟩
    · exact hinv.states x (mem_part₂ hx) hhx
    · obtain ⟨cs, hr, hrep⟩ := hm m hmm (step_holds_next hstep hhx)
      have hok := step_ok hctx (step_holds_next hstep hhx) hrep (reach_nofault hr hexec ho hf)
      obtain ⟨cs', hcs', hrep'⟩ := hok.sound_next x hstep hhx
      exact ⟨cs', .step hr hcs', hrep'⟩
  · rcases (h2 l).1 hl with hl | ⟨m, hmm, hstep⟩
    · exact hinv.outs l hl hhl
    · obtain ⟨cs, hr, hrep⟩ := hm m hmm (step_holds_leaf hstep hhl)
      have hok := step_ok hctx (step_holds_leaf hstep hhl) hrep (reach_nofault hr hexec ho hf)
      exact ⟨cs, hr, hok.sound_leaf l hstep hhl⟩
  · rcases hinv.live with ⟨s, hs, hhs⟩ | ⟨l, hl, hhl⟩
    · by_cases hp : s.pc = p
      · obtain ⟨m, hmm, hhm⟩ := mergeAll_complete (s := s) (ss := (wl.partition (·.pc == p)).1)
          (by rw [List.partition_eq_filter_filter]; exact List.mem_filter.mpr ⟨hs, by simp [hp]⟩) hhs
        obtain ⟨cs, hr, hrep⟩ := hm m hmm hhm
        have hok := step_ok hctx hhm hrep (reach_nofault hr hexec ho hf)
        obtain ⟨r, hrm, hh'⟩ := hok.complete
        cases r with
        | next s' => exact .inl ⟨s', (h1 s').2 (.inr ⟨m, hmm, hrm⟩), hh'⟩
        | leaf l => exact .inr ⟨l, (h2 l).2 (.inr ⟨m, hmm, hrm⟩), hh'⟩
        | drop => exact (show False from hh').elim
      · exact .inl ⟨s, (h1 s).2 (.inl (by
          rw [List.partition_eq_filter_filter]; exact List.mem_filter.mpr ⟨hs, by simp [hp]⟩)), hhs⟩
    · exact .inr ⟨l, (h2 l).2 (.inl hl), hhl⟩

theorem loop_inv {c : CompiledProg} {req : Request} {ctx : Ctx} (hctx : CtxOK σ c req es ctx)
    {s₀ : PState} {fuel o} (hexec : pexec fuel (Env.ofProg c req es) s₀ = o)
    (ho : o ≠ .outOfFuel) (hf : o ≠ .fault) :
    ∀ (n : Nat) (wl : List SState) (leaves : List Leaf) (st : Stats) (ls : List Leaf),
      Inv σ es (Env.ofProg c req es) s₀ wl leaves →
      (loop ctx n wl leaves st).leaves = some ls →
      Inv σ es (Env.ofProg c req es) s₀ [] ls := by
  intro n
  induction n with
  | zero => intro wl leaves st ls _ h; simp [loop] at h
  | succ n ih =>
    intro wl leaves st ls hinv h
    unfold loop at h
    match wl, hinv, h with
    | [], hinv, h =>
      simp only [Option.some.injEq] at h
      subst h
      exact hinv.reverse
    | s :: rest, hinv, h =>
      simp only at h
      obtain ⟨h1, h2⟩ := fold_succs ctx (mergeAll ((s :: rest).partition (·.pc == s.pc)).1)
        ((s :: rest).partition (·.pc == s.pc)).2 leaves
        { st with merges := st.merges + (((s :: rest).partition (·.pc == s.pc)).1.length -
                    (mergeAll ((s :: rest).partition (·.pc == s.pc)).1).length),
                  steps := st.steps + (mergeAll ((s :: rest).partition (·.pc == s.pc)).1).length,
                  maxLive := max st.maxLive (s :: rest).length }
      exact ih _ _ _ ls (round_inv hctx hexec ho hf hinv s.pc h1 h2) h

/-! ### The theorem -/

theorem init_rep (nres : Nat) :
    Rep σ es { pc := 0, facts := [], rest := Term.bool true, stack := [],
               res := Array.replicate nres (Term.int 0), hnd := none, err := Term.int 0 }
      (PState.init nres) := by
  refine ⟨rfl, rfl, by simp, ?_, rfl, ?_, by simp [PState.init]⟩
  · simp [PState.init, Term.eval, slotV, Term.int]
  · simp [PState.init, Term.eval, slotV, Term.int]

/-- **Soundness of the symbolic VM.** On the packed form of an assembled
    program `c` whose seeded literal arena is below `2^32` bytes (`hfits`), a
    partial input `(preq, pst)` and a concrete input `(req, es)` consistent with
    it under `σ` (`hcons`): if the symbolic VM ends with the leaves `ls` and the
    program machine ends with an outcome `o` that is neither a fault (`hf`) nor
    out of fuel (`ho`), then some leaf's guard holds on the concrete input, and
    every leaf whose guard holds evaluates to `o`. -/
public theorem runSym_sound (c : CompiledProg) (req : Request) (es : Entities) (σ : Nat → Value)
    (preq : PRequest) (pst : PStore)
    (hfits : (seedLits c.lits).1.data.size < UInt32.size)
    (hcons : Consistent σ es preq pst req)
    {ls : List Leaf}
    (hrun : (runSym (toPackedProg c).1 (toPackedProg c).2 c.nres pst preq).leaves = some ls)
    {fuel : Nat} {o : POut} (hexec : prun fuel c req es = o)
    (hf : o ≠ .fault) (ho : o ≠ .outOfFuel) :
    (∃ l ∈ ls, l.Holds σ es) ∧ (∀ l ∈ ls, l.Holds σ es → l.evalOut σ es = o) := by
  have hctx : CtxOK σ c req es (Ctx.mk (toPackedProg c).1 (toPackedProg c).2 pst preq) :=
    ⟨rfl, rfl, hfits, hcons⟩
  have hinv0 : Inv σ es (Env.ofProg c req es) (PState.init c.nres)
      [{ pc := 0, facts := [], rest := Term.bool true, stack := [],
         res := Array.replicate c.nres (Term.int 0), hnd := none, err := Term.int 0 }] [] := by
    refine ⟨fun s hs _ => ?_, fun l hl => by simp at hl, .inl ⟨_, List.mem_singleton_self _, ?_⟩⟩
    · rw [List.mem_singleton.mp hs]
      exact ⟨_, .refl, init_rep c.nres⟩
    · exact ⟨fun f hf => by simp at hf, by simp [Term.eval, Term.bool, valBool]⟩
  have hinv := loop_inv hctx hexec ho hf _ _ _ _ ls hinv0 hrun
  refine ⟨?_, fun l hl hhl => ?_⟩
  · rcases hinv.live with ⟨s, hs, _⟩ | h
    · simp at hs
    · exact h
  · obtain ⟨cs, hr, hh⟩ := hinv.outs l hl hhl
    exact reach_halt hr hexec ho hh

end Cedarz.Thm
