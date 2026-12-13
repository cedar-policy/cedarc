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

import CedarzProofs.Norm

/-!
# The machine and the states

The VM threads a machine `vm.Mach`: the term arena and the working arena, which only grow, and
the `oom` flag. `MGrows x x'` says that `x'` grows from `x`: its working arena extends that of
`x`, its term arena meets `ArenaOK` and extends that of `x`, and the `full` and `oom` flags stay
set. `MOk x` is that neither flag is set; `run_sym` fails unless its final machine is `MOk`.

A Rust state `vm.SState` decodes to a Lean state `Cedarz.SState` (`SR`): the ids decode (`TR`),
the facts and the stack in reverse order (the Rust vectors are newest last, the Lean lists newest
first). The specs of the VM functions take states that decode to any Lean state, and say that
the result decodes, to the Lean result unless the final machine is not `MOk` (`Dec`): once an
arena is full, `intern` returns `FALSE`, and the run goes on with ids that no longer mean the
terms of `runSym` until it fails at the end.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-- Neither arena overflowed. -/
def MOk (x : vm.Mach I) : Prop := x.t.full = false ∧ x.oom = false

/-- `x'` grows from `x`. -/
structure MGrows (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (x x' : vm.Mach I) : Prop where
  wk : ∃ xs, x'.wk.val = x.wk.val ++ xs
  ok : ArenaOK inst view m x'.wk x'.t
  ext : ∃ more, x'.t.nodes.val = x.t.nodes.val ++ more
  full : x.t.full = true → x'.t.full = true
  oom : x.oom = true → x'.oom = true

/-- A value that decodes by `P`, to `a` when `ok` holds. -/
def Dec {α : Type} (P : α → Prop) (ok : Prop) (a : α) : Prop := ∃ a', P a' ∧ (ok → a' = a)

theorem Dec.of {α : Type} {P : α → Prop} {ok : Prop} {a : α} (h : P a) : Dec P ok a :=
  ⟨a, h, fun _ => rfl⟩

theorem Dec.mono {α : Type} {P Q : α → Prop} {ok ok' : Prop} {a : α} (hPQ : ∀ a, P a → Q a)
    (hok : ok' → ok) (h : Dec P ok a) : Dec Q ok' a := by
  obtain ⟨a', h1, h2⟩ := h
  exact ⟨a', hPQ _ h1, fun h => h2 (hok h)⟩

/-- Composing with a function: if `a` decodes and `g` maps every decoded value to a decoded
    result, the result decodes, to `g a` when both conditions hold. -/
theorem Dec.bind {α β : Type} {P : α → Prop} {Q : β → Prop} {ok ok' : Prop} {a : α}
    {g : α → β} (h : Dec P ok a) (hg : ∀ a', P a' → Dec Q ok' (g a')) (hok : ok' → ok) :
    Dec Q ok' (g a) := by
  obtain ⟨a', h1, h2⟩ := h
  obtain ⟨b, hb1, hb2⟩ := hg a' h1
  exact ⟨b, hb1, fun h => by rw [hb2 h, h2 (hok h)]⟩

/-- The memory and the arena of a machine. -/
abbrev MTR (m : term.Mem) (x : vm.Mach I) (i : Nat) (u : Term) : Prop :=
  TR (memOf m x.wk) x.t.nodes.val i u

/-- An id built from `x`: `x'` grows from `x`, and `r` decodes in `x'`, to `u` when `x'` is
    `MOk`. -/
structure MBuilt (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (x x' : vm.Mach I) (r : Std.U32) (u : Term) : Prop where
  grows : MGrows inst view m x x'
  dec : Dec (MTR m x' r.val) (MOk x') u

section Grows
variable {m : term.Mem}

theorem MGrows.refl {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) :
    MGrows inst view m x x :=
  ⟨⟨[], by simp⟩, hA, ⟨[], by simp⟩, id, id⟩

theorem MGrows.trans {x x' x'' : vm.Mach I} (h1 : MGrows inst view m x x')
    (h2 : MGrows inst view m x' x'') : MGrows inst view m x x'' := by
  refine ⟨?_, h2.ok, ?_, fun h => h2.full (h1.full h), fun h => h2.oom (h1.oom h)⟩
  · obtain ⟨a, ha⟩ := h1.wk; obtain ⟨b, hb⟩ := h2.wk
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩
  · obtain ⟨a, ha⟩ := h1.ext; obtain ⟨b, hb⟩ := h2.ext
    exact ⟨a ++ b, by rw [hb, ha, List.append_assoc]⟩

theorem MGrows.ok_back {x x' : vm.Mach I} (h : MGrows inst view m x x') (hx : MOk x') : MOk x := by
  refine ⟨?_, ?_⟩
  · cases e : x.t.full
    · rfl
    · have := h.full e; rw [hx.1] at this; cases this
  · cases e : x.oom
    · rfl
    · have := h.oom e; rw [hx.2] at this; cases this

/-- Ids keep their terms in a machine that grows. -/
theorem MGrows.tr {x x' : vm.Mach I} (h : MGrows inst view m x x') {i : Nat} {u : Term}
    (hi : MTR m x i u) : MTR m x' i u := by
  obtain ⟨xs, hw⟩ := h.wk
  have : TR (memOf m x'.wk) x.t.nodes.val i u :=
    TR.mono_mem (fun _ _ hc => CellO.push_wk hc hw) i hi
  exact this.ext h.ext

theorem MGrows.tr_fun {x x' : vm.Mach I} (h : MGrows inst view m x x') :
    ∀ i u, MTR m x i u → MTR m x' i u := fun _ _ hi => h.tr hi

theorem MBuilt.of_grows {x0 x x' : vm.Mach I} {r : Std.U32} {u : Term}
    (hg : MGrows inst view m x0 x) (h : MBuilt inst view m x x' r u) : MBuilt inst view m x0 x' r u :=
  ⟨hg.trans h.grows, h.dec⟩

theorem MBuilt.refl {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t) {r : Std.U32} {u : Term}
    (h : MTR m x r.val u) : MBuilt inst view m x x r u :=
  ⟨MGrows.refl hA, Dec.of h⟩

/-- A term built in the arena of `x`, with the working arena unchanged. -/
theorem MBuilt.of_built {x : vm.Mach I} {t' : term.Terms I} {r : Std.U32} {u : Term}
    (h : Built inst view m x.wk x.t t' r u) : MBuilt inst view m x { x with t := t' } r u := by
  refine ⟨⟨⟨[], by simp⟩, h.grows.ok, h.grows.ext, h.grows.full, id⟩, ?_⟩
  obtain ⟨v, hv, e⟩ := h.dec
  exact ⟨v, hv, fun hok => e hok.1⟩

end Grows

/-! ### States -/

/-- The handler of a Rust state and of a Lean state. -/
def HndR : Option (Std.Usize × Std.Usize) → Option (Nat × Nat) → Prop
  | some (t, h), some (t', h') => t.val = t' ∧ h.val = h'
  | none, none => True
  | _, _ => False

/-- A Rust state decodes to a Lean state. -/
structure SR (M : KernelProofs.Mem) (nodes : List term.Node) (s : vm.SState) (S : Cedarz.SState) :
    Prop where
  pc : s.pc.val = S.pc
  facts : FactsR M nodes s.facts.val S.facts.reverse
  rest : TR M nodes s.rest.val S.rest
  stack : IdsR (TR M nodes) s.stack.val S.stack.reverse
  res : IdsR (TR M nodes) s.res.val S.res.toList
  hnd : HndR s.hnd S.hnd
  err : TR M nodes s.err.val S.err

/-- The outcome of a leaf. -/
def SOutR (M : KernelProofs.Mem) (nodes : List term.Node) : vm.SOut → Cedarz.SOut → Prop
  | .Done res, .done lres => IdsR (TR M nodes) res.val lres.toList
  | .Err e, .err le => toCedarError e = le
  | .Ok v, .ok lv => TR M nodes v.val lv
  | _, _ => False

structure LeafR (M : KernelProofs.Mem) (nodes : List term.Node) (l : vm.Leaf) (L : Cedarz.Leaf) :
    Prop where
  guard : TR M nodes l.guard.val L.guard
  out : SOutR M nodes l.out L.out

/-- A successor. -/
def SuccR (M : KernelProofs.Mem) (nodes : List term.Node) : vm.Succ → Cedarz.Succ → Prop
  | .Next s, .next S => SR M nodes s S
  | .Leaf l, .leaf L => LeafR M nodes l L
  | .Drop, .drop => True
  | _, _ => False

section Mono
variable {M M' : KernelProofs.Mem} {nodes nodes' : List term.Node}
  (hT : ∀ i u, TR M nodes i u → TR M' nodes' i u)
include hT

theorem IdsR.monoT {ts : List Std.U32} {lts : List Term} (h : IdsR (TR M nodes) ts lts) :
    IdsR (TR M' nodes') ts lts := h.mono hT

theorem FactsR.monoT {fs : List (Std.U32 × Bool)} {lf : List (Term × Bool)}
    (h : FactsR M nodes fs lf) : FactsR M' nodes' fs lf :=
  h.imp fun _ _ hf => ⟨hT _ _ hf.1, hf.2⟩

theorem SR.mono {s : vm.SState} {S : Cedarz.SState} (h : SR M nodes s S) : SR M' nodes' s S :=
  ⟨h.pc, h.facts.monoT hT, hT _ _ h.rest, h.stack.monoT hT, h.res.monoT hT, h.hnd, hT _ _ h.err⟩

theorem SOutR.mono {o : vm.SOut} {O : Cedarz.SOut} (h : SOutR M nodes o O) : SOutR M' nodes' o O := by
  cases o <;> cases O <;> simp only [SOutR] at h ⊢
  · exact h.monoT hT
  · exact h
  · exact hT _ _ h

theorem LeafR.mono {l : vm.Leaf} {L : Cedarz.Leaf} (h : LeafR M nodes l L) : LeafR M' nodes' l L :=
  ⟨hT _ _ h.guard, h.out.mono hT⟩

theorem SuccR.mono {s : vm.Succ} {S : Cedarz.Succ} (h : SuccR M nodes s S) : SuccR M' nodes' s S := by
  cases s <;> cases S <;> simp only [SuccR] at h ⊢
  · exact h.mono hT
  · exact h.mono hT

end Mono

end CedarzProofs
