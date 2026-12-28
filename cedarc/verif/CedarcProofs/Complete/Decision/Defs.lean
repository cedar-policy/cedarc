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
import CedarcProofs.Complete.Defs
import CedarcSpec.Thm.Pass.Decision
import CedarcSpec.Thm.Compilation.Validated

/-!
# Interfaces of the completeness proof of the decision path

A `Split` instance of the tree engine has methods `base` and `pays`. The three instances of the
decision path do not succeed on every argument whose items satisfy a predicate:
`base` of `BranchSplit` and `FallSplit` assembles the block of each item (`block_cost`) and
indexes the items (`phase_tree`), and `pays` of all three adds costs (`covers`), and each of these
has a `usize` limit that depends on the whole list of items and on the environments. We define
here `SplitOkB`, in which `base` and `pays` succeed on arguments that satisfy a condition on
their Lean arguments, and `SplitTreeCompleteB`, the completeness of `split_tree` that requires
that condition only at the calls the Lean `splitTree` makes (`SplitCallsOk`).

The last section defines the compilable items of the decision path (`DItemOk`) and proves that
their blocks assemble.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs

/-- A group of `splitTree`: a type of the variable with its environments, and what `refine`
    makes of each item of the branch there. -/
abbrev LGrp := (EntityType × List TypeEnv) × List (Option Pass.Item)

/-- The condition `Bb` holds at every call of `base`, and `Bp` at every call of `pays`, that
    `splitTree base refine pays vs envs L` makes. -/
def SplitCallsOk (base : List TypeEnv → List Pass.Item → Pass.Tree Pass.Item)
    (refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item)
    (pays : List Pass.Item → List LGrp → Bool)
    (Bb : List TypeEnv → List Pass.Item → Prop) (Bp : List Pass.Item → List LGrp → Prop) :
    List Var → List TypeEnv → List Pass.Item → Prop
  | [], envs, L => Bb envs L
  | v :: vs, envs, L =>
    if (groupsOf v envs).length ≤ 1 then SplitCallsOk base refine pays Bb Bp vs envs L else
    let grp := (groupsOf v envs).map fun g => (g, L.map (refine (envs.map (varType v · == g.1)) g.2))
    Bp L grp ∧
      (if pays L grp then ∀ x ∈ grp, SplitCallsOk base refine pays Bb Bp vs x.1.2 (x.2.filterMap id)
       else SplitCallsOk base refine pays Bb Bp vs envs L)

/-- The methods of the `Split` instance `SI` on `s` succeed on related arguments whose Lean items
    satisfy `P`: `base` when its Lean arguments satisfy `Bb`, `refine` always, and `pays` when its
    Lean arguments satisfy `Bp`; and the Lean `refine` keeps `P`. -/
def SplitOkB {S : Type} (SI : cedarc_kernel.tree.Split S) (s : S)
    (refine : List Bool → List TypeEnv → Pass.Item → Option Pass.Item) (P : Pass.Item → Prop)
    (Bb : List TypeEnv → List Pass.Item → Prop) (Bp : List Pass.Item → List LGrp → Prop) :
    Prop :=
  (∀ envs envs' l l', List.Forall₂ REnv envs.val envs' → List.Forall₂ RItem l.val l' →
      (∀ it' ∈ l', P it') → Bb envs' l' → ∃ t, SI.base s envs l = ok (.Ok t)) ∧
  (∀ keep genvs genvs' it it', List.Forall₂ REnv genvs.val genvs' → RItem it it' → P it' →
      ∃ o, SI.refine s keep genvs it = ok (.Ok o)) ∧
  (∀ l l' grp grp', List.Forall₂ RItem l.val l' → List.Forall₂ RGrp grp.val grp' →
      (∀ it' ∈ l', P it') → Bp l' grp' → ∃ b, SI.pays s l grp = ok (.Ok b)) ∧
  (∀ keep genvs' it' o', P it' → refine keep genvs' it' = some o' → P o')

/-- `tree.split_tree` succeeds for an instance related to `base`, `refine`, `pays` (`SplitRel`)
    that satisfies `SplitOkB`, on items whose Lean counterparts satisfy `P`, at Lean arguments at
    which every call of `base` and `pays` satisfies the conditions (`SplitCallsOk`), when `M` is
    at most `Usize.max`. -/
def SplitTreeCompleteB
    (M : (List Bool → List TypeEnv → Pass.Item → Option Pass.Item) → List Var → List TypeEnv →
      List Pass.Item → Nat) : Prop :=
  ∀ {S : Type} (SI : cedarc_kernel.tree.Split S) (s : S) base refine pays (P : Pass.Item → Prop)
    Bb Bp, SplitRel SI s base refine pays → SplitOkB SI s refine P Bb Bp →
    ∀ (vs : alloc.vec.Vec cedarc_kernel.types.RequestVar) (i : Usize)
      {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
      {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item},
      List.Forall₂ REnv envs.val envs' → List.Forall₂ RItem l.val l' → (∀ it' ∈ l', P it') →
      SplitCallsOk base refine pays Bb Bp ((vs.val.map absVar).drop i.val) envs' l' →
      M refine ((vs.val.map absVar).drop i.val) envs' l' ≤ Usize.max →
      ∃ t, cedarc_kernel.tree.split_tree SI s vs i envs l = ok (.Ok t)

end CedarcProofs

/-!
## The Lean items of the decision path whose blocks assemble

We say that a Lean item `it` is *compilable* (`DItemOk it`) when its typing is the merged typing
of its policy's expression over trees each of which is dead or a successful typing
(`Pass.Compilable`). The block of a compilable item assembles (`block_asm_ok`), and
`restrictItem` keeps items compilable (`restrictItem_ok`). Every item of a policy typed by
`mergedIn` is compilable (`dItemOk_of_mergedIn`).
-/

open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs.Dec

/-- The Lean item `it` is compilable: its typing is `Compilable` for its policy's expression. -/
def DItemOk (it : Pass.Item) : Prop := Pass.Compilable it.2.1.toExpr it.2.2

theorem mem_pick {α : Type} : ∀ (keep : List Bool) (l : List α) (a : α),
    a ∈ Merged.pick keep l → a ∈ l
  | [], _, _, h => by simp [Merged.pick] at h
  | _ :: _, [], _, h => by simp [Merged.pick] at h
  | b :: keep, x :: l, a, h => by
    have e : Merged.pick (b :: keep) (x :: l) =
        (if b then [x] else []) ++ Merged.pick keep l := by
      cases b <;> simp [Merged.pick]
    rw [e] at h
    rcases List.mem_append.1 h with h | h
    · cases b <;> simp at h; exact h ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_pick keep l a h)

/-- `restrictItem` keeps items compilable. -/
theorem restrictItem_ok {keep : List Bool} {it o : Pass.Item} (h : DItemOk it)
    (ho : DecisionPath.restrictItem keep it = some o) : DItemOk o := by
  unfold DecisionPath.restrictItem at ho
  split at ho
  · cases ho
  · simp only [Option.some.injEq] at ho
    subst ho
    obtain ⟨ts, hg, he⟩ := h
    refine ⟨Merged.pick keep ts, fun t ht => hg t (mem_pick keep ts t ht), ?_⟩
    show Merged.restrict keep it.2.2 = _
    rw [he, Cedarc.Proof.Merged.restrict_merge]

theorem refineItem_ok {keep : List Bool} {genvs : List TypeEnv} {it o : Pass.Item}
    (h : DItemOk it) (ho : DecisionPath.refineItem keep genvs it = some o) : DItemOk o :=
  restrictItem_ok h ho

/-- The block of a compilable item assembles, from any literal table and index. -/
theorem block_asm_ok {it : Pass.Item} (h : DItemOk it) (lits : Array Cedarx.Lit) (base : Nat) :
    ∃ q, IR.asm lits base (DecisionPath.block it) = .ok q := by
  obtain ⟨l, c, hc⟩ := asm_total _ (DecisionPath.compiles_block h) lits base
  exact ⟨_, hc⟩

/-- The item of a policy with the typing `mergedIn` gives is compilable. -/
theorem dItemOk_of_mergedIn {k : Nat} {p : Policy} {envs : List TypeEnv} {m : Merged.MTypedExpr}
    (h : Cedarc.mergedIn p envs = .ok m) : DItemOk (k, p, m) := by
  obtain ⟨m', h', hc⟩ := Cedarc.Proof.mergedIn_ok_of_typechecks
    (Cedarc.Proof.Merged.mergedIn_typechecks h)
  rw [h] at h'; cases h'; exact hc

end CedarcProofs.Dec
