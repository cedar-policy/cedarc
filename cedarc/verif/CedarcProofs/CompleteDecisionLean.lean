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
import CedarcProofs.CompleteDecisionDefs
import CedarcSpec.Thm.Pass.Decision
import CedarcSpec.Thm.Compilation.Validated

/-!
# The Lean items of the decision path whose blocks assemble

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
