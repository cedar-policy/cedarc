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
  CedarcSpec.Exec.Simplify — rewrites of `IR.Code` that need no typing (P5 `simplify`,
  `docs/COMPILER_PASSES.md` §2.7). The first is the merge of the classes of a dispatch on
  actions whose code is equal (`docs/COMPILER_PASSES.md` §2.5).

  The dispatch on classes of actions (`dispatchIn`, `Exec/IR.lean`) is a chain of
  `uidIn .action us c rest`, the last class `f` having no test. The assembler writes it
  as one `jmpAct` with the UIDs of `us` as entries, and the body `c` once for all of them.
  Two classes `us₁ c₁` and `us₂ c₂` with `c₁ = c₂` therefore cost two bodies where one
  would do: `us₁ ++ us₂ c₁` has the same meaning. The case that matters is the decision
  program, where the class of an action that every policy of the class permits (or none
  applies to) is `stop true` (or nothing), whichever policies make it: the items of two
  classes differ in their positions, and so in their key (`classKey`), and the code is the same.

  `mergeAction c` merges the equal classes of the chains in `c` that are reached through
  `seq`, and drops the classes whose code is that of the last class, since a request that
  matches no test runs the last class. It is a rewrite of the code, and not of the dispatch
  tree: the meaning of a merged class as a tree (`Semantics/TreeSem.lean`) is not Cedar's
  decision over the environments of both (the policies of the first class do not hold on
  the actions of the second), and only their code is the same. The rewrite is exact:
  `Thm/Pass/Simplify.lean` shows that `mergeAction c` runs as `c` on every request, when
  the classes of the chain are disjoint, and a chain whose classes are not disjoint is not
  changed (`pairwiseDisj`). Equal means structurally equal without expression leaves
  (`Code.same`): an expression is compiled from its typing, and equal instructions do not
  make two expressions equal.
-/
module

public import CedarcSpec.Exec.IR

namespace Cedarc.IR
open Cedar.Spec

/-- Structural equality of two codes without expression leaves: an `expr` is never the
    same as another code. -/
public def Code.same : Code → Code → Bool
  | .actionEq a, .actionEq b => decide (a = b)
  | .uidIn v us t e, .uidIn v' us' t' e' =>
    decide (v = v') && decide (us = us') && t.same t' && e.same e'
  | .typeIs v ty t e, .typeIs v' ty' t' e' =>
    decide (v = v') && decide (ty = ty') && t.same t' && e.same e'
  | .lit a, .lit b => decide (a = b)
  | .pick a, .pick b => decide (a = b)
  | .setRes a, .setRes b => decide (a = b)
  | .setErr a, .setErr b => decide (a = b)
  | .seq a b, .seq a' b' => a.same a' && b.same b'
  | .cond a b, .cond a' b' => a.same a' && b.same b'
  | .handle a b, .handle a' b' => a.same a' && b.same b'
  | .halt, .halt => true
  | .skip, .skip => true
  | _, _ => false

/-- The classes of a chain of `uidIn .action`, and the code after the last test. -/
public def chainOf : Code → List (List EntityUID × Code) × Code
  | .uidIn .action us t e => ((us, t) :: (chainOf e).1, (chainOf e).2)
  | c => ([], c)

/-- The chain of the classes `bs`, then `f`. -/
public def chainBuild : List (List EntityUID × Code) → Code → Code
  | [], f => f
  | (us, c) :: bs, f => .uidIn .action us c (chainBuild bs f)

/-- No UID is in two of the classes. -/
public def pairwiseDisj : List (List EntityUID × Code) → Bool
  | [] => true
  | b :: rest => rest.all (fun b' => b.1.all fun u => !b'.1.contains u) && pairwiseDisj rest

/-- The classes with each class that has the code of an earlier one merged into it: the first
    class of each code, with the UIDs of all the classes of that code. -/
public def mergeEq : List (List EntityUID × Code) → List (List EntityUID × Code)
  | [] => []
  | (us, c) :: rest =>
    (us ++ (rest.filter fun b => c.same b.2).flatMap (·.1), c) ::
      mergeEq (rest.filter fun b => !c.same b.2)
termination_by bs => bs.length
decreasing_by
  simp only [List.length_cons, List.length_unattach]
  exact Nat.lt_succ_of_le (by simpa using List.length_filter_le _ rest.attach)

/-- The chain `c`, if its classes are disjoint, with the classes that have the code of the
    last one dropped and the other classes of equal code merged. -/
public def mergeChain (c : Code) : Code :=
  if pairwiseDisj (chainOf c).1 then
    chainBuild (mergeEq ((chainOf c).1.filter fun b => !b.2.same (chainOf c).2)) (chainOf c).2
  else c

/-- `mergeChain` on each chain of `c` that is reached through `seq`. -/
public def mergeAction : Code → Code
  | .seq a b => .seq (mergeAction a) (mergeAction b)
  | .uidIn .action us t e => mergeChain (.uidIn .action us t e)
  | c => c

end Cedarc.IR
