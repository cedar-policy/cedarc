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
  CedarzSpec.Thm — the soundness of the symbolic VM
  (docs/symbolic-vm-design.md §10).

      runSym_sound                                    -- Thm/Sound.lean

  On the packed form of an assembled program and a concrete input consistent
  with a partial input, if the symbolic VM ends with leaves and the program
  machine (`ProgSem.prun`) with an outcome that is not a fault, some leaf's
  guard holds and every leaf whose guard holds evaluates to that outcome.

      concrete_consistent, abstracts_consistent       -- Thm/NonVacuous.lean

  The hypothesis is satisfiable: a concrete input is consistent with itself,
  and with every partial input abstracted from it.

  Files: `Defs` (consistency, the state relation), `Basic` (terms),
  `Reduce` (the reducer, guards, rewriting under facts), `Erase`, `Lits` (literals of the arena), `Ops` (the
  operators against `evalOp`), `Step` (one step), `Merge`, `Sound` (the
  worklist), `NonVacuous`.
-/
module

public import CedarzSpec.Thm.Sound
public import CedarzSpec.Thm.NonVacuous
