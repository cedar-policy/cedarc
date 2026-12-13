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
  cedarc-guard-stats — how many items need an error handler and how many of those have a
  leading safe conjunct that `Pass.peel` evaluates before it (`docs/COMPILER_PASSES.md` §3).
  Internal measurement.

      cedarc-guard-stats <input.pb>

  Reads a `ValidationRequest` as `cedarc` does, takes the static policies with their typings over
  all the environments (the fixed steps of `Exec/Steps.lean`, as `cedarc` does) and prints one line of `key=value` fields:

  * `items`: the policies;
  * `full_handler`, `full_peeled`: the items whose full block (`fullBlock`, the typing over all
    the environments) has an error handler, and those of them that begin with a `guard`;
  * `dec_handler`, `dec_peeled`: the same for the decision block (`DecisionPath.block`);
  * `full_guards`, `full_handles`, `full_peeled_handles`, and the same for `dec_`: the `guard` and
    `handle` nodes of the code of the whole program (`Steps.fullCode` in the dispatch mode,
    `Steps.decisionCode`), and the `handle` nodes under a `guard`: the blocks whose error handler
    is entered only after a test. The code has a copy of a block in each class of actions that holds
    its policy, with the typing restricted to the class, which decides the action scope: a scope
    that the dispatch decided is not a `guard` there, so the `peeled` of an item (over all the
    environments) counts more than the code.
-/
import CedarcSpec.Exec
import CedarProto
import CedarxProto.TInput

open Cedarx Cedar.Validation Cedarc Cedarc.Pass Cedarc.IR

/-- The `guard` nodes, the `handle` nodes and the `handle` nodes under a `guard` of a code. -/
def counts (under : Bool) : Code → Nat × Nat × Nat
  | .uidIn _ _ t e | .typeIs _ _ t e | .cond t e | .seq t e =>
    let (a, b, c) := counts under t
    let (d, e', f) := counts under e
    (a + d, b + e', c + f)
  | .handle b h =>
    let (a, c, g) := counts under b
    let (d, e, f) := counts under h
    (a + d, c + e + 1, g + f + (if under then 1 else 0))
  | .guard _ t =>
    let (a, c, g) := counts true t
    (a + 1, c, g)
  | _ => (0, 0, 0)

def isGuard : Code → Bool
  | .guard .. => true
  | _ => false

def hasHandle (c : Code) : Bool := 0 < (counts false c).2.1

def main (args : List String) : IO UInt32 := do
  let [inp] := args | IO.eprintln "usage: cedarc-guard-stats <input.pb>"; return 1
  let bytes ← IO.FS.readBinFile inp
  match (Proto.Message.interpret? bytes : Except String Cedarc.ValidationRequestT) with
  | .error e => IO.eprintln s!"cannot parse {inp}: {e}"; return 1
  | .ok v =>
    match Cedarc.TInput.ofProto v.policies with
    | .error e => IO.eprintln s!"{e}"; return 1
    | .ok ti =>
      let ps := ti.statics
      let envs := v.schema.environments
      match ps.mapM (mergedIn · envs) with
      | .error e => IO.eprintln s!"{e}"; return 1
      | .ok ms =>
        let items := index 0 (Steps.policiesAll Steps.fullPolicy envs ps ms)
        let ditems := Steps.decisionItems envs (index 0 (Steps.policiesAll Steps.decisionPolicy envs ps ms))
        let fulls := items.map fullBlock
        let decs := ditems.map DecisionPath.block
        let (fg, fh, fp) := counts false (Steps.fullCode envs .dispatch ps ms)
        let (dg, dh, dp) := counts false (Steps.decisionCode envs ps ms)
        IO.println s!"items={items.length} full_handler={(fulls.filter hasHandle).length} full_peeled={(fulls.filter isGuard).length} dec_handler={(decs.filter hasHandle).length} dec_peeled={(decs.filter isGuard).length} full_guards={fg} full_handles={fh} full_peeled_handles={fp} dec_guards={dg} dec_handles={dh} dec_peeled_handles={dp}"
        return 0
