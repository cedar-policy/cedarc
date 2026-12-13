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
  cedarc-merge-stats — how many instructions of the classes of the `action` node of the decision
  tree have the assembled code of an earlier class (`saved`), and how many have a code equal
  to that of an earlier class as `IR.Code`, which is what `mergeAction` merges
  (`savedCodeEq`, `Exec/Simplify.lean`). The difference is the classes whose policies differ
  and whose expressions compile to the same instructions. Internal; measurement for
  `docs/COMPILER_PASSES.md` §3.

      cedarc-merge-stats <input.pb>
-/
import CedarcSpec.Exec
import CedarProto
import CedarxProto.TInput

open Cedarx Cedar.Validation Cedarc Cedarc.Pass Cedarc.DecisionPath Cedarc.IR

def classesOf : Tree Item → List (List Cedar.Spec.EntityUID × Tree Item)
  | .action cs => cs
  | .seq a b => classesOf a ++ classesOf b
  | _ => []

def main (args : List String) : IO UInt32 := do
  let [inp] := args | IO.eprintln "usage: cedarc-merge-stats <input.pb>"; return 1
  let bytes ← IO.FS.readBinFile inp
  match (Proto.Message.interpret? bytes : Except String Cedarc.ValidationRequestT) with
  | .error e => IO.eprintln s!"cannot parse {inp}: {e}"; return 1
  | .ok v =>
    match Cedarc.TInput.ofProto v.policies with
    | .error e => IO.eprintln s!"{e}"; return 1
    | .ok ti =>
      let ps := ti.statics
      let envs := v.schema.environments
      match ps.mapM (fun p => Cedarc.mergedIn p envs) with
      | .error e => IO.eprintln s!"{e}"; return 1
      | .ok ms =>
        let all := index 0 (ps.zip ms)
        let t := decisionTree envs all
        let cs := classesOf t
        let codes : List (List Cedarx.Instr) := cs.map fun c =>
          match asm #[] 0 (lowerTree (fun _ => DecisionPath.block) DecisionPath.block c.2) with
          | .ok (_, is) => is
          | .error _ => []
        let total := match asm #[] 0 (DecisionPath.codeOf envs (ps.zip ms)) with
          | .ok (_, is) => is.length
          | .error _ => 0
        let rec go : List (List Cedarx.Instr) → List (List Cedarx.Instr) → Nat → Nat × Nat
          | [], _, saved => (saved, 0)
          | c :: rest, seen, saved =>
            if seen.any (· == c) then go rest seen (saved + c.length) else go rest (c :: seen) saved
        let (saved, _) := go codes [] 0
        let lowered := cs.map fun c => lowerTree (fun _ => DecisionPath.block) DecisionPath.block c.2
        let rec go2 : List (Cedarc.IR.Code) → List (Cedarc.IR.Code) → Nat → Nat
          | [], _, saved => saved
          | c :: rest, seen, saved =>
            if seen.any (Cedarc.IR.Code.same · c) then
              let n := match asm #[] 0 c with | .ok (_, is) => is.length | .error _ => 0
              go2 rest seen (saved + n)
            else go2 rest (c :: seen) saved
        let saved2 := go2 lowered [] 0
        IO.println s!"policies={ps.length} classes={cs.length} instrs={total} saved={saved} savedCodeEq={saved2}"
        return 0
