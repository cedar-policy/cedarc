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
  cedarc-factor-stats — count the items the leaves of the `action` node of the
  decision program's dispatch tree share (internal; measurement for
  `docs/COMPILER_PASSES.md` §3).

      cedarc-factor-stats <input.pb>

  Reads a `ValidationRequest` as `cedarc` does, builds the dispatch tree of the decision
  program of the static policies (`DecisionPath.decisionTree`, the same tree `cedarc --decision`
  lowers) and prints one line of `key=value` fields:

  * `instrs`: the instructions of the decision program of the static policies without the
    sharing, one branch per class of actions (`asm`), and `after` those of the program
    `cedarc --decision` writes (`DecisionPath.codeOf`);
  * `classes`, `branches`: the classes of the `action` node and the branches under them (a
    class split on types has one branch per type group);
  * `every`: the policies that have an item in some branch of every class;
  * `strict`: the policies that have an item in every branch of every class;
  * `same`: those of `strict` whose item has the same safety and typing profile
    (`classKey`) in every branch. `factor` could hoist these;
  * `hoist`: those of `same` whose item over all the environments is not typed `false` in
    any of them and that is not always satisfied (`DecisionPath.hoistable`). These are the
    candidates of `DecisionPath.sharedPositions`, and `hoist_save` is the instructions hoisting
    them saves: all copies of each, less its block over all the environments;
  * `multi`: the policies that have an item in more than one class;
  * for each of `every`, `strict`, `same`, `multi`: `<name>_copies`, the items of those
    policies over all branches, and `<name>_instrs`, the instructions of those copies, and
    for `same` and `multi` also `<name>_save`, the instructions hoisting would save: all
    copies but one of each policy.
-/
import CedarcSpec.Exec
import CedarProto
import CedarxProto.TInput

open Cedarx Cedar.Validation Cedarc Cedarc.Pass Cedarc.DecisionPath Cedarc.IR

mutual
/-- The branches of the tree: the items run for one request once the dispatch on actions
    and types is done. A `seq` or `uid` node, which holds the forbids and the permits of one
    branch, gives one branch with the items of all its leaves. -/
def leavesOf : Tree Item → List (List Item)
  | .leaf _ items => [items]
  | .action cs => leavesClasses cs
  | .typeIs _ cs => leavesCases cs
  | .uid _ gs rest => [(leavesOf rest ++ leavesGroups gs).flatten]
  | .seq a b => [(leavesOf a ++ leavesOf b).flatten]
  | .halt => []

def leavesClasses : List (List Cedar.Spec.EntityUID × Tree Item) → List (List Item)
  | [] => []
  | (_, t) :: cs => leavesOf t ++ leavesClasses cs

def leavesCases : List (Cedar.Spec.EntityType × Tree Item) → List (List Item)
  | [] => []
  | (_, t) :: cs => leavesOf t ++ leavesCases cs

def leavesGroups : List (Cedar.Spec.EntityUID × Tree Item) → List (List Item)
  | [] => []
  | (_, t) :: gs => leavesOf t ++ leavesGroups gs
end

/-- The instructions of an item's block. -/
def blockLen (it : Item) : Nat :=
  match asm #[] 0 (DecisionPath.block it) with
  | .ok (_, is) => is.length
  | .error _ => 0

def keyOf (it : Item) : Bool × List (Bool × Bool × Bool) := (safeItem it, profile it.2.2)

def fmt (name : String) (pos : List Nat) (leaves : List (List Item)) (save : Bool) : String :=
  let items := leaves.flatMap fun l => l.filter fun it => pos.contains it.1
  let n := items.length
  let ins := (items.map blockLen).foldl (· + ·) 0
  let one := pos.map fun p => match items.find? (·.1 == p) with
    | some it => blockLen it
    | none => 0
  let saved := ins - one.foldl (· + ·) 0
  s!"{name}={pos.length} {name}_copies={n} {name}_instrs={ins}" ++
    (if save then s!" {name}_save={saved}" else "")

def main (args : List String) : IO UInt32 := do
  let [inp] := args | IO.eprintln "usage: cedarc-factor-stats <input.pb>"; return 1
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
        -- The tree without the sharing: one branch per class of actions.
        let t := Tree.action ((classList envs all).map fun g => (g.map Prod.fst,
          splitBranch splitVars (envsOf envs (g.map Prod.fst)) (classItems envs all g)))
        let count (c : Code) : Nat := match asm #[] 0 c with
          | .ok (_, is) => is.length
          | .error _ => 0
        let total := count (lowerTree (fun _ => DecisionPath.block) DecisionPath.block t)
        let after := count (DecisionPath.codeOf envs (ps.zip ms))
        let classes : List (List (List Item)) := match t with
          | .action cs => cs.map fun c => leavesOf c.2
          | _ => [leavesOf t]
        let leaves := classes.flatMap id
        let positions := (all.map (·.1))
        let inLeaf (p : Nat) (l : List Item) := l.any (·.1 == p)
        let every := positions.filter fun p => classes.all fun c => c.any (inLeaf p)
        let strict := positions.filter fun p => leaves.all (inLeaf p)
        let same := strict.filter fun p =>
          let ks := leaves.filterMap fun l => (l.find? (·.1 == p)).map keyOf
          match ks with
          | [] => false
          | k :: r => r.all (· == k)
        let hoist := same.filter fun p => match all.find? (·.1 == p) with
          | some it => DecisionPath.hoistable it
          | none => false
        let multi := positions.filter fun p => (classes.filter fun c => c.any (inLeaf p)).length > 1
        IO.println (s!"policies={ps.length} instrs={total} after={after} classes={classes.length} branches={leaves.length} " ++
          s!"{fmt "every" every leaves false} {fmt "strict" strict leaves false} " ++
          s!"{fmt "same" same leaves true} {fmt "hoist" hoist leaves true} " ++
          s!"hoist_full={(hoist.map fun p => match all.find? (·.1 == p) with | some it => blockLen it | none => 0).foldl (· + ·) 0} " ++
          s!"{fmt "multi" multi leaves true} " ++
          s!"same_items={same.map fun p => match all.find? (·.1 == p) with | some it => s!"{p}:{if allowOf it then "permit" else "forbid"}:noFF={it.2.2.anns.all fun a => !annFF a}:stops={stops it}" | none => "?"} " ++
          s!"chosen={(sharedPositions envs all (classList envs all)).map fun p => match all.find? (·.1 == p) with | some it => s!"{p}:{if allowOf it then "permit" else "forbid"}:{blockLen it}" | none => "?"}")
        return 0
