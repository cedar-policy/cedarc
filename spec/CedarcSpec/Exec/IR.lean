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
  CedarcSpec.Exec.IR — the structured intermediate representation
  of programs, between Cedar and the flat bytecode.

  The two compilation paths (`Exec/FullPath.lean`, `Exec/DecisionPath.lean`) write a policy set as a `Code`; the assembler
  (`Exec/Assemble.lean`) lowers a `Code` to bytecode, computing the jump targets.
  A `Code` works on a stack of values and an array of result slots, like a
  program (`CedarxSpec/Semantics/ProgSem.lean`), but with structured control flow: a
  conditional, an error handler around a piece of code, and sequencing. Its
  meaning is `Code.exec` (`Semantics/IRSem.lean`), a big-step semantics over
  Cedar values, so the correctness of the paths is proved without program
  counters (`Thm/Pass/`), and the assembler's once for all codes
  (`Thm/Program/Assemble.lean`).

  The leaves that compute values are Cedar expressions (`expr m`: `m` is a
  typing of an expression over the environments of the schema, the expression
  is `m.untyped`, and the code is generated from `m`) and a few primitive tests that the dispatch synthesizes (`actionEq`,
  `uidIn`).
-/
module

public import Cedar.Spec.Expr
public import Cedar.Spec.Policy
public import CedarcSpec.Exec.MergedTyping

namespace Cedarc.IR
open Cedar.Spec Cedar.Validation

/-- Structured code. -/
public inductive Code where
  /-- Push the value of `m.untyped`. The code is compiled from `m`
      (`Exec/Compiler.lean`). -/
  | expr (m : Merged.MTypedExpr)
  /-- Push whether the request's action is `uid`. -/
  | actionEq (uid : EntityUID)
  /-- `thn` if the UID of the request's variable `v` (the action, the
      principal or the resource) is one of `uids`, `els` otherwise. The
      expressions of `thn` need to be correct only for requests with one of
      those UIDs, and those of `els` only for the others (`LeavesOK`);
      `.seq (.actionEq uid) (.cond thn els)`, which runs the same instructions
      as `uidIn .action [uid] thn els`, asks both of every request. -/
  | uidIn (v : Var) (uids : List EntityUID) (thn els : Code)
  /-- `thn` if the request's variable `v` (the principal, the action or the
      resource) is an entity of type `ety`, `els` otherwise. As for
      `uidIn`, the expressions of `thn` need to be correct only for
      requests whose `v` has that type, and those of `els` only for the
      others (`LeavesOK`). -/
  | typeIs (v : Var) (ety : EntityType) (thn els : Code)
  /-- Push a boolean. -/
  | lit (b : Bool)
  /-- Push a copy of the value at depth `d` from the bottom of the stack. -/
  | pick (d : Nat)
  /-- Pop a boolean into result slot `k` (`1` or `0`). -/
  | setRes (k : Nat)
  /-- Store the status of the error the enclosing handler caught in slot `k`. -/
  | setErr (k : Nat)
  /-- `a`, then `b`. -/
  | seq (a b : Code)
  /-- Pop a boolean; `thn` if it is true, `els` otherwise. -/
  | cond (thn els : Code)
  /-- `body`; if it raises a Cedar error, drop what it pushed and run `handler`.
      Handlers do not nest. -/
  | handle (body handler : Code)
  /-- Evaluate `m.untyped`, compiled from `m`; run `thn` if it is `true` and nothing if it is
      `false`. It is `.seq (.expr m) (.cond thn .skip)`, except that the expressions of
      `thn` need to be correct only if `m.untyped` is `true` (`LeavesOK`): they may rely on the
      capabilities `m.untyped` gives and on the environments where it is not typed `false`. -/
  | guard (m : Merged.MTypedExpr) (thn : Code)
  /-- End the program with the result slots. -/
  | halt
  /-- Nothing. -/
  | skip
deriving Inhabited

/-- `cs` in order. -/
public def seqs : List Code → Code
  | []      => .skip
  | c :: cs => .seq c (seqs cs)

/-! ### Dispatch on classes of actions

The dispatch can give any partition of the actions it serves, and build the code of
each class for the environments of its actions only: a request of one of those
environments takes the branch of a class that holds its action
(`Thm/Pass/Blocks.lean`, `dispatchIn_exec`). -/

/-- Run the code of the first class that holds the request's action; the last
    class has no test. -/
public def dispatchIn : List (List EntityUID × Code) → Code
  | [] => .halt
  | [(_, c)] => c
  | (us, c) :: b :: rest => .uidIn .action us c (dispatchIn (b :: rest))

/-! ### Dispatch on the UID of the principal or the resource

`uidChain v gs`: the code of the first group of `gs` whose UID is that of the
request's variable `v`, and nothing if there is none. The assembler writes a
chain as one `jmpAct` on `v`, with an entry for each group (`Exec/Assemble.lean`). -/

/-- Run the code of the group whose UID is the request's `v`, if any. -/
public def uidChain (v : Var) : List (EntityUID × Code) → Code
  | [] => .skip
  | (u, c) :: rest => .uidIn v [u] c (uidChain v rest)

/-- The variables the paths index pinned policies on, in turn. -/
public def pinVars : List Var := [.principal, .resource]

/-- Indexing pinned items in the groups `gs` pays: there are at least eight,
    and a request of any UID skips the blocks of the other groups, at two steps
    or more each, which is more than the steps of the index (the `jmpAct` and
    the `jmp` that ends its group). -/
public def paysPinned {α : Type} (gs : List (EntityUID × List α)) : Bool :=
  let n := (gs.map (·.2.length)).sum
  8 ≤ n && gs.all fun g => 4 ≤ 2 * (n - g.2.length)

/-! ### Classes of actions

`groupByKey key xs`: the classes of `xs` under equal `key`, each class in the
order of `xs`, the classes in the order of their first element. The
decision path keys an action by its items (`DecisionPath.classKey`), the
full path by the policies whose scope may hold for it (`FullPath.actionClasses`).
`largestLast size xs`: `xs` with an element of the largest `size` moved to the
end. On `dispatchIn` the last class has no test, so this removes the most
tests: a request tests every action of the classes before its own, and the
order of the other classes does not change the total over all actions. -/

/-- Add `x` with key `k` to its class, or a new class at the end. -/
public def addToClass {α κ : Type} [BEq κ] (k : κ) (x : α) : List (κ × List α) → List (κ × List α)
  | [] => [(k, [x])]
  | (k', xs) :: gs => if k' == k then (k', xs ++ [x]) :: gs else (k', xs) :: addToClass k x gs

/-- The classes of `xs` under equal `key`, in the order of their first element. -/
public def groupByKey {α κ : Type} [BEq κ] (key : α → κ) (xs : List α) : List (κ × List α) :=
  xs.foldl (fun gs x => addToClass (key x) x gs) []

/-- One bubble pass: an element of the largest `size` ends last; the others
    keep their order. -/
public def largestLast {β : Type} (size : β → Nat) : List β → List β
  | [] => []
  | [b] => [b]
  | a :: b :: l =>
    if size b < size a then b :: largestLast size (a :: l) else a :: largestLast size (b :: l)
termination_by l => l.length

/-! ### Policies pinned to a UID

A policy whose principal (resource) scope is `== u` is satisfied only by the
requests whose principal (resource) is `u`. The dispatch can group such policies
by `u` and run, after the others, the group of the request's UID
(`uidChain`). -/

/-- The UID that the scope of `p` on `v` (the principal or the resource) pins
    `v` to: `some u` if the scope is `v == u`. A request whose `v` is not `u`
    does not satisfy `p`, and `p` raises no error on it (a scope never errs). -/
public def pinOf (v : Var) (p : Policy) : Option EntityUID :=
  match v, p.principalScope, p.resourceScope with
  | .principal, .principalScope (.eq u), _ => some u
  | .resource, _, .resourceScope (.eq u) => some u
  | _, _, _ => none

/-- The elements of `xs` with a key, grouped by key: each distinct key, in the
    order of its first element, with the elements that have it. -/
public def pinnedGroups {α : Type} (key : α → Option EntityUID) (xs : List α) :
    List (EntityUID × List α) :=
  (xs.filterMap key).eraseDups.map fun k => (k, xs.filter fun x => key x == some k)

/-! ### Dispatch on the type of a request variable

The dispatch can split the environments it serves by the type of the principal
or of the resource (`groupsOf`), build the code of each group for its environments only,
and select the group of a request with `typeIs` tests (`typeChain`). -/

/-- The entity type of the request variable `v` in `env`. -/
public def varType (v : Var) (env : TypeEnv) : EntityType :=
  match v with
  | .principal => env.reqty.principal
  | .action => env.reqty.action.ty
  | _ => env.reqty.resource

/-- The environments of `envs` by the type of `v`, the largest group last. -/
public def groupsOf (v : Var) (envs : List TypeEnv) : List (EntityType × List TypeEnv) :=
  largestLast (·.2.length)
    (((envs.map (varType v)).eraseDups).map fun t => (t, envs.filter (varType v · == t)))

/-- The actions of the environments, each once. -/
public def envActions (envs : List TypeEnv) : List EntityUID :=
  (envs.map (·.reqty.action)).eraseDups

/-- The environments of the actions `us`. -/
public def envsOf (envs : List TypeEnv) (us : List EntityUID) : List TypeEnv :=
  envs.filter fun env => us.contains env.reqty.action

/-- The variables the paths split a class on, in turn. -/
public def splitVars : List Var := [.principal, .resource]

/-- The steps of the tests a request of the `k`-th of `n` groups runs before
    its branch: three per test (`loadVar`, `isType`, `jmpIfFalse`), and the
    last group has none of its own. -/
public def testCost (k n : Nat) : Nat := 3 * min (k + 1) (n - 1)

/-- The code of the first group whose type is that of `v`; the last has no
    test. -/
public def typeChain (v : Var) : List (EntityType × Code) → Code
  | [] => .halt
  | [(_, c)] => c
  | (t, c) :: r => .typeIs v t c (typeChain v r)

end Cedarc.IR