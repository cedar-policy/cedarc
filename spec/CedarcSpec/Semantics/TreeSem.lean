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
  CedarcSpec.Semantics.TreeSem — the meaning of a dispatch tree (`Exec/Tree.lean`)
  without early exit.

  `t.holds req q` says that some item of the leaves the request `req` reaches in `t`
  has the property `q`. The nodes select by the tests the program has:

  * `leaf`: some item of the leaf has `q`;
  * `action cs`: the tree of the first class whose actions include the request's action,
    or the last class, which has no test (`dispatchIn`);
  * `typeIs v cs`: the tree of the first case whose type is that of the request's `v`, or
    the last case (`typeChain`);
  * `uid v gs rest`: `rest`, or the tree of the first group whose UID is the request's `v`
    (`uidChain`);
  * `seq a b`: `a` or `b`. An OR: the order does not matter, and nothing in it ends the run;
  * `halt`: nothing.

  The decision program's meaning is the pair `(t.holds req (satisfied forbid),
  t.holds req (satisfied permit))`, and its decision is "no forbid, and some permit". It
  does not say which `stop` skips which code. The lowering (`lowerTree`) adds the early
  exit, and `Thm/Pass/Order.lean` proves that the code computes this meaning.
-/
module

public import CedarcSpec.Exec.Tree
public import CedarcSpec.Semantics.IRSem

namespace Cedarc.Pass
open Cedar.Spec Cedar.Validation
open Cedarc.IR

mutual
/-- Some item of the leaves the request reaches in the tree has `q`. -/
public def holds {α : Type} (req : Request) (q : α → Prop) : Tree α → Prop
  | .leaf _ items => ∃ it ∈ items, q it
  | .action cs => holdsClasses req q cs
  | .typeIs v cs =>
    match entityVar req v with
    | some u => holdsCases req q u.ty cs
    | none => False
  | .uid v gs rest =>
    holds req q rest ∨
      match entityVar req v with
      | some u => holdsGroups req q u gs
      | none => False
  | .seq a b => holds req q a ∨ holds req q b
  | .halt => False

/-- The classes of an `action` node: the first that holds the request's action, or the
    last. -/
public def holdsClasses {α : Type} (req : Request) (q : α → Prop) :
    List (List EntityUID × Tree α) → Prop
  | [] => False
  | (us, t) :: cs => if cs.isEmpty || us.contains req.action then holds req q t else holdsClasses req q cs

/-- The cases of a `typeIs` node: the first of the type `ty`, or the last. -/
public def holdsCases {α : Type} (req : Request) (q : α → Prop) (ty : EntityType) :
    List (EntityType × Tree α) → Prop
  | [] => False
  | (t, c) :: cs => if cs.isEmpty || t == ty then holds req q c else holdsCases req q ty cs

/-- The groups of a `uid` node: the first whose UID is `u`, if any. -/
public def holdsGroups {α : Type} (req : Request) (q : α → Prop) (u : EntityUID) :
    List (EntityUID × Tree α) → Prop
  | [] => False
  | (k, c) :: gs => if k == u then holds req q c else holdsGroups req q u gs
end

end Cedarc.Pass
