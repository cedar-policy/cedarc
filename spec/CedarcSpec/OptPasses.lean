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
  CedarcSpec.OptPasses — prototype: optimization passes at every level of the compiler.

  A *level* is a representation of the program being compiled (typed policies, items, the
  dispatch tree, structured code, bytecode) with the relation `Sim` that says what a step at
  that level must keep, and the invariant `Inv` that the input of a step may assume and its
  output must keep. A *step* is a function on the level with one proof that its result keeps
  the invariant and is `Sim` to its input. `Step.pipeline` composes any list of steps of a
  level into one step, with the proof by induction, so a new step adds one function and one
  proof and no theorem of the pipeline changes.

  The compiler runs the sequences stated at the end of this file (`fullPolicySteps`,
  `decisionPolicySteps`, `decisionItemSteps`, `decisionCodeSteps`, `fullCodeSteps`), the level 2
  sequence `phaseSteps` (`OptPassesTree.lean`) and the level 4 sequence `progSteps`
  (`OptPassesBytecode.lean`): `Exec/Steps.lean` (`Exec/Tree.lean` for `phaseTree`) has the plain function of each,
  `Exec/Authorizer.lean` calls them, and `fullPolicySteps_run` and its siblings say they are the same.
  `OptPassesTree.lean` (trees with the shape the lowering reads) and `OptPassesBytecode.lean` (the
  relocation of a deleting step and `dropNopJumpsStep`) extend levels 2 and 4;
  `OptPassesTransfer.lean` and `OptPassesFacts.lean` carry the end-to-end statements along `Sim`.
-/
import CedarcSpec.Exec.Policy
import CedarcSpec.Exec.Normalize
import CedarcSpec.Exec.Rewrite
import CedarcSpec.Exec.Steps
import CedarcSpec.Exec.Tree
import CedarcSpec.Semantics.TreeSem
import CedarcSpec.Semantics.IRSem
import CedarcSpec.Thm.Program.Assemble
import CedarcSpec.Thm.Program.Forward
import CedarcSpec.Thm.Authorization.NormalizeP
import CedarcSpec.Thm.Authorization.Normalize
import CedarcSpec.Thm.Pass.Simplify
import CedarxSpec.Semantics.ProgSem
import Cedar.Thm.Validation.Typechecker.Types

namespace Cedarc.OptPasses
open Cedar.Spec Cedar.Validation Cedar.Thm Cedarc Cedarc.IR Cedarc.Pass Cedarc.Rewrite

/-! ### The interface -/

/-- A level of the compiler: `ctx` is what the step may read (the environments), `α` the
    representation. `Inv` holds of the input of the pipeline and is kept by every step; `Sim`
    says that the second value means what the first means. -/
structure Level (ctx α : Type) where
  Inv : ctx → α → Prop
  Sim : ctx → α → α → Prop
  refl : ∀ c a, Sim c a a
  trans : ∀ c a b d, Sim c a b → Sim c b d → Sim c a d

/-- A step of the level `L`: the output keeps the invariant and means what the input means.
    A step that also computes what the invariant says about its output (a new typing, for
    example) shows it in `inv`. -/
structure Step {ctx α : Type} (L : Level ctx α) where
  run : ctx → α → α
  inv : ∀ c a, L.Inv c a → L.Inv c (run c a)
  sim : ∀ c a, L.Inv c a → L.Sim c a (run c a)

namespace Step
variable {ctx α : Type} {L : Level ctx α}

/-- The step that does nothing. -/
def skip (L : Level ctx α) : Step L :=
  ⟨fun _ a => a, fun _ _ h => h, fun c a _ => L.refl c a⟩

/-- `s`, then `t`. -/
def comp (s t : Step L) : Step L where
  run c a := t.run c (s.run c a)
  inv c a h := t.inv c _ (s.inv c a h)
  sim c a h := L.trans c _ _ _ (s.sim c a h) (t.sim c _ (s.inv c a h))

/-- The steps in order. This is the super-step of the level. -/
def pipeline (L : Level ctx α) : List (Step L) → Step L
  | [] => skip L
  | s :: ss => comp s (pipeline L ss)

end Step

/-! ### Level 0: a typed policy

The observation `status` keeps the status of the policy (the full program writes it to a
slot); `decision` keeps whether it is satisfied. The rules that hold only under `decision`
(an erroring policy counts as unsatisfied) are steps of `Level0 .decision`. The typing is
part of the value, and `Inv` says it is the typing of the policy (`mergedIn`), so a step
that rewrites the policy returns the typing of its result, and proves it. -/

inductive Obs where
  | status
  | decision

/-- What an observer sees of a policy on a request. -/
def Obs.of : Obs → Policy → Request → Entities → UInt8
  | .status, p, req, es => stat p.toExpr req es
  | .decision, p, req, es => if stat p.toExpr req es = 1 then 1 else 0

/-- The policy `q` is the same to `o` as `p`, on the requests of `envs`: it has the id and the
    effect of `p`, it is no larger (`exprNodes`, which the size bounds of the compiled program
    read), and `o.of` agrees on every request of an environment of `envs`. -/
def PolicySim (o : Obs) (envs : List TypeEnv) (p q : Policy) : Prop :=
  q.id = p.id ∧ q.effect = p.effect ∧ Compiler.exprNodes q.toExpr ≤ Compiler.exprNodes p.toExpr ∧
    ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
      o.of q req es = o.of p req es

def Level0 (o : Obs) : Level (List TypeEnv) (Policy × Merged.MTypedExpr) where
  Inv envs a := mergedIn a.1 envs = .ok a.2
  Sim envs a b := PolicySim o envs a.1 b.1
  refl _ _ := ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl⟩
  trans _ _ _ _ h₁ h₂ := ⟨h₂.1.trans h₁.1, h₂.2.1.trans h₁.2.1, Nat.le_trans h₂.2.2.1 h₁.2.2.1,
    fun he hm => (h₂.2.2.2 he hm).trans (h₁.2.2.2 he hm)⟩

/-- A step from a rewrite of the policy that is the same to `o`, with the retyping done by
    `mergedIn`. If the rewritten policy does not type, the policy is kept. It is the step
    to use when no typed rewrite is at hand; its cost is one `mergedIn` of the new policy. -/
def retype (o : Obs) (rw : Policy → Policy)
    (h : ∀ envs p, PolicySim o envs p (rw p)) : Step (Level0 o) where
  run envs a :=
    match mergedIn (rw a.1) envs with
    | .ok n => (rw a.1, n)
    | .error _ => a
  inv envs a hi := by
    cases hm : mergedIn (rw a.1) envs with
    | ok n => simpa [Level0, hm]
    | error _ => exact hi
  sim envs a _ := by
    cases hm : mergedIn (rw a.1) envs with
    | ok n => exact h envs a.1
    | error _ => exact (Level0 o).refl envs a

/-- The existing rewrite `normMerged` as a step: it computes the new typing from the old one
    without typing again, and `normMerged_inv` is the proof that it is the typing of the new
    policy. It is the same to `status`, and so to `decision`. -/
def normStep (o : Obs) : Step (Level0 o) where
  run _ a := Normalize.normMerged a.1 a.2
  inv _ a hi := (Proof.normMerged_inv hi).2
  sim _ a hi := by
    have h := (Proof.normMerged_inv hi).1
    refine ⟨Proof.Normed.id h, Proof.Normed.effect h, Nat.le_of_eq (Proof.Normed.nodes h),
      fun {req es env} _ _ => ?_⟩
    have e := Proof.Normed.eval h req es
    cases o <;> simp only [Obs.of, stat, e] <;> rfl

/-! ### Level 1: the items of a leaf

A leaf is a list of items (position, policy, typing). `decision` sees only whether some
permit and some forbid is satisfied, so the order and the number of items do not matter;
`status` sees the status of each position, so only the order does not. -/

def obsItems (o : Obs) (req : Request) (es : Entities) (its : List Item) :
    List (Nat × Effect × UInt8) :=
  its.map fun it => (it.1, it.2.1.effect, o.of it.2.1 req es)

def ItemsSim (o : Obs) (envs : List TypeEnv) (its its' : List Item) : Prop :=
  ∀ {req es env}, InstanceOfWellFormedEnvironment req es env → env ∈ envs →
    match o with
    | .status => (obsItems o req es its').Perm (obsItems o req es its)
    | .decision => ∀ a : Bool, (∃ it ∈ its', (it.2.1.effect == .permit) = a ∧ o.of it.2.1 req es = 1) ↔
        (∃ it ∈ its, (it.2.1.effect == .permit) = a ∧ o.of it.2.1 req es = 1)

def Level1 (o : Obs) : Level (List TypeEnv) (List Item) where
  Inv envs its := ∀ it ∈ its, mergedIn it.2.1 envs = .ok it.2.2
  Sim envs its its' := ItemsSim o envs its its'
  refl _ _ := by
    intro req es env _ _
    cases o
    · exact List.Perm.refl _
    · intro a; exact Iff.rfl
  trans _ _ _ _ h₁ h₂ := by
    intro req es env he hm
    have a₁ := h₁ he hm
    have a₂ := h₂ he hm
    cases o
    · exact a₂.trans a₁
    · intro a; exact (a₂ a).trans (a₁ a)

/-- The step on the items of a leaf that applies a step of level 0 to each. -/
def mapItems (o : Obs) (s : Step (Level0 o)) : Step (Level1 o) where
  run envs its := its.map fun it =>
    let r := s.run envs (it.2.1, it.2.2)
    (it.1, r.1, r.2)
  inv envs its hi := by
    intro it hit
    obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
    exact s.inv envs (jt.2.1, jt.2.2) (hi jt hjt)
  sim envs its hi := by
    intro req es env he hm
    have key : ∀ jt ∈ its, ∀ r, r = s.run envs (jt.2.1, jt.2.2) →
        r.1.effect = jt.2.1.effect ∧ o.of r.1 req es = o.of jt.2.1 req es := by
      intro jt hjt r hr
      have := s.sim envs (jt.2.1, jt.2.2) (hi jt hjt)
      subst hr
      exact ⟨this.2.1, this.2.2.2 he hm⟩
    cases o
    · have : obsItems .status req es (its.map fun it =>
          let r := s.run envs (it.2.1, it.2.2); (it.1, r.1, r.2)) = obsItems .status req es its := by
        unfold obsItems
        rw [List.map_map]
        apply List.map_congr_left
        intro jt hjt
        obtain ⟨h1, h2⟩ := key jt hjt _ rfl
        simp only [Function.comp, h1, h2]
      simp only [this]
      exact List.Perm.refl _
    · intro a
      constructor
      · rintro ⟨it, hit, ha, hs⟩
        obtain ⟨jt, hjt, rfl⟩ := List.mem_map.mp hit
        obtain ⟨h1, h2⟩ := key jt hjt _ rfl
        exact ⟨jt, hjt, by simpa [h1] using ha, by simpa [h2] using hs⟩
      · rintro ⟨jt, hjt, ha, hs⟩
        obtain ⟨h1, h2⟩ := key jt hjt _ rfl
        exact ⟨_, List.mem_map.mpr ⟨jt, hjt, rfl⟩, by simpa [h1] using ha, by simpa [h2] using hs⟩

/-- A step of level 1 that does not look inside the items: the order of the items does not
    matter to either observation. -/
def reverseItems (o : Obs) : Step (Level1 o) where
  run _ its := its.reverse
  inv _ its hi := fun it hit => hi it (List.mem_reverse.mp hit)
  sim _ its _ := by
    intro req es env _ _
    cases o
    · simp [obsItems, List.map_reverse]
    · intro a; simp [List.mem_reverse]

/-! ### Level 2: the dispatch tree

What a tree means is `holds` (`Semantics/TreeSem.lean`); a step keeps it for every property
of the items. The lowering of the tree adds the early exit (`Thm/Pass/Order.lean`), which
reads the shape of the tree, so a step of this level that is to be lowered also needs the
facts that `lowerTree_phase` reads of its input; that is not part of `Sim` here. -/

def Level2 (α : Type) : Level Unit (Tree α) where
  Inv _ _ := True
  Sim _ t t' := ∀ (req : Request) (q : α → Prop), holds req q t' ↔ holds req q t
  refl _ _ := fun _ _ => Iff.rfl
  trans _ _ _ _ h₁ h₂ := fun req q => (h₂ req q).trans (h₁ req q)

/-- `seq t halt` is `t`, at the root. -/
def dropHalt (α : Type) : Step (Level2 α) where
  run _ t := match t with
    | .seq a .halt => a
    | t => t
  inv _ _ _ := trivial
  sim _ t _ := by
    intro req q
    match t with
    | .seq a .halt => simp [holds]
    | .leaf .. | .action .. | .typeIs .. | .uid .. | .halt => exact Iff.rfl
    | .seq a (.leaf ..) | .seq a (.action ..) | .seq a (.typeIs ..) | .seq a (.uid ..)
    | .seq a (.seq ..) => exact Iff.rfl

/-! ### Level 3: structured code

The meaning is `Code.exec` on every request and frame. The assembler is proved for the codes
that satisfy `LeavesCompile` and `LeavesOK` (`Thm/Program/Assemble.lean`), so a step also
keeps them. -/

def ExecEq (c c' : Code) : Prop :=
  ∀ req es t fr, c'.exec req es t fr = c.exec req es t fr

def CodeSim (c c' : Code) : Prop :=
  ExecEq c c' ∧ (LeavesCompile c → LeavesCompile c') ∧ ∀ E, LeavesOK E c → LeavesOK E c'

theorem CodeSim.refl (c : Code) : CodeSim c c := ⟨fun _ _ _ _ => rfl, id, fun _ => id⟩

theorem CodeSim.trans {a b c : Code} (h₁ : CodeSim a b) (h₂ : CodeSim b c) : CodeSim a c :=
  ⟨fun req es t fr => (h₂.1 req es t fr).trans (h₁.1 req es t fr),
   fun h => h₂.2.1 (h₁.2.1 h), fun E h => h₂.2.2 E (h₁.2.2 E h)⟩

def Level3 : Level Unit Code where
  Inv _ _ := True
  Sim _ c c' := CodeSim c c'
  refl _ c := CodeSim.refl c
  trans _ _ _ _ h₁ h₂ := CodeSim.trans h₁ h₂

theorem CodeSim.seq {a a' b b' : Code} (ha : CodeSim a a') (hb : CodeSim b b') :
    CodeSim (.seq a b) (.seq a' b') := by
  refine ⟨fun req es t fr => ?_, fun h => ⟨ha.2.1 h.1, hb.2.1 h.2⟩,
    fun E h => ⟨ha.2.2 E h.1, hb.2.2 E h.2⟩⟩
  simp only [Code.exec, ha.1 req es t fr]
  cases a.exec req es t fr <;> simp [hb.1 req es t]

theorem CodeSim.cond {a a' b b' : Code} (ha : CodeSim a a') (hb : CodeSim b b') :
    CodeSim (.cond a b) (.cond a' b') := by
  refine ⟨fun req es t fr => ?_, fun h => ⟨ha.2.1 h.1, hb.2.1 h.2⟩,
    fun E h => ⟨ha.2.2 E h.1, hb.2.2 E h.2⟩⟩
  simp only [Code.exec]
  split <;> simp [ha.1 req es t, hb.1 req es t]

theorem CodeSim.handle {a a' b b' : Code} (ha : CodeSim a a') (hb : CodeSim b b') :
    CodeSim (.handle a b) (.handle a' b') := by
  refine ⟨fun req es t fr => ?_, fun h => ⟨ha.2.1 h.1, hb.2.1 h.2⟩,
    fun E h => ⟨ha.2.2 E h.1, hb.2.2 E h.2⟩⟩
  simp only [Code.exec, ha.1 req es true fr, hb.1 req es false]

theorem CodeSim.uidIn (v : Var) (us : List EntityUID) {a a' b b' : Code}
    (ha : CodeSim a a') (hb : CodeSim b b') : CodeSim (.uidIn v us a b) (.uidIn v us a' b') := by
  refine ⟨fun req es t fr => ?_, fun h => ⟨ha.2.1 h.1, hb.2.1 h.2⟩,
    fun E h => ⟨fun u hu hm => ha.2.2 E (h.1 u hu hm), fun u hu hm => hb.2.2 E (h.2 u hu hm)⟩⟩
  simp only [Code.exec]
  cases entityVar req v with
  | none => rfl
  | some u => split <;> simp [ha.1 req es t, hb.1 req es t]

theorem CodeSim.typeIs (v : Var) (ty : EntityType) {a a' b b' : Code}
    (ha : CodeSim a a') (hb : CodeSim b b') : CodeSim (.typeIs v ty a b) (.typeIs v ty a' b') := by
  refine ⟨fun req es t fr => ?_, fun h => ⟨ha.2.1 h.1, hb.2.1 h.2⟩,
    fun E h => ⟨fun u hu hm => ha.2.2 E (h.1 u hu hm), fun u hu hm => hb.2.2 E (h.2 u hu hm)⟩⟩
  simp only [Code.exec]
  cases entityVar req v with
  | none => rfl
  | some u => split <;> simp [ha.1 req es t, hb.1 req es t]

theorem CodeSim.guard (m : Merged.MTypedExpr) {a a' : Code} (ha : CodeSim a a') :
    CodeSim (.guard m a) (.guard m a') := by
  refine ⟨fun req es t fr => ?_, fun h => ⟨h.1, ha.2.1 h.2⟩,
    fun E h => ⟨h.1, fun he => ha.2.2 E (h.2 he)⟩⟩
  simp only [Code.exec]
  split <;> simp [ha.1 req es t]

/-- The rewrite of `c` by the local rule `r`, applied to each node after its children. -/
def rewrite (r : Code → Code) : Code → Code
  | .seq a b => r (.seq (rewrite r a) (rewrite r b))
  | .cond a b => r (.cond (rewrite r a) (rewrite r b))
  | .handle a b => r (.handle (rewrite r a) (rewrite r b))
  | .uidIn v us a b => r (.uidIn v us (rewrite r a) (rewrite r b))
  | .typeIs v ty a b => r (.typeIs v ty (rewrite r a) (rewrite r b))
  | .guard m a => r (.guard m (rewrite r a))
  | c => r c

theorem rewrite_sim (r : Code → Code) (hr : ∀ c, CodeSim c (r c)) : ∀ c, CodeSim c (rewrite r c)
  | .seq a b => (CodeSim.seq (rewrite_sim r hr a) (rewrite_sim r hr b)).trans (hr _)
  | .cond a b => (CodeSim.cond (rewrite_sim r hr a) (rewrite_sim r hr b)).trans (hr _)
  | .handle a b => (CodeSim.handle (rewrite_sim r hr a) (rewrite_sim r hr b)).trans (hr _)
  | .uidIn v us a b => (CodeSim.uidIn v us (rewrite_sim r hr a) (rewrite_sim r hr b)).trans (hr _)
  | .typeIs v ty a b => (CodeSim.typeIs v ty (rewrite_sim r hr a) (rewrite_sim r hr b)).trans (hr _)
  | .guard m a => (CodeSim.guard m (rewrite_sim r hr a)).trans (hr _)
  | .expr _ => hr _ | .actionEq _ => hr _ | .lit _ => hr _ | .pick _ => hr _
  | .setRes _ => hr _ | .setErr _ => hr _ | .halt => hr _ | .skip => hr _

/-- A step of level 3 from a local rule with its proof. -/
def codeStep (r : Code → Code) (hr : ∀ c, CodeSim c (r c)) : Step Level3 where
  run _ c := rewrite r c
  inv _ _ _ := trivial
  sim _ c _ := rewrite_sim r hr c

/-- `skip; c` and `c; skip` are `c`. -/
def skipRule : Code → Code
  | .seq .skip c => c
  | .seq c .skip => c
  | c => c

theorem skipRule_sim (c : Code) : CodeSim c (skipRule c) := by
  unfold skipRule
  split
  · exact ⟨fun req es t fr => by simp [Code.exec], fun h => h.2, fun E h => h.2⟩
  · rename_i c' _
    refine ⟨fun req es t fr => ?_, fun h => h.1, fun E h => h.1⟩
    cases h : c'.exec req es t fr <;> simp [Code.exec, h]
  · exact CodeSim.refl _

def dropSkips : Step Level3 := codeStep skipRule skipRule_sim

open Cedarx Cedarx.ProgSem

/-- The existing pass `mergeAction` as a step, from its three theorems. -/
def mergeActionStep : Step Level3 where
  run _ c := mergeAction c
  inv _ _ _ := trivial
  sim _ c _ := ⟨fun req es t fr => mergeAction_exec c req es t fr,
    mergeAction_leavesCompile c, fun E => mergeAction_leavesOK E c⟩

/-! ### Level 4: bytecode

The meaning is the run of the program machine (`Cedarx.ProgSem.prun`). `Refines`: wherever
the old program has a verdict other than a fault, the new one has the same, so a step may
rely on the program being well typed. The invariant is `IR.FwdProg`: every step of the run
increases the program counter (`Thm/Program/Forward.lean`), so a run ends within as many steps
as the program has instructions (`IR.prun_fwd`), the fuel at which the VM is proved against the
machine. The assembler's output has it (`IR.assemble_forward`). -/

def PEvaluates (c : CompiledProg) (req : Request) (es : Entities) (o : POut) : Prop :=
  ∃ fuel, prun fuel c req es = o ∧ o ≠ .outOfFuel

def Level4 : Level Unit CompiledProg where
  Inv _ c := IR.FwdProg c
  Sim _ c c' := ∀ req es o, o ≠ POut.fault → PEvaluates c req es o → PEvaluates c' req es o
  refl _ _ := fun _ _ _ _ h => h
  trans _ _ _ _ h₁ h₂ := fun req es o hf h => h₂ req es o hf (h₁ req es o hf h)

/-- The step on bytecode that does nothing: the place a peephole pass goes. -/
def noPeephole : Step Level4 := Step.skip Level4

/-! ### Level 0: `dedupConj`

A conjunct of a `when` body that is syntactically equal to an earlier conjunct of the policy
(the scope, an earlier condition, or an earlier conjunct of the same body) is deleted. Reaching
the later one means the earlier one evaluated to `true`, so the later one evaluates to `true`
too, and leaving it out changes neither the value nor the errors. This needs no typing: the
rule is the same to `status` for every request. The typing of the result is recomputed by
`retype`; a fused version would have to give a `Typed` rewrite for the deletion. -/

/-- The result of an expression as a Boolean, as `&&` reads it. -/
def asB (e : Expr) (req : Request) (es : Entities) : Except Error Bool := (evaluate e req es).as Bool

theorem asB_and (a b : Expr) (req : Request) (es : Entities) :
    asB (.and a b) req es = match asB a req es with
      | .error e => .error e
      | .ok false => .ok false
      | .ok true => asB b req es := by
  unfold asB
  simp only [evaluate]
  rcases ha : (evaluate a req es).as Bool with e | (_ | _) <;>
    rcases hb : (evaluate b req es).as Bool with e' | (_ | _) <;>
    simp [ha, hb, Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure]

theorem eval_and_of (a b : Expr) (req : Request) (es : Entities) :
    evaluate (.and a b) req es = match asB a req es with
      | .error e => .error e
      | .ok false => .ok (.prim (.bool false))
      | .ok true => (asB b req es).map fun r => .prim (.bool r) := by
  unfold asB
  simp only [evaluate]
  rcases ha : (evaluate a req es).as Bool with e | (_ | _) <;>
    rcases hb : (evaluate b req es).as Bool with e' | (_ | _) <;>
    simp [ha, hb, Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure, Functor.map,
      Except.map]

/-- If `a` and `a'` agree, and `b` and `b'` agree when `a` is `true`, then `a && b` and `a' && b'`
    agree, as Booleans and as values. -/
theorem and_cong {a a' b b' : Expr} {req : Request} {es : Entities}
    (ha : asB a' req es = asB a req es) (hb : asB a req es = .ok true → asB b' req es = asB b req es) :
    asB (.and a' b') req es = asB (.and a b) req es ∧
    evaluate (.and a' b') req es = evaluate (.and a b) req es := by
  rw [asB_and, asB_and, eval_and_of, eval_and_of, ha]
  rcases h : asB a req es with e | (_ | _)
  · simp
  · simp
  · simp [hb h]

/-- The conjuncts in order, as `&&` evaluates them: it goes on only past a `true`. -/
def chain (req : Request) (es : Entities) : List Expr → Except Error Bool
  | [] => .ok true
  | x :: xs => match asB x req es with
    | .ok true => chain req es xs
    | r => r

theorem chain_true (req : Request) (es : Entities) :
    ∀ xs : List Expr, chain req es xs = .ok true ↔ ∀ x ∈ xs, asB x req es = .ok true
  | [] => by simp [chain]
  | x :: xs => by
    simp only [chain, List.mem_cons, forall_eq_or_imp]
    rcases h : asB x req es with e | (_ | _)
    · simp
    · simp
    · simp [chain_true req es xs]

theorem asB_foldAnd (req : Request) (es : Entities) (xs : List Expr) :
    ∀ A : Expr, asB (Normalize.foldAnd A xs) req es = match asB A req es with
      | .ok true => chain req es xs
      | r => r := by
  induction xs with
  | nil =>
    intro A
    show asB A req es = _
    rcases asB A req es with e | (_ | _) <;> simp [chain]
  | cons x xs ih =>
    intro A
    show asB (Normalize.foldAnd (.and A x) xs) req es = _
    rw [ih, asB_and]
    rcases h : asB A req es with e | (_ | _)
    · simp
    · simp
    · simp only [chain]

theorem asB_foldL (req : Request) (es : Entities) :
    ∀ xs : List Expr, asB (foldL xs) req es = chain req es xs
  | [] => by simp [foldL, chain, asB, evaluate, Result.as, Coe.coe, Value.asBool, pure, Except.pure]
  | h :: t => by
    show asB (Normalize.foldAnd h t) req es = _
    rw [asB_foldAnd]
    simp only [chain]

theorem asB_conds (req : Request) (es : Entities) :
    ∀ cs : Conditions, asB cs.toExpr req es = chain req es (cs.map Condition.toExpr)
  | [] => by simp [Conditions.toExpr, chain, asB, evaluate, Result.as, Coe.coe, Value.asBool, pure, Except.pure]
  | [c] => by
    rw [Proof.toExpr_single]
    simp only [List.map_cons, List.map_nil, chain]
    rcases asB c.toExpr req es with e | (_ | _) <;> simp [chain]
  | c :: d :: cs => by
    rw [Proof.toExpr_cons_cons, asB_and, asB_conds req es (d :: cs)]
    simp only [List.map_cons, chain]
    rcases asB c.toExpr req es with e | (_ | _) <;> simp

theorem asB_policy (p : Policy) (req : Request) (es : Entities) :
    asB p.toExpr req es = chain req es
      (p.principalScope.toExpr :: p.actionScope.toExpr :: p.resourceScope.toExpr ::
        p.condition.map Condition.toExpr) := by
  unfold Policy.toExpr
  rw [asB_and, asB_and, asB_and, asB_conds]
  simp only [chain]
  rcases asB p.principalScope.toExpr req es with e | (_ | _) <;> simp
  all_goals
    rcases asB p.actionScope.toExpr req es with e | (_ | _) <;> simp
    all_goals
      rcases asB p.resourceScope.toExpr req es with e | (_ | _) <;> simp

/-- `seen` is true on `req`, `es`. -/
def Ctx (req : Request) (es : Entities) (seen : List Expr) : Prop := ∀ s ∈ seen, asB s req es = .ok true

theorem chain_dedup (req : Request) (es : Entities) :
    ∀ (xs seen : List Expr), Ctx req es seen → chain req es (dedupList seen xs) = chain req es xs
  | [], _, _ => rfl
  | x :: xs, seen, hs => by
    unfold dedupList
    split
    · rename_i hx
      have := hs x hx
      simp only [chain, this]
      exact chain_dedup req es xs seen hs
    · simp only [chain]
      rcases h : asB x req es with e | (_ | _)
      · rfl
      · rfl
      · exact chain_dedup req es xs (x :: seen) (by
          intro s hm
          rcases List.mem_cons.mp hm with rfl | hm
          · exact h
          · exact hs s hm)

theorem foldL_spineList (b : Expr) : foldL (spineList b) = b := Proof.foldAnd_spineE b

theorem asB_dedupBody (req : Request) (es : Entities) (seen : List Expr) (b : Expr)
    (hs : Ctx req es seen) : asB (dedupBody seen b) req es = asB b req es := by
  rw [dedupBody, asB_foldL, chain_dedup req es _ _ hs, ← asB_foldL, foldL_spineList]

theorem condSeen_true (req : Request) (es : Entities) (c : Condition)
    (h : asB c.toExpr req es = .ok true) : Ctx req es (condSeen c) := by
  intro s hm
  unfold condSeen at hm
  rcases List.mem_cons.mp hm with rfl | hm
  · exact h
  · obtain ⟨kind, body⟩ := c
    cases kind
    · have h' : chain req es (spineList body) = .ok true := by
        rw [← asB_foldL, foldL_spineList]; exact h
      exact (chain_true req es _).1 h' s hm
    · simp at hm

theorem asB_dedupCond (req : Request) (es : Entities) (seen : List Expr) (c : Condition)
    (hs : Ctx req es seen) : asB (dedupCond seen c).toExpr req es = asB c.toExpr req es := by
  obtain ⟨kind, body⟩ := c
  cases kind
  · exact asB_dedupBody req es seen body hs
  · rfl

theorem chain_conds (req : Request) (es : Entities) :
    ∀ (cs : Conditions) (seen : List Expr), Ctx req es seen →
      chain req es ((dedupConds seen cs).map Condition.toExpr) = chain req es (cs.map Condition.toExpr)
  | [], _, _ => rfl
  | c :: cs, seen, hs => by
    simp only [dedupConds, List.map_cons, chain]
    rw [asB_dedupCond req es seen c hs]
    rcases h : asB c.toExpr req es with e | (_ | _)
    · rfl
    · rfl
    · exact chain_conds req es cs _ (by
        intro s hm
        rcases List.mem_append.mp hm with hm | hm
        · exact condSeen_true req es c h s hm
        · exact hs s hm)

theorem dedupPolicy_eval (p : Policy) (req : Request) (es : Entities) :
    evaluate (dedupPolicy p).toExpr req es = evaluate p.toExpr req es := by
  unfold Policy.toExpr
  refine (and_cong (a := p.principalScope.toExpr) rfl fun h1 => ?_).2
  refine (and_cong (a := p.actionScope.toExpr) rfl fun h2 => ?_).1
  refine (and_cong (a := p.resourceScope.toExpr) rfl fun h3 => ?_).1
  show asB (dedupPolicy p).condition.toExpr req es = _
  rw [asB_conds, asB_conds]
  exact chain_conds req es _ _ (by
    intro s hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;> assumption)

/-! The rewrite does not make the policy larger: a body keeps a sublist of its conjuncts, and
`foldL` of a sublist has no more nodes. -/

theorem nodes_foldAnd (t : List Expr) : ∀ a : Expr,
    Compiler.exprNodes (Normalize.foldAnd a t) =
      Compiler.exprNodes a + (t.map Compiler.exprNodes).sum + t.length := by
  induction t with
  | nil => intro a; simp [Normalize.foldAnd]
  | cons x t ih =>
    intro a
    show Compiler.exprNodes (Normalize.foldAnd (.and a x) t) = _
    rw [ih]
    simp only [Compiler.exprNodes, List.map_cons, List.sum_cons, List.length_cons]
    omega

theorem exprNodes_pos (e : Expr) : 1 ≤ Compiler.exprNodes e := by
  cases e <;> simp [Compiler.exprNodes] <;> omega

theorem sublist_sum_nodes {xs ys : List Expr} (h : xs.Sublist ys) :
    (xs.map Compiler.exprNodes).sum + xs.length ≤ (ys.map Compiler.exprNodes).sum + ys.length := by
  induction h with
  | slnil => simp
  | cons a _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
  | cons_cons a _ ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega

theorem nodes_foldL {xs ys : List Expr} (h : xs.Sublist ys) (hy : ys ≠ []) :
    Compiler.exprNodes (foldL xs) ≤ Compiler.exprNodes (foldL ys) := by
  have hS := sublist_sum_nodes h
  obtain ⟨y, ys', rfl⟩ : ∃ y ys', ys = y :: ys' := by
    cases ys with
    | nil => exact absurd rfl hy
    | cons y ys' => exact ⟨y, ys', rfl⟩
  have hy1 : Compiler.exprNodes (foldL (y :: ys')) =
      Compiler.exprNodes y + (ys'.map Compiler.exprNodes).sum + ys'.length := nodes_foldAnd ys' y
  have := exprNodes_pos y
  cases xs with
  | nil =>
    rw [hy1]
    show Compiler.exprNodes (Expr.lit (.bool true)) ≤ _
    simp only [Compiler.exprNodes]
    omega
  | cons x xs' =>
    have hx1 : Compiler.exprNodes (foldL (x :: xs')) =
        Compiler.exprNodes x + (xs'.map Compiler.exprNodes).sum + xs'.length := nodes_foldAnd xs' x
    simp only [List.map_cons, List.sum_cons, List.length_cons] at hS
    omega

theorem dedupList_sublist (seen : List Expr) : ∀ xs : List Expr, (dedupList seen xs).Sublist xs
  | [] => List.Sublist.slnil
  | x :: xs => by
    unfold dedupList
    split
    · exact (dedupList_sublist seen xs).cons _
    · exact (dedupList_sublist (x :: seen) xs).cons₂ _

theorem nodes_dedupBody (seen : List Expr) (b : Expr) :
    Compiler.exprNodes (dedupBody seen b) ≤ Compiler.exprNodes b := by
  have h := nodes_foldL (dedupList_sublist seen (spineList b)) (by simp [spineList])
  rw [foldL_spineList] at h
  exact h

theorem nodes_dedupCond (seen : List Expr) (c : Condition) :
    Compiler.exprNodes (dedupCond seen c).toExpr ≤ Compiler.exprNodes c.toExpr := by
  obtain ⟨kind, body⟩ := c
  cases kind
  · exact nodes_dedupBody seen body
  · exact Nat.le_refl _

theorem nodes_dedupConds : ∀ (cs : Conditions) (seen : List Expr),
    Compiler.exprNodes (dedupConds seen cs).toExpr ≤ Compiler.exprNodes cs.toExpr
  | [], _ => Nat.le_refl _
  | [c], seen => by
    show Compiler.exprNodes (Conditions.toExpr [dedupCond seen c]) ≤ _
    rw [Proof.toExpr_single, Proof.toExpr_single]
    exact nodes_dedupCond seen c
  | c :: d :: cs, seen => by
    show Compiler.exprNodes (Conditions.toExpr (dedupCond seen c :: dedupConds (condSeen c ++ seen) (d :: cs))) ≤ _
    have e : dedupConds (condSeen c ++ seen) (d :: cs) =
        dedupCond (condSeen c ++ seen) d :: dedupConds (condSeen d ++ (condSeen c ++ seen)) cs := rfl
    rw [e, Proof.toExpr_cons_cons, Proof.toExpr_cons_cons, ← e]
    have h1 := nodes_dedupCond seen c
    have h2 := nodes_dedupConds (d :: cs) (condSeen c ++ seen)
    simp only [Compiler.exprNodes]
    omega

theorem nodes_dedupPolicy (p : Policy) :
    Compiler.exprNodes (dedupPolicy p).toExpr ≤ Compiler.exprNodes p.toExpr := by
  unfold Policy.toExpr
  have := nodes_dedupConds p.condition
    [p.principalScope.toExpr, p.actionScope.toExpr, p.resourceScope.toExpr]
  simp only [dedupPolicy, Compiler.exprNodes]
  omega

theorem dedupPolicy_sim (o : Obs) (envs : List TypeEnv) (p : Policy) :
    PolicySim o envs p (dedupPolicy p) :=
  ⟨rfl, rfl, nodes_dedupPolicy p, fun {req es _} _ _ => by
    have e : stat (dedupPolicy p).toExpr req es = stat p.toExpr req es := by
      unfold stat; rw [dedupPolicy_eval]
    cases o <;> simp only [Obs.of, e]⟩

/-- Delete the conjuncts of the `when` bodies of a policy that repeat an earlier conjunct
    (`dedupPolicy`), and compute the typing of the result again (`retypeWith`). Sound for
    `status`, so for `decision`, with no typing. A policy with nothing deleted is returned
    as it is, with its typing; if the rewritten policy does not type, the input is kept.
    The retyping is the statement-level choice of the design: a fused version would have to give
    a `Typed` rewrite for the deletion. -/
def dedupConj (o : Obs) : Step (Level0 o) where
  run := retypeWith
  inv envs a hi := by
    unfold retypeWith
    split
    · exact hi
    · cases hm : mergedIn (dedupPolicy a.1) envs with
      | ok n => simpa [Level0, hm]
      | error _ => exact hi
  sim envs a _ := by
    unfold retypeWith
    split
    · exact (Level0 o).refl envs a
    · cases hm : mergedIn (dedupPolicy a.1) envs with
      | ok n => exact dedupPolicy_sim o envs a.1
      | error _ => exact (Level0 o).refl envs a

/-! ### Level 1: `dropDominated`

`Dominates Q P`: `Q` has the effect and the scopes of `P`, and each condition of `Q` is a
condition of `P`. If `P` is satisfied then every condition of `P` and the scopes hold, so `Q` is. -/

def Dominates (Q P : Policy) : Prop :=
  Q.effect = P.effect ∧ Q.principalScope = P.principalScope ∧ Q.actionScope = P.actionScope ∧
    Q.resourceScope = P.resourceScope ∧ ∀ c ∈ Q.condition, c ∈ P.condition

instance (Q P : Policy) : Decidable (Dominates Q P) := by unfold Dominates; infer_instance

theorem dominates_iff {Q P : Policy} : dominates Q P = true ↔ Dominates Q P := by
  simp [dominates, Dominates, List.all_eq_true, and_assoc]

theorem Dominates.refl (P : Policy) : Dominates P P := ⟨rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem Dominates.trans {R Q P : Policy} (h₁ : Dominates R Q) (h₂ : Dominates Q P) : Dominates R P :=
  ⟨h₁.1.trans h₂.1, h₁.2.1.trans h₂.2.1, h₁.2.2.1.trans h₂.2.2.1, h₁.2.2.2.1.trans h₂.2.2.2.1,
   fun c hc => h₂.2.2.2.2 c (h₁.2.2.2.2 c hc)⟩

theorem asB_true_iff (e : Expr) (req : Request) (es : Entities) :
    asB e req es = .ok true ↔ evaluate e req es = .ok (.prim (.bool true)) := by
  unfold asB
  rcases h : evaluate e req es with err | v
  · simp [Result.as]
  · rcases v with pv | _ | _ | _ <;>
      simp [Result.as, Coe.coe, Value.asBool, bind, Except.bind, pure, Except.pure]
    rcases pv with b | _ | _ | _ | _ <;> simp

/-- If `P` is satisfied, a policy that dominates it is. -/
theorem Dominates.sat {Q P : Policy} (h : Dominates Q P) {req : Request} {es : Entities}
    (hp : evaluate P.toExpr req es = .ok (.prim (.bool true))) :
    evaluate Q.toExpr req es = .ok (.prim (.bool true)) := by
  rw [← asB_true_iff] at hp ⊢
  rw [asB_policy, chain_true] at hp ⊢
  obtain ⟨he, h1, h2, h3, hc⟩ := h
  intro x hx
  apply hp
  simp only [List.mem_cons, List.mem_map] at hx ⊢
  rw [h1, h2, h3] at hx
  rcases hx with hx | hx | hx | ⟨c, hc', rfl⟩
  · exact .inl hx
  · exact .inr (.inl hx)
  · exact .inr (.inr (.inl hx))
  · exact .inr (.inr (.inr ⟨c, hc c hc', rfl⟩))

theorem obsDecision_iff (p : Policy) (req : Request) (es : Entities) :
    Obs.of .decision p req es = 1 ↔ evaluate p.toExpr req es = .ok (.prim (.bool true)) := by
  show (if stat p.toExpr req es = 1 then (1 : UInt8) else 0) = 1 ↔ _
  unfold stat
  rcases hev : evaluate p.toExpr req es with e | v
  · have : Cedarx.errStatus e ≠ 1 := by cases e <;> simp [Cedarx.errStatus]
    simp [this]
  · rcases v with pv | _ | _ | _ <;> try simp
    rcases pv with b | _ | _ | _ | _ <;> try simp
    cases b <;> simp

theorem dropDom_sub : ∀ (rest before : List Item), ∀ it ∈ dropDom before rest, it ∈ rest
  | [], _, it, h => by simp [dropDom] at h
  | x :: rest, before, it, h => by
    unfold dropDom at h
    rcases List.mem_append.mp h with h | h
    · split at h
      · simp at h
      · simp at h; simp [h]
    · exact List.mem_cons_of_mem _ (dropDom_sub rest _ it h)

theorem dropDom_sublist : ∀ (rest before : List Item), (dropDom before rest).Sublist rest
  | [], _ => List.Sublist.slnil
  | x :: rest, before => by
    unfold dropDom
    split
    · simpa using (dropDom_sublist rest (x :: before)).cons x
    · simpa using (dropDom_sublist rest (x :: before)).cons₂ x

/-- Each item of the list is dominated by an item that is kept, because a dropped item is
    dominated by an earlier one, which is kept or dominated by an earlier one, and `Dominates`
    is transitive. `kb` stands for the items of `before` that were kept. -/
theorem dropDom_cover : ∀ (rest before kb : List Item),
    (∀ q ∈ before, ∃ K, (K ∈ kb ∨ K ∈ dropDom before rest) ∧ Dominates K.2.1 q.2.1) →
    ∀ P ∈ rest, ∃ K, (K ∈ kb ∨ K ∈ dropDom before rest) ∧ Dominates K.2.1 P.2.1
  | [], _, _, _, P, hP => by simp at hP
  | it :: rest, before, kb, hb, P, hP => by
    -- the cover of `it` itself
    have hit : ∃ K, (K ∈ kb ∨ K ∈ dropDom before (it :: rest)) ∧ Dominates K.2.1 it.2.1 := by
      unfold dropDom
      by_cases hc : before.any (fun q => dominates q.2.1 it.2.1) = true
      · obtain ⟨q, hq, hd⟩ := List.any_eq_true.mp hc
        obtain ⟨K, hK, hKq⟩ := hb q hq
        exact ⟨K, by simpa [dropDom] using hK, hKq.trans (dominates_iff.1 hd)⟩
      · exact ⟨it, .inr (by simp [hc]), Dominates.refl _⟩
    have hmem : ∀ K, (K ∈ kb ++ (if before.any (fun q => dominates q.2.1 it.2.1) then [] else [it]) ∨
        K ∈ dropDom (it :: before) rest) ↔ (K ∈ kb ∨ K ∈ dropDom before (it :: rest)) := by
      intro K
      simp only [dropDom, List.mem_append, or_assoc]
    rcases List.mem_cons.mp hP with rfl | hP
    · exact hit
    · have := dropDom_cover rest (it :: before)
        (kb ++ (if before.any (fun q => dominates q.2.1 it.2.1) then [] else [it]))
        (by
          intro q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · obtain ⟨K, hK, hd⟩ := hit
            exact ⟨K, ((hmem K).2 hK).imp_left id, hd⟩
          · obtain ⟨K, hK, hd⟩ := hb q hq
            exact ⟨K, (hmem K).2 hK, hd⟩) P hP
      obtain ⟨K, hK, hd⟩ := this
      exact ⟨K, (hmem K).1 hK, hd⟩

/-- Drop an item that an earlier item of the list dominates (`Dominates`), keeping the first of
    a group of items that dominate each other. A step of `Level1 .decision` and not of
    `Level1 .status`: the full program reports the status of every policy, and a dropped
    item is a position whose slot would not be written. The type of the step makes that
    true by construction. -/
def dropDominated : Step (Level1 .decision) where
  run _ its := dropDom [] its
  inv _ its hi := fun it hit => hi it (dropDom_sub its [] it hit)
  sim _ its _ := by
    intro req es env _ _ a
    constructor
    · rintro ⟨it, hit, ha, hs⟩
      exact ⟨it, dropDom_sub its [] it hit, ha, hs⟩
    · rintro ⟨P, hP, ha, hs⟩
      obtain ⟨K, hK, hd⟩ := dropDom_cover its [] [] (by simp) P hP
      have hK : K ∈ dropDom [] its := by simpa using hK
      refine ⟨K, hK, by rw [hd.1]; exact ha, ?_⟩
      exact (obsDecision_iff _ _ _).2 (hd.sat ((obsDecision_iff _ _ _).1 hs))

/-! ### Composition

One list of steps per level is one step, with no new proof. -/

/-- Normalize, then retype with the identity rewrite (a stand-in for a new rewrite). -/
def policySteps (o : Obs) : Step (Level0 o) :=
  Step.pipeline (Level0 o) [normStep o, retype o id (fun envs p => (Level0 o).refl envs (p, default) )]

/-- Level 0 with the new step: delete repeated conjuncts, then normalize. -/
def policyStepsDedup (o : Obs) : Step (Level0 o) :=
  Step.pipeline (Level0 o) [dedupConj o, normStep o]

/-- Level 1 with the new step, for `decision`: drop dominated items, then the policy steps on
    each item that is left. -/
def itemStepsDecision : Step (Level1 .decision) :=
  Step.pipeline (Level1 .decision) [dropDominated, mapItems .decision (policyStepsDedup .decision)]

/-- The same steps on every item of a leaf, then a reordering. -/
def itemSteps (o : Obs) : Step (Level1 o) :=
  Step.pipeline (Level1 o) [mapItems o (policySteps o), reverseItems o]

def treeSteps (α : Type) : Step (Level2 α) := Step.pipeline (Level2 α) [dropHalt α, dropHalt α]

def codeSteps : Step Level3 := Step.pipeline Level3 [dropSkips, dropSkips]

-- Level 4: the sequence of the compiler, `progSteps`, is in `OptPassesBytecode.lean`, after
-- `dropNopJumpsStep`.

/-! ### The fixed sequences of the compiler

`Exec/Steps.lean` writes the order of the steps that the compiler runs, as plain functions.
Here the same order is a list of `Step`s per level and path, and `_run` says that the list runs
to those functions, so the sequence is stated once on each side and a different order on one
side does not prove. `_sim` is the proof that the sequence keeps `Inv` and is `Sim`, from
`Step.pipeline`. -/

/-- Level 0, full program (observation `status`): delete repeated conjuncts, then normalize. -/
def fullPolicySteps : Step (Level0 .status) :=
  Step.pipeline (Level0 .status) [dedupConj .status, normStep .status]

/-- Level 0, decision program (observation `decision`). -/
def decisionPolicySteps : Step (Level0 .decision) :=
  Step.pipeline (Level0 .decision) [dedupConj .decision, normStep .decision]

/-- Level 1, decision program only (a step of `Level1 .decision`, so the full program cannot run
    it): drop the items that an earlier item dominates. -/
def decisionItemSteps : Step (Level1 .decision) :=
  Step.pipeline (Level1 .decision) [dropDominated]

/-- Level 3, decision program: merge the classes of actions with equal code. -/
def decisionCodeSteps : Step Level3 := Step.pipeline Level3 [mergeActionStep]

/-- Level 3, full program: no step yet. -/
def fullCodeSteps : Step Level3 := Step.pipeline Level3 []

theorem decisionCodeSteps_run : ∀ u c, decisionCodeSteps.run u c = Steps.decisionCode3 c :=
  fun _ _ => rfl

theorem fullCodeSteps_run : ∀ u c, fullCodeSteps.run u c = Steps.fullCode3 c :=
  fun _ _ => rfl

theorem fullPolicySteps_run : fullPolicySteps.run = Steps.fullPolicy := by
  funext envs a; rfl

theorem decisionPolicySteps_run : decisionPolicySteps.run = Steps.decisionPolicy := by
  funext envs a; rfl

theorem decisionItemSteps_run : decisionItemSteps.run = Steps.decisionItems := by
  funext envs a; rfl

theorem fullPolicySteps_sim (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr)
    (h : mergedIn a.1 envs = .ok a.2) :
    PolicySim .status envs a.1 (Steps.fullPolicy envs a).1 ∧
      mergedIn (Steps.fullPolicy envs a).1 envs = .ok (Steps.fullPolicy envs a).2 := by
  rw [← fullPolicySteps_run]
  exact ⟨fullPolicySteps.sim envs a h, fullPolicySteps.inv envs a h⟩

theorem decisionPolicySteps_sim (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr)
    (h : mergedIn a.1 envs = .ok a.2) :
    PolicySim .decision envs a.1 (Steps.decisionPolicy envs a).1 ∧
      mergedIn (Steps.decisionPolicy envs a).1 envs = .ok (Steps.decisionPolicy envs a).2 := by
  rw [← decisionPolicySteps_run]
  exact ⟨decisionPolicySteps.sim envs a h, decisionPolicySteps.inv envs a h⟩

theorem decisionItemSteps_sim (envs : List TypeEnv) (its : List Item)
    (h : ∀ it ∈ its, mergedIn it.2.1 envs = .ok it.2.2) :
    ItemsSim .decision envs its (Steps.decisionItems envs its) ∧
      ∀ it ∈ Steps.decisionItems envs its, mergedIn it.2.1 envs = .ok it.2.2 := by
  rw [← decisionItemSteps_run]
  exact ⟨decisionItemSteps.sim envs its h, decisionItemSteps.inv envs its h⟩

/-- A level 0 sequence on each policy with its typing: the policies stay `PolicySim` to the
    policies they come from, the new typings are their merged typings, and the list is the
    policies zipped with the typings. -/
theorem policiesAll_inv {o : Obs} (S : Step (Level0 o))
    {f : List TypeEnv → Policy × Merged.MTypedExpr → Policy × Merged.MTypedExpr}
    (hf : ∀ envs a, f envs a = S.run envs a) {envs : List TypeEnv} :
    ∀ {ps : Policies} {ms : List Merged.MTypedExpr},
      List.Forall₂ (fun p m => mergedIn p envs = .ok m) ps ms →
      List.Forall₂ (PolicySim o envs) ps ((Steps.policiesAll f envs ps ms).map Prod.fst) ∧
      List.Forall₂ (fun q m => mergedIn q envs = .ok m)
        ((Steps.policiesAll f envs ps ms).map Prod.fst) ((Steps.policiesAll f envs ps ms).map Prod.snd) ∧
      Steps.policiesAll f envs ps ms =
        ((Steps.policiesAll f envs ps ms).map Prod.fst).zip ((Steps.policiesAll f envs ps ms).map Prod.snd)
  | [], [], .nil => ⟨.nil, .nil, rfl⟩
  | p :: ps, m :: ms, .cons hpm hrest => by
    obtain ⟨h1, h2, h3⟩ := policiesAll_inv S hf hrest
    have hc : Steps.policiesAll f envs (p :: ps) (m :: ms) =
        f envs (p, m) :: Steps.policiesAll f envs ps ms := rfl
    rw [hc]
    simp only [List.map_cons, List.zip_cons_cons]
    refine ⟨.cons ?_ h1, .cons ?_ h2, ?_⟩
    · rw [hf]; exact S.sim envs (p, m) hpm
    · rw [hf]; exact S.inv envs (p, m) hpm
    · rw [← h3]

/-- The prototype pipelines are steps, so they come with their proofs. -/
theorem policyStepsDedup_sim (o : Obs) (envs : List TypeEnv) (a : Policy × Merged.MTypedExpr)
    (h : (Level0 o).Inv envs a) :
    (Level0 o).Sim envs a ((policyStepsDedup o).run envs a) ∧
    (Level0 o).Inv envs ((policyStepsDedup o).run envs a) :=
  ⟨(policyStepsDedup o).sim envs a h, (policyStepsDedup o).inv envs a h⟩

theorem itemStepsDecision_sim (envs : List TypeEnv) (its : List Item)
    (h : (Level1 .decision).Inv envs its) :
    (Level1 .decision).Sim envs its (itemStepsDecision.run envs its) ∧
    (Level1 .decision).Inv envs (itemStepsDecision.run envs its) :=
  ⟨itemStepsDecision.sim envs its h, itemStepsDecision.inv envs its h⟩

end Cedarc.OptPasses
