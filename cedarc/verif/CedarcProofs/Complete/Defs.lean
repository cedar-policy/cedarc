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
import CedarcProofs.Tree
import CedarcProofs.Assemble
import CedarcProofs.Rewrite
import CedarcProofs.FullPath
import CedarcProofs.DecisionPath
import CedarcProofs.NormalizeM
import CedarcProofs.Pipeline
import CedarcProofs.Templates

/-!
# Interfaces of the completeness proofs of the Rust `cedarc`

The hypothesis on the hash, and the completeness statements of the kernel functions that one
part of the proof uses and another proves. `XComplete M` states that the Rust function `x`
returns `ok (.Ok _)` on every input related to a Lean input whose measure `M` is at most
`Usize.max`. The measure is a parameter; the proof of `XComplete` fixes it.

We divide the completeness proof of the policy compile path into four *parts*, one per
directory of `Complete/`: the *full part* (`Complete/Full/`, the full path), the *decision part*
(`Complete/Decision/`, the decision path), the *templates part* (`Complete/Templates/`, the
templates and the link types section) and the *encoder part* (`Complete/Encoder/`, the
expression compiler, the assembler and the writer). The module `Complete/X.lean` imports the
modules of `Complete/X/`. `Complete/Stage.lean` states the completeness of the stages that the
templates part calls, and `Complete/TypingSize.lean` bounds the typings of the typing pass. The
size bounds that discharge the measures of the parts are in `Size/`, and the totality lemmas of
the kernel functions without a size limit are in `Total/` and in the `Total*.lean` modules of the
root. A part takes the completeness of a function
of another part as a hypothesis stated in this file. A *local copy* is a proof, in the part that
uses it, of a statement about a function of another part, made so that the part does not depend
on that other part.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx Cedarx.Packed Cedarc Cedarc.IR Cedarc.Pass

namespace CedarcProofs

/-- The hash `H` returns 32 bytes on every input. -/
def HashOut32 (H : ByteArray → ByteArray) : Prop := ∀ x, (H x).size = 32

/-! ### Functions of the full part used by the decision part -/

/-- `tree.index_tree envs vs i l` succeeds when `M` of the Lean environments, the variables from
    `i` on and the items fits. -/
def IndexTreeComplete (M : List TypeEnv → List Var → List Pass.Item → Nat) : Prop :=
  ∀ {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv}
    (vs : alloc.vec.Vec cedarc_kernel.types.RequestVar) (i : Usize)
    {l : alloc.vec.Vec cedarc_kernel.tree.Item} {l' : List Pass.Item},
    List.Forall₂ REnv envs.val envs' → List.Forall₂ RItem l.val l' →
    M envs' ((vs.val.map absVar).drop i.val) l' ≤ Usize.max →
    ∃ t, cedarc_kernel.tree.index_tree envs vs i l = ok (.Ok t)

/-- The methods of a `Lower` instance succeed on every item related to a Lean item that
    satisfies `P`. -/
def LowerOk {L : Type} (LI : cedarc_kernel.tree.Lower L) (l : L) (P : Pass.Item → Prop) : Prop :=
  (∀ us it it', RItem it it' → P it' → ∃ c, LI.code_in l us it = ok (.Ok c)) ∧
  (∀ it it', RItem it it' → P it' → ∃ c, LI.code l it = ok (.Ok c))

/-- `tree.lower_tree` succeeds on a tree related to a Lean tree `t'` whose items satisfy `P`,
    for an instance whose methods succeed on those items, when `M t'` fits. -/
def LowerTreeComplete (M : Pass.Tree Pass.Item → Nat) : Prop :=
  ∀ {L : Type} (LI : cedarc_kernel.tree.Lower L) (l : L) (P : Pass.Item → Prop), LowerOk LI l P →
    ∀ (cls : Option (alloc.vec.Vec cedarc_kernel.types.Uid)) {t : cedarc_kernel.tree.Tree}
      {t' : Pass.Tree Pass.Item}, RTree t t' → (∀ it' ∈ (leafItems t').flatten, P it') →
      M t' ≤ Usize.max → ∃ c, cedarc_kernel.tree.lower_tree LI l cls t = ok (.Ok c)

/-- `steps.norm_step envs a` succeeds when `M a'` fits. -/
def NormStepComplete (M : Policy × Merged.MTypedExpr → Nat) : Prop :=
  ∀ (envs : alloc.vec.Vec cedarc_kernel.types.Env)
    {a : cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr}
    {a' : Policy × Merged.MTypedExpr},
    RPM a a' → M a' ≤ Usize.max → ∃ y, cedarc_kernel.steps.norm_step envs a = ok (.Ok y)

/-! ### Functions of the encoder part used by the decision part -/

/-- `assemble.asm lits base c` succeeds when the Lean `IR.asm` succeeds and `M` fits. -/
def AsmComplete (M : Array Cedarx.Lit → Nat → Code → Nat) : Prop :=
  ∀ {c : cedarc_kernel.ir.Code} {c' : Code}, RCode c c' →
    ∀ {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {lits' : Array Cedarx.Lit},
    RLits lits lits' → ∀ (base : Usize), (∃ q, IR.asm lits' base.val c' = .ok q) →
    M lits' base.val c' ≤ Usize.max → ∃ r, cedarc_kernel.assemble.asm lits base c = ok (.Ok r)

/-- The measures of the functions that the decision part takes from the full and encoder
    parts. -/
structure IRMeas where
  index : Nat → List (Policy × Merged.MTypedExpr) → Nat
  indexTree : List TypeEnv → List Var → List Pass.Item → Nat
  lowerTree : Pass.Tree Pass.Item → Nat
  splitTree : (List Bool → List TypeEnv → Pass.Item → Option Pass.Item) → List Var →
    List TypeEnv → List Pass.Item → Nat
  normStep : Policy × Merged.MTypedExpr → Nat
  asm : Array Cedarx.Lit → Nat → Code → Nat

/-! ### Functions of the decision part used by the full part -/

/-- `restrict.restrict`, `restrict.clone_mexpr` and `schedule.schedule` return on every
    argument. -/
def DecTotal : Prop :=
  (∀ keep m, ∃ r, cedarc_kernel.restrict.restrict keep m = ok r) ∧
  (∀ m, ∃ r, cedarc_kernel.restrict.clone_mexpr m = ok r) ∧
  (∀ t, ∃ r, cedarc_kernel.schedule.schedule t = ok r)

/-! ### Stages used by the templates part -/

/-- `full_path.code_of envs mode ps` succeeds when `M` fits. -/
def FullCodeOfComplete
    (M : List TypeEnv → FullPath.Mode → List (Policy × Merged.MTypedExpr) → Nat) : Prop :=
  ∀ {envs : alloc.vec.Vec cedarc_kernel.types.Env} {envs' : List TypeEnv},
    List.Forall₂ REnv envs.val envs' → ∀ (mode : cedarc_kernel.full_path.Mode)
    {ps : alloc.vec.Vec (cedarc_kernel.types.Policy × cedarc_kernel.types.MTypedExpr)}
    {ps' : List (Policy × Merged.MTypedExpr)}, List.Forall₂ RPM ps.val ps' →
    M envs' (absMode mode) ps' ≤ Usize.max →
    ∃ c, cedarc_kernel.full_path.code_of envs mode ps = ok (.Ok c)

/-- `normalize.norm_merged p m` succeeds when `M p' m'` fits. -/
def NormMergedComplete (M : Policy → Merged.MTypedExpr → Nat) : Prop :=
  ∀ {p : cedarc_kernel.types.Policy} {p' : Policy}, RPolicy p p' →
    ∀ {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr}, RMExpr m m' →
    M p' m' ≤ Usize.max → ∃ r, cedarc_kernel.normalize.norm_merged p m = ok (.Ok r)

/-- `prog.compile_prog ets nres c` succeeds when the Lean `compileProg` succeeds and `M` fits. -/
def CompileProgComplete (M : EntitySchema → Nat → Code → Nat) : Prop :=
  ∀ {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}, REts ets ets' →
    ∀ {c : cedarc_kernel.ir.Code} {c' : Code}, RCode c c' → ∀ (nres : Usize),
    (∃ q, compileProg ets' nres.val c' = .ok q) → M ets' nres.val c' ≤ Usize.max →
    ∃ r, cedarc_kernel.prog.compile_prog ets nres c = ok (.Ok r)

/-- The measures of the stages that the templates part calls. -/
structure StageMeas where
  typed : List Policy → List Merged.MTypedExpr → Schema → Kind → FullPath.Mode → Nat
  fullCodeOf : List TypeEnv → FullPath.Mode → List (Policy × Merged.MTypedExpr) → Nat
  decisionCodeOf : List TypeEnv → List (Policy × Merged.MTypedExpr) → Nat
  normMerged : Policy → Merged.MTypedExpr → Nat
  prog : EntitySchema → Nat → Code → Nat

end CedarcProofs
