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

-- [cedarz_kernel]: external functions.
-- Hand-written from the template Aeneas generates (scripts/extract.sh checks the names).
module
public import Aeneas
public import CedarxKernel.Funs
public import CedarzKernel.Types
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error
set_option linter.dupNamespace false
set_option linter.hashCommand false
set_option linter.unusedVariables false
set_option linter.style.whitespace false
set_option linter.style.setOption false
set_option linter.style.longLine false
set_option linter.internalConstructors false

/-! The functions the cedarz kernel (`../kernel`) uses that neither Aeneas nor the translation
of the cedarx kernel (`CedarxKernel.Funs`, `CedarxKernel.FunsExternal` of `../../cedarx/verif`, which
defines `alloc.vec.Vec.truncate`) defines. The models are the documented behavior: `pop`
removes and returns the last element (`none` on an empty vector); `clone` of an `Option`
clones its content; `PatElem` is `Copy`, so its `clone` is the identity. They are part of what
the proofs trust about Rust, like the models in `Aeneas.Std`. -/

/-- [alloc::vec::{alloc::vec::Vec<T>}::pop] -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::pop"]
def alloc.vec.Vec.pop
  {T : Type _} (A : Type _) (v : alloc.vec.Vec T) : Result ((Option T) × (alloc.vec.Vec T)) :=
  match h : v.val.getLast? with
  | none => ok (none, v)
  | some x => ok (some x, alloc.vec.Vec.from v.val.dropLast
      (Nat.le_trans (by simp) v.property))

/-- [core::option::{core::clone::Clone<core::option::Option<T>>}::clone] -/
@[rust_fun
  "core::option::{core::clone::Clone<core::option::Option<@T>>}::clone"]
def core.option.Option.Insts.CoreCloneClone.clone
  {T : Type _} (cloneCloneInst : core.clone.Clone T) : Option T → Result (Option T)
  | none => ok none
  | some x => do
    let y ← cloneCloneInst.clone x
    ok (some y)

/-- [cedarx_kernel::prog::{core::clone::Clone<cedarx_kernel::prog::PatElem>}::clone] -/
@[rust_fun
  "cedarx_kernel::prog::{core::clone::Clone<cedarx_kernel::prog::PatElem>}::clone"]
def cedarx_kernel.prog.PatElem.Insts.CoreCloneClone.clone
  (x : cedarx_kernel.prog.PatElem) : Result cedarx_kernel.prog.PatElem := ok x

/-! The specifications of the models, for the `step` tactic. -/

@[step]
theorem alloc.vec.Vec.pop_spec {T : Type _} (A : Type _) (v : alloc.vec.Vec T) :
    alloc.vec.Vec.pop A v ⦃ r v' => r = v.val.getLast? ∧ v'.val = v.val.dropLast ⦄ := by
  unfold alloc.vec.Vec.pop
  split
  · rename_i h
    have hv : v.val = [] := List.getLast?_eq_none_iff.mp h
    simp [h, hv]
  · rename_i x h; simp [h, alloc.vec.Vec.from_val]
