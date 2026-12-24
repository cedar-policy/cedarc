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

-- [cedarc_kernel]: external functions.
-- Hand-written from the template Aeneas generates (scripts/extract.sh checks the names).
module
public import Aeneas
public import CedarcKernel.Types
public import CommonKernel.Funs
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-! The functions of the Rust standard library that the kernel (`../kernel`) uses and that
Aeneas has no model for, with their documented behavior. They are part of what the proofs
trust about Rust, like the models in `Aeneas.Std`. `Rc::new`, `Rc::clone` and the `Deref`
of `Rc` return their argument (`Rc<T>` is `T`, `CedarcKernel/TypesExternal.lean`). `Vec::append`
moves the elements of `other` to the end of `self` and leaves `other` empty; it panics when
the length overflows. -/

/-- [alloc::rc::{alloc::rc::Rc<T>}::new] -/
@[rust_fun "alloc::rc::{alloc::rc::Rc<@T>}::new", simp]
def alloc.rc.Rc.new {T : Type} (x : T) : Result (alloc.rc.Rc T) := ok x

/-- [alloc::rc::{impl core::ops::deref::Deref<T> for alloc::rc::Rc<T>}::deref] -/
@[rust_fun "alloc::rc::{core::ops::deref::Deref<alloc::rc::Rc<@T>, @T>}::deref", simp]
def alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref {T : Type} (A : Type _) (x : alloc.rc.Rc T) :
    Result T := ok x

/-- [alloc::rc::{impl core::clone::Clone for alloc::rc::Rc<T>}::clone] -/
@[rust_fun "alloc::rc::{core::clone::Clone<alloc::rc::Rc<@T>>}::clone", simp]
def alloc.rc.Rc.Insts.CoreCloneClone.clone {T : Type} {A : Type _}
    (coreallocAllocatorCloneInst : cedarc_kernel.core.alloc.AllocatorClone A)
    (x : alloc.rc.Rc T) : Result (alloc.rc.Rc T) := ok x

/-- [alloc::vec::{alloc::vec::Vec<T, A>}::append] -/
@[rust_fun "alloc::vec::{alloc::vec::Vec<@T>}::append"]
def alloc.vec.Vec.append {T : Type} (A : Type _) (v other : alloc.vec.Vec T) :
    Result (alloc.vec.Vec T × alloc.vec.Vec T) :=
  if h : v.length + other.length ≤ Usize.max then
    ok (alloc.vec.Vec.from (v.val ++ other.val) (by simpa using h), alloc.vec.Vec.new T)
  else fail .panic
