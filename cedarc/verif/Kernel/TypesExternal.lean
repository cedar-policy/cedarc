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

-- [cedarc_kernel]: external types.
-- Hand-written from the template Aeneas generates (scripts/extract.sh checks the names).
module
public import Aeneas
@[expose] public section
open Aeneas Aeneas.Std Result ControlFlow Error

/-! The types of the Rust standard library that the kernel (`../kernel`) uses and that
Aeneas has no model for. `Rc<T>` (the `ets` and `acts` of `types::Env`, shared by the
environments of `validate::environments`) is modeled as `T`: the kernel never mutates through
an `Rc`, so the value behind it is that of the `Rc::new` that made it. Part of what the
proofs trust about Rust, like the models in `Aeneas.Std`. -/

/-- [alloc::rc::Rc] -/
@[rust_type "alloc::rc::Rc", reducible]
def alloc.rc.Rc (T : Type) : Type := T
