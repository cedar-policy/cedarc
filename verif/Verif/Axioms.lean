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
  Verif.Axioms — the axioms of the theorems of `Verif.CompilerRuntimeComposition`, checked when the
  library is built: `#guard_msgs` fails the build if one of them depends on an axiom other than
  `propext`, `Classical.choice` and `Quot.sound` (`sorryAx` from a `sorry`, `Lean.ofReduceBool`
  from `native_decide`, or a new `axiom`).
-/
import Verif.CompilerRuntimeComposition

/-- info: 'Verif.cedarc_cedarx_end_to_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end

/-- info: 'Verif.cedarc_cedarx_end_to_end_decision' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_decision

/-- info: 'Verif.cedarc_cedarx_end_to_end_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_t

/-- info: 'Verif.cedarc_cedarx_end_to_end_decision_t' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_decision_t

/-- info: 'Verif.cedarc_cedarx_end_to_end_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_complete

/-- info: 'Verif.cedarc_cedarx_end_to_end_decision_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_decision_complete

/-- info: 'Verif.cedarc_cedarx_end_to_end_t_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_t_complete

/-- info: 'Verif.cedarc_cedarx_end_to_end_decision_t_complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_decision_t_complete

/-- info: 'Verif.cedarc_cedarx_end_to_end_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_complete_wire

/-- info: 'Verif.cedarc_cedarx_end_to_end_decision_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_decision_complete_wire

/-- info: 'Verif.cedarc_cedarx_end_to_end_t_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_t_complete_wire

/-- info: 'Verif.cedarc_cedarx_end_to_end_decision_t_complete_wire' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Verif.cedarc_cedarx_end_to_end_decision_t_complete_wire
