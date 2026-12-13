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
  CedarzSpec.Axioms — the axioms of the top-level theorem of `CedarzSpec/Thm/Sound.lean`,
  `runSym_sound`, checked when the library is built: `#guard_msgs` fails the build if it
  depends on an axiom other than `propext`, `Classical.choice` and `Quot.sound` (`sorryAx`
  from a `sorry`, `Lean.ofReduceBool` from `native_decide`, or a new `axiom`).
-/
import CedarzSpec.Thm

/-- info: 'Cedarz.Thm.runSym_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Cedarz.Thm.runSym_sound
