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
  CedarcSpec.Thm.ListLemmas — lemmas on `List.Forall₂` that neither the core
  library nor Cedar's (`Cedar.Thm.Data.List`) has. For the others, use
  `Cedar.List.Forall₂.imp`, `List.forall₂_implies_all_left` and
  `List.forall₂_implies_all_right`.
-/
module

public import Cedar.Thm.Data.List

namespace Cedarc

/-- Related lists have the same length. -/
public theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ hr => by simp [forall₂_length hr]

end Cedarc
