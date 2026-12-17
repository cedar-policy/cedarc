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

import CommonProofs.Basic

/-!
# `validateUTF8At` on the first byte

`vat_one` to `vat_four` say that `ByteArray.validateUTF8At` accepts a character when its first
byte has the matching prefix and the continuation bytes verify, with the `utf8ByteSize` of the
character; `vat_none` and `vat_*_false` say it rejects. `go_step_eq`, `go_bad` and `go_end` are the
steps of `ByteArray.validateUTF8.go`. The kernel crates (`cedarc/kernel/src/read.rs`,
`cedarx/kernel/src/utf8.rs`) both write their validators after these.
-/

open Aeneas Aeneas.Std Result
open ByteArray.utf8DecodeChar?

namespace CommonProofs

theorem shl_ok (x : Std.U32) (k : Std.I32) (h0 : k.val ≥ 0) (h1 : k.toNat < 32) :
    (x <<< k : Result Std.U32) = ok ⟨x.bv.shiftLeft k.toNat⟩ := by
  simp only [HShiftLeft.hShiftLeft, UScalar.shiftLeft_IScalar, UScalar.shiftLeft, h0,
    show k.toNat < UScalarTy.U32.numBits from h1, ↓reduceIte]

section VAt
variable {d : ByteArray} {j : Nat} (hj : j < d.size)
include hj

theorem vat_one (h : d[j] &&& 0x80 = 0) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 1 := by
  have hp : parseFirstByte d[j] = .done := by simp [parseFirstByte, h]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | rfl | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h]⟩

theorem vat_two (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : d[j] &&& 0xe0 = 0xc0) (hj1 : j + 1 < d.size)
    (hv2 : verify₂ d[j] d[j + 1] = true) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 2 := by
  have hp : parseFirstByte d[j] = .oneMore := by simp [parseFirstByte, h1, h2]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | (simp only [hj1, ↓reduceDIte, hv2]) | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h1, h2]⟩

theorem vat_three (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : d[j] &&& 0xf0 = 0xe0) (hj2 : j + 2 < d.size)
    (hv3 : verify₃ d[j] d[j + 1] d[j + 2] = true) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 3 := by
  have hp : parseFirstByte d[j] = .twoMore := by simp [parseFirstByte, h1, h2, h3]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | (simp only [hj2, ↓reduceDIte, hv3]) | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h1, h2, h3]⟩

theorem vat_four (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : ¬ d[j] &&& 0xf0 = 0xe0) (h4 : d[j] &&& 0xf8 = 0xf0) (hj3 : j + 3 < d.size)
    (hv4 : verify₄ d[j] d[j + 1] d[j + 2] d[j + 3] = true) :
    ∃ hv : d.validateUTF8At j = true,
      (d[j]'(ByteArray.lt_size_of_validateUTF8At hv)).utf8ByteSize
        (ByteArray.isUTF8FirstByte_of_validateUTF8At hv) = 4 := by
  have hp : parseFirstByte d[j] = .threeMore := by simp [parseFirstByte, h1, h2, h3, h4]
  have hv : d.validateUTF8At j = true := by
    unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
    split <;> rename_i heq <;> rw [hp] at heq <;> first | (simp only [hj3, ↓reduceDIte, hv4]) | cases heq
  exact ⟨hv, by simp [UInt8.utf8ByteSize, h1, h2, h3]⟩

end VAt

section VAtF
variable {d : ByteArray} {j : Nat} (hj : j < d.size)
include hj

theorem vat_none (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : ¬ d[j] &&& 0xf0 = 0xe0) (h4 : ¬ d[j] &&& 0xf8 = 0xf0) : d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .invalid := by simp [parseFirstByte, h1, h2, h3, h4]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> cases heq

theorem vat_two_false (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : d[j] &&& 0xe0 = 0xc0)
    (hf : ∀ hj1 : j + 1 < d.size, verify₂ d[j] d[j + 1] = false) : d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .oneMore := by simp [parseFirstByte, h1, h2]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> first | (cases heq; done) | (split <;> first | rfl | exact hf _)

theorem vat_three_false (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : d[j] &&& 0xf0 = 0xe0)
    (hf : ∀ hj2 : j + 2 < d.size, verify₃ d[j] d[j + 1] d[j + 2] = false) :
    d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .twoMore := by simp [parseFirstByte, h1, h2, h3]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> first | (cases heq; done) | (split <;> first | rfl | exact hf _)

theorem vat_four_false (h1 : ¬ d[j] &&& 0x80 = 0) (h2 : ¬ d[j] &&& 0xe0 = 0xc0)
    (h3 : ¬ d[j] &&& 0xf0 = 0xe0) (h4 : d[j] &&& 0xf8 = 0xf0)
    (hf : ∀ hj3 : j + 3 < d.size, verify₄ d[j] d[j + 1] d[j + 2] d[j + 3] = false) :
    d.validateUTF8At j = false := by
  have hp : parseFirstByte d[j] = .threeMore := by simp [parseFirstByte, h1, h2, h3, h4]
  unfold ByteArray.validateUTF8At; simp only [hj, ↓reduceDIte]
  split <;> rename_i heq <;> rw [hp] at heq <;> first | (cases heq; done) | (split <;> first | rfl | exact hf _)

end VAtF

theorem go_step_eq {d : ByteArray} {j k : Nat} (hj : j < d.size) (hv : d.validateUTF8At j = true)
    (hk : k = (d[j]'hj).utf8ByteSize (ByteArray.isUTF8FirstByte_of_validateUTF8At hv))
    (hjk : j + k ≤ d.size) (hj' : j ≤ d.size) :
    ByteArray.validateUTF8.go d j hj' = ByteArray.validateUTF8.go d (j + k) hjk := by
  rw [ByteArray.validateUTF8.go]
  simp only [hj, ↓reduceDIte]
  split
  · rename_i heq; rw [hv] at heq; cases heq
  · subst hk; rfl

theorem go_bad {d : ByteArray} {j : Nat} (hj : j < d.size) (hv : d.validateUTF8At j = false)
    (hj' : j ≤ d.size) : ByteArray.validateUTF8.go d j hj' = false := by
  rw [ByteArray.validateUTF8.go]
  simp only [hj, ↓reduceDIte]
  split
  · rfl
  · rename_i heq; rw [hv] at heq; cases heq

theorem go_end {d : ByteArray} {j : Nat} (hj : ¬ j < d.size) (hj' : j ≤ d.size) :
    ByteArray.validateUTF8.go d j hj' = true := by
  rw [ByteArray.validateUTF8.go]; simp only [hj, ↓reduceDIte]


end CommonProofs
