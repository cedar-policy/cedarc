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
  CedarcProofs.RustCompilerTotalitySchema: totality of the Rust `cedarc --schema`, the converse of
  `rust_cedarc_schema` (`RustCompilerSoundness.lean`). When the Lean function returns bytes, the
  kernel stage returns `ok (.Ok _)` with these bytes.

  The Lean functions compute on `Nat` and lists, the kernel on `usize` and `Vec`, whose length
  is at most `Usize.max`. The theorems assume that the bytes the Lean function returns have at
  most `Usize.max` bytes; the bounds on the intermediate vectors of the kernel follow from it.
  `rust_cedarc_schema_total` assumes instead that `System.Platform.numBits = 64`: the vector of
  the environments of the schema is then bounded by the square of the size of the compiled
  schema.

  `isAuthorizedP` and `decideP` read the other fields of the set and not `linksDigest`.
-/
import CedarcProofs.RustCompilerSoundness
import CedarcProofs.Total.Read

open Aeneas Aeneas.Std Result
open Cedar.Spec (Request)
open Cedarx Cedarx.Packed
open Cedarx.Packed (Store)

namespace CedarcProofs

/-- `isAuthorizedP` does not depend on the links digest of the set. -/
theorem isAuthorizedP_linksDigest (c : PCompiledPolicySet) (ld : ByteArray) (req : Request)
    (store : Store) :
    isAuthorizedP { c with linksDigest := ld } req store = isAuthorizedP c req store := rfl

theorem anyLinkSatIn_linksDigest (c : PCompiledPolicySet) (ld : ByteArray) (eff : Cedar.Spec.Effect)
    (req : Request) (store : Store) (l : List (PTemplate × Nat)) :
    anyLinkSatIn { c with linksDigest := ld } eff req store l = anyLinkSatIn c eff req store l := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨t, i⟩ := a
    simp only [anyLinkSatIn, ih]

/-- `decideP` does not depend on the links digest of the set. -/
theorem decideP_linksDigest (c : PCompiledPolicySet) (ld : ByteArray) (req : Request)
    (store : Store) :
    decideP { c with linksDigest := ld } req store = decideP c req store := by
  unfold decideP anyLinkSat
  simp only [anyLinkSatIn_linksDigest]

/-- `--schema`: on a 64-bit platform and related schemas, for any hash `H` of the tables, if
    `tablesOf s' >>= fun t => compileSchemaEncoded (H t) s'` returns bytes, `tables_of` returns
    the bytes `t` of `tablesOf s'`, and for any digest `d` that holds `H` of them,
    `compile_schema_encoded d s` returns the bytes of the Lean function. The kernel collects the
    environments of the schema in a `Vec`; their number is at most the square of the size of the
    compiled schema (`Cedarc.Thm.environments_le` and `applies_le_encoded`), which is at most
    `Usize.max` when `System.Platform.numBits = 64` (`environments_le_usize`). -/
theorem rust_cedarc_schema_total (hplat : System.Platform.numBits = 64)
    {s : cedarc_kernel.types.Schema} {s' : Cedar.Validation.Schema}
    (hs : RSchema s s') (H : ByteArray → ByteArray) {b : ByteArray}
    (h : (Cedarc.Schema.tablesOf s' >>= fun t => Cedarc.Schema.compileSchemaEncoded (H t) s') = .ok b) :
    ∃ t, cedarc_kernel.schema_check.tables_of s = ok (.Ok t) ∧
      ∀ d : alloc.vec.Vec Std.U8, (∀ y, RBytes t y → RBytes d (H y)) →
        ∃ r, cedarc_kernel.schema_check.compile_schema_encoded d s = ok (.Ok r) ∧ RBytes r b := by
  obtain ⟨t', ht, h2⟩ := bind_ok_ex h
  have hsize : b.size ≤ Usize.max := by
    have := Cedarc.Schema.compileSchemaEncoded_size_le h2
    have := usize_max_ge; simp only [Cedarc.Schema.schemaMax] at *; omega
  obtain ⟨t, h1, hr⟩ := tables_of_total hs ht (Nat.le_trans (tablesOf_size_le ht h2) hsize)
  exact ⟨t, h1, fun d hd =>
    compile_schema_encoded_total (hd t' hr) hs (environments_le_usize hplat h2) h2⟩

/-- `tables_of` returns the bytes of `tablesOf` when they fit in a `Vec`. -/
theorem rust_tables_of_total {s : cedarc_kernel.types.Schema} {s' : Cedar.Validation.Schema}
    (hs : RSchema s s') {t' : ByteArray} (h : Cedarc.Schema.tablesOf s' = .ok t')
    (hsize : t'.size ≤ Usize.max) :
    ∃ t, cedarc_kernel.schema_check.tables_of s = ok (.Ok t) ∧ RBytes t t' :=
  tables_of_total hs h hsize

/-- `tables_of` returns bytes exactly when `tablesOf` returns bytes that fit in a `Vec`. -/
theorem rust_tables_of_ok_iff {s : cedarc_kernel.types.Schema} {s' : Cedar.Validation.Schema}
    (hs : RSchema s s') :
    (∃ t, cedarc_kernel.schema_check.tables_of s = ok (.Ok t)) ↔
      ∃ t', Cedarc.Schema.tablesOf s' = .ok t' ∧ t'.size ≤ Usize.max := by
  constructor
  · rintro ⟨t, ht⟩
    obtain ⟨t', e, hr⟩ := tables_of_rel hs ht
    exact ⟨t', e, by rw [rbytes_size hr]; exact vec_len_le t⟩
  · rintro ⟨t', e, hsize⟩
    obtain ⟨t, ht, -⟩ := tables_of_total hs e hsize
    exact ⟨t, ht⟩

/-- Where `tablesOf` fails, `tables_of` does not return bytes. -/
theorem rust_tables_of_fails {s : cedarc_kernel.types.Schema} {s' : Cedar.Validation.Schema}
    (hs : RSchema s s') {e : String} (h : Cedarc.Schema.tablesOf s' = .error e) :
    ¬ ∃ t, cedarc_kernel.schema_check.tables_of s = ok (.Ok t) := by
  rintro ⟨t, ht⟩
  obtain ⟨t', e', -⟩ := tables_of_rel hs ht
  rw [h] at e'; cases e'

end CedarcProofs
