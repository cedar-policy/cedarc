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
  CedarcSpec.Thm.SchemaDecompile — top-level theorems: typing policies from the tables of a
  compiled schema (`.cesc`) is typing them with the schema the tables were compiled from.

  `decompileSchema cs` (`Exec/SchemaDecompile.lean`) gives back `s` from the tables of
  `compileSchema s` (`decompileSchema_compileSchema`). So on tables with
  `FromCompileSchema cs` (`Exec/Provenance.lean`):

  * `typePoliciesC_eq`: `typePoliciesC ps cs` is `typePolicies ps s`, so every theorem
    about `typePolicies` on `s` (and `compileArtifactH` on `s`, below) holds for the typing
    from `cs`;
  * `compileArtifactHC_eq`: `compileArtifactHC inp cs kind md H` is
    `compileArtifactH inp s kind md H`;
  * `idIsTablesHash_tablesOf`: `IdIsTablesHash H id cs` says `id` is `H` of `tablesOf s`,
    the schema id `cedarc --policies --schema` writes in the metadata, so an artifact
    compiled from `cs` and from the Cedar schema carry the same id.

  `typePoliciesC_ok` takes no assumption. On any tables, the typing from them is the typing
  of the schema they decompile to. Only with `FromCompileSchema cs` is that schema one
  that the checks of the runtime, which read `cs`, agree with (`checkRequest_iff`).

  The assumption `FromCompileSchema cs` is the only one the first two theorems take; the
  third also takes `IdIsTablesHash`. The Cedar-schema path (`compileSchema`, then
  `typePolicies` on the schema) uses neither.
-/
import CedarcSpec.Thm.SchemaDecompile.Decompile
import CedarcSpec.Exec.Provenance

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation Cedarc Cedarc.Schema

theorem decompileSchema_compileSchema {s : Schema} {cs : CompiledSchema}
    (h : compileSchema s = .ok cs) : decompileSchema cs = .ok s :=
  Schema.Thm.Decompile.decompileSchema_compileSchema h

theorem typePoliciesC_eq {s : Schema} {cs : CompiledSchema} (ps : Policies)
    (h : compileSchema s = .ok cs) : typePoliciesC ps cs = typePolicies ps s := by
  simp [typePoliciesC, decompileSchema_compileSchema h, bind, Except.bind]

theorem compileArtifactHC_eq {s : Schema} {cs : CompiledSchema} (inp : TInput) (kind : Cedarx.Packed.Kind)
    (md : Cedarx.Packed.Wire.Metadata) (H : ByteArray → ByteArray)
    (h : compileSchema s = .ok cs) :
    compileArtifactHC inp cs kind md H = compileArtifactH inp s kind md H := by
  simp [compileArtifactHC, decompileSchema_compileSchema h, bind, Except.bind]

theorem typePoliciesC_ok {cs : CompiledSchema} {ps : Policies} {ms : List Merged.MTypedExpr}
    (h : typePoliciesC ps cs = .ok ms) :
    ∃ s, decompileSchema cs = .ok s ∧ typePolicies ps s = .ok ms := by
  simp only [typePoliciesC, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i s hs
    exact ⟨s, hs, h⟩

/-- Under `FromCompileSchema`, the typing from the tables is the typing of a schema that
    compiles to them. -/
theorem typePoliciesC_provenance {cs : CompiledSchema} (hp : FromCompileSchema cs) (ps : Policies) :
    ∃ s, compileSchema s = .ok cs ∧ typePoliciesC ps cs = typePolicies ps s := by
  obtain ⟨s, hs⟩ := hp
  exact ⟨s, hs, typePoliciesC_eq ps hs⟩

theorem tablesOf_eq {s : Schema} {cs : CompiledSchema} (h : compileSchema s = .ok cs) :
    tablesOf s = encodeTables .empty cs := by
  have hc : compileTables s = .ok cs := by
    simp only [compileSchema, bind, Except.bind, Except.mapError] at h
    split at h
    · cases h
    · exact h
  simp [tablesOf, hc, bind, Except.bind]

theorem idIsTablesHash_tablesOf {s : Schema} {cs : CompiledSchema} {H : ByteArray → ByteArray}
    {id : ByteArray} (hc : compileSchema s = .ok cs) (hid : IdIsTablesHash H id cs) :
    ∃ t, tablesOf s = .ok t ∧ id = H t := by
  obtain ⟨t, ht, rfl⟩ := hid
  exact ⟨t, by rw [tablesOf_eq hc]; exact ht, rfl⟩

end Cedarc.Thm
