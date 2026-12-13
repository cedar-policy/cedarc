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
  CedarcSpec.Thm.SchemaDecode — top-level theorems: the compiled schema (`.cesc`)
  has a reference decoder, and the uid check on its tables is Cedar's.

  `encodeSchema id cs` (`Exec/SchemaCheck.lean`) writes the schema id `id` and the
  tables `cs`; `decodeSchema` (`Exec/SchemaDecode.lean`) reads them back
  (`decodeSchema_encodeSchema`). On the tables of a schema, `uidValidIn cs u`, the
  validity of a slot uid computed from the tables, is `slotUIDValid u schema`, the
  check `compileSetT` makes of the uids of a link (`uidValidIn_iff`). So a `.cesc`
  that `cedarc --schema` wrote for a schema decodes to tables on which the uid check
  of a link is the one of a compile with that schema (`cesc_uidValid`).
  Lemmas: `Thm/Read.lean`, `Thm/SchemaDecode/RoundTrip.lean`.
-/
import CedarcSpec.Thm.SchemaDecode.RoundTrip
import CedarcSpec.Thm.Template.Link

namespace Cedarc.Thm
open Cedar.Spec Cedar.Validation Cedarc.Schema

theorem decodeSchema_encodeSchema {id : ByteArray} {cs : CompiledSchema} {b : ByteArray}
    (h : encodeSchema id cs = .ok b) : decodeSchema b = .ok (id, cs) :=
  Proof.decodeSchema_ok h

theorem uidValidIn_iff {schema : Schema} {cs : CompiledSchema}
    (h : compileSchema schema = .ok cs) (u : EntityUID) :
    uidValidIn cs u = slotUIDValid u schema := by
  rw [Proof.uidValidIn_schema h u]
  exact (Bool.eq_iff_iff.mpr (Proof.slotUIDValid_iff u schema)).symm

theorem cesc_uidValid {schema : Schema} {cs : CompiledSchema} {id b : ByteArray}
    (hcs : compileSchema schema = .ok cs) (hk : encodeSchema id cs = .ok b) :
    ∃ cs', decodeSchema b = .ok (id, cs') ∧ ∀ u, uidValidIn cs' u = slotUIDValid u schema :=
  ⟨cs, decodeSchema_encodeSchema hk, uidValidIn_iff hcs⟩

end Cedarc.Thm
