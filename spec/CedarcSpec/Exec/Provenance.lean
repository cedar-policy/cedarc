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
  CedarcSpec.Exec.Provenance — what `cedarc` assumes about a compiled schema (`.cesc`)
  that it types policies from (`typePoliciesC`, `compilePolicySetEncodedHC`).

  The typing pass uses the tables to omit run-time checks, so tables that are not those
  of a well-formed schema can change decisions: if the entity hierarchy is not
  transitive, `in` can be typed `false` where Cedar says `true`. `cedarc` does not check
  that the tables are well formed. It assumes they come from `compileSchema`.
  Checking where a `.cesc` comes from, for example by signing it, is the responsibility
  of whoever runs `cedarc` or `cedarx`. A schema given as a Cedar schema (`--schema`) is
  compiled by `compileSchema` and does not rely on any of this.

  Each assumption is a definition of its own. A theorem takes the ones it uses, so its
  statement shows what it depends on; `ProvenanceHypotheses` only bundles them.

  * `FromCompileSchema cs`: some schema compiles to `cs`.
  * `IdIsTablesHash H id cs`: `id` is `H` of the encoded tables of `cs`, which is the
    schema id `cedarc` writes in the header of a `.cesc` and in the metadata of the
    compiled policy sets compiled for it. `cedarc` checks this one, for corruption only: a hash
    does not say who made the tables.
-/
module

public import CedarcSpec.Exec.SchemaCheck

namespace Cedarc.Schema

/-- The tables are those of some schema (`compileSchema`, so that schema is well formed). -/
public def FromCompileSchema (cs : CompiledSchema) : Prop :=
  ∃ s, compileSchema s = .ok cs

/-- `id` is the hash `H` of the encoded tables of `cs`. -/
public def IdIsTablesHash (H : ByteArray → ByteArray) (id : ByteArray) (cs : CompiledSchema) : Prop :=
  ∃ t, encodeTables .empty cs = .ok t ∧ id = H t

/-- The assumptions on a compiled schema `cs` with the schema id `id`, each as a field. -/
public structure ProvenanceHypotheses (H : ByteArray → ByteArray) (id : ByteArray)
    (cs : CompiledSchema) : Prop where
  fromCompileSchema : FromCompileSchema cs
  idIsTablesHash : IdIsTablesHash H id cs

end Cedarc.Schema
