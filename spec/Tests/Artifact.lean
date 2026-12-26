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
  Tests of the metadata of the compiled policy set (`CedarxSpec/Exec/Wire.lean`): SHA-256
  (`Cli/Sha256.lean`) on the test vectors of FIPS 180-4 and on messages at the
  padding boundaries, and the round trip of the metadata through
  `compilePolicySetEncoded` and `Cli.Decode.decodeArtifact`.
-/
import Tests.Examples
import Cli.Sha256
import Cli.Decode
import UnitTest.Run

namespace Tests.Artifact

open Cedarx
open Tests.Examples
open UnitTest
open Tests.Util

def rep (n : Nat) : ByteArray := ByteArray.mk (Array.replicate n 0x61)

def vectors : List (String × ByteArray × String) := [
  ("empty", ByteArray.empty, "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"),
  ("abc", "abc".toUTF8, "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"),
  ("448 bits", "abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq".toUTF8,
    "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"),
  ("55 bytes", rep 55, "9f4390f8d30c2dd92ec9f095b65e2b9ae9b0a925a5258e241c9f1e910f734318"),
  ("56 bytes", rep 56, "b35439a4ac6f0948b6d6f9e3c6af0f5f590ce20f1bde7090ef7970686ec6738a"),
  ("64 bytes", rep 64, "ffe054fe7ae0cb6dc65c3af9b61d5209f439851db43d0ba5997337df154668eb"),
  ("10^6 bytes", rep 1000000, "cdc76e5c9914fb9281a1c7e284d73e67f1809a48a497200e046d39ccc7112cd0")]

/-- Compile with `md`, decode, and return the decoded metadata (the hash in hexadecimal) and
    the number of policies. -/
def roundTrip (md : Packed.Wire.Metadata) : Except String (String × String × Nat) := do
  let b ← Cedarc.compilePolicySetEncoded [readAdults, writeOrOld] sampleSchema .full md
  let (md', cps) ← Cli.Decode.decodeArtifact b
  pure (Cli.Sha256.hex md'.hash, md'.payload, cps.policies.length)

/-- Compile with `md` and decode; the ids and the hexadecimal bytes of the sections read back. -/
def sectionsBack (md : Packed.Wire.Metadata) : Except String (List (Nat × String)) := do
  let b ← Cedarc.compilePolicySetEncoded [readAdults, writeOrOld] sampleSchema .full md
  let (md', _) ← Cli.Decode.decodeArtifact b
  pure (md'.sections.map fun (i, s) => (i.toNat, Cli.Sha256.hex s))

def isError {α} : Except String α → Bool
  | .ok _ => false
  | .error _ => true

/-- Compile with `md`, decode, and return the schema id read back, in hexadecimal. -/
def schemaIdBack (md : Packed.Wire.Metadata) : Except String String := do
  let b ← Cedarc.compilePolicySetEncoded [readAdults, writeOrOld] sampleSchema .full md
  let (md', _) ← Cli.Decode.decodeArtifact b
  pure (Cli.Sha256.hex md'.schemaId)

def tests : List (TestSuite IO) := [
  suite "SHA-256" (vectors.map fun (n, m, h) =>
    test n ⟨fun _ => checkEq (Cli.Sha256.hex (Cli.Sha256.hash m)) h⟩),
  suite "artifact metadata" [
    test "the hash and the payload are read back" ⟨fun _ =>
      let h := Cli.Sha256.hash "input".toUTF8
      checkEq (roundTrip { hash := h, payload := "tenant=α; build 7" })
        (.ok (Cli.Sha256.hex h, "tenant=α; build 7", 2))⟩,
    test "the payload is empty by default" ⟨fun _ =>
      let h := Cli.Sha256.hash ByteArray.empty
      checkEq (roundTrip { hash := h }) (.ok (Cli.Sha256.hex h, "", 2))⟩,
    test "a hash of the wrong size is rejected" ⟨fun _ =>
      checkEq (match roundTrip { hash := "short".toUTF8 } with
        | .ok _ => false | .error _ => true) true⟩,
    test "the schema id is read back" ⟨fun _ =>
      let h := Cli.Sha256.hash ByteArray.empty
      let s := Cli.Sha256.hash "tables".toUTF8
      checkEq (schemaIdBack { hash := h, schemaId := s }) (.ok (Cli.Sha256.hex s))⟩,
    test "a schema id of the wrong size is rejected" ⟨fun _ =>
      let h := Cli.Sha256.hash ByteArray.empty
      checkEq (isError (schemaIdBack { hash := h, schemaId := "short".toUTF8 })) true⟩,
    test "the sections are read back" ⟨fun _ =>
      let h := Cli.Sha256.hash ByteArray.empty
      checkEq (sectionsBack { hash := h, sections := [(1, "ab".toUTF8), (7, .empty)] })
        (.ok [(1, "6162"), (7, "")])⟩,
    test "sections out of order are rejected" ⟨fun _ =>
      let h := Cli.Sha256.hash ByteArray.empty
      checkEq (isError (sectionsBack { hash := h, sections := [(7, .empty), (1, .empty)] }))
        true⟩,
    test "an unknown critical section is rejected" ⟨fun _ =>
      let h := Cli.Sha256.hash ByteArray.empty
      checkEq (isError (sectionsBack { hash := h, sections := [(0x80000002, .empty)] })) true⟩
  ]
]

end Tests.Artifact
