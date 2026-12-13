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
  CedarzSpec.Thm.Lits — the symbolic VM reads back the literals seeded in the
  program's arena: `decName` inverts `encName` (`decName_encName`),
  `ipOfFields` inverts `ipFields` (`ipOfFields_ipFields`), so `litOfRef` gives
  the value of each literal (`litOfRef_ok`). `numLit` gives the number that
  `pushNum` pushes (`numLit_tag`).
-/
module

public import CedarzSpec.Exec.Term
public import CedarxSpec.Thm.VM.SimFrame
import all CedarzSpec.Exec.Term
import all CedarxSpec.Exec.Arena
import all Cedar.Spec.Ext.IPAddr
import all CedarxSpec.Thm.VM.NameEnc
import all CedarxSpec.Thm.VM.ValCorr
import all CedarxSpec.Thm.VM.SimFrame

namespace Cedarz.Thm

open Cedar.Spec Cedar.Data
open Cedarx Cedarx.Packed Cedarx.Simulate
open Cedarz

/-! ### Entity-type names -/

theorem decComps_esc (tail : List Char) (acc : List String) :
    ∀ (cs : List Char) (cur : String),
      decComps (escChars cs ++ tail) cur acc = decComps tail (cur ++ String.ofList cs) acc
  | [], cur => by simp [escChars]
  | c :: cs, cur => by
    by_cases hc : c = ':'
    · subst hc
      simp only [escChars, ite_true, List.cons_append]
      rw [decComps, decComps_esc tail acc cs]
      congr 1
      apply String.ext
      simp
    · simp only [escChars, hc, ite_false, List.cons_append]
      have : decComps (c :: (escChars cs ++ tail)) cur acc =
          decComps (escChars cs ++ tail) (cur.push c) acc := by
        rw [decComps.eq_def]; split <;> simp_all
      rw [this, decComps_esc tail acc cs]
      congr 1
      apply String.ext
      simp

theorem decComps_encComps (id : String) :
    ∀ (ps : List String) (acc : List String),
      decComps (encComps ps id).toList "" acc = (acc.reverse ++ ps, id)
  | [], acc => by
    simp only [encComps, escComp_toList]
    rw [← List.append_nil (escChars _), decComps_esc]
    simp [decComps]
  | p :: ps, acc => by
    simp only [encComps, String.toList_append, escComp_toList, List.append_assoc]
    rw [decComps_esc]
    show decComps (':' :: '/' :: (encComps ps id).toList) _ acc = _
    rw [decComps, decComps_encComps id ps]
    simp

public theorem decName_encName (n : Name) : decName (encName n) = n := by
  simp only [decName, encName, decComps_encComps n.id n.path []]
  simp

/-! ### IP addresses -/

public theorem ipOfFields_ipFields (ip : IPAddr) :
    ipOfFields (ipFields ip).1 (ipFields ip).2.1 (ipFields ip).2.2.1 (ipFields ip).2.2.2 =
      .ext (.ipaddr ip) := by
  cases ip with
  | V4 c =>
    obtain ⟨addr, pre⟩ := c
    have ha := addr.isLt
    simp only [ipFields, ipOfFields, Bool.false_eq_true, ite_false]
    congr
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      simp [Ext.IPAddr.ADDR_SIZE, Ext.IPAddr.V4_WIDTH] at ha ⊢
      omega
    · cases pre with
      | none => simp [Ext.IPAddr.IPNetPrefix.toNat, Ext.IPAddr.ADDR_SIZE, Ext.IPAddr.V4_WIDTH]
      | some p =>
        have hp := p.isLt
        simp [Ext.IPAddr.IPNetPrefix.toNat, Ext.IPAddr.V4_WIDTH] at hp ⊢
        have h256 : p.toNat % 256 = p.toNat := Nat.mod_eq_of_lt (by omega)
        refine ⟨by omega, ?_⟩
        rw [h256]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt p.isLt
  | V6 c =>
    obtain ⟨addr, pre⟩ := c
    have ha := addr.isLt
    simp only [ipFields, ipOfFields, ite_true]
    congr
    · apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]
      simp [Ext.IPAddr.ADDR_SIZE, Ext.IPAddr.V6_WIDTH] at ha ⊢
      rw [Nat.shiftRight_eq_div_pow]
      omega
    · cases pre with
      | none => simp [Ext.IPAddr.IPNetPrefix.toNat, Ext.IPAddr.ADDR_SIZE, Ext.IPAddr.V6_WIDTH]
      | some p =>
        have hp := p.isLt
        simp [Ext.IPAddr.IPNetPrefix.toNat, Ext.IPAddr.V6_WIDTH] at hp ⊢
        have h256 : p.toNat % 256 = p.toNat := Nat.mod_eq_of_lt (by omega)
        refine ⟨by omega, ?_⟩
        rw [h256]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt p.isLt

/-! ### Literals -/

/-- The tag `pshref` carries for a literal. -/
public def litTag : Lit → UInt8
  | .str _ => TAG_STR
  | .uid _ => TAG_UID
  | .ip _ => TAG_IP

public theorem litOfRef_ok {a : Arena} {lits : Array Lit} {refs : Array Ref}
    (h : LitsRel a lits refs) {l : Nat} {lit : Lit} (hl : lits[l]? = some lit) :
    litOfRef a (litTag lit) refs[l]! = some (litValue lit) := by
  have hv := h l lit hl
  cases lit with
  | str s =>
    simp only [litValue, VCorr, StrAt] at hv
    simp [litOfRef, litTag, litValue, hv.2.2]
  | uid u =>
    simp only [litValue, VCorr, UidAt] at hv
    simp [litOfRef, litTag, litValue, hv.2.2.2.1, hv.2.2.2.2, decName_encName, TAG_UID, TAG_STR]
  | ip net =>
    simp only [litValue, VCorr] at hv
    obtain ⟨_, _, hf⟩ := hv
    have := ipOfFields_ipFields net
    rw [← hf] at this
    simp [litOfRef, litTag, litValue, this, TAG_UID, TAG_STR, TAG_IP]

public theorem numLit_tag (k : NumKind) (i : Int64) : numLit k.tag i = some (k.value i) := by
  cases k <;> rfl

end Cedarz.Thm
