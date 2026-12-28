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
import CedarcProofs.Size.Templates.Basic
import CedarcProofs.Complete.Encoder.LeanOk

/-!
# Size of the input of the links digest

We bound the wire measure `wDigest cps` of the links digest input of a set that `compileSetT`
returns by the links of the input (`wDigest_le`). A row of the digest input is built from one
link by `linkRow`: the id of the link, the id of its template, and the uids bound to the at most
two slots of the template. The id of the link and the uids are atoms of the link (`linkAtom`); the
id of the template is the id of a template of the input, an atom of `idsAtomMax`.
-/

open Cedar.Spec Cedar.Data Cedar.Validation
open Cedarx Cedarx.Packed Cedarc
open Cedarc.Compiler (except_bind_ok_iff)

namespace CedarcProofs

namespace SzT

/-- If `linkRow ts l` returns the row `r`, then `r` has the id of `l`, at most two uids, and each
    of them is bound in the slot environment of `l`. -/
theorem linkRow_out {ts : List (TemplateID × Template)} {l : TemplateLinkedPolicy} {r : PLink}
    (h : linkRow ts l = .ok r) :
    r.id = l.id ∧ r.uids.length ≤ 2 ∧ ∀ u ∈ r.uids, ∃ k, l.slotEnv.find? k = some u := by
  unfold linkRow at h
  split at h
  · split at h
    · split at h
      split at h
      obtain ⟨uids, hu, h⟩ := except_bind_ok_iff.1 h
      simp only [Except.ok.injEq] at h; subst h
      refine ⟨rfl, ?_, fun u hu' => ?_⟩
      · rw [mapM_length_ok hu]
        exact Nat.le_trans (List.length_filterMap_le _ _) (by simp)
      · obtain ⟨k, -, hk⟩ := mapM_ok_out hu u hu'
        split at hk
        · rename_i v hv
          simp only [Except.ok.injEq] at hk; subst hk
          exact ⟨k, hv⟩
        · cases hk
    · simp at h
  · simp at h

theorem compileTemplate_id {id : String} {t : Template} {s : Schema} {kind : Kind}
    {mode : FullPath.Mode} {r : PTemplate} (h : compileTemplate id t s kind mode = .ok r) :
    r.id = id := by
  unfold compileTemplate at h
  dsimp only at h
  split at h <;>
  · obtain ⟨prog, -, h⟩ := except_bind_ok_iff.1 h
    simp only [Except.ok.injEq] at h; subst h; rfl

theorem uidAtom_le_linkAtom {l : TemplateLinkedPolicy} {k : SlotID} {u : EntityUID}
    (h : l.slotEnv.find? k = some u) : uidAtom u ≤ linkAtom l := by
  have hm := Map.find?_mem_toList h
  have := le_foldr_max_of_mem (fun x : SlotID × EntityUID => uidAtom x.2) hm
  simp only at this
  unfold linkAtom; omega

theorem wUid_eq_uidAtom (u : EntityUID) : wUid u = uidAtom u := by
  simp only [wUid, wStr, uidAtom]; omega

end SzT

open SzT

/-- Returns the bound of the wire measure of one row of the links digest input of the input
    `inp`: two strings of at most `linkAtomMax inp` and `idsAtomMax inp` bytes with their 4-byte
    lengths, 4 bytes for the count of uids, and at most two uids of at most `linkAtomMax inp`
    bytes each, each with a count byte. -/
def digestRowBound (inp : TInput) : Nat := 3 * linkAtomMax inp + idsAtomMax inp + 14

/-- For every input `inp`, schema `s`, kind and mode, if `compileSetT inp s kind mode` returns the
    compiled set `cps`, then the wire measure of the links digest input of `cps` is at most
    `inp.links.length * digestRowBound inp`. -/
theorem wDigest_le {inp : TInput} {s : Schema} {kind : Kind} {mode : FullPath.Mode}
    {cps : PCompiledPolicySet} (h : compileSetT inp s kind mode = .ok cps) :
    wDigest cps ≤ inp.links.length * digestRowBound inp := by
  unfold compileSetT at h
  obtain ⟨ms, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨cps0, hc0, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨-, -, hl0⟩ := compileTyped_shape hc0
  dsimp only at h
  obtain ⟨u1, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨lk, -, h⟩ := except_bind_ok_iff.1 h
  obtain ⟨u2, -, h⟩ := except_bind_ok_iff.1 h
  split at h
  · have h' : (Except.ok cps0 : Except String PCompiledPolicySet) = .ok cps := h
    cases h'
    simp [wDigest, hl0]
  · obtain ⟨templates, htm, h⟩ := except_bind_ok_iff.1 h
    obtain ⟨links, hlk, h⟩ := except_bind_ok_iff.1 h
    have hcps : cps.links = links ∧ cps.templates = templates := by
      split at h
      · obtain ⟨f, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
      · obtain ⟨f, -, h⟩ := except_bind_ok_iff.1 h
        simp only [Except.ok.injEq] at h; subst h; exact ⟨rfl, rfl⟩
    unfold wDigest
    rw [hcps.1]
    simp only [rowOf, hcps.2]
    rw [← mapM_length_ok hlk]
    refine sum_le_length_mul _ _ _ (fun r hr => ?_)
    obtain ⟨l, hl, hr'⟩ := mapM_ok_out hlk r hr
    obtain ⟨e1, e2, e3⟩ := linkRow_out hr'
    have hla : linkAtom l ≤ linkAtomMax inp := le_foldr_max_of_mem linkAtom hl
    have hid : strAtom r.id ≤ linkAtomMax inp := by
      rw [e1]; unfold linkAtom at hla; omega
    have htid : (((templates[r.tpl]?).map (·.id)).getD "").toUTF8.size ≤ idsAtomMax inp := by
      cases ht : templates[r.tpl]? with
      | none => simp
      | some t =>
        obtain ⟨p, hp, hpt⟩ := mapM_ok_out htm t (List.mem_of_getElem? ht)
        have := compileTemplate_id hpt
        have h2 := le_foldr_max_of_mem (fun t : TemplateID × Template => strAtom t.1) hp
        simp only [Option.map_some, Option.getD_some, this]
        unfold idsAtomMax; simp only [strAtom] at h2 ⊢; omega
    have hu : (r.uids.map wUid).sum ≤ r.uids.length * linkAtomMax inp :=
      sum_le_length_mul _ _ _ (fun u hu => by
        obtain ⟨k, hk⟩ := e3 u hu
        rw [wUid_eq_uidAtom]
        exact Nat.le_trans (uidAtom_le_linkAtom hk) hla)
    have := Nat.mul_le_mul_right (linkAtomMax inp) e2
    simp only [wRow, wStr, digestRowBound]
    simp only [strAtom] at hid
    omega

end CedarcProofs
