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
import CedarcProofs.Complete.Encoder.LeanSize
import CedarcProofs.Total.RelinkStage2
import CedarcProofs.Total.WireLinks
import CedarcProofs.Total.WireSet

/-!
# Lower bounds of the bytes of the Lean writer of compiled policy sets

`Complete/Encoder/LeanSize.lean` bounds the bytes of `encodePolicySet` from above. This file
proves the converse direction for the parts of a compiled policy set that are written into its
bytes: whenever `encodePolicySet md cps` returns the bytes `b`, then `b` has at most
`policySetMax` bytes, and the number of sections of `md`, the bytes of each section, the arena of
each program of `cps`, the number of links, and the wire measure of each link id, slot uid and
template id are at most `b.size` (`encodePolicySet_lower`, `encodeLinks_lower`). With them, the
measures of the Rust compiler that count these parts are bounded by the size of the output.

The file also bounds the size of the links digest input by its wire measure `wDigest` without a
hypothesis on `wDigest` (`linksDigestInput_size_le`), and bounds `wDigest` by the sizes of the
links section (`wDigest_le_links`).
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec (Pattern PatElem PolicyID Effect EntityUID)
open Cedarx Cedarx.Packed
namespace CedarcProofs

/-! ### Steps of the writer -/

/-- For every writer step `f` that only appends and every list `l`, if `foldE f b l` returns `z`,
    then every element of `l` is written by a call of `f` that returns at most `z.size` bytes. -/
theorem foldE_step_le {β : Type} (f : ByteArray → β → Except String ByteArray) (hg : Grows f) :
    ∀ (l : List β) b z, foldE f b l = .ok z → ∀ x ∈ l, ∃ b1 b2, f b1 x = .ok b2 ∧ b2.size ≤ z.size := by
  intro l
  induction l with
  | nil => intro b z h x hx; cases hx
  | cons y ys ih =>
    intro b z h x hx
    simp only [foldE] at h
    cases hy : f b y with
    | error e => rw [hy] at h; simp [Except.bind] at h
    | ok b1 =>
      rw [hy] at h
      cases hx with
      | head => exact ⟨b, b1, hy, foldE_grows f hg ys b1 z h⟩
      | tail _ hx => exact ih b1 z h x hx

/-- For every writer step `f` that appends at least `g x` bytes for `x`, if `foldE f b l` returns
    `z`, then `z` has at least `b.size` plus the sum of `g` over `l` bytes. -/
theorem foldE_sum_ge {β : Type} (f : ByteArray → β → Except String ByteArray) (g : β → Nat)
    (hf : ∀ b x z, f b x = .ok z → b.size + g x ≤ z.size) :
    ∀ (l : List β) b z, foldE f b l = .ok z → b.size + (l.map g).sum ≤ z.size := by
  intro l
  induction l with
  | nil => intro b z h; simp only [foldE, Except.ok.injEq] at h; subst h; simp
  | cons y ys ih =>
    intro b z h
    simp only [foldE] at h
    cases hy : f b y with
    | error e => rw [hy] at h; simp [Except.bind] at h
    | ok b1 =>
      rw [hy] at h
      have := hf b y b1 hy
      have := ih b1 z h
      simp only [List.map_cons, List.sum_cons]; omega

/-- Whenever `encodeProg b p` returns `y`, `y` has at least `b.size` plus the bytes of the arena
    of `p`. -/
theorem encodeProg_arena_le {b : ByteArray} {p : PProg} {y : ByteArray}
    (h : Wire.encodeProg b p = .ok y) : b.size + p.arena.data.size ≤ y.size := by
  unfold Wire.encodeProg at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have g0 := wire_u32_grows _ _ _ hv
  rw [encodeProgram_eq] at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, hf⟩ := bind_ok_ex h
  have g1 := wire_u32_grows _ _ _ hv1
  have g2 := wire_u32_grows _ _ _ hv2
  have g3 := foldE_grows_art encodeInstr_grows _ _ _ hf
  rw [size_pushBytes] at g2
  omega

/-- Whenever `uidStep b u` returns `z`, it has appended `wUid u` bytes. -/
theorem uidStep_ge : ∀ b u z, uidStep b u = .ok z → b.size + wUid u ≤ z.size := by
  intro b u z h
  simp only [uidStep] at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have e1 := str_eq_size hv
  have e2 := str_eq_size h
  unfold wUid wStr; omega

/-- Whenever `tplStep b t` returns `z`, `z` has at least `b.size` plus `wStr t.id` bytes, and at
    least `b.size` plus the bytes of the arena of the program of `t`. -/
theorem tplStep_ge {b : ByteArray} {t : PTemplate} {z : ByteArray} (h : tplStep b t = .ok z) :
    b.size + wStr t.id ≤ z.size ∧ b.size + t.prog.arena.data.size ≤ z.size := by
  simp only [tplStep] at h
  obtain ⟨y1, hy1, h⟩ := bind_ok_ex h
  obtain ⟨pb, hpb, h⟩ := bind_ok_ex h
  obtain ⟨y4, hy4, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  have e1 := str_eq_size hy1
  have e2 := encodeProg_arena_le hpb
  have h4 := (wire_u32_size hy4).2
  have e4 : y4.size = y1.size + 3 + 4 := by
    rw [h4, size_pushU32, size_pushU8, size_pushU8, size_pushU8]
  have he : ByteArray.empty.size = 0 := rfl
  rw [size_pushBytes]
  unfold wStr
  omega

/-- Whenever `linkStep b l` returns `z`, `z` has at least `b.size` plus `wStr l.id`, 4 and the
    sum of `wUid` over the uids of `l` bytes. -/
theorem linkStep_sum_ge : ∀ b l z, linkStep b l = .ok z →
    b.size + (wStr l.id + 4 + (l.uids.map wUid).sum) ≤ z.size := by
  intro b l z h
  simp only [linkStep] at h
  obtain ⟨z1, h1, h⟩ := bind_ok_ex h
  obtain ⟨z2, h2, h⟩ := bind_ok_ex h
  have e1 := str_eq_size h1
  have e2 := u32_size_eq h2
  have e3 := foldE_sum_ge uidStep wUid uidStep_ge _ _ _ h
  unfold wStr; omega

/-! ### The links section -/

/-- **Parts of the links section.** For every compiled set `cps`, if `encodeLinks cps` returns the
    bytes `L`, then the wire measure of the id of each template of `cps` and the arena of its
    program are at most `L.size`; the number of links is at most `L.size`; the sum over the links
    of `wStr` of the link id, 4 and the `wUid` of its uids is at most `L.size`; and on a decision
    set, the arena of the forbids program is at most `L.size`. -/
theorem encodeLinks_lower {cps : PCompiledPolicySet} {L : ByteArray}
    (h : Wire.encodeLinks cps = .ok L) :
    (∀ t ∈ cps.templates, wStr t.id ≤ L.size ∧ t.prog.arena.data.size ≤ L.size) ∧
    cps.links.length ≤ L.size ∧
    (cps.links.map fun l => wStr l.id + 4 + (l.uids.map wUid).sum).sum ≤ L.size ∧
    (cps.kind = .decision → ∀ f, cps.forbids = some f → f.arena.data.size ≤ L.size) := by
  have hd := (encodeLinks_sizeLe h).1
  rw [encodeLinks_eq cps hd] at h
  obtain ⟨v1, hv1, h⟩ := ebind_ok h
  obtain ⟨v2, hv2, h⟩ := ebind_ok h
  obtain ⟨v3, hv3, h⟩ := ebind_ok h
  obtain ⟨v4, hv4, h⟩ := ebind_ok h
  have g2 := u32_size_eq hv3
  have g4 := linksTail_grows cps _ _ h
  have gl := foldE_sum_ge linkStep (fun l => wStr l.id + 4 + (l.uids.map wUid).sum)
    linkStep_sum_ge _ _ _ hv4
  have glen := foldE_len_le linkStep (fun b l z h => by have := linkStep_ge b l z h; omega)
    _ _ _ hv4
  have g3 := foldE_grows tplStep tplStep_grows _ _ _ hv2
  refine ⟨fun t ht => ?_, by omega, by omega, fun hk f hf => ?_⟩
  · obtain ⟨b1, b2, hb, hb2⟩ := foldE_step_le tplStep tplStep_grows _ _ _ hv2 t ht
    have := tplStep_ge hb
    omega
  · unfold linksTail at h
    rw [hk, hf] at h
    have := encodeProg_arena_le h
    omega

/-! ### The compiled policy set -/

/-- **Parts of a compiled policy set.** For every metadata `md` and compiled set `cps`, if
    `encodePolicySet md cps` returns the bytes `b`, then `b` has at most `policySetMax` bytes; the
    number of sections of `md` and the bytes of each section are at most `b.size`; the arena of the
    program of `cps` is at most `b.size`; and when `cps` has templates, `encodeLinks cps` returns
    bytes of at most `b.size` bytes. -/
theorem encodePolicySet_lower {md : Wire.Metadata} {cps : PCompiledPolicySet} {b : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok b) :
    b.size ≤ policySetMax ∧ md.sections.length ≤ b.size ∧
      (∀ x ∈ md.sections, x.2.size ≤ b.size) ∧ cps.prog.arena.data.size ≤ b.size ∧
      (cps.templates ≠ [] → ∃ L, Wire.encodeLinks cps = .ok L ∧ L.size ≤ b.size) := by
  cases hnc : md.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) with
  | true =>
    unfold Wire.encodePolicySet at h
    simp [hnc, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
  rw [encodePolicySet_eq md cps hnc] at h
  -- The parts of `setBody` on the metadata `md'`.
  have body : ∀ {md' : Wire.Metadata} {y : ByteArray}, setBody md' cps = .ok y →
      md'.sections.length ≤ y.size ∧ (∀ x ∈ md'.sections, x.2.size ≤ y.size) ∧
        cps.prog.arena.data.size ≤ y.size := by
    intro md' y hy
    obtain ⟨v, hv, hvy⟩ := setBody_grows_meta hy
    obtain ⟨e1, e2⟩ := encodeMetadata_sections_le hv
    unfold setBody at hy
    obtain ⟨w1, -, hy⟩ := ebind_ok hy
    obtain ⟨w2, -, hy⟩ := ebind_ok hy
    obtain ⟨w3, -, hy⟩ := ebind_ok hy
    have := encodeProg_arena_le hy
    exact ⟨by omega, fun x hx => le_trans (e2 x hx) hvy, by omega⟩
  cases hT : cps.templates.isEmpty
  · have hne : cps.templates ≠ [] := by intro e; rw [e] at hT; simp at hT
    simp only [hT, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨h, hs⟩ := checkPolicySetSize_bind h
    obtain ⟨lb, hlb, h⟩ := ebind_ok h
    obtain ⟨e1, e2, e3⟩ := body h
    simp only [List.length_append, List.length_singleton] at e1
    refine ⟨hs, by omega, fun x hx => e2 x (List.mem_append_left _ hx), e3, fun _ => ⟨lb, hlb, ?_⟩⟩
    exact e2 _ (List.mem_append_right _ (List.mem_singleton_self _))
  · have he : cps.templates = [] := List.isEmpty_iff.mp hT
    simp only [hT, ↓reduceIte] at h
    obtain ⟨h, hs⟩ := checkPolicySetSize_bind h
    obtain ⟨e1, e2, e3⟩ := body h
    exact ⟨hs, e1, e2, e3, fun h => absurd he h⟩

/-! ### The links digest input -/

theorem rowStep_sizeLe : SizeLe rowStep wRow := by
  intro b r y h
  unfold rowStep at h
  obtain ⟨v1, hv1, h⟩ := ebind_ok h
  obtain ⟨v2, hv2, h⟩ := ebind_ok h
  obtain ⟨v3, hv3, h⟩ := ebind_ok h
  have e1 := str_sizeLe _ _ _ hv1
  have e2 := str_sizeLe _ _ _ hv2
  have e3 := u32_size_eq hv3
  have e4 := foldE_size uidStep_sizeLe h
  unfold wRow; omega

/-- **Size of the links digest input.** For every compiled set `cps` whose links name templates
    of `cps`, if `linksDigestInput cps` returns the bytes `y`, then `y` has at most `wDigest cps`
    bytes. Unlike `linksDigestInput_fit`, there is no hypothesis on `wDigest cps`. -/
theorem linksDigestInput_size_le {cps : PCompiledPolicySet}
    (hin : ∀ l ∈ cps.links, l.tpl < cps.templates.length) {y : ByteArray}
    (h : Wire.linksDigestInput cps = .ok y) : y.size ≤ wDigest cps := by
  have e : Wire.linksDigestInput cps =
      (cps.links.mapM (digestRowOf cps)).bind Wire.linksDigestInputRows := rfl
  rw [e, mapM_digestRowOf _ hin] at h
  simp only [Except.bind] at h
  rw [linksDigestInputRows_eq] at h
  have hs := foldE_size rowStep_sizeLe h
  have : ((cps.links.map (rowOf cps)).map wRow).sum = wDigest cps := by
    unfold wDigest; rw [List.map_map]; rfl
  have he : ByteArray.empty.size = 0 := rfl
  omega

/-- For every compiled set `cps` whose links name templates of `cps`, and all numbers `L` and
    `T`: if the wire measure of the id of each template of `cps` is at most `T` and the sum over
    the links of `wStr` of the link id, 4 and the `wUid` of its uids is at most `L`, then
    `wDigest cps` is at most `2 * L + cps.links.length * T`. -/
theorem wDigest_le_links {cps : PCompiledPolicySet} {L T : Nat}
    (hin : ∀ l ∈ cps.links, l.tpl < cps.templates.length)
    (ht : ∀ t ∈ cps.templates, wStr t.id ≤ T)
    (hl : (cps.links.map fun l => wStr l.id + 4 + (l.uids.map wUid).sum).sum ≤ L) :
    wDigest cps ≤ 2 * L + cps.links.length * T := by
  have hrow : ∀ l ∈ cps.links, wRow (rowOf cps l) ≤
      2 * (wStr l.id + 4 + (l.uids.map wUid).sum) + T := by
    intro l hl'
    have hT : wStr (rowOf cps l).2.1 ≤ T := by
      simp only [rowOf, List.getElem?_eq_getElem (hin l hl'), Option.map_some, Option.getD_some]
      exact ht _ (List.getElem_mem _)
    have hu : l.uids.length ≤ (l.uids.map wUid).sum := by
      have h1 : (l.uids.map fun _ : EntityUID => 1).sum ≤ (l.uids.map wUid).sum :=
        List.sum_le_sum (fun u _ => by unfold wUid wStr; omega)
      have h2 : (l.uids.map fun _ : EntityUID => 1).sum = l.uids.length := by simp
      omega
    simp only [wRow, rowOf] at hT ⊢
    omega
  have h1 : (cps.links.map fun l => wRow (rowOf cps l)).sum ≤
      (cps.links.map fun l => 2 * (wStr l.id + 4 + (l.uids.map wUid).sum) + T).sum :=
    List.sum_le_sum (fun l hl' => hrow l hl')
  have h2 : (cps.links.map fun l => 2 * (wStr l.id + 4 + (l.uids.map wUid).sum) + T).sum =
      2 * (cps.links.map fun l => wStr l.id + 4 + (l.uids.map wUid).sum).sum +
        cps.links.length * T := by
    rw [List.sum_map_add, List.sum_map_mul_left]; simp
  unfold wDigest
  omega

end CedarcProofs
