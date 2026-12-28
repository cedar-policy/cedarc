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
  CedarcSpec.Thm.Relink.Split — `splitPolicySet` reads back what
  `Wire.encodePolicySet` writes, and `compileRelink` writes again what
  `Wire.encodePolicySet` writes for the new rows.

  * `encodeLinks_eq`, `encodePolicySet_eq`: the encoders as folds, with the
    templates' blocks and the forbids program as bytes (`RawOf`, `FbOf`): the
    form `compileRelink` writes (`encodeRawLinks`, `encodeHeader`).
  * `sections_iff`, `rdLinks_read`, `rdSplit_main`: the readers of
    `Exec/Relink.lean` on those bytes (with the `Reads` lemmas of
    `Thm/Read.lean`). The sections are read back iff their ids increase.
  * `splitPolicySet_encode`, `splitPolicySet_md`: the split of an encoded set.
  * `relinkCheck_ok`: the id checks of a relink as a proposition.
  * `compileRelink_of_split`: `compileRelink` on such a split is the encoding
    of the set with the new rows.
-/
module

public import CedarcSpec.Exec.Relink
public import CedarcSpec.Thm.Read
import all CedarcSpec.Exec.Relink
import all CedarcSpec.Exec.Read
import all CedarcSpec.Thm.Read
import all CedarcSpec.Exec.SchemaCheck
import all CedarcSpec.Exec.SchemaDecode
import all CedarcSpec.Thm.SchemaDecode.RoundTrip
import all CedarxSpec.Exec.Wire
import all CedarxSpec.Exec.Bytes
import all CedarcSpec.Thm.Relink.Shift
import CedarxSpec.Thm.VM.ByteLemmas

namespace Cedarc.Proof
open Cedar.Spec Cedarx.Packed Cedarc.Read Cedarc.Schema

/-! ### The encoders as folds -/

theorem forIn_foldlM {α σ : Type} (f : σ → α → Except String σ)
    (g : α → σ → Except String (ForInStep σ))
    (hg : ∀ a s, g a s = ForInStep.yield <$> f s a) :
    ∀ (l : List α) (b : σ), forIn l b g = l.foldlM f b
  | [], b => rfl
  | a :: l, b => by
    rw [List.forIn_cons, List.foldlM_cons, hg]
    cases f b a with
    | error e => rfl
    | ok x => exact forIn_foldlM f g hg l x

theorem wire_u32 : Wire.u32 = wu32 := rfl
theorem wire_str : Wire.str = wstr := rfl

theorem foldlM_witems {α : Type} (f : ByteArray → α → Except String ByteArray) :
    ∀ (xs : List α) (b : ByteArray), xs.foldlM f b = witems f b xs
  | [], b => rfl
  | x :: xs, b => by
    rw [List.foldlM_cons]
    simp only [witems]
    cases f b x with
    | error e => rfl
    | ok c => exact foldlM_witems f xs c

theorem forall₂_length {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → xs.length = ys.length
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons _ h => by simp [forall₂_length h]

theorem ok_bind {α β : Type} (x : α) (f : α → Except String β) :
    (Except.ok x >>= f) = f x := rfl

/-- A template of the links section, as `Wire.encodeLinks` writes it. -/
def tplStep (s : ByteArray) (t : PTemplate) : Except String ByteArray := do
  let b ← Wire.str s t.id
  let b := pushU8 (pushU8 (pushU8 b (Wire.effectCode t.effect)) (Wire.slotTestCode t.ptest))
    (Wire.slotTestCode t.rtest)
  let pb ← Wire.encodeProg ByteArray.empty t.prog
  let b ← Wire.u32 b pb.size
  pure (pushBytes b pb)

/-- `r` is the template `t` with its block as bytes. -/
public def RawOf (t : PTemplate) (r : RawTemplate) : Prop :=
  r.id = t.id ∧ r.effect = t.effect ∧ r.ptest = t.ptest ∧ r.rtest = t.rtest ∧
    Wire.encodeProg ByteArray.empty t.prog = .ok r.block

/-- `fb` is the forbids program of `cps` as bytes: empty on the full kind. -/
public def FbOf (cps : PCompiledPolicySet) (fb : ByteArray) : Prop :=
  (cps.kind = .full ∧ fb = ByteArray.empty) ∨
    (cps.kind = .decision ∧ ∃ f, cps.forbids = some f ∧ Wire.encodeProg ByteArray.empty f = .ok fb)

theorem tplStep_raw : ∀ {tps : List PTemplate} {ts : List RawTemplate},
    List.Forall₂ RawOf tps ts → ∀ b, tps.foldlM tplStep b = ts.foldlM encRawTemplate b
  | [], [], .nil, b => rfl
  | t :: tps, r :: ts, .cons ⟨hid, he, hp, hr, hb⟩ hrest, b => by
    rw [List.foldlM_cons, List.foldlM_cons]
    have : tplStep b t = encRawTemplate b r := by
      simp only [tplStep, encRawTemplate, hid, he, hp, hr, hb, bind, Except.bind, pure,
        Except.pure]
    rw [this]
    cases encRawTemplate b r with
    | error e => rfl
    | ok c => exact tplStep_raw hrest c

/-- The end of the links section, as `Wire.encodeLinks` writes it. -/
def forbStep (cps : PCompiledPolicySet) (b : ByteArray) : Except String ByteArray :=
  match cps.kind, cps.forbids with
  | .full, _ => .ok b
  | .decision, some f => Wire.encodeProg b f
  | .decision, none => .error "a decision set with templates and no forbids program"

theorem encodeLinks_fold (cps : PCompiledPolicySet) : Wire.encodeLinks cps =
    if cps.linksDigest.size ≠ Wire.hashSize then
      .error s!"a links digest of {cps.linksDigest.size} bytes, expected {Wire.hashSize}"
    else (do
      let b ← Wire.u32 (pushBytes ByteArray.empty cps.linksDigest) cps.templates.length
      let b ← cps.templates.foldlM tplStep b
      let b ← Wire.u32 b cps.links.length
      let b ← cps.links.foldlM encRow b
      forbStep cps b) := by
  unfold Wire.encodeLinks
  dsimp only
  by_cases hd : cps.linksDigest.size = Wire.hashSize
  · simp only [hd, ne_eq, not_true_eq_false, ↓reduceIte]
    cases Wire.u32 (pushBytes ByteArray.empty cps.linksDigest) cps.templates.length with
    | error e => rfl
    | ok b1 =>
    rw [ok_bind, ok_bind, forIn_foldlM tplStep _ ?hg]
    case hg =>
      intro t s
      simp only [tplStep]
      cases Wire.str s t.id with
      | error e => rfl
      | ok c =>
        cases Wire.encodeProg ByteArray.empty t.prog with
        | error e => rfl
        | ok pb =>
          simp only [ok_bind]
          cases Wire.u32 (pushU8 (pushU8 (pushU8 c (Wire.effectCode t.effect))
            (Wire.slotTestCode t.ptest)) (Wire.slotTestCode t.rtest)) pb.size <;> rfl
    cases cps.templates.foldlM tplStep b1 with
    | error e => rfl
    | ok b2 =>
    rw [ok_bind, ok_bind]
    cases Wire.u32 b2 cps.links.length with
    | error e => rfl
    | ok b3 =>
    rw [ok_bind, ok_bind, forIn_foldlM encRow _ ?hg2]
    case hg2 =>
      intro l s
      simp only [encRow]
      cases Wire.str s l.id with
      | error e => rfl
      | ok c =>
        simp only [ok_bind]
        cases Wire.u32 c l.tpl with
        | error e => rfl
        | ok d =>
          simp only [ok_bind]
          rw [forIn_foldlM (fun (b : ByteArray) (u : EntityUID) =>
            (do Wire.str (← Wire.str b (encName u.ty)) u.eid : Except String ByteArray)) _ ?hg3]
          case hg3 =>
            intro u s
            cases Wire.str s (encName u.ty) with
            | error e => rfl
            | ok c => simp only [ok_bind]; cases Wire.str c u.eid <;> rfl
          cases l.uids.foldlM (m := Except String) (fun (b : ByteArray) (u : EntityUID) =>
            (do Wire.str (← Wire.str b (encName u.ty)) u.eid : Except String ByteArray)) d <;> rfl
    cases cps.links.foldlM encRow b3 with
    | error e => rfl
    | ok b4 => rfl
  · simp only [hd, ne_eq, not_false_eq_true, ↓reduceIte]; rfl

theorem tplStep_ex : ∀ (tps : List PTemplate) (b c : ByteArray), tps.foldlM tplStep b = .ok c →
    ∃ ts, List.Forall₂ RawOf tps ts
  | [], _, _, _ => ⟨[], .nil⟩
  | t :: tps, b, c, h => by
    rw [List.foldlM_cons] at h
    obtain ⟨b', h1, h⟩ := bind_ok h
    simp only [tplStep] at h1
    obtain ⟨b1, -, h1⟩ := bind_ok h1
    obtain ⟨pb, hpb, -⟩ := bind_ok h1
    obtain ⟨ts, hts⟩ := tplStep_ex tps b' c h
    exact ⟨⟨t.id, t.effect, t.ptest, t.rtest, pb⟩ :: ts, .cons ⟨rfl, rfl, rfl, rfl, hpb⟩ hts⟩

theorem forbStep_ex {cps : PCompiledPolicySet} {b c : ByteArray} (h : forbStep cps b = .ok c) :
    ∃ fb, FbOf cps fb ∧ c = pushBytes b fb := by
  unfold forbStep at h
  cases hk : cps.kind with
  | full =>
    rw [hk] at h
    cases h
    exact ⟨ByteArray.empty, .inl ⟨hk, rfl⟩, by simp [pushBytes]⟩
  | decision =>
    cases hf : cps.forbids with
    | none => rw [hk, hf] at h; cases h
    | some f =>
      rw [hk, hf] at h
      simp only at h
      rw [encodeProg_of_empty] at h
      cases he : Wire.encodeProg ByteArray.empty f with
      | error e => rw [he] at h; cases h
      | ok fb =>
        rw [he] at h
        cases h
        exact ⟨fb, .inr ⟨hk, f, hf, he⟩, rfl⟩

theorem forbStep_fb {cps : PCompiledPolicySet} {fb : ByteArray} (h : FbOf cps fb) (b : ByteArray) :
    forbStep cps b = .ok (pushBytes b fb) := by
  unfold forbStep
  rcases h with ⟨hk, rfl⟩ | ⟨hk, f, hf, hfb⟩
  · rw [hk]; simp [pushBytes]
  · rw [hk, hf]
    simp only
    rw [encodeProg_of_empty, hfb]
    rfl

theorem encodeLinks_eq {cps : PCompiledPolicySet} {ts fb} (hts : List.Forall₂ RawOf cps.templates ts)
    (hfb : FbOf cps fb) :
    Wire.encodeLinks cps = encodeRawLinks cps.linksDigest ts cps.links fb := by
  rw [encodeLinks_fold]
  unfold encodeRawLinks
  simp only [tplStep_raw hts, forbStep_fb hfb, forall₂_length hts]
  rfl

def polStep : ByteArray → PolicyID × Effect → Except String ByteArray :=
  fun b (id, e) => do .ok (pushU8 (← Wire.str b id) (Wire.effectCode e))

theorem encodeHeader_eq (b : ByteArray) (ps : List (PolicyID × Effect)) :
    encodeHeader b ps = (do let b ← Wire.u32 b ps.length; ps.foldlM polStep b) := rfl

theorem header_forIn {β : Type} (b : ByteArray) (ps : List (PolicyID × Effect))
    (K : ByteArray → Except String β) :
    (do
      let x ← Wire.u32 b ps.length
      let s ← forIn ps x fun x s => do
        let y ← Wire.str s x.fst
        Except.ok (ForInStep.yield (pushU8 y (Wire.effectCode x.snd)))
      K s) = (encodeHeader b ps >>= K) := by
  rw [encodeHeader_eq]
  cases Wire.u32 b ps.length with
  | error e => rfl
  | ok c =>
    rw [ok_bind, ok_bind, forIn_foldlM polStep _ ?hg]
    case hg =>
      intro x s
      obtain ⟨id, e⟩ := x
      simp only [polStep]
      cases Wire.str s id <;> rfl

/-- `checkPolicySetSize b` returns `c` iff `c` is `b` and `b` has at most `policySetMax`
    bytes. -/
public theorem checkPolicySetSize_ok {b c : ByteArray} :
    Wire.checkPolicySetSize b = .ok c ↔ c = b ∧ b.size ≤ policySetMax := by
  unfold Wire.checkPolicySetSize
  split
  · rename_i h; simp only [Except.ok.injEq]; exact ⟨fun e => ⟨e.symm, h⟩, fun ⟨e, _⟩ => e.symm⟩
  · rename_i h; simp only [reduceCtorEq, false_iff, not_and]; exact fun _ => h

theorem encodePolicySet_eq (md : Wire.Metadata) (cps : PCompiledPolicySet)
    (hc : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical) :
    Wire.encodePolicySet md cps = (do
      let ss ← if cps.templates.isEmpty then pure md.sections else do
        pure (md.sections ++ [(Wire.sectionLinks, ← Wire.encodeLinks cps)])
      let b ← Wire.encodeMetadata "CEPA".toUTF8 {md with sections := ss}
      let b ← encodeHeader b cps.policies
      Wire.encodeProg (pushU8 b (Wire.kindCode cps.kind)) cps.prog >>= Wire.checkPolicySetSize) := by
  have hcrit : (md.sections.any fun s => decide (Wire.sectionCritical ≤ s.fst)) = false := by
    rw [List.any_eq_false]
    intro x hx
    simpa using hc x hx
  unfold Wire.encodePolicySet
  simp only [hcrit, Bool.false_eq_true, ↓reduceIte]
  by_cases ht : cps.templates.isEmpty = true
  · simp only [ht, ↓reduceIte, ok_bind, pure, Except.pure]
    cases Wire.encodeMetadata "CEPA".toUTF8 md with
    | error e => rfl
    | ok b => rw [ok_bind, ok_bind, header_forIn]
  · simp only [ht, Bool.false_eq_true, ↓reduceIte]
    cases Wire.encodeLinks cps with
    | error e => rfl
    | ok L =>
      simp only [ok_bind, pure, Except.pure]
      cases Wire.encodeMetadata "CEPA".toUTF8 _ with
      | error e => rfl
      | ok b => rw [ok_bind, ok_bind, header_forIn]

/-! ### Readers -/

theorem u8_ext {b B : ByteArray} {x : UInt8} (hB : Ext (pushU8 b x) B) :
    (u8 B).run b.size = .ok (x, (pushU8 b x).size) := by
  obtain ⟨rest, rfl⟩ := hB; exact u8_read _ _ _

theorem bytes_ext {b d B : ByteArray} (hB : Ext (pushBytes b d) B) :
    (bytes B d.size).run b.size = .ok (d, (pushBytes b d).size) := by
  obtain ⟨rest, rfl⟩ := hB; exact bytes_read _ _ _

theorem u32_ext {b B : ByteArray} {x : UInt32} (hB : Ext (pushU32 b x) B) :
    (u32 B).run b.size = .ok (x.toNat, (pushU32 b x).size) := by
  have hw : wu32 b x.toNat = .ok (pushU32 b x) := by
    have hx : x.toNat < 4294967296 := x.toNat_lt
    simp [wu32, hx]
  exact (u32_reads x.toNat).step hw hB

theorem wu32_ext {b c : ByteArray} {n : Nat} (h : wu32 b n = .ok c) : Ext b c :=
  (u32_reads n).ext h

theorem items_step {α : Type} {f : ByteArray → α → Except String ByteArray} {r : ByteArray → R α}
    {xs : List α} (hx : ∀ x ∈ xs, Reads f r x) {b c B : ByteArray} (h : witems f b xs = .ok c)
    (hB : Ext c B) : (items (r B) xs.length).run b.size = .ok (xs, c.size) := by
  obtain ⟨rest, rfl⟩ := hB; exact (items_reads xs hx b c h).2 rest

theorem items_ext {α : Type} {f : ByteArray → α → Except String ByteArray} {r : ByteArray → R α}
    {xs : List α} (hx : ∀ x ∈ xs, Reads f r x) {b c : ByteArray} (h : witems f b xs = .ok c) :
    Ext b c := (items_reads xs hx b c h).1

theorem effect_read {b B : ByteArray} (e : Effect) (hB : Ext (pushU8 b (Wire.effectCode e)) B) :
    (rdEffect B).run b.size = .ok (e, (pushU8 b (Wire.effectCode e)).size) := by
  simp only [rdEffect]
  rw [run_bind_ok (u8_ext hB)]
  cases e <;> rfl

theorem test_read {b B : ByteArray} (t : SlotTest) (hB : Ext (pushU8 b (Wire.slotTestCode t)) B) :
    (rdTest B).run b.size = .ok (t, (pushU8 b (Wire.slotTestCode t)).size) := by
  simp only [rdTest]
  rw [run_bind_ok (u8_ext hB)]
  cases t <;> rfl

theorem kind_read {b B : ByteArray} (k : Kind) (hB : Ext (pushU8 b (Wire.kindCode k)) B) :
    (rdKind B).run b.size = .ok (k, (pushU8 b (Wire.kindCode k)).size) := by
  simp only [rdKind]
  rw [run_bind_ok (u8_ext hB)]
  cases k <;> rfl

theorem policy_reads (x : PolicyID × Effect) : Reads polStep rdPolicy x := by
  intro b c h
  obtain ⟨id, e⟩ := x
  simp only [polStep, wire_str] at h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  cases h
  refine ⟨(str_reads id).ext h1 |>.trans (Ext.pushU8 _ _), fun rest => ?_⟩
  have hB : Ext (pushU8 c1 (Wire.effectCode e)) (pushU8 c1 (Wire.effectCode e) ++ rest) :=
    ⟨rest, rfl⟩
  simp only [rdPolicy]
  rw [run_bind_ok ((str_reads id).step h1 ((Ext.pushU8 _ _).trans hB)), run_bind_ok (effect_read e hB)]
  rfl

theorem template_reads (t : RawTemplate) (ht : testCount t.ptest + testCount t.rtest ≠ 0) :
    Reads encRawTemplate rdTemplate t := by
  intro b c h
  simp only [encRawTemplate, wire_str, wire_u32] at h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  obtain ⟨c2, h2, h⟩ := bind_ok h
  cases h
  have e1 := (str_reads t.id).ext h1
  have e2 := wu32_ext h2
  refine ⟨e1.trans ((((Ext.pushU8 _ _).trans (Ext.pushU8 _ _)).trans (Ext.pushU8 _ _)).trans
    (e2.trans (Ext.pushBytes _ _))), fun rest => ?_⟩
  have hB : Ext (pushBytes c2 t.block) (pushBytes c2 t.block ++ rest) := ⟨rest, rfl⟩
  have hB2 : Ext c2 (pushBytes c2 t.block ++ rest) := (Ext.pushBytes _ _).trans hB
  have hB1 := e2.trans hB2
  simp only [rdTemplate]
  rw [run_bind_ok ((str_reads t.id).step h1 ((((Ext.pushU8 _ _).trans (Ext.pushU8 _ _)).trans
      (Ext.pushU8 _ _)).trans hB1)),
    run_bind_ok (effect_read t.effect (((Ext.pushU8 _ _).trans (Ext.pushU8 _ _)).trans hB1)),
    run_bind_ok (test_read t.ptest ((Ext.pushU8 _ _).trans hB1)),
    run_bind_ok (test_read t.rtest hB1)]
  simp only [ht, ↓reduceIte]
  rw [run_bind_ok ((u32_reads _).step h2 hB2), run_bind_ok (bytes_ext hB)]
  rfl

theorem row_reads (ts : List RawTemplate) (r : PLink) {t : RawTemplate} (ht : ts[r.tpl]? = some t)
    (hl : r.uids.length = testCount t.ptest + testCount t.rtest) :
    Reads encRow (fun B => rdRow B ts) r := by
  intro b c h
  simp only [encRow, foldlM_witems, wire_str, wire_u32] at h
  obtain ⟨c1, h1, h⟩ := bind_ok h
  obtain ⟨c2, h2, h⟩ := bind_ok h
  have hu : ∀ u ∈ r.uids, Reads wuid rdUid u := fun u _ => uid_reads u
  have e1 := (str_reads r.id).ext h1
  have e2 := wu32_ext h2
  have e3 := items_ext hu h
  refine ⟨e1.trans (e2.trans e3), fun rest => ?_⟩
  have hB : Ext c (c ++ rest) := ⟨rest, rfl⟩
  simp only [rdRow]
  rw [run_bind_ok ((str_reads r.id).step h1 (e2.trans (e3.trans hB))),
    run_bind_ok ((u32_reads _).step h2 (e3.trans hB))]
  simp only [ht, ← hl]
  rw [run_bind_ok (items_step hu h hB)]
  rfl

theorem run_zero {α : Type} (r : R α) : r.run 0 = r.run ByteArray.empty.size := rfl

theorem rdLinks_read {d : ByteArray} {ts : List RawTemplate} {rows : List PLink} {fb L : ByteArray}
    {kind : Kind} {np : Nat}
    (hL : encodeRawLinks d ts rows fb = .ok L) (hne : ts ≠ [])
    (hslot : ∀ t ∈ ts, testCount t.ptest + testCount t.rtest ≠ 0)
    (hrows : ∀ r ∈ rows, ∃ t, ts[r.tpl]? = some t ∧
      r.uids.length = testCount t.ptest + testCount t.rtest)
    (hnp : rows.length ≤ np) (hfb : kind = .full → fb = ByteArray.empty) :
    (rdLinks L kind np).run 0 =
      .ok ({ digest := d, templates := ts, rows, forbids := fb }, L.size) := by
  unfold encodeRawLinks at hL
  split at hL
  · cases hL
  rename_i hd
  simp only [foldlM_witems, wire_u32] at hL
  obtain ⟨b1, h1, hL⟩ := bind_ok hL
  obtain ⟨b2, h2, hL⟩ := bind_ok hL
  obtain ⟨b3, h3, hL⟩ := bind_ok hL
  obtain ⟨b4, h4, hL⟩ := bind_ok hL
  cases hL
  have ht : ∀ t ∈ ts, Reads encRawTemplate rdTemplate t := fun t h => template_reads t (hslot t h)
  have hr : ∀ r ∈ rows, Reads encRow (fun B => rdRow B ts) r := fun r h => by
    obtain ⟨t, h1, h2⟩ := hrows r h
    exact row_reads ts r h1 h2
  have e1 := wu32_ext h1
  have e2 := items_ext ht h2
  have e3 := wu32_ext h3
  have e4 := items_ext hr h4
  have hB : Ext (pushBytes b4 fb) (pushBytes b4 fb) := Ext.refl _
  have hB4 : Ext b4 (pushBytes b4 fb) := Ext.pushBytes _ _
  have hd' : Wire.hashSize = d.size := by simp at hd; exact hd.symm
  have hlen : ts.length ≠ 0 := by simpa using hne
  simp only [rdLinks, hd']
  rw [run_zero, run_bind_ok (bytes_ext (e1.trans (e2.trans (e3.trans (e4.trans hB4))))),
    run_bind_ok ((u32_reads _).step h1 (e2.trans (e3.trans (e4.trans hB4))))]
  simp only [hlen, ↓reduceIte]
  rw [run_bind_ok (items_step ht h2 (e3.trans (e4.trans hB4))),
    run_bind_ok ((u32_reads _).step h3 (e4.trans hB4))]
  simp only [show ¬ rows.length > np by omega, ↓reduceIte]
  rw [run_bind_ok (items_step hr h4 hB4)]
  cases kind with
  | full =>
    have hf := hfb rfl
    subst hf
    have hs : (pushBytes b4 ByteArray.empty) = b4 := by simp [pushBytes]
    rw [hs]
    have hend : (atEnd b4).run b4.size = .ok ((), b4.size) := by simp [atEnd, StateT.run]
    rw [run_bind_ok hend]
    rfl
  | decision =>
    simp only
    have hsz : (pushBytes b4 fb).size - b4.size = fb.size := by simp [size_pushBytes]
    rw [run_bind_ok (run_get _), hsz, run_bind_ok (bytes_ext hB)]
    rfl

/-! ### The sections -/

/-- The ids of the sections are above `last` and increase. -/
def Incr : Nat → List (UInt32 × ByteArray) → Prop
  | _, [] => True
  | last, (i, _) :: ss => last < i.toNat ∧ Incr i.toNat ss

theorem bind_run_iff {α β : Type} {r : R α} {f : α → R β} {p : Nat} {P : Prop} {Y : α} {Q : Nat}
    (h : ∀ y q', r.run p = .ok (y, q') ↔ P ∧ y = Y ∧ q' = Q) :
    ∀ x q, (r >>= f).run p = .ok (x, q) ↔ P ∧ (f Y).run Q = .ok (x, q) := by
  intro x q
  cases hr : r.run p with
  | error e =>
    simp only [StateT.run_bind, hr]
    constructor
    · intro h'; cases h'
    · intro ⟨hP, _⟩
      have := (h Y Q).2 ⟨hP, rfl, rfl⟩
      rw [hr] at this; cases this
  | ok yq =>
    obtain ⟨y, q'⟩ := yq
    obtain ⟨hP, rfl, rfl⟩ := (h y q').1 hr
    simp only [StateT.run_bind, hr]
    exact ⟨fun h' => ⟨hP, h'⟩, fun h' => h'.2⟩

theorem nat_and_two_pow {n k : Nat} (h : n < 2 ^ k) : n &&& 2 ^ k = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_two_pow, Nat.zero_testBit]
  by_cases hj : k = j
  · subst hj; simp [Nat.testBit_lt_two_pow h]
  · simp [hj]

theorem not_crit {i : UInt32} (h : i < Wire.sectionCritical) :
    (i &&& Wire.sectionCritical != 0) = false := by
  have hc : Wire.sectionCritical.toNat = 2 ^ 31 := rfl
  have hi : i.toNat < 2 ^ 31 := by
    rw [← hc]; exact UInt32.lt_iff_toNat_lt.1 h
  have : i &&& Wire.sectionCritical = 0 := by
    apply UInt32.toNat_inj.1
    rw [UInt32.toNat_and, hc, nat_and_two_pow hi]
    rfl
  simp [this]

theorem links_ne {i : UInt32} (h : i < Wire.sectionCritical) :
    (i == Wire.sectionLinks) = false := by
  have : i ≠ Wire.sectionLinks := by
    intro he; subst he
    exact absurd h (by decide)
  simpa using this

/-- One section: its id, its size and its bytes. -/
theorem section_parts {i : UInt32} {s b c : ByteArray} {rest : List (UInt32 × ByteArray)}
    (h : Wire.sectionsBody b ((i, s) :: rest) = .ok c) :
    ∃ c2, wu32 (pushU32 b i) s.size = .ok c2 ∧
      Wire.sectionsBody (pushBytes c2 s) rest = .ok c := by
  simp only [Wire.sectionsBody] at h
  split at h
  · rename_i hs
    exact ⟨_, by simp [wu32, hs], h⟩
  · cases h

theorem sectionsBody_ext : ∀ {b c : ByteArray} {ss : List (UInt32 × ByteArray)},
    Wire.sectionsBody b ss = .ok c → Ext b c
  | b, c, [], h => by simp only [Wire.sectionsBody, Except.ok.injEq] at h; subst h; exact Ext.refl _
  | b, c, (i, s) :: ss, h => by
    obtain ⟨c2, h2, h⟩ := section_parts h
    exact ((Ext.pushU32 _ _).trans (wu32_ext h2)).trans ((Ext.pushBytes _ _).trans
      (sectionsBody_ext h))

theorem sections_iff (tl : Option ByteArray) : ∀ (ss : List (UInt32 × ByteArray)) (last : Nat)
    (b c B : ByteArray), (∀ x ∈ ss, x.1 < Wire.sectionCritical) →
    Wire.sectionsBody b (ss ++ tl.toList.map (Wire.sectionLinks, ·)) = .ok c → Ext c B →
    ∀ x q, (rdSections B (ss.length + tl.toList.length) last).run b.size = .ok (x, q) ↔
      (Incr last (ss ++ tl.toList.map (Wire.sectionLinks, ·)) ∧ x = (ss, tl) ∧ q = c.size)
  | [], last, b, c, B, _, h, hB => by
    cases tl with
    | none =>
      simp only [Wire.sectionsBody, Option.toList_none, List.map_nil, List.append_nil,
        Except.ok.injEq] at h
      subst h
      intro x q
      simp only [Option.toList_none, List.length_nil, Nat.add_zero, rdSections, List.map_nil,
        List.append_nil, Incr, true_and]
      constructor
      · intro h; cases h; exact ⟨rfl, rfl⟩
      · intro ⟨h1, h2⟩; subst h1 h2; rfl
    | some L =>
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.nil_append] at h ⊢
      obtain ⟨c2, h2, h⟩ := section_parts h
      simp only [Wire.sectionsBody, Except.ok.injEq] at h
      subst h
      have e2 := wu32_ext h2
      intro x q
      simp only [List.length_nil, List.length_singleton, Nat.zero_add, rdSections]
      rw [run_bind_ok (run_get _),
        run_bind_ok (u32_ext (e2.trans ((Ext.pushBytes _ _).trans hB))),
        run_bind_ok ((u32_reads _).step h2 ((Ext.pushBytes _ _).trans hB)),
        run_bind_ok (bytes_ext hB)]
      by_cases hl : Wire.sectionLinks.toNat ≤ last
      · simp only [hl, ↓reduceIte, Incr]
        constructor
        · intro h; cases h
        · intro ⟨⟨h, _⟩, _⟩; omega
      · simp only [hl, ↓reduceIte, Nat.toUInt32_eq, UInt32.ofNat_toNat, beq_self_eq_true]
        simp only [Incr]
        constructor
        · intro h; cases h; exact ⟨⟨by omega, trivial⟩, rfl, rfl⟩
        · intro ⟨_, h1, h2⟩; subst h1 h2; rfl
  | (i, s) :: ss, last, b, c, B, hcrit, h, hB => by
    have hi := hcrit (i, s) List.mem_cons_self
    have hss : ∀ x ∈ ss, x.1 < Wire.sectionCritical := fun x hx => hcrit x (List.mem_cons_of_mem _ hx)
    simp only [List.cons_append] at h
    obtain ⟨c2, h2, h⟩ := section_parts h
    have e2 := wu32_ext h2
    have e3 := sectionsBody_ext h
    have ih := sections_iff tl ss i.toNat (pushBytes c2 s) c B hss h hB
    intro x q
    simp only [List.length_cons, Nat.add_right_comm _ 1, rdSections]
    rw [run_bind_ok (run_get _),
      run_bind_ok (u32_ext (e2.trans ((Ext.pushBytes _ _).trans (e3.trans hB)))),
      run_bind_ok ((u32_reads _).step h2 ((Ext.pushBytes _ _).trans (e3.trans hB))),
      run_bind_ok (bytes_ext (e3.trans hB))]
    by_cases hl : i.toNat ≤ last
    · simp only [hl, ↓reduceIte, List.cons_append, Incr]
      constructor
      · intro h; cases h
      · intro ⟨⟨h, _⟩, _⟩; omega
    · simp only [hl, ↓reduceIte, Nat.toUInt32_eq, UInt32.ofNat_toNat, links_ne hi, not_crit hi,
        Bool.false_eq_true]
      rw [bind_run_iff ih]
      simp only [List.cons_append, Incr]
      constructor
      · intro ⟨hI, h⟩; cases h; exact ⟨⟨by omega, hI⟩, rfl, rfl⟩
      · intro ⟨⟨_, hI⟩, h1, h2⟩; subst h1 h2; exact ⟨hI, rfl⟩

/-! ### The parts of a compiled policy set -/

theorem encodeMetadata_parts {b : ByteArray} {md : Wire.Metadata} {c : ByteArray}
    (h : Wire.encodeMetadata b md = .ok c) :
    md.hash.size = Wire.hashSize ∧ md.schemaId.size = Wire.hashSize ∧ ∃ y1 y2,
      wstr (pushBytes (pushBytes (pushU32 b Wire.version) md.hash) md.schemaId) md.payload =
        .ok y1 ∧
      wu32 y1 md.sections.length = .ok y2 ∧ Wire.sectionsBody y2 md.sections = .ok c := by
  unfold Wire.encodeMetadata at h
  split at h
  · rename_i hs
    obtain ⟨y1, h1, h⟩ := bind_ok h
    unfold Wire.encodeSections at h
    obtain ⟨y2, h2, h⟩ := bind_ok h
    exact ⟨hs.1, hs.2, y1, y2, h1, h2, h⟩
  · cases h

public theorem encodePolicySet_crit {md : Wire.Metadata} {cps : PCompiledPolicySet} {art : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok art) : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical := by
  unfold Wire.encodePolicySet at h
  by_cases hc : md.sections.any (fun s => decide (Wire.sectionCritical ≤ s.1)) = true
  · simp only [hc, ↓reduceIte] at h; cases h
  · intro x hx
    by_contra hlt
    exact hc (List.any_eq_true.2 ⟨x, hx, by simpa using (UInt32.not_lt.1 hlt)⟩)

theorem encodePolicySet_parts {md : Wire.Metadata} {cps : PCompiledPolicySet} {art : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok art) :
    ∃ tl X0 X1 P,
      ((cps.templates = [] ∧ tl = none) ∨
        (cps.templates ≠ [] ∧ ∃ L, tl = some L ∧ Wire.encodeLinks cps = .ok L)) ∧
      Wire.encodeMetadata "CEPA".toUTF8
        { md with sections := md.sections ++ tl.toList.map (Wire.sectionLinks, ·) } = .ok X0 ∧
      encodeHeader X0 cps.policies = .ok X1 ∧
      Wire.encodeProg ByteArray.empty cps.prog = .ok P ∧
      art = pushBytes (pushU8 X1 (Wire.kindCode cps.kind)) P ∧ art.size ≤ policySetMax := by
  rw [encodePolicySet_eq _ _ (encodePolicySet_crit h)] at h
  have tail : ∀ {md' : Wire.Metadata}, (do
      let b ← Wire.encodeMetadata "CEPA".toUTF8 md'
      let b ← encodeHeader b cps.policies
      Wire.encodeProg (pushU8 b (Wire.kindCode cps.kind)) cps.prog >>= Wire.checkPolicySetSize) =
        Except.ok art →
      ∃ X0 X1 P, Wire.encodeMetadata "CEPA".toUTF8 md' = .ok X0 ∧
        encodeHeader X0 cps.policies = .ok X1 ∧
        Wire.encodeProg ByteArray.empty cps.prog = .ok P ∧
        art = pushBytes (pushU8 X1 (Wire.kindCode cps.kind)) P ∧ art.size ≤ policySetMax :=
      fun h => by
    obtain ⟨X0, h0, h⟩ := bind_ok h
    obtain ⟨X1, h1, h⟩ := bind_ok h
    rw [encodeProg_of_empty] at h
    cases hP : Wire.encodeProg ByteArray.empty cps.prog with
    | error e => rw [hP] at h; cases h
    | ok P =>
      rw [hP] at h
      obtain ⟨rfl, hs⟩ := checkPolicySetSize_ok.1 h
      exact ⟨X0, X1, P, h0, h1, rfl, rfl, hs⟩
  by_cases ht : cps.templates.isEmpty = true
  · simp only [ht, ↓reduceIte, ok_bind, pure, Except.pure] at h
    obtain ⟨X0, X1, P, h0, h1, h2, h3⟩ := tail h
    exact ⟨none, X0, X1, P, .inl ⟨by simpa using ht, rfl⟩, by simpa using h0, h1, h2, h3⟩
  · simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
    obtain ⟨L, hL, h⟩ := bind_ok h
    obtain ⟨X0, X1, P, h0, h1, h2, h3⟩ := tail h
    exact ⟨some L, X0, X1, P, .inr ⟨by simpa using ht, L, rfl, hL⟩, by simpa using h0, h1, h2, h3⟩

/-- Every compiled policy set that `Wire.encodePolicySet` returns has at most `policySetMax`
    bytes. -/
public theorem encodePolicySet_size_le {md : Wire.Metadata} {cps : PCompiledPolicySet}
    {art : ByteArray} (h : Wire.encodePolicySet md cps = .ok art) : art.size ≤ policySetMax :=
  (encodePolicySet_parts h).choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2

/-- Every result of `m` satisfies `P`. -/
def Ret {α : Type} (m : R α) (P : α → Prop) : Prop := ∀ p x q, m.run p = .ok (x, q) → P x

theorem ret_bind {α β : Type} {m : R α} {f : α → R β} {P : β → Prop} (h : ∀ a, Ret (f a) P) :
    Ret (m >>= f) P := by
  intro p x q hr
  simp only [StateT.run_bind] at hr
  cases hm : m.run p with
  | error e => rw [hm] at hr; cases hr
  | ok aq => rw [hm] at hr; exact h aq.1 _ _ _ hr

theorem ret_pure {α : Type} {x : α} {P : α → Prop} (h : P x) : Ret (pure x) P := by
  intro p y q hr; cases hr; exact h

theorem ret_throw {α : Type} {e : String} {P : α → Prop} : Ret (throw e : R α) P := by
  intro p y q hr; cases hr

theorem forall₂_getElem?' {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {j : Nat} {x : α}, xs[j]? = some x →
      ∃ y, ys[j]? = some y ∧ R x y
  | [], [], .nil, _, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, j, x, h => by
    cases j with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h ⊢; subst h; exact ⟨b, rfl, hab⟩
    | succ j => simpa using forall₂_getElem?' hr (by simpa using h)

theorem forall₂_mem_left' {α β : Type} {R : α → β → Prop} :
    ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys → ∀ {y : β}, y ∈ ys → ∃ x ∈ xs, R x y
  | [], [], .nil, _, h => by simp at h
  | a :: xs, b :: ys, .cons hab hr, y, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, by simp, hab⟩
    · obtain ⟨x, hx, hxy⟩ := forall₂_mem_left' hr h
      exact ⟨x, List.mem_cons_of_mem _ hx, hxy⟩

theorem raw_effect : ∀ {tps : List PTemplate} {ts : List RawTemplate}, List.Forall₂ RawOf tps ts →
    ∀ i : Nat, (tps[i]?.map PTemplate.effect) = (ts[i]?.map RawTemplate.effect)
  | [], [], .nil, i => by simp
  | t :: tps, r :: ts, .cons h hr, i => by
    cases i with
    | zero => simp [h.2.1]
    | succ i => simpa using raw_effect hr i

theorem run_lift_run' {α : Type} {r : R α} {s p q : Nat} {x : α} (h : r.run s = .ok (x, q)) :
    (StateT.lift (r.run' s) : R α).run p = .ok (x, p) := by
  have h' : r s = .ok (x, q) := h
  simp only [StateT.lift, StateT.run', StateT.run, h']
  rfl

theorem hcepa : "CEPA".toUTF8.size = 4 := by
  rw [String.toUTF8_eq_toByteArray, String.size_toByteArray]; with_unfolding_all rfl

theorem rdSplit_main {md : Wire.Metadata} {cps : PCompiledPolicySet} {art : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok art) :
    ∃ tl, ((cps.templates = [] ∧ tl = none) ∨
        (cps.templates ≠ [] ∧ ∃ L, tl = some L ∧ Wire.encodeLinks cps = .ok L)) ∧
      (∀ sp q, (rdSplit art).run 0 = .ok (sp, q) →
        tl.isSome ∧ Incr 0 (md.sections ++ tl.toList.map (Wire.sectionLinks, ·)) ∧ sp.md = md) ∧
      (∀ ps ts fb P, cps.templates ≠ [] →
        Incr 0 (md.sections ++ tl.toList.map (Wire.sectionLinks, ·)) →
        List.Forall₂ RawOf cps.templates ts → FbOf cps fb →
        Wire.encodeProg ByteArray.empty cps.prog = .ok P →
        (∀ t ∈ cps.templates, testCount t.ptest + testCount t.rtest ≠ 0) →
        (∀ r ∈ cps.links, ∃ t, cps.templates[r.tpl]? = some t ∧
          r.uids.length = testCount t.ptest + testCount t.rtest) →
        cps.policies = ps ++ cps.links.map (fun r =>
          (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)) →
        (rdSplit art).run 0 = .ok (Split.mk md cps.policies cps.kind P
          (RawLinks.mk cps.linksDigest ts cps.links fb), art.size)) := by
  obtain ⟨tl, X0, X1, P0, htl, hX0, hX1, hP0, hart, -⟩ := encodePolicySet_parts h
  have hcrit := encodePolicySet_crit h
  obtain ⟨hh, hs, y1, y2, hy1, hy2, hbody⟩ := encodeMetadata_parts hX0
  dsimp only at hh hs hy1 hy2 hbody
  rw [encodeHeader_eq] at hX1
  simp only [wire_u32] at hX1
  obtain ⟨X0', hX0', hX1⟩ := bind_ok hX1
  rw [foldlM_witems] at hX1
  have hpr : ∀ x ∈ cps.policies, Reads polStep rdPolicy x := fun x _ => policy_reads x
  have eP : Ext (pushU8 X1 (Wire.kindCode cps.kind)) art := by rw [hart]; exact Ext.pushBytes _ _
  have eX1 : Ext X1 art := (Ext.pushU8 _ _).trans eP
  have eX0' : Ext X0' art := (items_ext hpr hX1).trans eX1
  have eX0 : Ext X0 art := (wu32_ext hX0').trans eX0'
  have ey2 : Ext y2 art := (sectionsBody_ext hbody).trans eX0
  have ey1 : Ext y1 art := (wu32_ext hy2).trans ey2
  have ea3 : Ext (pushBytes (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) md.schemaId)
      art := ((str_reads md.payload).ext hy1).trans ey1
  have ea2 : Ext (pushBytes (pushU32 "CEPA".toUTF8 Wire.version) md.hash) art :=
    (Ext.pushBytes _ _).trans ea3
  have ea1 : Ext (pushU32 "CEPA".toUTF8 Wire.version) art := (Ext.pushBytes _ _).trans ea2
  have r1 : (bytes art 4).run 0 = .ok ("CEPA".toUTF8, 4) := by
    have he : pushBytes ByteArray.empty "CEPA".toUTF8 = "CEPA".toUTF8 := by simp [pushBytes]
    have hE : Ext (pushBytes .empty "CEPA".toUTF8) art := by
      rw [he]; exact (Ext.pushU32 _ _).trans ea1
    have := bytes_ext hE
    rw [he, hcepa] at this
    exact this
  have r2 := u32_ext ea1
  rw [hcepa] at r2
  have r3 := bytes_ext ea2
  rw [hh] at r3
  have r4 := bytes_ext ea3
  rw [hs] at r4
  have r5 := (str_reads md.payload).step hy1 ey1
  have r6 := (u32_reads _).step hy2 ey2
  have r7 := sections_iff tl md.sections 0 y2 X0 art hcrit hbody eX0
  have hn : (md.sections ++ tl.toList.map (Wire.sectionLinks, ·)).length =
      md.sections.length + tl.toList.length := by simp
  rw [hn] at r6
  refine ⟨tl, htl, fun sp q hr => ?_, fun ps ts fb P hne hI hts hfb hP hslot hrows hpol => ?_⟩
  · simp only [rdSplit] at hr
    rw [run_bind_ok r1] at hr
    simp only [beq_self_eq_true, ↓reduceIte] at hr
    rw [run_bind_ok r2] at hr
    simp only [beq_self_eq_true, ↓reduceIte] at hr
    rw [run_bind_ok r3, run_bind_ok r4, run_bind_ok r5, run_bind_ok r6, bind_run_iff r7] at hr
    obtain ⟨hI, hr⟩ := hr
    cases tl with
    | none => cases hr
    | some L =>
      refine ⟨rfl, hI, (?_ : Ret _ (fun sp : Split => sp.md = md)) _ _ _ hr⟩
      repeat (first | exact ret_pure rfl | exact ret_throw | refine ret_bind fun _ => ?_ | split)
  · have hPP : P = P0 := by rw [hP0] at hP; cases hP; rfl
    subst hPP
    obtain ⟨L, rfl, hL⟩ : ∃ L, tl = some L ∧ Wire.encodeLinks cps = .ok L := by
      rcases htl with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact absurd h1 hne
      · exact h2
    rw [encodeLinks_eq hts hfb] at hL
    have hts' : ts ≠ [] := by
      have := forall₂_length hts
      intro h'; subst h'
      exact hne (List.eq_nil_of_length_eq_zero (by simpa using this))
    have hslot' : ∀ t ∈ ts, testCount t.ptest + testCount t.rtest ≠ 0 := by
      intro r hr
      obtain ⟨t, ht, ⟨_, _, hp, hr', _⟩⟩ := forall₂_mem_left' hts hr
      rw [hp, hr']; exact hslot t ht
    have hrows' : ∀ r ∈ cps.links, ∃ t, ts[r.tpl]? = some t ∧
        r.uids.length = testCount t.ptest + testCount t.rtest := by
      intro r hr
      obtain ⟨t, ht, hl⟩ := hrows r hr
      obtain ⟨t', ht', _, _, hp, hr', _⟩ := forall₂_getElem?' hts ht
      exact ⟨t', ht', by rw [hp, hr']; exact hl⟩
    have hnp : cps.links.length ≤ cps.policies.length := by rw [hpol]; simp
    have hfb' : cps.kind = .full → fb = ByteArray.empty := by
      intro hk
      rcases hfb with ⟨_, h⟩ | ⟨h, _⟩
      · exact h
      · rw [hk] at h; cases h
    have r12 := rdLinks_read (kind := cps.kind) (np := cps.policies.length) hL hts' hslot'
      hrows' hnp hfb'
    have hdrop : cps.policies.drop (cps.policies.length - cps.links.length) =
        cps.links.map (fun r => (r.id, rowEffect ts r)) := by
      rw [hpol]
      simp only [List.length_append, List.length_map, Nat.add_sub_cancel, List.drop_left]
      apply List.map_congr_left
      intro r _
      simp only [rowEffect, raw_effect hts]
    simp only [rdSplit]
    rw [run_bind_ok r1]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [run_bind_ok r2]
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [run_bind_ok r3, run_bind_ok r4, run_bind_ok r5, run_bind_ok r6,
      run_bind_ok ((r7 _ _).2 ⟨hI, rfl, rfl⟩)]
    simp only
    rw [run_bind_ok ((u32_reads _).step hX0' eX0'), run_bind_ok (items_step hpr hX1 eX1),
      run_bind_ok (kind_read cps.kind eP), run_bind_ok (run_get _)]
    have hsz : art.size - (pushU8 X1 (Wire.kindCode cps.kind)).size = P.size := by
      rw [hart, size_pushBytes]; omega
    have hE : Ext (pushBytes (pushU8 X1 (Wire.kindCode cps.kind)) P) art := by
      rw [← hart]; exact Ext.refl art
    rw [hsz, run_bind_ok (bytes_ext hE), ← hart, run_bind_ok (run_lift_run' r12)]
    simp only [hdrop, beq_self_eq_true, ↓reduceIte]
    rfl

/-! ### The checks and the reassembly -/

public theorem forM_ok_iff {α : Type} (f : α → Except String Unit) :
    ∀ (l : List α), l.forM f = .ok () ↔ ∀ a ∈ l, f a = .ok ()
  | [] => by simp [List.forM_nil]; rfl
  | a :: l => by
    show (f a >>= fun _ => l.forM f) = _ ↔ _
    cases h : f a with
    | error e =>
      constructor
      · intro h'; cases h'
      · intro h'; rw [h' a List.mem_cons_self] at h; cases h
    | ok u =>
      rw [ok_bind, forM_ok_iff f l]
      simp [h]

theorem freshCheck_ok (statics tids kept : List String) : ∀ ids : List String,
    freshCheck statics tids kept ids = .ok () ↔
      ids.Nodup ∧ ∀ a ∈ ids, a ∉ statics ∧ a ∉ tids ∧ a ∉ kept
  | [] => by simp [freshCheck]
  | a :: as => by
    simp only [freshCheck]
    by_cases h1 : as.contains a = true
    · simp only [h1, ↓reduceIte]
      constructor
      · intro h; cases h
      · intro ⟨hn, _⟩; exact absurd (List.contains_iff_mem.1 h1) (List.nodup_cons.1 hn).1
    · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      by_cases h2 : statics.contains a = true
      · simp only [h2, ↓reduceIte]
        constructor
        · intro h; cases h
        · intro ⟨_, h⟩; exact absurd (List.contains_iff_mem.1 h2) (h a List.mem_cons_self).1
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        by_cases h3 : tids.contains a = true
        · simp only [h3, ↓reduceIte]
          constructor
          · intro h; cases h
          · intro ⟨_, h⟩; exact absurd (List.contains_iff_mem.1 h3) (h a List.mem_cons_self).2.1
        · simp only [h3, Bool.false_eq_true, ↓reduceIte]
          by_cases h4 : kept.contains a = true
          · simp only [h4, ↓reduceIte]
            constructor
            · intro h; cases h
            · intro ⟨_, h⟩; exact absurd (List.contains_iff_mem.1 h4) (h a List.mem_cons_self).2.2
          · simp only [h4, Bool.false_eq_true, ↓reduceIte]
            rw [freshCheck_ok statics tids kept as]
            simp only [List.contains_iff_mem] at h1 h2 h3 h4
            simp only [List.nodup_cons, List.mem_cons, forall_eq_or_imp]
            exact ⟨fun ⟨hn, h⟩ => ⟨⟨h1, hn⟩, ⟨h2, h3, h4⟩, h⟩, fun ⟨⟨_, hn⟩, _, h⟩ => ⟨hn, h⟩⟩

theorem take_statics {ps : List (PolicyID × Effect)} {rows : List PLink}
    {f : PLink → PolicyID × Effect} :
    (ps ++ rows.map f).take ((ps ++ rows.map f).length - rows.length) = ps := by
  simp

theorem raw_id : ∀ {tps : List PTemplate} {ts : List RawTemplate}, List.Forall₂ RawOf tps ts →
    ts.map RawTemplate.id = tps.map PTemplate.id
  | [], [], .nil => rfl
  | _ :: _, _ :: _, .cons h hr => by simp [h.1, raw_id hr]

theorem raw_id? : ∀ {tps : List PTemplate} {ts : List RawTemplate}, List.Forall₂ RawOf tps ts →
    ∀ i : Nat, (tps[i]?.map PTemplate.id) = (ts[i]?.map RawTemplate.id)
  | [], [], .nil, i => by simp
  | t :: tps, r :: ts, .cons h hr, i => by
    cases i with
    | zero => simp [h.1]
    | succ i => simpa using raw_id? hr i

theorem relinkCheck_ok {md : Wire.Metadata} {cps : PCompiledPolicySet} {ts : List RawTemplate}
    {fb P : ByteArray} {ps : List (PolicyID × Effect)} (hts : List.Forall₂ RawOf cps.templates ts)
    (hpol : cps.policies = ps ++ cps.links.map (fun r =>
      (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)))
    (A : TemplateLinkedPolicies) (R : List PolicyID) :
    relinkCheck ⟨md, cps.policies, cps.kind, P, ⟨cps.linksDigest, ts, cps.links, fb⟩⟩ A R = .ok () ↔
      (∀ r ∈ R, ∃ row ∈ cps.links, row.id = r) ∧ (A.map (·.id)).Nodup ∧
      ∀ a ∈ A, a.id ∉ ps.map (·.1) ∧ a.id ∉ cps.templates.map (·.id) ∧
        a.id ∉ (cps.links.filter fun r => !R.contains r.id).map (·.id) := by
  unfold relinkCheck
  dsimp only
  cases h : R.forM (fun r => if cps.links.any (·.id == r) then Except.ok ()
      else Except.error s!"link {r} is not in the compiled policy set") with
  | error e =>
    have : ¬ ∀ r ∈ R, ∃ row ∈ cps.links, row.id = r := by
      intro hR
      have hall : ∀ r ∈ R, (if cps.links.any (·.id == r) then (Except.ok () : Except String Unit)
          else Except.error s!"link {r} is not in the compiled policy set") = .ok () := fun r hr => by
        obtain ⟨row, hrow, hid⟩ := hR r hr
        have : cps.links.any (·.id == r) = true := List.any_eq_true.2 ⟨row, hrow, by simp [hid]⟩
        simp only [this, ↓reduceIte]
      have := (forM_ok_iff _ R).2 hall
      rw [h] at this; cases this
    constructor
    · intro h'; cases h'
    · intro ⟨hR, _⟩; exact absurd hR this
  | ok u =>
    have hR : ∀ r ∈ R, ∃ row ∈ cps.links, row.id = r := by
      intro r hr
      have := (forM_ok_iff _ R).1 h r hr
      split at this
      · rename_i ha
        obtain ⟨row, hrow, hid⟩ := List.any_eq_true.1 ha
        exact ⟨row, hrow, by simpa using hid⟩
      · cases this
    rw [ok_bind, hpol, take_statics, freshCheck_ok, raw_id hts]
    simp only [List.mem_map]
    exact ⟨fun ⟨h1, h2⟩ => ⟨hR, h1, fun a ha => h2 a.id ⟨a, ha, rfl⟩⟩,
      fun ⟨_, h1, h2⟩ => ⟨h1, fun x ⟨a, ha, hx⟩ => hx ▸ h2 a ha⟩⟩

theorem tail_eq {md : Wire.Metadata} {cps : PCompiledPolicySet} {ts : List RawTemplate}
    {fb P : ByteArray} {ps : List (PolicyID × Effect)} (hts : List.Forall₂ RawOf cps.templates ts)
    (hfb : FbOf cps fb) (hP : Wire.encodeProg ByteArray.empty cps.prog = .ok P)
    (hcrit : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical) (hne : cps.templates ≠ [])
    (hpol : cps.policies = ps ++ cps.links.map (fun r =>
      (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)))
    (rows : List PLink) (d : ByteArray) :
    (do
      let links ← encodeRawLinks d ts rows fb
      let b ← Wire.encodeMetadata "CEPA".toUTF8
        { hash := md.hash, schemaId := md.schemaId, payload := md.payload,
          sections := md.sections ++ [(Wire.sectionLinks, links)] }
      let b ← encodeHeader b (List.take (cps.policies.length - cps.links.length) cps.policies ++
        List.map (fun r => (r.id, rowEffect ts r)) rows)
      Wire.checkPolicySetSize (pushBytes (pushU8 b (Wire.kindCode cps.kind)) P)) =
    Wire.encodePolicySet md { cps with
      links := rows,
      policies := ps ++ rows.map (fun r => (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)),
      linksDigest := d } := by
  rw [encodePolicySet_eq _ _ hcrit]
  have hne' : cps.templates.isEmpty = false := by simpa using hne
  simp only [hne', Bool.false_eq_true, ↓reduceIte]
  rw [encodeLinks_eq (cps := { cps with
      links := rows,
      policies := ps ++ rows.map (fun r => (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)),
      linksDigest := d }) hts hfb]
  have hhead : List.take (cps.policies.length - cps.links.length) cps.policies ++
      List.map (fun r => (r.id, rowEffect ts r)) rows =
      ps ++ rows.map (fun r => (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)) := by
    rw [hpol, take_statics]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [rowEffect, raw_effect hts]
  rw [hhead]
  dsimp only
  cases encodeRawLinks d ts rows fb with
  | error e => rfl
  | ok L =>
    simp only [ok_bind, pure, Except.pure]
    cases Wire.encodeMetadata "CEPA".toUTF8 _ with
    | error e => rfl
    | ok b =>
      rw [ok_bind, ok_bind]
      cases encodeHeader b _ with
      | error e => rfl
      | ok c =>
        rw [ok_bind, ok_bind, encodeProg_of_empty, hP]
        rfl

theorem mapM_ext {α β : Type} {f g : α → Except String β} (h : ∀ x, f x = g x) (l : List α) :
    l.mapM f = l.mapM g := by
  rw [funext h]

/-- `compileRelink` on a compiled policy set that splits into the parts of a compiled
    set `cps` (`splitPolicySet_encode`): it succeeds iff the link types section,
    the compiled schema, the ids, and the added rows check, and then its output
    is what `Wire.encodePolicySet` writes for `cps` with the new rows, header
    and links digest. -/
public theorem compileRelink_of_split {art : ByteArray} {md : Wire.Metadata}
    {cps : PCompiledPolicySet} {ts : List RawTemplate} {fb P : ByteArray}
    {ps : List (PolicyID × Effect)}
    (hs : splitPolicySet art = .ok ⟨md, cps.policies, cps.kind, P, ⟨cps.linksDigest, ts, cps.links, fb⟩⟩)
    (hts : List.Forall₂ RawOf cps.templates ts) (hfb : FbOf cps fb)
    (hP : Wire.encodeProg ByteArray.empty cps.prog = .ok P)
    (hcrit : ∀ x ∈ md.sections, x.1 < Wire.sectionCritical) (hne : cps.templates ≠ [])
    (hpol : cps.policies = ps ++ cps.links.map (fun r =>
      (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)))
    (H : ByteArray → ByteArray) (cesc : ByteArray) (A : TemplateLinkedPolicies) (R : List PolicyID)
    (out : ByteArray) :
    compileRelink H art cesc A R = .ok out ↔
      ∃ lts lt sid cs added di,
        (md.sections.find? (·.1 == Wire.sectionLinkTypes)).map (·.2) = some lts ∧
        decodeLinkTypes lts ts = .ok lt ∧ Schema.decodeSchema cesc = .ok (sid, cs) ∧
        sid = md.schemaId ∧
        (∀ r ∈ R, ∃ row ∈ cps.links, row.id = r) ∧ (A.map (·.id)).Nodup ∧
        (∀ a ∈ A, a.id ∉ ps.map (·.1) ∧ a.id ∉ cps.templates.map (·.id) ∧
          a.id ∉ (cps.links.filter fun r => !R.contains r.id).map (·.id)) ∧
        A.mapM (addedRow ts lt cs) = .ok added ∧
        Wire.linksDigestInput { cps with links := cps.links.filter (fun r => !R.contains r.id) ++ added } =
          .ok di ∧
        Wire.encodePolicySet md { cps with
          links := cps.links.filter (fun r => !R.contains r.id) ++ added,
          policies := ps ++ (cps.links.filter (fun r => !R.contains r.id) ++ added).map (fun r =>
            (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit)),
          linksDigest := H di } = .ok out := by
  unfold compileRelink
  rw [hs, ok_bind]
  dsimp only
  constructor
  · intro h
    split at h
    · rename_i fst lts hf
      obtain ⟨lt, hlt, h⟩ := bind_ok h
      obtain ⟨⟨sid, cs⟩, hsc, h⟩ := bind_ok h
      dsimp only at h
      split at h
      · rename_i hid
        obtain ⟨u, hck, h⟩ := bind_ok h
        obtain ⟨added, had, h⟩ := bind_ok h
        obtain ⟨x, hx, h⟩ := bind_ok h
        obtain ⟨di, hdi, h⟩ := bind_ok h
        rw [tail_eq hts hfb hP hcrit hne hpol] at h
        obtain ⟨hR, hN, hF⟩ := (relinkCheck_ok hts hpol A R).1 hck
        refine ⟨lts, lt, sid, cs, added, di, by rw [hf]; rfl, hlt, hsc,
          ByteArray.ext (by simpa using hid), hR, hN, hF, had, ?_, h⟩
        unfold Wire.linksDigestInput
        dsimp only
        rw [show List.mapM _ _ = Except.ok x from ?_, ok_bind, hdi]
        rw [← hx]
        apply mapM_ext
        intro r
        have := raw_id? hts r.tpl
        cases h1 : cps.templates[r.tpl]? <;> cases h2 : ts[r.tpl]? <;> simp_all
      · cases h
    · cases h
  · rintro ⟨lts, lt, sid, cs, added, di, hf, hlt, hsc, rfl, hR, hN, hF, had, hdi, h⟩
    obtain ⟨⟨fst, lts'⟩, hf', rfl⟩ := Option.map_eq_some_iff.1 hf
    rw [hf']
    dsimp only
    rw [hlt, ok_bind, hsc, ok_bind]
    dsimp only
    simp only [beq_self_eq_true, ↓reduceIte]
    rw [(relinkCheck_ok hts hpol A R).2 ⟨hR, hN, hF⟩, ok_bind, had, ok_bind]
    unfold Wire.linksDigestInput at hdi
    dsimp only at hdi
    obtain ⟨x, hx, hdi⟩ := bind_ok hdi
    rw [show List.mapM _ _ = Except.ok x from ?_, ok_bind, hdi, ok_bind,
      tail_eq hts hfb hP hcrit hne hpol]
    · exact h
    · rw [← hx]
      apply mapM_ext
      intro r
      have := raw_id? hts r.tpl
      cases h1 : cps.templates[r.tpl]? <;> cases h2 : ts[r.tpl]? <;> simp_all

/-! ### The split of an encoded set -/

theorem split_ok_iff {b : ByteArray} {sp : Split} :
    splitPolicySet b = .ok sp ↔ ∃ q, (rdSplit b).run 0 = .ok (sp, q) := by
  unfold splitPolicySet
  show (Prod.fst <$> (rdSplit b).run 0) = _ ↔ _
  cases h : (rdSplit b).run 0 with
  | error e => simp [Functor.map, Except.map]
  | ok x =>
    obtain ⟨y, q⟩ := x
    simp only [Functor.map, Except.map, Except.ok.injEq, Prod.mk.injEq]
    exact ⟨fun h => ⟨q, h, rfl⟩, fun ⟨_, h, _⟩ => h⟩

theorem testCount_eq (t : SlotTest) : testCount t = if t = .none then 0 else 1 := by
  cases t <;> rfl

/-- A compiled policy set that `Wire.encodePolicySet` writes for a set with templates
    splits into its parts: the metadata, the policy table, the kind, the main
    program's bytes, and the links section with the templates' blocks and the
    forbids program as bytes, if `splitPolicySet` succeeds. It succeeds when the
    only section of the metadata is the link types section. -/
public theorem splitPolicySet_encode {md : Wire.Metadata} {cps : PCompiledPolicySet}
    {art : ByteArray} {ps : List (PolicyID × Effect)}
    (h : Wire.encodePolicySet md cps = .ok art) (hne : cps.templates ≠ [])
    (hslot : ∀ t ∈ cps.templates, t.ptest ≠ .none ∨ t.rtest ≠ .none)
    (hrows : ∀ r ∈ cps.links, ∃ t, cps.templates[r.tpl]? = some t ∧
      r.uids.length = (if t.ptest = .none then 0 else 1) + (if t.rtest = .none then 0 else 1))
    (hpol : cps.policies = ps ++ cps.links.map (fun r =>
      (r.id, (cps.templates[r.tpl]?.map (·.effect)).getD .permit))) :
    ∃ ts fb P, List.Forall₂ RawOf cps.templates ts ∧ FbOf cps fb ∧
      Wire.encodeProg ByteArray.empty cps.prog = .ok P ∧
      (∀ sp, splitPolicySet art = .ok sp →
        sp = ⟨md, cps.policies, cps.kind, P, ⟨cps.linksDigest, ts, cps.links, fb⟩⟩) ∧
      (∀ ltb, md.sections = [(Wire.sectionLinkTypes, ltb)] →
        splitPolicySet art = .ok ⟨md, cps.policies, cps.kind, P, ⟨cps.linksDigest, ts, cps.links, fb⟩⟩) := by
  obtain ⟨tl, htl, hN, hR⟩ := rdSplit_main h
  obtain ⟨-, -, -, P, -, -, -, hP, -, -⟩ := encodePolicySet_parts h
  obtain ⟨L, rfl, hL⟩ : ∃ L, tl = some L ∧ Wire.encodeLinks cps = .ok L := by
    rcases htl with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact absurd h1 hne
    · exact h2
  rw [encodeLinks_fold] at hL
  split at hL
  · cases hL
  obtain ⟨b1, -, hL⟩ := bind_ok hL
  obtain ⟨b2, h2, hL⟩ := bind_ok hL
  obtain ⟨b3, -, hL⟩ := bind_ok hL
  obtain ⟨b4, -, hL⟩ := bind_ok hL
  obtain ⟨ts, hts⟩ := tplStep_ex _ _ _ h2
  obtain ⟨fb, hfb, -⟩ := forbStep_ex hL
  have hslot' : ∀ t ∈ cps.templates, testCount t.ptest + testCount t.rtest ≠ 0 := by
    intro t ht
    rw [testCount_eq, testCount_eq]
    rcases hslot t ht with h | h <;> simp [h]
  have hrows' : ∀ r ∈ cps.links, ∃ t, cps.templates[r.tpl]? = some t ∧
      r.uids.length = testCount t.ptest + testCount t.rtest := by
    intro r hr
    obtain ⟨t, ht, hl⟩ := hrows r hr
    exact ⟨t, ht, by rw [testCount_eq, testCount_eq]; exact hl⟩
  have full := fun hI => hR ps ts fb P hne hI hts hfb hP hslot' hrows' hpol
  refine ⟨ts, fb, P, hts, hfb, hP, fun sp hs => ?_, fun ltb hsec => ?_⟩
  · obtain ⟨q, hq⟩ := split_ok_iff.1 hs
    obtain ⟨-, hI, -⟩ := hN sp q hq
    rw [full hI] at hq
    cases hq
    rfl
  · have hI : Incr 0 (md.sections ++ (some L).toList.map (Wire.sectionLinks, ·)) := by
      rw [hsec]
      simp only [Option.toList_some, List.map_cons, List.map_nil, List.cons_append,
        List.nil_append, Incr, and_true]
      exact ⟨by decide, by decide⟩
    exact split_ok_iff.2 ⟨_, full hI⟩

/-- A compiled policy set that `Wire.encodePolicySet` writes splits only if the set has
    templates, and then the metadata of the split is that of the encoder,
    without the links section. -/
public theorem splitPolicySet_md {md : Wire.Metadata} {cps : PCompiledPolicySet} {art : ByteArray}
    (h : Wire.encodePolicySet md cps = .ok art) {sp : Split} (hs : splitPolicySet art = .ok sp) :
    cps.templates ≠ [] ∧ sp.md = md := by
  obtain ⟨tl, htl, hN, -⟩ := rdSplit_main h
  obtain ⟨q, hq⟩ := split_ok_iff.1 hs
  obtain ⟨hsome, -, hmd⟩ := hN sp q hq
  refine ⟨fun ht => ?_, hmd⟩
  rcases htl with ⟨_, rfl⟩ | ⟨hne, _⟩
  · cases hsome
  · exact hne ht

end Cedarc.Proof
