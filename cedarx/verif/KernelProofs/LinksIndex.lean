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

import KernelProofs.Readers
import KernelProofs.Authz
import KernelProofs.Pack

/-!
# The index of the links

`links::link_index` groups the links of a set by the hash (`uid_hash`) of the UIDs of their `==`
slot tests (`KLinkIndex`), so that `authz::any_link_sat` and, with an index that has buckets,
`links::link_statuses` (`LinksRun.mark_index_spec`) read only the links that can hold on a
request. What the search relies on is in two parts:

* `uid_eq_hash`, `test_holds_hash`, `link_holds_at_hash`: a `==` slot test that holds compares
  the request variable's UID with the slot's by `uid_eq`, and two UIDs that `uid_eq` finds equal
  have the same `uid_hash`. So the `var_hash` of the request variable is the hash of the slot's
  UID.
* `link_index_spec`: every link is in the bucket of the hashes of its `==` slot UIDs, in the
  table of its template's tests, or in `rest` (`IndexOK`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel

namespace KernelProofs.LinksIndex

open KernelProofs KernelProofs.Pack

/-! ### The hash -/

/-- The modulus of the hash, `links::HASH_MOD`. -/
abbrev M : Nat := 4294967291

theorem hash_mod_val : links.HASH_MOD.val = M := by simp [links.HASH_MOD]

/-- The `u64` that `mem::rd_u64` reads at `p`, as a number. -/
def w (s : alloc.vec.Vec Std.U8) (p : Nat) : Nat := (Cedarx.Packed.readU64 (toBytes s) p).toNat

/-- The hash `uid_hash` computes from the key `(p, n)` that `uid_key` returns, in range. -/
def keyHash (s : alloc.vec.Vec Std.U8) (p n : Nat) : Nat :=
  if n < 8 then n else ((w s p % M) * 2654435761 + w s (p + n - 8) % M) % M

/-- The tail of `uid_hash` once the key `(p, n)` is in range. -/
theorem uid_hash_tail (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (p n : Std.Usize)
    (hpn : p.val + n.val ≤ s.val.length) :
    (if n < 8#usize then ok (UScalar.cast UScalarTy.U64 n) else do
      let i4 ← mem.rd_u64 s p
      let a ← i4 % links.HASH_MOD
      let i5 ← p + n
      let i6 ← i5 - 8#usize
      let i7 ← mem.rd_u64 s i6
      let b ← i7 % links.HASH_MOD
      let i8 ← a * 2654435761#u64
      let i9 ← i8 + b
      i9 % links.HASH_MOD) ⦃ r => r.val < M ∧ r.val = keyHash s p.val n.val ⦄ := by
  have hm := usize_max_of hplat
  have hl : s.length = s.val.length := rfl
  split
  · rename_i h8
    rw [WP.spec_ok]
    have h8' : n.val < 8 := by scalar_tac
    have hc : (UScalar.cast UScalarTy.U64 n).val = n.val := by
      rw [UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp only [UScalarTy.numBits]; omega)
    rw [hc]
    refine ⟨by simp only [M]; omega, ?_⟩
    simp [keyHash, h8']
  · rename_i h8
    have h8' : ¬ n.val < 8 := by scalar_tac
    step with rd_u64_spec s p as ⟨i4, h4, h4'⟩
    step with U64.rem_spec i4 (y := links.HASH_MOD) (by rw [hash_mod_val]; norm_num) as ⟨a, ha⟩
    have ha' : a.val < M := by rw [ha, hash_mod_val]; exact Nat.mod_lt _ (by norm_num)
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    step with rd_u64_spec s i6 as ⟨i7, h7, h7'⟩
    step with U64.rem_spec i7 (y := links.HASH_MOD) (by rw [hash_mod_val]; norm_num) as ⟨b, hb⟩
    have hb' : b.val < M := by rw [hb, hash_mod_val]; exact Nat.mod_lt _ (by norm_num)
    step as ⟨i8, hi8⟩
    step as ⟨i9, hi9⟩
    step with U64.rem_spec i9 (y := links.HASH_MOD) (by rw [hash_mod_val]; norm_num) as ⟨r, hr⟩
    refine ⟨by rw [hr, hash_mod_val]; exact Nat.mod_lt _ (by norm_num), ?_⟩
    have e4 : i4.val = w s p.val := by
      rw [w, ← h4 (by omega), toU64_toNat]
    have e7 : i7.val = w s (p.val + n.val - 8) := by
      have : i6.val = p.val + n.val - 8 := by omega
      rw [w, ← this, ← h7 (by omega), toU64_toNat]
    rw [hr, hash_mod_val, hi9, hi8, ha, hb, hash_mod_val, e4, e7]
    simp [keyHash, h8']

/-- **`uid_hash`** returns a hash below `M`. -/
theorem uid_hash_lt (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) : links.uid_hash s o ⦃ r => r.val < M ⦄ := by
  unfold links.uid_hash
  rw [seg_max_eq, Std.bind_ok]
  by_cases ho : o ≥ 1073741824#usize
  · simp only [ho, ↓reduceIte, WP.spec_ok]; norm_num
  simp only [ho, ↓reduceIte]
  step with uid_key_spec hplat s o (by scalar_tac) as ⟨p, n, _hk⟩
  split
  · simp only [WP.spec_ok]; norm_num
  step as ⟨i3, hi3⟩
  split
  · simp only [WP.spec_ok]; norm_num
  have : (alloc.vec.Vec.len s).val = s.val.length := by simp
  exact WP.spec_mono (uid_hash_tail hplat s p n (by scalar_tac)) (fun r h => h.1)

/-- **`uid_hash` of a key in range** is `keyHash` of it. -/
theorem uid_hash_key (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (ho : o.val < 2^30)
    (p n : Std.Usize) (hk : mem.uid_key s o = ok (p, n)) (hpn : p.val + n.val ≤ s.val.length) :
    links.uid_hash s o ⦃ r => r.val = keyHash s p.val n.val ⦄ := by
  unfold links.uid_hash
  rw [seg_max_eq, Std.bind_ok]
  have ho' : ¬ (o ≥ 1073741824#usize) := by scalar_tac
  simp only [ho', ↓reduceIte, hk, Std.bind_ok, uncurry_apply_pair]
  have : (alloc.vec.Vec.len s).val = s.val.length := by simp
  have h1 : ¬ (n > alloc.vec.Vec.len s) := by scalar_tac
  simp only [h1, ↓reduceIte]
  step as ⟨i3, hi3⟩
  have h2 : ¬ (p > i3) := by scalar_tac
  simp only [h2, ↓reduceIte]
  exact WP.spec_mono (uid_hash_tail hplat s p n hpn) (fun r h => h.2)

/-- Two keys with the same bytes have the same words inside them. -/
theorem w_eq_of_take (sa sb : alloc.vec.Vec Std.U8) (pa pb n q : Nat) (hq : q + 8 ≤ n)
    (h1 : pa + n ≤ sa.length) (h2 : pb + n ≤ sb.length)
    (heq : (sa.val.drop pa).take n = (sb.val.drop pb).take n) :
    w sa (pa + q) = w sb (pb + q) := by
  unfold w
  congr 1
  rw [readU64_eq_iff sa sb (pa + q) (pb + q) (by omega) (by omega)]
  intro k hk
  have hla : sa.length = sa.val.length := rfl
  have hlb : sb.length = sb.val.length := rfl
  have e := congrArg (fun l => l[q + k]?) heq
  rw [List.getElem?_eq_getElem (by simp; omega), List.getElem?_eq_getElem (by simp; omega)] at e
  simp only [Option.some.injEq, List.getElem_take, List.getElem_drop] at e
  rw [getElem!_pos sa.val _ (by omega), getElem!_pos sb.val _ (by omega)]
  simpa [Nat.add_assoc] using e

/-- **Two UIDs that `uid_eq` finds equal have the same `uid_hash`.** -/
theorem uid_eq_hash (hplat : System.Platform.numBits = 64) (sa : alloc.vec.Vec Std.U8)
    (oa : Std.Usize) (sb : alloc.vec.Vec Std.U8) (ob : Std.Usize)
    (hoa : oa.val < 2^30) (hob : ob.val < 2^30) (h : mem.uid_eq sa oa sb ob = ok true) :
    links.uid_hash sa oa = links.uid_hash sb ob := by
  obtain ⟨⟨pa, na⟩, hka, -⟩ := of_spec (uid_key_spec hplat sa oa hoa)
  obtain ⟨⟨pb, nb⟩, hkb, -⟩ := of_spec (uid_key_spec hplat sb ob hob)
  unfold mem.uid_eq at h
  simp only [hka, hkb, Std.bind_ok, uncurry_apply_pair] at h
  split at h
  swap
  · simp at h
  rename_i hn
  subst hn
  obtain ⟨b, hb, hbiff⟩ := of_spec (bytes_eq_spec sa pa sb pb na)
  rw [hb] at h
  simp only [ok.injEq] at h
  subst h
  obtain ⟨h1, h2, heq⟩ := hbiff.1 rfl
  obtain ⟨ra, hra, hra2⟩ := of_spec (uid_hash_key hplat sa oa hoa pa na hka h1)
  obtain ⟨rb, hrb, hrb2⟩ := of_spec (uid_hash_key hplat sb ob hob pb na hkb h2)
  rw [hra, hrb]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hra2, hrb2]
  unfold keyHash
  split
  · rfl
  rename_i h8
  have e1 := w_eq_of_take sa sb pa.val pb.val na.val 0 (by omega) h1 h2 heq
  have e2 := w_eq_of_take sa sb pa.val pb.val na.val (na.val - 8) (by omega) h1 h2 heq
  simp only [Nat.add_zero] at e1
  rw [show pa.val + na.val - 8 = pa.val + (na.val - 8) by omega,
    show pb.val + na.val - 8 = pb.val + (na.val - 8) by omega, e1, e2]

theorem vindex_eq {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  obtain ⟨x, hx, hxv⟩ := of_spec (alloc.vec.Vec.index_usize_spec v i h)
  rw [alloc.vec.Vec.index_slice_index, hx, hxv]

/-- `tl` and `el` are the lengths that `uid_lens` (the two reads of `uid_key`) gives for the
    request variable at `a` (in a memory with empty literal and work segments), as
    `links::var_keys` computes them. -/
def VarKeyAt (st rq : alloc.vec.Vec Std.U8) (a : Std.U32) (tl el : Std.U32) : Prop :=
  ∃ oa : Std.Usize, oa.val = a.val % 2^30 ∧
    links.uid_lens (segOf st rq (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) a) oa =
      ok (tl, el)

/-- `vk` holds the lengths of the request's principal and resource. -/
def VarKeysR (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (vk : links.VarKeys) : Prop :=
  VarKeyAt st rq vars.principal vk.ptl vk.pel ∧ VarKeyAt st rq vars.resource vk.rtl vk.rel

theorem uid_lens_ok (hplat : System.Platform.numBits = 64) (s : alloc.vec.Vec Std.U8)
    (o : Std.Usize) (ho : o.val < 2^30) : ∃ tl el, links.uid_lens s o = ok (tl, el) := by
  have hm := usize_max_of hplat
  have h : links.uid_lens s o ⦃ _ => True ⦄ := by
    unfold links.uid_lens
    step*
  obtain ⟨⟨tl, el⟩, h, -⟩ := of_spec h
  exact ⟨tl, el, h⟩

/-- **`var_keys`** gives the lengths of the request's principal and resource. -/
theorem var_keys_spec (hplat : System.Platform.numBits = 64) (st rq : alloc.vec.Vec Std.U8)
    (vars : exec.Vars) : links.var_keys st rq vars ⦃ vk => VarKeysR st rq vars vk ⦄ := by
  unfold links.var_keys
  step with seg_spec as ⟨s1, hs1⟩
  step with off_spec as ⟨o1, ho1⟩
  obtain ⟨tl1, el1, h1⟩ := uid_lens_ok hplat s1 o1 (by rw [ho1]; omega)
  rw [h1, Std.bind_ok]
  simp only [uncurry_apply_pair]
  step with seg_spec as ⟨s2, hs2⟩
  step with off_spec as ⟨o2, ho2⟩
  obtain ⟨tl2, el2, h2⟩ := uid_lens_ok hplat s2 o2 (by rw [ho2]; omega)
  rw [h2, Std.bind_ok]
  simp only [uncurry_apply_pair]
  rw [WP.spec_ok]
  subst hs1 hs2
  exact ⟨⟨o1, ho1, h1⟩, ⟨o2, ho2, h2⟩⟩

/-- **The key of a request variable from its lengths.** What `test_holds` computes from `tl`
    and `el` is the key span that `uid_key` gives for the variable at `a`. -/
theorem lens_key (hplat : System.Platform.numBits = 64) {st rq : alloc.vec.Vec Std.U8}
    {a tl el : Std.U32} (hk : VarKeyAt st rq a tl el) :
    ∃ oa k1 i3 n1 : Std.Usize, mem.off a = ok oa ∧ oa.val = a.val % 2^30 ∧
      oa + 1#usize = ok k1 ∧ 8#usize + UScalar.cast .Usize tl = ok i3 ∧
      i3 + UScalar.cast .Usize el = ok n1 ∧
      mem.uid_key (segOf st rq (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) a) oa =
        ok (k1, n1) := by
  have hm := usize_max_of hplat
  obtain ⟨oa, hoav, h⟩ := hk
  obtain ⟨oa', hoa', hoav'⟩ := of_spec (off_spec a)
  have : oa' = oa := UScalar.eq_of_val_eq (by rw [hoav, hoav'])
  subst this
  unfold links.uid_lens at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
  obtain ⟨t, ht, h⟩ := bind_eq_ok.mp h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
  obtain ⟨i3', hi3', h⟩ := bind_eq_ok.mp h
  obtain ⟨e, he, h⟩ := bind_eq_ok.mp h
  simp only [ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  simp only [lift, ok.injEq] at hi2
  subst hi2
  have htv : (UScalar.cast UScalarTy.Usize t).val = t.val := U32.cast_Usize_val_eq t
  have hev : (UScalar.cast UScalarTy.Usize e).val = e.val := U32.cast_Usize_val_eq e
  have ht32 := t.hBounds
  have he32 := e.hBounds
  obtain ⟨i3, hi3, hi3v⟩ := of_spec (Usize.add_spec (x := 8#usize)
    (y := UScalar.cast UScalarTy.Usize t) (by scalar_tac))
  obtain ⟨n1, hn1, -⟩ := of_spec (Usize.add_spec (x := i3)
    (y := UScalar.cast UScalarTy.Usize e) (by scalar_tac))
  refine ⟨oa', i, i3, n1, hoa', hoav', hi, hi3, hn1, ?_⟩
  unfold mem.uid_key
  rw [hi, Std.bind_ok, ht, Std.bind_ok]
  simp only [lift, Std.bind_ok]
  rw [hi1, Std.bind_ok, hi3', Std.bind_ok, he, Std.bind_ok, hi3, Std.bind_ok, hn1, Std.bind_ok]

/-- `key_eq` on the key spans of two UIDs is `uid_eq` on the UIDs. -/
theorem key_eq_uid_eq {sa sb : alloc.vec.Vec Std.U8} {oa ob k1 n1 k2 n2 : Std.Usize}
    (h1 : mem.uid_key sa oa = ok (k1, n1)) (h2 : mem.uid_key sb ob = ok (k2, n2)) :
    links.key_eq sa k1 n1 sb k2 n2 = mem.uid_eq sa oa sb ob := by
  unfold mem.uid_eq links.key_eq
  simp only [h1, h2, Std.bind_ok, uncurry_apply_pair]

/-- **A `==` slot test that holds** compares the UID of the request variable at `a` with the
    slot's UID by `uid_eq`, so the `var_hash` of the variable is the `uid_hash` of the slot's
    UID. -/
theorem test_holds_hash (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    (st rq : alloc.vec.Vec Std.U8) (ents : E) (a : Std.U32) (tl el : Std.U32)
    (hk : VarKeyAt st rq a tl el) (test : Std.U8)
    (uids : alloc.vec.Vec Std.U8) (o : Std.Usize) (htest : test = links.TEST_EQ)
    (h : links.test_holds EI st rq ents a tl el test uids o = ok true) :
    links.var_hash st rq a = links.uid_hash uids o := by
  unfold links.test_holds at h
  have hn : ¬ (test = links.TEST_NONE) := by
    rw [htest]; simp [links.TEST_EQ, links.TEST_NONE]
  simp only [hn, ↓reduceIte, seg_max_eq, Std.bind_ok] at h
  by_cases ho : o ≥ 1073741824#usize
  · simp [ho] at h
  simp only [ho, ↓reduceIte] at h
  obtain ⟨sv, hs, rfl⟩ := of_spec (seg_spec st rq (alloc.vec.Vec.new Std.U8)
    (alloc.vec.Vec.new Std.U8) a)
  obtain ⟨oa', k1, i3, n1, hoa', hoav', hk1', hi3, hn1, hk1⟩ := lens_key hplat hk
  obtain ⟨⟨k2, n2⟩, hk2, -⟩ := of_spec (uid_key_spec hplat uids o (by scalar_tac))
  rw [hs, Std.bind_ok, hoa', Std.bind_ok, hk1', Std.bind_ok] at h
  simp only [lift, Std.bind_ok] at h
  rw [hi3, Std.bind_ok, hn1, Std.bind_ok, hk2, Std.bind_ok] at h
  simp only [uncurry_apply_pair] at h
  rw [key_eq_uid_eq hk1 hk2] at h
  unfold links.var_hash
  rw [hs, Std.bind_ok, hoa', Std.bind_ok]
  obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
  cases b
  · simp [htest] at h
  · exact uid_eq_hash hplat _ oa' uids o (by rw [hoav']; omega) (by scalar_tac) hb

/-- **A link that holds** is in the bucket of the request: for each `==` slot test of its
    template, the `var_hash` of the request variable is the `uid_hash` of the slot's UID. -/
theorem link_holds_at_hash (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E)
    (vk : links.VarKeys) (hvk : VarKeysR st rq vars vk)
    (lk : links.KLinks) (k : Std.Usize) (hk : k.val < lk.links.val.length)
    (ht : (lk.links.val[k.val]).tpl.val < lk.templates.val.length)
    (h : links.link_holds_at EI st rq vars ents vk lk k = ok true) :
    ((lk.templates.val[(lk.links.val[k.val]).tpl.val]).ptest = links.TEST_EQ →
      links.var_hash st rq vars.principal =
        links.uid_hash (lk.links.val[k.val]).uids (lk.links.val[k.val]).principal) ∧
    ((lk.templates.val[(lk.links.val[k.val]).tpl.val]).rtest = links.TEST_EQ →
      links.var_hash st rq vars.resource =
        links.uid_hash (lk.links.val[k.val]).uids (lk.links.val[k.val]).resource) := by
  unfold links.link_holds_at at h
  rw [vindex_eq lk.links k hk, Std.bind_ok] at h
  obtain ⟨ti, hti, h⟩ := bind_eq_ok.mp h
  have htiv : ti.val = (lk.links.val[k.val]).tpl.val := by
    simp only [lift, ok.injEq] at hti; rw [← hti, U32.cast_Usize_val_eq]
  rw [vindex_eq lk.templates ti (by rw [htiv]; exact ht), Std.bind_ok] at h
  have htt : lk.templates.val[ti.val] = lk.templates.val[(lk.links.val[k.val]).tpl.val] := by
    simp only [htiv]
  rw [htt] at h
  unfold links.link_holds_key at h
  obtain ⟨b1, h1, h⟩ := bind_eq_ok.mp h
  cases b1
  · simp at h
  · simp only [↓reduceIte] at h
    exact ⟨fun he => test_holds_hash hplat EI st rq ents _ _ _ hvk.1 _ _ _ he h1,
      fun he => test_holds_hash hplat EI st rq ents _ _ _ hvk.2 _ _ _ he h⟩

/-! ### The index -/

/-- `k` is in the bucket of the hash `h` of the table `tbl` (bucket `h % tbl.length`). -/
def InBucket (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (h k : Nat) : Prop :=
  ∃ v, tbl.val[h % tbl.val.length]? = some v ∧ ∃ x ∈ v.val, x.val = k

/-- `k` is in the list `rest`. -/
def InList (rest : alloc.vec.Vec Std.Usize) (k : Nat) : Prop := ∃ x ∈ rest.val, x.val = k

/-- The link `l` at position `k`, of the template `t`, is where `link_index` puts it in the tables
    `bb`, `pb`, `rb` and the list `rest`: by the hashes of its `==` slot UIDs. -/
def Placed (bb pb rb : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Std.Usize)
    (t : links.KTemplate) (l : links.KLink) (k : Nat) : Prop :=
  if t.ptest = links.TEST_EQ ∧ t.rtest = links.TEST_EQ then
    ∃ hp hr h, links.uid_hash l.uids l.principal = ok hp ∧
      links.uid_hash l.uids l.resource = ok hr ∧ links.pair_hash hp hr = ok h ∧ InBucket bb h.val k
  else if t.ptest = links.TEST_EQ then
    ∃ hp, links.uid_hash l.uids l.principal = ok hp ∧ InBucket pb hp.val k
  else if t.rtest = links.TEST_EQ then
    ∃ hr, links.uid_hash l.uids l.resource = ok hr ∧ InBucket rb hr.val k
  else InList rest k

/-- **The index of the links `lk`**: the three tables have buckets, and every link is placed. -/
def IndexOK (lk : links.KLinks) (ix : links.KLinkIndex) : Prop :=
  ix.bb.val ≠ [] ∧ ix.pb.val ≠ [] ∧ ix.rb.val ≠ [] ∧
  ∀ k (hk : k < lk.links.val.length) (ht : (lk.links.val[k]).tpl.val < lk.templates.val.length),
    Placed ix.bb ix.pb ix.rb ix.rest (lk.templates.val[(lk.links.val[k]).tpl.val]) (lk.links.val[k]) k

/-- The tables `T'` hold what the tables `T` hold. -/
def Sub (T T' : alloc.vec.Vec (alloc.vec.Vec Std.Usize) × alloc.vec.Vec (alloc.vec.Vec Std.Usize) ×
    alloc.vec.Vec (alloc.vec.Vec Std.Usize) × alloc.vec.Vec Std.Usize) : Prop :=
  (∀ h j, InBucket T.1 h j → InBucket T'.1 h j) ∧ (∀ h j, InBucket T.2.1 h j → InBucket T'.2.1 h j) ∧
  (∀ h j, InBucket T.2.2.1 h j → InBucket T'.2.2.1 h j) ∧ (∀ j, InList T.2.2.2 j → InList T'.2.2.2 j)

theorem placed_mono {T T' : alloc.vec.Vec (alloc.vec.Vec Std.Usize) ×
    alloc.vec.Vec (alloc.vec.Vec Std.Usize) × alloc.vec.Vec (alloc.vec.Vec Std.Usize) ×
    alloc.vec.Vec Std.Usize} (hs : Sub T T') {t : links.KTemplate} {l : links.KLink} {k : Nat}
    (h : Placed T.1 T.2.1 T.2.2.1 T.2.2.2 t l k) : Placed T'.1 T'.2.1 T'.2.2.1 T'.2.2.2 t l k := by
  unfold Placed at h ⊢
  split_ifs at h ⊢
  · obtain ⟨hp, hr, x, h1, h2, h3, h4⟩ := h; exact ⟨hp, hr, x, h1, h2, h3, hs.1 _ _ h4⟩
  · obtain ⟨hp, h1, h4⟩ := h; exact ⟨hp, h1, hs.2.1 _ _ h4⟩
  · obtain ⟨hr, h1, h4⟩ := h; exact ⟨hr, h1, hs.2.2.1 _ _ h4⟩
  · exact hs.2.2.2 _ h

/-- Every bucket of `tbl` has at most `n` entries. -/
def SizeLe (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (n : Nat) : Prop :=
  ∀ v ∈ tbl.val, v.val.length ≤ n

theorem inBucket_set (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (b : Std.Usize)
    (hb : b.val < tbl.val.length) (v : alloc.vec.Vec Std.Usize) (hv : tbl.val[b.val] = v)
    (v1 : alloc.vec.Vec Std.Usize) (hv1 : ∀ x ∈ v.val, x ∈ v1.val) :
    ∀ h j, InBucket tbl h j → InBucket (tbl.set b v1) h j := by
  intro h j ⟨w, hw, x, hx, hxj⟩
  simp only [InBucket, alloc.vec.Vec.set_val_eq, List.length_set]
  by_cases he : h % tbl.val.length = b.val
  · refine ⟨v1, by rw [he, List.getElem?_set_self hb], x, ?_, hxj⟩
    rw [he, List.getElem?_eq_getElem hb, hv] at hw
    cases hw; exact hv1 x hx
  · refine ⟨w, by rw [List.getElem?_set_ne (Ne.symm he)]; exact hw, x, hx, hxj⟩

/-- Pushing `k` into the bucket of the hash `h` of the table `tbl`, then `f` of the new table. -/
theorem push_bucket_spec {X : Type} (hplat : System.Platform.numBits = 64)
    (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (h : Std.U64) (k : Std.Usize) (n : Nat)
    (hne : 0 < tbl.val.length) (hsz : SizeLe tbl n) (hn : n < Usize.max)
    (f : alloc.vec.Vec (alloc.vec.Vec Std.Usize) → Result X) (P : X → Prop)
    (hf : ∀ tbl', tbl'.val.length = tbl.val.length → (∀ h j, InBucket tbl h j → InBucket tbl' h j) →
      InBucket tbl' h.val k.val → SizeLe tbl' (n + 1) → f tbl' ⦃ P ⦄) :
    (do
      let i3 ← lift (UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len tbl))
      let i4 ← h % i3
      let b ← lift (UScalar.cast UScalarTy.Usize i4)
      let (v, index_mut_back) ← tbl.index_mut_usize b
      let v1 ← alloc.vec.Vec.push v k
      f (index_mut_back v1)) ⦃ P ⦄ := by
  have hm := usize_max_of hplat
  have hlen : (alloc.vec.Vec.len tbl).val = tbl.val.length := by simp
  step as ⟨i3, hi3⟩
  have hi3' : i3.val = tbl.val.length := by
    rw [hi3, UScalar.cast_val_eq, hlen]
    exact Nat.mod_eq_of_lt (by have := tbl.property; simp only [UScalarTy.numBits]; omega)
  step with U64.rem_spec h (y := i3) (by rw [hi3']; omega) as ⟨i4, hi4⟩
  have hi4l : i4.val < tbl.val.length := by rw [hi4, hi3']; exact Nat.mod_lt _ hne
  step as ⟨b, hb⟩
  have hb' : b.val = h.val % tbl.val.length := by
    rw [hb, UScalar.cast_val_eq, hi4, hi3']
    have e : (2:Nat)^UScalarTy.Usize.numBits = 2^64 := by simp [UScalarTy.numBits, hplat]
    rw [e]
    have := Nat.mod_lt h.val hne
    have := tbl.property
    exact Nat.mod_eq_of_lt (by omega)
  have hbl : b.val < tbl.val.length := by rw [hb']; exact Nat.mod_lt _ hne
  step with alloc.vec.Vec.index_mut_usize_spec tbl b hbl as ⟨v, back, hv, hback⟩
  subst hback
  have hvl : v.val.length ≤ n := hsz v (by rw [hv]; exact List.getElem_mem hbl)
  step with alloc.vec.Vec.push_spec v k (by omega) as ⟨v1, hv1⟩
  apply hf
  · simp
  · exact inBucket_set tbl b hbl v hv.symm v1 (fun x hx => by rw [hv1]; simp [hx])
  · refine ⟨v1, ?_, k, by rw [hv1]; simp, rfl⟩
    simp only [alloc.vec.Vec.set_val_eq, List.length_set]
    rw [← hb', List.getElem?_set_self hbl]
  · intro w hw
    simp only [alloc.vec.Vec.set_val_eq] at hw
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact Nat.le_succ_of_le (hsz w hw)
    · rw [hv1]; simp; omega

theorem pair_hash_ok (hp hr : Std.U64) : links.pair_hash hp hr ⦃ _ => True ⦄ := by
  unfold links.pair_hash
  have hM : links.HASH_MOD.val ≠ 0 := by rw [hash_mod_val]; norm_num
  step with U64.rem_spec hp (y := links.HASH_MOD) hM as ⟨i, hi⟩
  have hi' : i.val < M := by rw [hi, hash_mod_val]; exact Nat.mod_lt _ (by norm_num)
  step as ⟨i1, hi1⟩
  step with U64.rem_spec hr (y := links.HASH_MOD) hM as ⟨i2, hi2⟩
  have hi2' : i2.val < M := by rw [hi2, hash_mod_val]; exact Nat.mod_lt _ (by norm_num)
  step as ⟨i3, hi3⟩
  step with U64.rem_spec i3 (y := links.HASH_MOD) hM as ⟨i4, hi4⟩

/-- What `index_link` leaves: the same numbers of buckets, what was there, the link `k` placed,
    and at most `n + 1` entries per bucket and in `rest`. -/
def LinkPost (bb pb rb : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Std.Usize)
    (t : links.KTemplate) (l : links.KLink) (k n : Nat)
    (T' : alloc.vec.Vec (alloc.vec.Vec Std.Usize) × alloc.vec.Vec (alloc.vec.Vec Std.Usize) ×
      alloc.vec.Vec (alloc.vec.Vec Std.Usize) × alloc.vec.Vec Std.Usize) : Prop :=
  T'.1.val.length = bb.val.length ∧ T'.2.1.val.length = pb.val.length ∧
  T'.2.2.1.val.length = rb.val.length ∧ Sub (bb, pb, rb, rest) T' ∧
  Placed T'.1 T'.2.1 T'.2.2.1 T'.2.2.2 t l k ∧
  SizeLe T'.1 (n + 1) ∧ SizeLe T'.2.1 (n + 1) ∧ SizeLe T'.2.2.1 (n + 1) ∧
  T'.2.2.2.val.length ≤ n + 1

theorem sizeLe_succ {tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)} {n : Nat} (h : SizeLe tbl n) :
    SizeLe tbl (n + 1) := fun v hv => Nat.le_succ_of_le (h v hv)

theorem index_link_spec (hplat : System.Platform.numBits = 64) (lk : links.KLinks) (k : Std.Usize)
    (hk : k.val < lk.links.val.length)
    (ht : (lk.links.val[k.val]).tpl.val < lk.templates.val.length)
    (bb pb rb : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (rest : alloc.vec.Vec Std.Usize) (n : Nat)
    (hn : n < Usize.max) (hbb : 0 < bb.val.length) (hpb : 0 < pb.val.length)
    (hrb : 0 < rb.val.length) (hsb : SizeLe bb n) (hsp : SizeLe pb n) (hsr : SizeLe rb n)
    (hrest : rest.val.length ≤ n) :
    links.index_link lk k bb pb rb rest ⦃ T' =>
      LinkPost bb pb rb rest (lk.templates.val[(lk.links.val[k.val]).tpl.val]) (lk.links.val[k.val])
        k.val n T' ⦄ := by
  have hm := usize_max_of hplat
  unfold links.index_link
  rw [vindex_eq lk.links k hk, Std.bind_ok]
  step as ⟨i, hi⟩
  have hiv : i.val = (lk.links.val[k.val]).tpl.val := by rw [hi, U32.cast_Usize_val_eq]
  step with alloc.vec.Vec.index_usize_spec lk.templates i (by rw [hiv]; exact ht) as ⟨t0, ht0⟩
  subst ht0
  have htt : lk.templates.val[i.val] = lk.templates.val[(lk.links.val[k.val]).tpl.val] := by
    simp only [hiv]
  rw [htt]
  generalize lk.templates.val[(lk.links.val[k.val]).tpl.val] = t
  generalize lk.links.val[k.val] = l
  have subid : Sub (bb, pb, rb, rest) (bb, pb, rb, rest) :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ h => h⟩
  by_cases hpe : t.ptest = links.TEST_EQ <;> by_cases hre : t.rtest = links.TEST_EQ <;>
    simp only [hpe, hre, ↓reduceIte]
  · -- both slots are `==`
    obtain ⟨hp, hhp, -⟩ := of_spec (uid_hash_lt hplat l.uids l.principal)
    obtain ⟨hr, hhr, -⟩ := of_spec (uid_hash_lt hplat l.uids l.resource)
    obtain ⟨h, hh, -⟩ := of_spec (pair_hash_ok hp hr)
    rw [hhp, Std.bind_ok, hhr, Std.bind_ok, hh, Std.bind_ok]
    apply push_bucket_spec hplat bb h k n hbb hsb (by omega) (fun bb1 => ok (bb1, pb, rb, rest))
    intro bb1 hl hsub hin hsz
    rw [WP.spec_ok]
    refine ⟨hl, rfl, rfl, ⟨hsub, subid.2.1, subid.2.2.1, subid.2.2.2⟩, ?_, hsz, sizeLe_succ hsp,
      sizeLe_succ hsr, Nat.le_succ_of_le hrest⟩
    simp only [Placed, hpe, hre, and_self, ↓reduceIte]
    exact ⟨hp, hr, h, hhp, hhr, hh, hin⟩
  · -- `principal == ?slot` only
    obtain ⟨hp, hhp, -⟩ := of_spec (uid_hash_lt hplat l.uids l.principal)
    rw [hhp, Std.bind_ok]
    apply push_bucket_spec hplat pb hp k n hpb hsp (by omega) (fun pb1 => ok (bb, pb1, rb, rest))
    intro pb1 hl hsub hin hsz
    rw [WP.spec_ok]
    refine ⟨rfl, hl, rfl, ⟨subid.1, hsub, subid.2.2.1, subid.2.2.2⟩, ?_, sizeLe_succ hsb, hsz,
      sizeLe_succ hsr, Nat.le_succ_of_le hrest⟩
    simp only [Placed, hpe, hre, and_false, ↓reduceIte]
    exact ⟨hp, hhp, hin⟩
  · -- `resource == ?slot` only
    obtain ⟨hr, hhr, -⟩ := of_spec (uid_hash_lt hplat l.uids l.resource)
    rw [hhr, Std.bind_ok]
    apply push_bucket_spec hplat rb hr k n hrb hsr (by omega) (fun rb1 => ok (bb, pb, rb1, rest))
    intro rb1 hl hsub hin hsz
    rw [WP.spec_ok]
    refine ⟨rfl, rfl, hl, ⟨subid.1, subid.2.1, hsub, subid.2.2.2⟩, ?_, sizeLe_succ hsb,
      sizeLe_succ hsp, hsz, Nat.le_succ_of_le hrest⟩
    simp only [Placed, hpe, hre, and_true, ↓reduceIte]
    exact ⟨hr, hhr, hin⟩
  · -- no `==` slot
    step with alloc.vec.Vec.push_spec rest k (by omega) as ⟨rest1, hrest1⟩
    refine ⟨rfl, rfl, rfl, ⟨subid.1, subid.2.1, subid.2.2.1, fun j ⟨x, hx, hxj⟩ =>
      ⟨x, by rw [hrest1]; simp [hx], hxj⟩⟩, ?_, sizeLe_succ hsb, sizeLe_succ hsp,
      sizeLe_succ hsr, by rw [hrest1]; simp; omega⟩
    simp only [Placed, hpe, hre, and_false, ↓reduceIte]
    exact ⟨k, by rw [hrest1]; simp, rfl⟩

theorem sizeLe_nil (n : Nat) : SizeLe (alloc.vec.Vec.new (alloc.vec.Vec Std.Usize)) n := by
  intro v hv; simp [alloc.vec.Vec.new] at hv

/-- The loop of `buckets`: `n` empty buckets. -/
theorem buckets_loop_spec (n : Std.Usize) :
    ∀ (m : Nat) (b : Std.Usize) (v : alloc.vec.Vec (alloc.vec.Vec Std.Usize)),
      n.val - b.val ≤ m → b.val ≤ n.val → v.val.length = b.val → SizeLe v 0 →
      links.buckets_loop n v b ⦃ r => r.val.length = n.val ∧ SizeLe r 0 ⦄ := by
  intro m
  induction m with
  | zero =>
    intro b v hm hb h1 s1
    rw [links.buckets_loop]
    have : ¬ (b < n) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨by omega, s1⟩
  | succ m ih =>
    intro b v hm hb h1 s1
    rw [links.buckets_loop]
    by_cases hlt : b < n
    swap
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      have : b.val = n.val := by scalar_tac
      exact ⟨by omega, s1⟩
    simp only [hlt, ↓reduceIte]
    have hbm : b.val < Usize.max := by have := n.hmax; scalar_tac
    step with alloc.vec.Vec.push_spec v _ (by omega) as ⟨v1, hv1⟩
    step as ⟨b1, hb1⟩
    refine ih b1 v1 (by scalar_tac) (by scalar_tac) (by rw [hv1]; simp; omega) ?_
    intro w hw
    rw [hv1] at hw
    rcases List.mem_append.1 hw with hw | hw
    · exact s1 w hw
    · simp at hw; subst hw; simp [alloc.vec.Vec.new]

/-- **`buckets`**: `n` empty buckets. -/
theorem buckets_spec (n : Std.Usize) :
    links.buckets n ⦃ r => r.val.length = n.val ∧ SizeLe r 0 ⦄ := by
  unfold links.buckets
  simp only [with_capacity_eq_new]
  exact buckets_loop_spec n _ 0#usize _ (Nat.le_refl _) (by simp) (by simp [alloc.vec.Vec.new])
    (sizeLe_nil 0)

/-- The first loop of `link_index`, which counts the links of each table: it returns. -/
theorem link_index_loop0_spec (dg : alloc.vec.Vec Std.U8)
    (ts : alloc.vec.Vec links.KTemplate) (ls : alloc.vec.Vec links.KLink)
    (fo : Option prog.Program) (nl : Std.Usize) (hnl : nl.val = ls.val.length)
    (htp : ∀ k (hk : k < ls.val.length), (ls.val[k]).tpl.val < ts.val.length) :
    ∀ (m : Nat) (k n2 np nr : Std.Usize), nl.val - k.val ≤ m → k.val ≤ nl.val →
      n2.val ≤ k.val → np.val ≤ k.val → nr.val ≤ k.val →
      links.link_index_loop0 dg ts ls fo nl n2 np nr k ⦃ _ => True ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k n2 np nr hm hk h2 hp hr
    rw [links.link_index_loop0]
    have : ¬ (k < nl) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ m ih =>
    intro k n2 np nr hm hk h2 hp hr
    rw [links.link_index_loop0]
    by_cases hlt : k < nl
    swap
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
    simp only [hlt, ↓reduceIte]
    have hkl : k.val < ls.val.length := by scalar_tac
    have hkm : k.val < Usize.max := by have := nl.hmax; scalar_tac
    have ht := htp k.val hkl
    have hlt' : links.link_table ⟨dg, ts, ls, fo⟩ k ⦃ _ => True ⦄ := by
      unfold links.link_table
      step with alloc.vec.Vec.index_usize_spec ls k hkl as ⟨l, hl⟩
      step as ⟨i, hi⟩
      have hi' : i.val < ts.val.length := by rw [hi, U32.cast_Usize_val_eq, hl]; exact ht
      step with alloc.vec.Vec.index_usize_spec ts i hi' as ⟨t, ht'⟩
      split_ifs <;> simp
    obtain ⟨c, hc, -⟩ := of_spec hlt'
    rw [hc, Std.bind_ok]
    split
    · step as ⟨n22, h22⟩
      try simp only [Std.bind_ok, uncurry_apply_pair]
      step as ⟨k1, hk1⟩
      exact ih _ _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
        (by scalar_tac)
    · split
      · step as ⟨np2, h22⟩
        try simp only [Std.bind_ok, uncurry_apply_pair]
        step as ⟨k1, hk1⟩
        exact ih _ _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
          (by scalar_tac)
      · split
        · step as ⟨nr2, h22⟩
          try simp only [Std.bind_ok, uncurry_apply_pair]
          step as ⟨k1, hk1⟩
          exact ih _ _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
            (by scalar_tac)
        · try simp only [Std.bind_ok, uncurry_apply_pair]
          step as ⟨k1, hk1⟩
          exact ih _ _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac) (by scalar_tac)
            (by scalar_tac)

/-- The second loop of `link_index`: each link from `k` placed by `index_link`. -/
theorem link_index_loop1_spec (hplat : System.Platform.numBits = 64) (dg : alloc.vec.Vec Std.U8)
    (ts : alloc.vec.Vec links.KTemplate) (ls : alloc.vec.Vec links.KLink)
    (fo : Option prog.Program) (nl : Std.Usize) (hnl : nl.val = ls.val.length)
    (htp : ∀ k (hk : k < ls.val.length), (ls.val[k]).tpl.val < ts.val.length) :
    ∀ (m : Nat) (k : Std.Usize) (bb pb rb : alloc.vec.Vec (alloc.vec.Vec Std.Usize))
      (rest : alloc.vec.Vec Std.Usize), nl.val - k.val ≤ m → k.val ≤ nl.val →
      0 < bb.val.length → 0 < pb.val.length → 0 < rb.val.length →
      SizeLe bb k.val → SizeLe pb k.val → SizeLe rb k.val → rest.val.length ≤ k.val →
      (∀ j (_ : j < k.val) (hjl : j < ls.val.length),
        Placed bb pb rb rest (ts.val[(ls.val[j]).tpl.val]'(htp j hjl)) (ls.val[j]) j) →
      links.link_index_loop1 dg ts ls fo nl bb pb rb rest k ⦃ T =>
        0 < T.1.val.length ∧ 0 < T.2.1.val.length ∧ 0 < T.2.2.1.val.length ∧
        ∀ j (hj : j < ls.val.length), Placed T.1 T.2.1 T.2.2.1 T.2.2.2
          (ts.val[(ls.val[j]).tpl.val]'(htp j hj)) (ls.val[j]) j ⦄ := by
  have hm := usize_max_of hplat
  intro m
  induction m with
  | zero =>
    intro k bb pb rb rest hm' hk h1 h2 h3 s1 s2 s3 s4 hpl
    rw [links.link_index_loop1]
    have : ¬ (k < nl) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact ⟨h1, h2, h3, fun j hj => hpl j (by omega) hj⟩
  | succ m ih =>
    intro k bb pb rb rest hm' hk h1 h2 h3 s1 s2 s3 s4 hpl
    rw [links.link_index_loop1]
    by_cases hlt : k < nl
    swap
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      exact ⟨h1, h2, h3, fun j hj => hpl j (by scalar_tac) hj⟩
    simp only [hlt, ↓reduceIte]
    have hkl : k.val < ls.val.length := by scalar_tac
    apply WP.spec_bind (index_link_spec hplat ⟨dg, ts, ls, fo⟩ k hkl (htp k.val hkl) bb pb rb rest
      k.val (by scalar_tac) h1 h2 h3 s1 s2 s3 s4)
    rintro ⟨bb1, pb1, rb1, rest1⟩ ⟨l1, l2, l3, hsub, hpk, z1, z2, z3, z4⟩
    simp only at l1 l2 l3 hsub hpk z1 z2 z3 z4
    simp only [uncurry_apply_pair]
    step as ⟨k1, hk1⟩
    apply ih k1 bb1 pb1 rb1 rest1 (by scalar_tac) (by scalar_tac) (by omega) (by omega) (by omega)
      (by rw [hk1]; exact z1) (by rw [hk1]; exact z2) (by rw [hk1]; exact z3) (by rw [hk1]; exact z4)
    intro j hj hjl
    by_cases hjk : j = k.val
    · subst hjk; exact hpk
    · exact placed_mono hsub (hpl j (by scalar_tac) hjl)

/-- **`link_index`** places every link of `lk` (`IndexOK`). -/
theorem link_index_spec (hplat : System.Platform.numBits = 64) (lk : links.KLinks)
    (htp : ∀ k (hk : k < lk.links.val.length), (lk.links.val[k]).tpl.val < lk.templates.val.length) :
    links.link_index lk ⦃ ix => IndexOK lk ix ⦄ := by
  obtain ⟨dg, ts, ls, fo⟩ := lk
  simp only at htp ⊢
  unfold links.link_index
  simp only
  have hnl : (alloc.vec.Vec.len ls).val = ls.val.length := by simp
  apply WP.spec_bind (link_index_loop0_spec dg ts ls fo (alloc.vec.Vec.len ls) hnl htp _ 0#usize
    0#usize 0#usize 0#usize (Nat.le_refl _) (by simp) (by simp) (by simp) (by simp))
  rintro ⟨n2, np, nr⟩ -
  simp only [uncurry_apply_pair]
  have hpos : ∀ x : Std.Usize, ∀ y : Std.Usize,
      (if x = 0#usize then ok 1#usize else ok x) = ok y → 0 < y.val := by
    intro x y h
    split at h
    · rw [← ok_inj h]; simp
    · rename_i h0; rw [← ok_inj h]
      have : x.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by rw [e]; rfl))
      omega
  have hite : ∀ x : Std.Usize, ∃ y, (if x = 0#usize then ok 1#usize else ok x) = ok y := by
    intro x; split <;> exact ⟨_, rfl⟩
  obtain ⟨y1, hy1⟩ := hite n2
  obtain ⟨y2, hy2⟩ := hite np
  obtain ⟨y3, hy3⟩ := hite nr
  rw [hy1, Std.bind_ok]
  apply WP.spec_bind (buckets_spec y1)
  rintro bb ⟨l1, s1⟩
  rw [hy2, Std.bind_ok]
  apply WP.spec_bind (buckets_spec y2)
  rintro pb ⟨l2, s2⟩
  rw [hy3, Std.bind_ok]
  apply WP.spec_bind (buckets_spec y3)
  rintro rb ⟨l3, s3⟩
  apply WP.spec_bind (link_index_loop1_spec hplat dg ts ls fo (alloc.vec.Vec.len ls) hnl htp _
    0#usize bb pb rb (alloc.vec.Vec.new Std.Usize) (Nat.le_refl _) (by simp)
    (by rw [l1]; exact hpos _ _ hy1) (by rw [l2]; exact hpos _ _ hy2) (by rw [l3]; exact hpos _ _ hy3)
    s1 s2 s3 (by simp [alloc.vec.Vec.new]) (fun j hj _ => absurd hj (by simp)))
  rintro ⟨bb1, pb1, rb1, rest⟩ ⟨p1, p2, p3, hpl⟩
  simp only [uncurry_apply_pair, WP.spec_ok]
  exact ⟨List.ne_nil_of_length_pos p1, List.ne_nil_of_length_pos p2,
    List.ne_nil_of_length_pos p3, fun k hk ht => hpl k hk⟩

/-- **`var_hash`** returns a hash below `M`. -/
theorem var_hash_lt (hplat : System.Platform.numBits = 64) (st rq : alloc.vec.Vec Std.U8)
    (a : Std.U32) : links.var_hash st rq a ⦃ r => r.val < M ⦄ := by
  unfold links.var_hash
  step with seg_spec as ⟨s, hs⟩
  step with off_spec as ⟨o, ho⟩
  exact uid_hash_lt hplat s o

/-- **Every link that holds is in a list the search reads.** With `hp` and `hr` the `var_hash`
    of the request's principal and resource and `h2` their `pair_hash`, a link of `lk` that holds
    is in the bucket of `h2` in `ix.bb`, of `hp` in `ix.pb`, of `hr` in `ix.rb`, or in
    `ix.rest`. -/
theorem holds_in_index (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (ents : E) (vk : links.VarKeys)
    (hvk : VarKeysR st rq vars vk) (lk : links.KLinks)
    (ix : links.KLinkIndex) (hix : IndexOK lk ix) (hp hr h2 : Std.U64)
    (hhp : links.var_hash st rq vars.principal = ok hp)
    (hhr : links.var_hash st rq vars.resource = ok hr) (hph : links.pair_hash hp hr = ok h2)
    (k : Std.Usize) (hk : k.val < lk.links.val.length)
    (ht : (lk.links.val[k.val]).tpl.val < lk.templates.val.length)
    (h : links.link_holds_at EI st rq vars ents vk lk k = ok true) :
    InBucket ix.bb h2.val k.val ∨ InBucket ix.pb hp.val k.val ∨ InBucket ix.rb hr.val k.val ∨
      InList ix.rest k.val := by
  obtain ⟨hpe, hre⟩ := link_holds_at_hash hplat EI st rq vars ents vk hvk lk k hk ht h
  have hpl := hix.2.2.2 k.val hk ht
  unfold Placed at hpl
  split_ifs at hpl with h1 h2' h3
  · obtain ⟨hp', hr', x, e1, e2, e3, hin⟩ := hpl
    have : hp' = hp := by
      have := (hpe h1.1).trans e1; rw [hhp] at this; exact (ok_inj this).symm
    subst this
    have : hr' = hr := by
      have := (hre h1.2).trans e2; rw [hhr] at this; exact (ok_inj this).symm
    subst this
    have : x = h2 := by rw [hph] at e3; exact (ok_inj e3).symm
    subst this
    exact .inl hin
  · obtain ⟨hp', e1, hin⟩ := hpl
    have : hp' = hp := by
      have := (hpe h2').trans e1; rw [hhp] at this; exact (ok_inj this).symm
    subst this
    exact .inr (.inl hin)
  · obtain ⟨hr', e2, hin⟩ := hpl
    have : hr' = hr := by
      have := (hre h3).trans e2; rw [hhr] at this; exact (ok_inj this).symm
    subst this
    exact .inr (.inr (.inl hin))
  · exact .inr (.inr (.inr hpl))

end KernelProofs.LinksIndex
