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

import KernelProofs.SchemaCheck

/-!
# The kernel's input checks are complete

`SchemaCheck.lean` proves `schema.check_request` and `schema.check_entities` sound: when they
return `true`, the Lean checker (`checkRequest`, `checkEntities` of
`CedarxSpec/Exec/SchemaTables.lean`) accepts the inputs. This file proves the converses, from
the decoded tables (`KSR ks cs`) and under the hypotheses of the soundness theorems:

* `check_value_complete`: if `v` is held at an address and is an instance of the type a node
  denotes, `check_value` returns `true`. Every call of the translation returns, so the
  statements are of `⦃ r => r = true ⦄`: no function fails or diverges on the way.
* `check_request_complete`: `checkRequest cs req = true` gives `check_request ... = ok true`. The
  kernel finds the action of the request by bisection over `ks.order`, which `KSR` does not
  relate to `cs`: the proof takes `OrderR ks cs`, that `ks.order` is `actionOrder cs.acts`. It
  finds the action it looks for only if the keys of `cs.acts` are distinct, which holds when a
  request is accepted (`acts_distinct`: some environment exists, in which `validateWellFormed`
  holds).
* `check_entities_complete`: `checkEntities cs es = true` gives `check_entities ... = ok true`.
  The kernel checks every entry of the index with data, and the Lean checker the entities of
  `es`. `IndexSem` does not say that the keys of such an entry, and of the entries of its
  ancestor run, are keys of UIDs; the proof takes that as `KeysUid ix`
  (`build_index_keys`: `build_index` returns such an index).
* `check_request_iff`, `check_entities_iff`: the two directions together.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarx.Packed
open Cedar.Spec Cedar.Validation Cedar.Data
open Cedarc.Schema Cedarc.Schema.Thm

namespace KernelProofs.SchemaComplete

open KernelProofs
open KernelProofs.SchemaCheck
open KernelProofs.Index (ukb kb N st klen ast anc hasData IxOK IndexSem)

/-- The span `k` of `bf` is the range `s[ko..ko+kl]`. -/
def KeyIsN (s : alloc.vec.Vec Std.U8) (ko kl : Nat) (bf : alloc.vec.Vec Std.U8)
    (k : schema.Span) : Prop :=
  kl = k.n.val ∧ ko + kl ≤ s.length ∧ k.o.val + k.n.val ≤ bf.length ∧
    vbytes s ko kl = sb bf k

abbrev KeyIs (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (k : schema.Span) : Prop := KeyIsN s ko.val kl.val bf k

theorem key_is_spec' (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (k : schema.Span) :
    schema.key_is s ko kl bf k ⦃ b => (b = true ↔ KeyIs s ko kl bf k) ⦄ := by
  obtain ⟨b, hb, hP⟩ := key_is_eq s ko kl bf k
  rw [hb]; simp only [WP.spec_ok]; exact hP

theorem key_in_loop_true {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {ks : alloc.vec.Vec schema.Span} (i : Std.Usize) (j : Nat) (hij : i.val ≤ j)
    (hj : j < ks.length) (hk : KeyIs s ko kl bf (ks.val[j]'(by scalar_tac))) :
    schema.key_in_loop s ko kl bf ks i ⦃ r => r = true ⦄ := by
  unfold schema.key_in_loop
  step*
  step with key_is_spec' as ⟨b, hb⟩
  split
  · simp
  · rename_i hbf
    step as ⟨i2, hi2⟩
    rcases Nat.eq_or_lt_of_le hij with e | e
    · subst e
      exfalso; apply hbf
      have := hb.mpr (by simpa [s1_post] using hk)
      exact this
    · exact key_in_loop_true i2 j (by scalar_tac) hj hk
termination_by ks.length - i.val
decreasing_by scalar_tac


theorem key_starts_spec' (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (p : schema.Span) :
    schema.key_starts s ko kl bf p ⦃ b => (b = true → p.n.val ≤ kl.val) ⦄ := by
  obtain ⟨b, hb, hP⟩ := key_starts_eq s ko kl bf p
  rw [hb]; simp only [WP.spec_ok]
  intro h; exact (hP.mp h).1

theorem key_in_loop_total {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span} (i : Std.Usize) :
    schema.key_in_loop s ko kl bf ks i ⦃ _ => True ⦄ := by
  unfold schema.key_in_loop
  have hfl := ks.property
  step*
  step with key_is_spec' as ⟨b, hb⟩
  split
  · simp
  · step as ⟨i2, hi2⟩
    exact key_in_loop_total i2
termination_by ks.length - i.val
decreasing_by scalar_tac

theorem key_ok_total (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (tyk : schema.Span) (ke : schema.SEids) :
    schema.key_ok s ko kl bf tyk ke ⦃ _ => True ⦄ := by
  unfold schema.key_ok
  step with key_starts_spec' as ⟨b, hb⟩
  split
  · rename_i hbt
    cases ke with
    | Any => simp
    | OneOf ks =>
      have hle := hb hbt
      step as ⟨i, hi⟩
      split
      · step as ⟨i1, hi1⟩
        step as ⟨i2, hi2⟩
        exact key_in_loop_total 0#usize
      · simp
  · simp

/-- The distance from `x` to `y` going up, wrapping at `len`. -/
def dist (len x y : Nat) : Nat := if x ≤ y then y - x else y + len - x

theorem find_field_loop_some {fs : alloc.vec.Vec schema.SField} {bf s : alloc.vec.Vec Std.U8}
    {p n : Std.Usize} (len : Std.Usize) (hlen : len.val = fs.length) (x k : Std.Usize)
    (hx : x.val < len.val) (y : Nat) (f : schema.SField) (hf : fs.val[y]? = some f)
    (hKy : KeyIs s p n bf f.key) (hd : dist len.val x.val y < len.val - k.val) :
    schema.find_field_loop fs bf s p n len x k ⦃ r =>
      ∃ y', r = some y' ∧ ∃ f', fs.val[y'.val]? = some f' ∧ KeyIs s p n bf f'.key ⦄ := by
  have hy : y < fs.length := (List.getElem?_eq_some_iff.mp hf).1
  have hfy : fs.val[y] = f := (List.getElem?_eq_some_iff.mp hf).2
  unfold schema.find_field_loop
  split
  swap
  · exfalso; unfold dist at hd; split_ifs at hd <;> scalar_tac
  · step as ⟨s1, hs1⟩
    have hs1' : fs.val[x.val]? = some s1 := by
      rw [hs1]; exact List.getElem?_eq_getElem (by scalar_tac)
    step with key_is_spec' as ⟨b, hb⟩
    split
    · rename_i hbt
      simp only [WP.spec_ok]
      exact ⟨x, rfl, s1, hs1', hb.mp hbt⟩
    · rename_i hbf
      have hne : y ≠ x.val := by
        intro e
        apply hbf; apply hb.mpr
        rw [e] at hf
        rw [hs1'] at hf
        cases hf
        exact hKy
      step as ⟨i, hi⟩
      have hx1 : ∃ x1 : Std.Usize, (if i < len then Result.ok i else Result.ok 0#usize) =
          Result.ok x1 ∧ x1.val = if x.val + 1 < len.val then x.val + 1 else 0 := by
        by_cases hlt : i < len
        · exact ⟨i, by simp only [hlt, ↓reduceIte],
            by rw [ite_eq_left (by scalar_tac)]; exact hi⟩
        · exact ⟨0#usize, by simp only [hlt, ↓reduceIte],
            by rw [ite_eq_right (by scalar_tac)]; rfl⟩
      obtain ⟨x1, hx1e, hx1v⟩ := hx1
      rw [hx1e]
      simp only [Std.bind_ok]
      step as ⟨k1, hk1⟩
      refine find_field_loop_some len hlen x1 k1 ?_ y f hf hKy ?_
      · rw [hx1v]; split_ifs <;> omega
      · rw [hx1v]; unfold dist at hd ⊢
        split_ifs at hd ⊢ <;> omega
termination_by len.val - k.val
decreasing_by scalar_tac

theorem find_field_some {fs : alloc.vec.Vec schema.SField} {bf s : alloc.vec.Vec Std.U8}
    {p n : Std.Usize} (h : Std.Usize) {y : Nat} {f : schema.SField} (hf : fs.val[y]? = some f)
    (hKy : KeyIs s p n bf f.key) :
    schema.find_field fs bf s p n h ⦃ r =>
      ∃ y', r = some y' ∧ ∃ f', fs.val[y'.val]? = some f' ∧ KeyIs s p n bf f'.key ⦄ := by
  have hy : y < fs.length := (List.getElem?_eq_some_iff.mp hf).1
  unfold schema.find_field
  have hx : ∃ x : Std.Usize, (if h < alloc.vec.Vec.len fs then Result.ok h else Result.ok 0#usize) =
      Result.ok x ∧ x.val < fs.length := by
    by_cases hlt : h < alloc.vec.Vec.len fs
    · exact ⟨h, by simp only [hlt, ↓reduceIte], by scalar_tac⟩
    · exact ⟨0#usize, by simp only [hlt, ↓reduceIte], by scalar_tac⟩
  obtain ⟨x, hxe, hxl⟩ := hx
  dsimp only
  rw [hxe]
  simp only [Std.bind_ok]
  refine find_field_loop_some _ rfl x 0#usize (by simp [alloc.vec.Vec.len]; scalar_tac) y f hf hKy ?_
  simp only [alloc.vec.Vec.len]
  unfold dist; split_ifs <;> scalar_tac

/-- `key_ok` accepts the key of a UID of the type of the node whose eid is valid. -/
theorem key_ok_true {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {bf : alloc.vec.Vec Std.U8}
    {tyk : schema.Span} {ke : schema.SEids} {ety : EntityType} {eids : Eids} {u : EntityUID}
    (hty : (utf8 (encName ety)).length < 2^32) (htyk : SpR bf tyk (tyKey ety))
    (hE : EidsR bf ety ke eids) (hK : KeyAt s ko kl u) (hu : u.ty = ety)
    (hok : eidOk eids u.eid = true) :
    schema.key_ok s ko kl bf tyk ke ⦃ r => r = true ⦄ := by
  subst hu
  have hkb : vbytes s ko.val kl.val = ukb u := hK.2
  obtain ⟨b, hb, -⟩ := key_starts_eq s ko kl bf tyk
  have hbt : b = true := (key_starts_uid hty htyk hty hK.1 hkb hb).mpr rfl
  have hlen : tyk.n.val = (tyKey u.ty).length := htyk.len
  have hkl : kl.val = (ukb u).length := by rw [← hkb, vbytes_len hK.1]
  have hukb : ukb u = tyKey u.ty ++ eidKey u.eid := uidKeyBytes_eq u.ty u.eid
  have hkl' : kl.val = (tyKey u.ty).length + (eidKey u.eid).length := by
    rw [hkl, hukb, List.length_append]
  unfold schema.key_ok
  rw [hb]
  simp only [Std.bind_ok, hbt, ↓reduceIte]
  cases ke with
  | Any => simp
  | OneOf ks =>
    cases eids with
    | any => exact hE.elim
    | oneOf es =>
      simp only [eidOk, List.contains_iff_mem] at hok
      obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hok
      have hl := hE.length_eq
      have hfj := (List.forall₂_iff_get.mp hE).2 j (by scalar_tac) hj
      simp only [List.get_eq_getElem] at hfj
      rw [hje] at hfj
      have hle : tyk.n.val ≤ kl.val := by omega
      step as ⟨i, hi⟩
      split
      swap
      · exfalso; have := hK.1; scalar_tac
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      have hsp := vbytes_split s ko.val tyk.n.val (kl.val - tyk.n.val)
      rw [Nat.add_sub_cancel' hle, hkb, hukb] at hsp
      have h1 : (vbytes s ko.val tyk.n.val).length = (tyKey u.ty).length := by
        rw [vbytes_len (by have := hK.1; omega), hlen]
      have h2 := (List.append_inj hsp h1.symm).2
      have hjk : j < ks.val.length := by omega
      have hKI : KeyIs s i1 i2 bf (ks.val[j]'hjk) := by
        refine ⟨?_, ?_, hfj.1, ?_⟩
        · rw [hi2, hfj.len]; omega
        · rw [hi1, hi2]; have := hK.1; omega
        · rw [hi1, hi2]; rw [hfj.2]; exact h2.symm
      exact key_in_loop_true (ks := ks) 0#usize j (by simp) hjk hKI

theorem NodesR.get' {bf : alloc.vec.Vec Std.U8} {ns : alloc.vec.Vec schema.SNode} {ns' : Array Node}
    (h : NodesR bf ns ns') {i : Nat} {y : Node} (hy : ns'[i]? = some y) :
    ∃ x, ns.val[i]? = some x ∧ NodeR bf x y := by
  have hl := h.length_eq
  have hy2 : ns'.toList[i]? = some y := by rw [Array.getElem?_toList]; exact hy
  obtain ⟨y', hy', hr⟩ := forall₂_get h.flip hy2
  exact ⟨y', hy', hr⟩

section Value
variable (st rq li wk bf : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec schema.SNode)

theorem check_set_loop_true (hplat : System.Platform.numBits = 64) {j n : Std.U32}
    {s : alloc.vec.Vec Std.U8} {o : Std.Usize} (ho : o.val < 2^30)
    (hb : o.val + 5 + 4 * n.val ≤ s.length) (k : Std.U32)
    (hE : ∀ (k' : Nat) (e : Std.U32), k.val ≤ k' → k' < n.val →
      toU32 e = readU32 (toBytes s) (o.val + 5 + k' * 4) →
      schema.check_value st rq li wk bf nodes e j ⦃ r => r = true ⦄) :
    schema.check_set_loop st rq li wk bf nodes j n s o k ⦃ r => r = true ⦄ := by
  unfold schema.check_set_loop
  split
  · rename_i hk
    step with set_elem_spec hplat s o k ho as ⟨e, he⟩
    have hk' : k.val < n.val := by scalar_tac
    step with hE k.val e (le_refl _) hk' (he (by omega)) as ⟨b, hb'⟩
    split
    · step as ⟨k1, hk1⟩
      exact check_set_loop_true hplat ho hb k1 (fun k' e' h1 h2 h3 => hE k' e' (by scalar_tac) h2 h3)
    · rename_i hbf; exact absurd hb' hbf
  · simp
termination_by n.val - k.val
decreasing_by scalar_tac

theorem check_fields_loop_true (hplat : System.Platform.numBits = 64) {i n : Std.U32}
    {fs : alloc.vec.Vec schema.SField} {s : alloc.vec.Vec Std.U8} {o : Std.Usize}
    (ho : o.val < 2^30) (hb : o.val + 5 + 8 * n.val ≤ s.length) (k : Std.U32) (hint : Std.Usize)
    (hF : ∀ (k' : Nat) (ka va : Std.U32), k.val ≤ k' → k' < n.val →
      toU32 ka = readU32 (toBytes s) (o.val + 5 + k' * 8) →
      toU32 va = readU32 (toBytes s) (o.val + 5 + k' * 8 + 4) →
      ka.val % 2^30 + 5 ≤ (segOf st rq li wk ka).length ∧
      (∃ (y : Nat) (f : schema.SField), fs.val[y]? = some f ∧
        KeyIsN (segOf st rq li wk ka) (ka.val % 2^30 + 5)
          (readU32 (toBytes (segOf st rq li wk ka)) (ka.val % 2^30 + 1)).toNat bf f.key) ∧
      ∀ (y : Nat) (f : schema.SField), fs.val[y]? = some f →
        KeyIsN (segOf st rq li wk ka) (ka.val % 2^30 + 5)
          (readU32 (toBytes (segOf st rq li wk ka)) (ka.val % 2^30 + 1)).toNat bf f.key →
        f.node.val < i.val ∧ schema.check_value st rq li wk bf nodes va f.node ⦃ r => r = true ⦄) :
    schema.check_fields_loop st rq li wk bf nodes i fs n s o k hint ⦃ r => r = true ⦄ := by
  unfold schema.check_fields_loop
  split
  · rename_i hk
    have hk' : k.val < n.val := by scalar_tac
    step with rec_field_spec hplat s o k ho as ⟨ka, va, hkv⟩
    obtain ⟨hka, hva⟩ := hkv (by omega)
    obtain ⟨hstr, ⟨y0, f0, hf0, hK0⟩, hall⟩ := hF k.val ka va (le_refl _) hk' hka hva
    step as ⟨v, hv⟩
    subst hv
    step as ⟨i1, hi1⟩
    have hi1b : i1.val < 2^30 := by rw [hi1]; exact mod_lt30 ka
    step with str_view_spec _ i1 hi1b as ⟨p, len, hp, hlen⟩
    have hlen' := hlen (by rw [hi1]; exact hstr)
    have hK0' : KeyIs (segOf st rq li wk ka) p len bf f0.key := by
      show KeyIsN _ p.val len.val bf f0.key
      rw [hp, hlen', hi1]; exact hK0
    step with find_field_some hint hf0 hK0' as ⟨o1, y, ho1, f, hf, hKf⟩
    subst ho1
    dsimp only
    have hyl : y.val < fs.length := (List.getElem?_eq_some_iff.mp hf).1
    have hfl := fs.property
    step as ⟨s1, hs1⟩
    have hs1' : fs.val[y.val]? = some s1 := by
      rw [hs1]; exact List.getElem?_eq_getElem (by scalar_tac)
    rw [hf] at hs1'; cases hs1'
    obtain ⟨hnode, hcv⟩ := hall y.val f hf (by
      have h := hKf
      change KeyIsN _ p.val len.val bf f.key at h
      rw [hp, hlen', hi1] at h; exact h)
    split
    · exfalso; rename_i hge; have := hnode; scalar_tac
    · step with hcv as ⟨b, hb'⟩
      split
      · step as ⟨h1, hh1⟩
        have hkmax : k.val + (1#u32).val ≤ Std.U32.max := by scalar_tac
        step as ⟨k1, hk1⟩
        exact check_fields_loop_true hplat ho hb k1 h1
          (fun k' ka' va' h1' h2 h3 h4 => hF k' ka' va' (by scalar_tac) h2 h3 h4)
      · rename_i hbf; exact absurd hb' hbf
  · simp
termination_by n.val - k.val
decreasing_by scalar_tac

theorem check_required_loop_true {a : Std.U32} {fs : alloc.vec.Vec schema.SField} (x : Std.Usize)
    (hR : ∀ (x' : Nat) (f : schema.SField), x.val ≤ x' → fs.val[x']? = some f → f.req = true →
      ∃ r, mem.rec_find st rq li wk a bf f.key.o f.key.n = Result.ok (some r)) :
    schema.check_required_loop st rq li wk bf a fs x ⦃ r => r = true ⦄ := by
  unfold schema.check_required_loop
  dsimp only
  split
  · step as ⟨f, hf⟩
    have hf' : fs.val[x.val]? = some f := by
      rw [hf]; exact List.getElem?_eq_getElem (by scalar_tac)
    split
    · rename_i hreq
      obtain ⟨r, hr⟩ := hR x.val f (le_refl _) hf' hreq
      rw [hr]
      simp only [Std.bind_ok]
      step as ⟨x1, hx1⟩
      exact check_required_loop_true x1 (fun x' g h1 h2 h3 => hR x' g (by scalar_tac) h2 h3)
    · step as ⟨x1, hx1⟩
      exact check_required_loop_true x1 (fun x' g h1 h2 h3 => hR x' g (by scalar_tac) h2 h3)
  · simp
termination_by fs.length - x.val
decreasing_by all_goals scalar_tac

theorem keySorted_inj {β} {l : List (Attr × β)} (h : KeySorted l) {a b : Nat}
    (ha : a < l.length) (hb : b < l.length) (e : l[a].1 = l[b].1) : a = b := by
  unfold KeySorted at h
  rw [List.pairwise_iff_getElem] at h
  rcases Nat.lt_trichotomy a b with hab | rfl | hab
  · have := h a b ha hb hab; rw [e] at this; exact absurd this (str_lt_irrefl _)
  · rfl
  · have := h b a hb ha hab; rw [e] at this; exact absurd this (str_lt_irrefl _)

theorem zip_mem {α β} {l1 : List α} {l2 : List β} (hl : l1.length = l2.length) (y : Nat)
    (h1 : y < l1.length) : (l1[y], l2[y]'(by omega)) ∈ l1.zip l2 := by
  rw [List.mem_iff_getElem]
  exact ⟨y, by simp; omega, by simp⟩

/-- `check_set` accepts a set whose elements pass `check_value`. -/
theorem check_set_true (hplat : System.Platform.numBits = 64) {a j c : Std.U32}
    {vs : List Value} (hv : OCorr (Mem.ofVecs st rq li wk) (.set (.mk vs)) (toU32 a))
    (hc : c.val = vs.length)
    (hel : ∀ (e : Std.U32) (x : Value), x ∈ vs → OCorr (Mem.ofVecs st rq li wk) x (toU32 e) →
      schema.check_value st rq li wk bf nodes e j ⦃ r => r = true ⦄) :
    schema.check_set st rq li wk bf nodes a j c ⦃ r => r = true ⦄ := by
  unfold schema.check_set
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  subst hsg
  have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
  have hv' := hv
  simp only [OCorr] at hv'
  obtain ⟨-, hb, hcnt, -, -, hall⟩ := hv'
  simp only [Mem.off, size_ofVecs, toU32_toNat] at hb
  rw [hcnt, ← ho] at hb
  refine check_set_loop_true st rq li wk bf nodes hplat hob (by omega) 0#u32 ?_
  intro k' e _ hk he
  have hmem : toU32 e ∈ (Mem.ofVecs st rq li wk).setElems (toU32 a) := by
    refine mem_setElems.mpr ⟨k', by rw [hcnt]; omega, ?_⟩
    rw [setElem_ofVecs, he, ho]
  obtain ⟨x, hx, hxe⟩ := OInVals_iff.mp (hall _ hmem)
  exact hel e x hx hxe

/-- The checks of the fields of a record node on a record value: the fields of the value are
    those of the type, and their values pass `check_value`. -/
theorem check_fields_true (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} {a i c : Std.U32} {fs : alloc.vec.Vec schema.SField}
    {fs' : List (Attr × Bool × Nat)} {rty : RecordType} {kvs : List (Attr × Value)}
    (hxy : List.Forall₂ (FieldR bf) fs.val fs') (hks : KeySorted rty.toList)
    (hfl : fs'.length = rty.toList.length)
    (hz1 : ∀ p ∈ fs'.zip rty.toList, p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.isRequired ∧ p.1.2.2 < i.val)
    (hz2 : ∀ p ∈ fs'.zip rty.toList, Den s cs.nodes p.1.2.2 p.2.2.getType)
    (hv : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 a))
    (hc : Canonical (.record (.mk kvs)))
    (hall : ∀ kv ∈ (Map.mk kvs).toList, ∃ x ∈ rty.toList, x.1 = kv.1 ∧
      instanceOfType kv.2 x.2.getType s = true)
    (hcn : c.val = kvs.length)
    (ih : ∀ (j e : Std.U32) (x : Value) (t' : CedarType), j.val < i.val →
      Den s cs.nodes j.val t' → OCorr (Mem.ofVecs st rq li wk) x (toU32 e) → Canonical x →
      instanceOfType x t' s = true →
      schema.check_value st rq li wk bf nodes e j ⦃ r => r = true ⦄) :
    schema.check_fields st rq li wk bf nodes a i fs c ⦃ r => r = true ⦄ := by
  unfold schema.check_fields
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  subst hsg
  have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
  have hcv := hv
  simp only [OCorr] at hcv
  obtain ⟨-, hbd, hcnt, -, hflds⟩ := hcv
  obtain ⟨hlr, hfl1⟩ := OFields_iff.mp hflds
  simp only [Mem.off, size_ofVecs, toU32_toNat] at hbd
  rw [hcnt, ← ho] at hbd
  have hcf : CanonicalFields kvs := hc.2
  refine check_fields_loop_true st rq li wk bf nodes hplat hob (by omega) 0#u32 0#usize ?_
  intro k' ka va _ hk' hka hva
  have hk : k' < kvs.length := by omega
  have hrf := recField_ofVecs st rq li wk a k'
  rw [← ho, ← hka, ← hva] at hrf
  have hf1 := hfl1 k' hk
  rw [getElem_recFields _ _ _ (by rw [hlr]; exact hk), hrf] at hf1
  obtain ⟨hstr, hval⟩ := hf1
  have hstr' := hstr
  simp only [MStrAt, Mem.strLen, Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size,
    bytesAt_toBytes] at hstr'
  have hvb : vbytes (segOf st rq li wk ka) (ka.val % 2^30 + 5)
      (readU32 (toBytes (segOf st rq li wk ka)) (ka.val % 2^30 + 1)).toNat = utf8 kvs[k'].1 :=
    hstr'.2
  have hlen : (readU32 (toBytes (segOf st rq li wk ka)) (ka.val % 2^30 + 1)).toNat =
      (utf8 kvs[k'].1).length := by
    rw [← vbytes_len hstr'.1, hvb]
  obtain ⟨x, hx, hxk, hxi⟩ := hall kvs[k'] (List.getElem_mem hk)
  obtain ⟨y0, hy0, rfl⟩ := List.mem_iff_getElem.mp hx
  have hl2 := hxy.length_eq
  have hy0f : y0 < fs.val.length := by omega
  have hFR := (List.forall₂_iff_get.mp hxy).2 y0 hy0f (by omega)
  simp only [List.get_eq_getElem] at hFR
  have hmz := zip_mem hfl y0 (by omega)
  obtain ⟨hz1a, -, hz1c⟩ := hz1 _ hmz
  have hden := hz2 _ hmz
  simp only at hz1a hz1c hden
  have hkey0 : sb bf (fs.val[y0]'hy0f).key = utf8 kvs[k'].1 := by
    rw [hFR.1.2, hz1a, hxk]
  refine ⟨by omega, ⟨y0, fs.val[y0]'hy0f, List.getElem?_eq_getElem hy0f, ?_, ?_, hFR.1.1, ?_⟩, ?_⟩
  · rw [hlen, hFR.1.len, hz1a, hxk]
  · omega
  · rw [hkey0]; exact hvb
  · intro y f hf hKI
    have hyf : y < fs.val.length := (List.getElem?_eq_some_iff.mp hf).1
    have hfe : fs.val[y] = f := (List.getElem?_eq_some_iff.mp hf).2
    have hFRy := (List.forall₂_iff_get.mp hxy).2 y hyf (by omega)
    simp only [List.get_eq_getElem, hfe] at hFRy
    have hmzy := zip_mem hfl y (by omega)
    obtain ⟨hza, -, hzc⟩ := hz1 _ hmzy
    simp only at hza hzc
    -- the key bytes of the field are those of the key of the value
    have hbk : utf8 fs'[y].1 = utf8 kvs[k'].1 := by
      rw [← hFRy.1.2, ← hvb]; exact hKI.2.2.2.symm
    have hyy : y = y0 := by
      apply keySorted_inj hks (by omega) hy0
      rw [← hza, utf8_inj hbk, ← hxk]
    subst hyy
    have hfe' : fs.val[y] = f := hfe
    refine ⟨by rw [hFRy.2.2]; exact hzc, ?_⟩
    have hdenf : Den s cs.nodes f.node.val (rty.toList[y]).2.getType := by
      rw [hFRy.2.2]; exact hden
    exact ih f.node va kvs[k'].2 _ (by rw [hFRy.2.2]; exact hzc) hdenf
      (by rw [← hfe'] at *; exact hval) (CanonicalFields_iff.mp hcf _ (List.getElem_mem hk)) hxi

theorem check_required_true (hplat : System.Platform.numBits = 64) {a : Std.U32}
    {fs : alloc.vec.Vec schema.SField}
    {fs' : List (Attr × Bool × Nat)} {rty : RecordType} {kvs : List (Attr × Value)}
    (hxy : List.Forall₂ (FieldR bf) fs.val fs')
    (hfl : fs'.length = rty.toList.length)
    (hz1 : ∀ p ∈ fs'.zip rty.toList, p.1.1 = p.2.1 ∧ p.1.2.1 = p.2.2.isRequired)
    (hv : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 a))
    (hwf : (Map.mk kvs).WellFormed)
    (hreq : ∀ x ∈ rty.toList, x.2.isRequired = true → ∃ kv ∈ (Map.mk kvs).toList, kv.1 = x.1) :
    schema.check_required st rq li wk bf a fs ⦃ r => r = true ⦄ := by
  refine check_required_loop_true st rq li wk bf 0#usize ?_
  intro x' f _ hf hreqf
  have hxf : x' < fs.val.length := (List.getElem?_eq_some_iff.mp hf).1
  have hfe : fs.val[x'] = f := (List.getElem?_eq_some_iff.mp hf).2
  have hl2 := hxy.length_eq
  have hFR := (List.forall₂_iff_get.mp hxy).2 x' hxf (by omega)
  simp only [List.get_eq_getElem, hfe] at hFR
  have hmz := zip_mem hfl x' (by omega)
  obtain ⟨hza, hzr⟩ := hz1 _ hmz
  simp only at hza hzr
  have hrq : (rty.toList[x']).2.isRequired = true := by rw [← hzr, ← hFR.2.1]; exact hreqf
  obtain ⟨kv, hkv, hkk⟩ := hreq _ (List.getElem_mem (by omega)) hrq
  have hfind : (Map.mk kvs).find? (rty.toList[x']).1 = some kv.2 :=
    (Map.in_list_iff_find?_some hwf).mp (by rw [← hkk]; exact hkv)
  have hkey : vbytes bf f.key.o.val f.key.n.val = utf8 (rty.toList[x']).1 := by
    rw [← hza]; exact hFR.1.2
  unfold mem.rec_find
  obtain ⟨o, ho, hP⟩ := of_spec (rec_find_at_corr st rq li wk hplat bf f.key.o f.key.n
    core.num.U32.MAX (rty.toList[x']).1 hv hwf hFR.1.1 hkey)
  cases o with
  | none => rw [hfind] at hP; simp at hP
  | some r => exact ⟨r, ho⟩

theorem check_value_complete (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hN : NodesR bf nodes cs.nodes) :
    ∀ (n : Nat) (i : Std.U32), i.val < n → ∀ (a : Std.U32) (v : Value) (t : CedarType),
    Den s cs.nodes i.val t → OCorr (Mem.ofVecs st rq li wk) v (toU32 a) → Canonical v →
    instanceOfType v t s = true →
    schema.check_value st rq li wk bf nodes a i ⦃ r => r = true ⦄
  | 0, i, hi, _, _, _, _, _, _, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, a, v, t, hd, hv, hc, hI => by
    have hiN : i.val < cs.nodes.size := hd.lt
    obtain ⟨y, hy⟩ : ∃ y, cs.nodes[i.val]? = some y := ⟨_, Array.getElem?_eq_getElem hiN⟩
    have hD := den_inv hd hy
    obtain ⟨x, hx, hxy⟩ := (NodesR.get' hN hy)
    have hilt : i.val < nodes.length := (List.getElem?_eq_some_iff.mp hx).1
    rw [schema.check_value]
    step as ⟨i1, hi1⟩
    split
    · exfalso; scalar_tac
    step as ⟨sg, hsg⟩
    step as ⟨o, ho⟩
    step as ⟨tg, htg, htg1⟩
    step as ⟨i3, hi3⟩
    step as ⟨s1, hs1⟩
    have hs1x : s1 = x := by
      have e3 : i3.val = i.val := by rw [hi3, U32.cast_Usize_val_eq]
      rw [hs1]
      have := (List.getElem?_eq_some_iff.mp hx).2
      simpa [e3] using this
    subst hs1x
    subst hsg
    have htv := tag_eq st rq li wk hv (by rw [← ho]; exact htg)
    have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
    cases s1 with
    | BoolAny =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType, instanceOfBoolType] at hI
      simp only [WP.spec_ok, decide_eq_true_eq]
      exact toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_BOOL.symm)
    | BoolTrue =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨b|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType] at hI
      cases b <;> simp [instanceOfBoolType] at hI
      have htb : tg = mem.TAG_BOOL := toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_BOOL.symm)
      simp only [htb, ↓reduceIte]
      step with read_bool_spec _ o hob as ⟨r, hr⟩
      have hm := hv.mcorr
      simp only [MCorr, Mem.readBool, seg_ofVecs, off_toU32] at hm
      rw [← ho] at hm
      rw [hr, hm.2.2]
    | BoolFalse =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨b|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType] at hI
      cases b <;> simp [instanceOfBoolType] at hI
      have htb : tg = mem.TAG_BOOL := toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_BOOL.symm)
      simp only [htb, ↓reduceIte]
      step with read_bool_spec _ o hob as ⟨r, hr⟩
      have hm := hv.mcorr
      simp only [MCorr, Mem.readBool, seg_ofVecs, off_toU32] at hm
      rw [← ho] at hm
      simp only [decide_eq_true_eq]
      rw [hr, hm.2.2]; simp
    | Long =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType] at hI
      simp only [WP.spec_ok, decide_eq_true_eq]
      exact toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_INT.symm)
    | Str =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType] at hI
      simp only [WP.spec_ok, decide_eq_true_eq]
      exact toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_STR.symm)
    | Decimal =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType, instanceOfExtType] at hI
      simp only [WP.spec_ok, decide_eq_true_eq]
      exact toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_DEC.symm)
    | Datetime =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType, instanceOfExtType] at hI
      simp only [WP.spec_ok, decide_eq_true_eq]
      exact toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_DT.symm)
    | Duration =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType, instanceOfExtType] at hI
      simp only [WP.spec_ok, decide_eq_true_eq]
      exact toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_DUR.symm)
    | Ip =>
      cases y <;> simp only [NodeR] at hxy
      simp only [DenOf] at hD; subst hD
      rcases v with ⟨_|_|_|_⟩ | _ | _ | ⟨_|_|_|_⟩ <;> simp [instanceOfType, instanceOfExtType] at hI
      simp only [WP.spec_ok, decide_eq_true_eq]
      exact toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_IP.symm)
    | Entity tyk ke =>
      cases y <;> simp only [NodeR] at hxy
      rename_i ety eids
      obtain ⟨hty, htyk, hE⟩ := hxy
      obtain ⟨rfl, rfl⟩ := hD
      rcases v with ⟨_|_|_|u⟩ | _ | _ | ⟨_|_|_|_⟩ <;>
        try (simp only [instanceOfType] at hI; exact absurd hI (by decide))
      simp only [instanceOfType] at hI
      rw [instanceOfEntityType_eq] at hI
      simp only [Bool.and_eq_true, beq_iff_eq] at hI
      have htu : tg = mem.TAG_UID :=
        toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_UID.symm)
      have hne : (tg != mem.TAG_UID) = false := by simp [htu]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      step with uid_key_at st rq li wk hplat a o u ho hv.mcorr as ⟨ko, kl, hK⟩
      exact key_ok_true hty htyk hE hK hI.1 hI.2
    | Set j =>
      cases y <;> simp only [NodeR] at hxy
      rename_i j'
      obtain ⟨t', rfl, hj, hdj⟩ := hD
      rcases v with ⟨_|_|_|_⟩ | ⟨⟨vs⟩⟩ | _ | ⟨_|_|_|_⟩ <;>
        try (simp only [instanceOfType] at hI; exact absurd hI (by decide))
      simp only [instanceOfType] at hI
      rw [Set.all₁_eq_all (f := (instanceOfType · _ s))] at hI
      simp only [Set.all, List.all_eq_true] at hI
      have hts : tg = mem.TAG_SET :=
        toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_SET.symm)
      have hne : (tg != mem.TAG_SET) = false := by simp [hts]
      have hji : ¬ j ≥ i := by scalar_tac
      simp only [hne, hji, Bool.false_eq_true, ↓reduceIte]
      step with count_spec _ o hob as ⟨c, hc'⟩
      have hcv := hv
      simp only [OCorr] at hcv
      obtain ⟨-, hbd, hcnt, -⟩ := hcv
      simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size, Mem.count] at hbd hcnt
      rw [← ho] at hbd hcnt
      have hc'' := hc' (by omega)
      have hcval : c.val = vs.length := by rw [← hcnt, ← hc'', toU32_toNat]
      have hjn : j.val < n := by scalar_tac
      have hcs : CanonicalList vs := hc.2
      refine check_set_true st rq li wk bf nodes hplat hv hcval ?_
      intro e x hx hxe
      have hjv : j.val = j' := hxy
      exact check_value_complete hplat hN n j hjn e x t' (hjv ▸ hdj) hxe
        (CanonicalList_iff.mp hcs x hx) (hI x hx)
    | Record fs =>
      cases y <;> simp only [NodeR] at hxy
      rename_i fs'
      obtain ⟨rty, rfl, hks, hfl, hz, hdz⟩ := hD
      rcases v with ⟨_|_|_|_⟩ | _ | ⟨⟨kvs⟩⟩ | ⟨_|_|_|_⟩ <;>
        try (simp only [instanceOfType] at hI; exact absurd hI (by decide))
      have hI' : instanceOfType (.record (.mk kvs)) (.record rty) s = true := hI
      rw [instanceOfType_record_iff s _ rty hks] at hI'
      obtain ⟨hall, hreq⟩ := hI'
      have htr : tg = mem.TAG_REC :=
        toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_REC.symm)
      have hne : (tg != mem.TAG_REC) = false := by simp [htr]
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      step with count_spec _ o hob as ⟨c, hc'⟩
      have hcv := hv
      simp only [OCorr] at hcv
      obtain ⟨-, hbd, hcnt, -⟩ := hcv
      simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size, Mem.count] at hbd hcnt
      rw [← ho] at hbd hcnt
      have hc'' := hc' (by omega)
      have hcval : c.val = kvs.length := by rw [← hcnt, ← hc'', toU32_toNat]
      have hwf : (Map.mk kvs).WellFormed := hc.1
      step with check_fields_true st rq li wk bf nodes hplat hxy hks hfl
        (fun p hp => hz p hp) (fun p hp => hdz p hp) hv hc hall hcval
        (fun j e x t' hj hd hx hcx hix =>
          check_value_complete hplat hN n j (by scalar_tac) e x t' hd hx hcx hix) as ⟨b, hb⟩
      split
      · exact check_required_true st rq li wk bf hplat hxy hfl
          (fun p hp => ⟨(hz p hp).1, (hz p hp).2.1⟩) hv hwf hreq
      · rename_i hbf; exact absurd hb hbf

/-- `check_value` on an entity node and a UID returns. -/
theorem check_value_entity_total (hplat : System.Platform.numBits = 64) {tyk : schema.Span}
    {ke : schema.SEids} {c : Std.U32} (hc : nodes.val[c.val]? = some (.Entity tyk ke))
    {a : Std.U32} {u : EntityUID}
    (hv : OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a)) :
    ∃ b, schema.check_value st rq li wk bf nodes a c = Result.ok b := by
  suffices h : schema.check_value st rq li wk bf nodes a c ⦃ _ => True ⦄ by
    obtain ⟨b, hb, -⟩ := of_spec h; exact ⟨b, hb⟩
  have hilt : c.val < nodes.length := (List.getElem?_eq_some_iff.mp hc).1
  rw [schema.check_value]
  step as ⟨i1, hi1⟩
  split
  · exfalso; scalar_tac
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  step as ⟨tg, htg, htg1⟩
  step as ⟨i3, hi3⟩
  step as ⟨s1, hs1⟩
  have hs1x : s1 = .Entity tyk ke := by
    have e3 : i3.val = c.val := by rw [hi3, U32.cast_Usize_val_eq]
    rw [hs1]
    have := (List.getElem?_eq_some_iff.mp hc).2
    simpa [e3] using this
  subst hs1x
  subst hsg
  have htv := tag_eq st rq li wk hv (by rw [← ho]; exact htg)
  have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
  have htu : tg = mem.TAG_UID :=
    toU8_inj (htv.trans (by simp [valTag]) |>.trans toU8_TAG_UID.symm)
  have hne : (tg != mem.TAG_UID) = false := by simp [htu]
  simp only [hne, Bool.false_eq_true, ↓reduceIte]
  step with uid_key_at st rq li wk hplat a o u ho hv.mcorr as ⟨ko, kl, hK⟩
  exact key_ok_total _ _ _ _ _ _

theorem check_any_loop_true {a : Std.U32} {is : alloc.vec.Vec Std.U32} (j : Std.Usize)
    (hT : ∀ c, c ∈ is.val → ∃ b, schema.check_value st rq li wk bf nodes a c = Result.ok b)
    (j' : Nat) (hj : j.val ≤ j') (c : Std.U32) (hc : is.val[j']? = some c)
    (hcv : schema.check_value st rq li wk bf nodes a c ⦃ r => r = true ⦄) :
    schema.check_any_loop st rq li wk bf nodes a is j ⦃ r => r = true ⦄ := by
  have hj' : j' < is.length := (List.getElem?_eq_some_iff.mp hc).1
  have hfl := is.property
  unfold schema.check_any_loop
  dsimp only
  split
  swap
  · exfalso; scalar_tac
  · step as ⟨ci, hci⟩
    have hci' : is.val[j.val]? = some ci := by
      rw [hci]; exact List.getElem?_eq_getElem (by scalar_tac)
    obtain ⟨b, hb⟩ := hT ci (List.mem_of_getElem? hci')
    rw [hb]
    simp only [Std.bind_ok]
    split
    · simp
    · rename_i hbf
      step as ⟨j1, hj1⟩
      rcases Nat.eq_or_lt_of_le hj with e | e
      · exfalso
        apply hbf
        rw [← e] at hc
        rw [hci'] at hc
        cases hc
        obtain ⟨r, hr, hrt⟩ := of_spec hcv
        rw [hb] at hr
        exact (ok_inj hr).trans hrt
      · exact check_any_loop_true j1 hT j' (by scalar_tac) c hc hcv
termination_by is.length - j.val
decreasing_by scalar_tac

/-! ### The comparison of keys -/

theorem u8_lt_iff (x y : Std.U8) : toU8 x < toU8 y ↔ x.val < y.val := by
  rw [UInt8.lt_iff_toNat_lt, toU8_toNat, toU8_toNat]

theorem key_cmp_loop_spec (a b : Slice Std.U8) (hl : a.val.length = b.val.length)
    (i : Std.Usize) (hi : i.val ≤ a.val.length) :
    schema.key_cmp_loop a b i ⦃ c =>
      (c = 0#u8 ∧ Wire.bytesLe ((a.val.drop i.val).map toU8) ((b.val.drop i.val).map toU8) = true ∧
        (a.val.drop i.val).map toU8 ≠ (b.val.drop i.val).map toU8) ∨
      (c = 2#u8 ∧ Wire.bytesLe ((b.val.drop i.val).map toU8) ((a.val.drop i.val).map toU8) = true ∧
        (a.val.drop i.val).map toU8 ≠ (b.val.drop i.val).map toU8) ∨
      (c = 1#u8 ∧ (a.val.drop i.val).map toU8 = (b.val.drop i.val).map toU8) ⦄ := by
  unfold schema.key_cmp_loop
  dsimp only
  split
  · rename_i hlt
    have hia : i.val < a.val.length := by scalar_tac
    have hib : i.val < b.val.length := by omega
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have hda : (a.val.drop i.val) = a.val[i.val] :: a.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hia
    have hdb : (b.val.drop i.val) = b.val[i.val] :: b.val.drop (i.val + 1) :=
      List.drop_eq_getElem_cons hib
    split
    · rename_i hxy
      have : x.val < y.val := by scalar_tac
      rw [WP.spec_ok]
      left
      refine ⟨rfl, ?_, ?_⟩
      · rw [hda, hdb, List.map_cons, List.map_cons, ← hx, ← hy]
        simp only [Wire.bytesLe, Bool.or_eq_true, decide_eq_true_eq]
        exact .inl ((u8_lt_iff x y).mpr this)
      · rw [hda, hdb, List.map_cons, List.map_cons, ← hx, ← hy]
        intro h
        have := List.cons.inj h |>.1
        have := congrArg UInt8.toNat this
        simp only [toU8_toNat] at this
        omega
    · rename_i hxy
      split
      · rename_i hxy2
        have : y.val < x.val := by scalar_tac
        rw [WP.spec_ok]
        right; left
        refine ⟨rfl, ?_, ?_⟩
        · rw [hda, hdb, List.map_cons, List.map_cons, ← hx, ← hy]
          simp only [Wire.bytesLe, Bool.or_eq_true, decide_eq_true_eq]
          exact .inl ((u8_lt_iff y x).mpr this)
        · rw [hda, hdb, List.map_cons, List.map_cons, ← hx, ← hy]
          intro h
          have := List.cons.inj h |>.1
          have := congrArg UInt8.toNat this
          simp only [toU8_toNat] at this
          omega
      · rename_i hxy2
        have hxe : x.val = y.val := by scalar_tac
        step as ⟨i4, hi4⟩
        have ih := key_cmp_loop_spec a b hl i4 (by scalar_tac)
        apply WP.spec_mono ih
        intro c hc
        have hxe' : toU8 x = toU8 y := by
          apply UInt8.toNat_inj.mp
          simp only [toU8_toNat]; exact hxe
        rw [hi4] at hc
        rw [hda, hdb, List.map_cons, List.map_cons, ← hx, ← hy, hxe']
        have hlt : ¬ (toU8 y < toU8 y) := by rw [UInt8.lt_iff_toNat_lt]; omega
        simp only [Wire.bytesLe, hlt, decide_false, beq_self_eq_true, Bool.true_and, Bool.false_or,
          ne_eq, List.cons.injEq, true_and]
        exact hc
  · rename_i hge
    have : a.val.length ≤ i.val := by scalar_tac
    have h1 : a.val.drop i.val = [] := List.drop_eq_nil_of_le this
    have h2 : b.val.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp only [WP.spec_ok, h1, h2]
    right; right; simp
termination_by a.val.length - i.val
decreasing_by scalar_tac

theorem keyLe_of_len_eq {a b : List UInt8} (h : a.length = b.length) :
    keyLe a b = Wire.bytesLe a b := by
  simp [keyLe, h]

theorem key_cmp_spec (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) (bf : alloc.vec.Vec Std.U8)
    (k : schema.Span) (h1 : ko.val + kl.val ≤ s.length) (h2 : k.o.val + k.n.val ≤ bf.length) :
    schema.key_cmp s ko kl bf k ⦃ c =>
      (c = 0#u8 ∧ keyLe (vbytes s ko.val kl.val) (sb bf k) = true ∧
        vbytes s ko.val kl.val ≠ sb bf k) ∨
      (c = 2#u8 ∧ keyLe (sb bf k) (vbytes s ko.val kl.val) = true ∧
        vbytes s ko.val kl.val ≠ sb bf k) ∨
      (c = 1#u8 ∧ vbytes s ko.val kl.val = sb bf k) ⦄ := by
  have hR : (vbytes s ko.val kl.val).length = kl.val := vbytes_len h1
  have hA : (sb bf k).length = k.n.val := vbytes_len h2
  unfold schema.key_cmp
  dsimp only
  split
  · exfalso; scalar_tac
  step as ⟨i2, hi2⟩
  split
  · exfalso; scalar_tac
  split
  · exfalso; scalar_tac
  step as ⟨i5, hi5⟩
  split
  · exfalso; scalar_tac
  split
  · rename_i hlt
    rw [WP.spec_ok]
    left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [keyLe, hR, hA, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (by scalar_tac)
    · intro h; have := congrArg List.length h; rw [hR, hA] at this; scalar_tac
  split
  · rename_i hge hgt
    rw [WP.spec_ok]
    right; left
    refine ⟨rfl, ?_, ?_⟩
    · simp only [keyLe, hR, hA, Bool.or_eq_true, decide_eq_true_eq]
      exact .inl (by scalar_tac)
    · intro h; have := congrArg List.length h; rw [hR, hA] at this; scalar_tac
  rename_i hge hle
  have hkl : kl.val = k.n.val := by scalar_tac
  step with alloc.vec.Vec.as_slice_spec alloc.alloc.Global s as ⟨t1, ht1⟩
  step as ⟨i6, hi6⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := ko, «end» := i6 } t1 (by scalar_tac) (by simp [Slice.length, ht1]; scalar_tac)
    as ⟨a, ha, ha'⟩
  step with alloc.vec.Vec.as_slice_spec alloc.alloc.Global bf as ⟨t2, ht2⟩
  step as ⟨i7, hi7⟩
  step with core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := k.o, «end» := i7 } t2 (by scalar_tac) (by simp [Slice.length, ht2]; scalar_tac)
    as ⟨b, hb, hb'⟩
  have hea : a.val.map toU8 = vbytes s ko.val kl.val := by
    rw [ha, ht1]; simp only [List.slice, hi6, Nat.add_sub_cancel_left]; rfl
  have heb : b.val.map toU8 = sb bf k := by
    rw [hb, ht2]; simp only [List.slice, hi7, Nat.add_sub_cancel_left]; simp only [sb, vbytes]
  have hla : a.val.length = kl.val := by
    have := congrArg List.length hea; rw [List.length_map, hR] at this; exact this
  have hlb : b.val.length = k.n.val := by
    have := congrArg List.length heb; rw [List.length_map, hA] at this; exact this
  apply WP.spec_mono (key_cmp_loop_spec a b (by omega) 0#usize (by simp))
  intro c hc
  have h0v : (0#usize).val = 0 := rfl
  simp only [h0v, List.drop_zero, hea, heb] at hc
  rcases hc with ⟨h0, hh1, hh2⟩ | ⟨h2', hh1, hh2⟩ | ⟨h1', hh⟩
  · left
    refine ⟨h0, ?_, hh2⟩
    rw [keyLe_of_len_eq (by rw [hR, hA, hkl])]
    exact hh1
  · right; left
    refine ⟨h2', ?_, hh2⟩
    rw [keyLe_of_len_eq (by rw [hR, hA, hkl])]
    exact hh1
  · right; right; exact ⟨h1', hh⟩

/-! ### The order of the actions -/

theorem u8_cases (a b : UInt8) : a < b ∨ b < a ∨ a = b := by
  rcases Nat.lt_trichotomy a.toNat b.toNat with h | h | h
  · exact .inl (UInt8.lt_iff_toNat_lt.2 h)
  · exact .inr (.inr (UInt8.toNat_inj.1 h))
  · exact .inr (.inl (UInt8.lt_iff_toNat_lt.2 h))

theorem u8_lt_trans' {a b c : UInt8} (h₁ : a < b) (h₂ : b < c) : a < c := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

theorem u8_lt_asymm' {a b : UInt8} (h₁ : a < b) (h₂ : b < a) : False := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

theorem u8_lt_irrefl' {a : UInt8} (h : a < a) : False := by
  rw [UInt8.lt_iff_toNat_lt] at *; omega

theorem bytesLe_total' : ∀ (x y : List UInt8), (Wire.bytesLe x y || Wire.bytesLe y x) = true
  | [], _ => by simp [Wire.bytesLe]
  | _ :: _, [] => by simp [Wire.bytesLe]
  | a :: xs, b :: ys => by
    simp only [Wire.bytesLe]
    rcases u8_cases a b with h | h | rfl
    · simp [h]
    · simp [h]
    · have := bytesLe_total' xs ys
      simp only [Bool.or_eq_true] at this
      rcases this with h | h <;> simp [h]

theorem bytesLe_trans' : ∀ (x y z : List UInt8), Wire.bytesLe x y = true → Wire.bytesLe y z = true →
    Wire.bytesLe x z = true
  | [], _, _, _, _ => by simp [Wire.bytesLe]
  | _ :: _, [], _, h, _ => by simp [Wire.bytesLe] at h
  | _ :: _, _ :: _, [], _, h => by simp [Wire.bytesLe] at h
  | a :: xs, b :: ys, c :: zs, h₁, h₂ => by
    simp only [Wire.bytesLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      at h₁ h₂ ⊢
    rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨rfl, h₂⟩
    · exact .inl (u8_lt_trans' h₁ h₂)
    · exact .inl h₁
    · exact .inl h₂
    · exact .inr ⟨rfl, bytesLe_trans' xs ys zs h₁ h₂⟩

theorem bytesLe_antisymm' : ∀ (x y : List UInt8), Wire.bytesLe x y = true →
    Wire.bytesLe y x = true → x = y
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [Wire.bytesLe] at h
  | _ :: _, [], h, _ => by simp [Wire.bytesLe] at h
  | a :: xs, b :: ys, h₁, h₂ => by
    simp only [Wire.bytesLe, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
      at h₁ h₂
    rcases h₁ with h₁ | ⟨rfl, h₁⟩ <;> rcases h₂ with h₂ | ⟨h₂e, h₂⟩
    · exact (u8_lt_asymm' h₁ h₂).elim
    · subst h₂e; exact (u8_lt_irrefl' h₁).elim
    · exact (u8_lt_irrefl' h₂).elim
    · rw [bytesLe_antisymm' xs ys h₁ h₂]

theorem keyLe_total (a b : List UInt8) : (keyLe a b || keyLe b a) = true := by
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  rcases Nat.lt_trichotomy a.length b.length with h | h | h
  · exact .inl (.inl h)
  · have := bytesLe_total' a b
    simp only [Bool.or_eq_true] at this
    rcases this with h' | h'
    · exact .inl (.inr ⟨h, h'⟩)
    · exact .inr (.inr ⟨h.symm, h'⟩)
  · exact .inr (.inl h)

theorem keyLe_trans {a b c : List UInt8} (h₁ : keyLe a b = true) (h₂ : keyLe b c = true) :
    keyLe a c = true := by
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h₁ h₂ ⊢
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inl (by omega)
  · exact .inr ⟨by omega, bytesLe_trans' _ _ _ h₁' h₂'⟩

theorem keyLe_antisymm {a b : List UInt8} (h₁ : keyLe a b = true) (h₂ : keyLe b a = true) :
    a = b := by
  simp only [keyLe, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h₁ h₂
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩
  · omega
  · omega
  · omega
  · exact bytesLe_antisymm' _ _ h₁' h₂'

theorem uidKey_eq (u : EntityUID) : Cedarc.Schema.uidKey u = ukb u := by
  simp only [Cedarc.Schema.uidKey, pushBytes_toList, pushU32_toList, ukb, uidKeyBytes, utf8,
    ByteArray.empty, List.append_assoc]
  have h1 : (ByteArray.emptyWithCapacity 0).data.toList = [] := rfl
  rw [h1, List.nil_append]
  simp only [ByteArray.size, Array.length_toList]

theorem actionOrder_perm (acts : List ActionEntry) :
    (actionOrder acts).Perm (List.range acts.length) := by
  unfold actionOrder; exact List.mergeSort_perm _ _

theorem actionOrder_pairwise (acts : List ActionEntry) :
    (actionOrder acts).Pairwise (fun i j =>
      keyLe (ukb (acts.getD i default).uid) (ukb (acts.getD j default).uid) = true) := by
  unfold actionOrder
  have hs := List.pairwise_mergeSort (l := List.range acts.length)
    (le := fun i j => keyLe (((acts.map (Cedarc.Schema.uidKey ·.uid)).toArray)[i]!)
      (((acts.map (Cedarc.Schema.uidKey ·.uid)).toArray)[j]!))
    (fun a b c hab hbc => keyLe_trans hab hbc) (fun a b => keyLe_total _ _)
  refine List.Pairwise.imp_of_mem ?_ hs
  intro i j hi hj h
  dsimp only at hi hj
  rw [List.mem_mergeSort, List.mem_range] at hi hj
  have key : ∀ x, x < acts.length →
      ((acts.map (Cedarc.Schema.uidKey ·.uid)).toArray)[x]! = ukb (acts.getD x default).uid := by
    intro x hx
    rw [getElem!_pos _ _ (by simpa using hx)]
    simp [uidKey_eq, List.getElem?_eq_getElem hx]
  rw [key i hi, key j hj] at h
  exact h

/-- The bisection of `check_request_loop` finds the action whose key is the request's, when it
    is in `order[lo..hi]`, and that action passes the checks. -/
theorem check_request_loop_true {acts : alloc.vec.Vec schema.SAction}
    {order : alloc.vec.Vec Std.U32} {pa ra ca : Std.U32} {sa : alloc.vec.Vec Std.U8}
    {ko kl : Std.Usize} (K : Nat → List UInt8) (hin : ko.val + kl.val ≤ sa.length)
    (hK : ∀ (x : Nat) (hx : x < acts.length), SpR bf (acts.val[x]'hx).key (K x))
    (hord : ∀ (q : Nat) (hq : q < order.length), (order.val[q]'hq).val < acts.length)
    (hsorted : ∀ (q1 q2 : Nat) (h1 : q1 < order.length) (h2 : q2 < order.length), q1 < q2 →
      keyLe (K (order.val[q1]'h1).val) (K (order.val[q2]'h2).val) = true)
    (hinj : ∀ (q1 q2 : Nat) (h1 : q1 < order.length) (h2 : q2 < order.length),
      K (order.val[q1]'h1).val = K (order.val[q2]'h2).val → q1 = q2)
    (qs : Nat) (hqs : qs < order.length)
    (hqR : K (order.val[qs]'hqs).val = vbytes sa ko.val kl.val)
    (hgood : ∀ act : schema.SAction, acts.val[(order.val[qs]'hqs).val]? = some act →
      schema.check_any st rq li wk bf nodes pa act.principals ⦃ r => r = true ⦄ ∧
      schema.check_any st rq li wk bf nodes ra act.resources ⦃ r => r = true ⦄ ∧
      schema.check_value st rq li wk bf nodes ca act.context ⦃ r => r = true ⦄)
    (lo hi : Std.Usize) (hlo : lo.val ≤ qs) (hhi : qs < hi.val) (hh : hi.val ≤ order.length) :
    schema.check_request_loop nodes acts order st rq li wk pa ra ca bf sa ko kl lo hi ⦃
      r => r = true ⦄ := by
  have hofl := order.property
  have hafl := acts.property
  unfold schema.check_request_loop
  dsimp only
  split
  swap
  · exfalso; scalar_tac
  rename_i hlh
  step as ⟨i3, hi3⟩
  step as ⟨i4, hi4⟩
  step as ⟨mid, hmid⟩
  have hm1 : mid.val < hi.val := by scalar_tac
  have hm0 : lo.val ≤ mid.val := by scalar_tac
  have hmo : mid.val < order.length := by omega
  step as ⟨i5, hi5⟩
  step as ⟨x, hx⟩
  have hxv : x.val = (order.val[mid.val]'hmo).val := by
    rw [hx, U32.cast_Usize_val_eq, hi5]
  have hxl : x.val < acts.length := by rw [hxv]; exact hord _ hmo
  split
  · exfalso; scalar_tac
  step as ⟨act, hact⟩
  have hact' : acts.val[x.val]? = some act := by
    rw [hact]; exact List.getElem?_eq_getElem hxl
  have hKx : SpR bf act.key (K (order.val[mid.val]'hmo).val) := by
    have h1 := hK x.val hxl
    have h2 : acts.val[x.val] = act := (List.getElem?_eq_some_iff.mp hact').2
    rw [h2] at h1
    have h3 : K x.val = K (order.val[mid.val]'hmo).val := by rw [hxv]
    rw [h3] at h1; exact h1
  have hqm : ∀ (q1 q2 : Nat) (h1 : q1 < order.length) (h2 : q2 < order.length), q1 = q2 →
      K (order.val[q1]'h1).val = K (order.val[q2]'h2).val := by
    intro q1 q2 h1 h2 e; subst e; rfl
  step with key_is_spec' as ⟨b, hb⟩
  split
  · rename_i hbt
    have hki := hb.mp hbt
    have hmq : mid.val = qs := by
      apply hinj mid.val qs hmo hqs
      rw [hqR]; exact hKx.2.symm.trans hki.2.2.2.symm
    have hact2 : acts.val[(order.val[qs]'hqs).val]? = some act := by
      have : (order.val[mid.val]'hmo) = order.val[qs]'hqs := by simp [hmq]
      rw [← this, ← hxv]; exact hact'
    obtain ⟨g1, g2, g3⟩ := hgood act hact2
    step with g1 as ⟨b1, hb1⟩
    split
    · step with g2 as ⟨b2, hb2⟩
      split
      · exact g3
      · rename_i hbf2; exact absurd hb2 hbf2
    · rename_i hbf1; exact absurd hb1 hbf1
  · rename_i hbf
    have hb2 : act.key.o.val + act.key.n.val ≤ bf.length := hKx.1
    step with key_cmp_spec sa ko kl bf act.key hin hb2 as ⟨c, hc⟩
    have hsb : sb bf act.key = K (order.val[mid.val]'hmo).val := hKx.2
    rw [hsb] at hc
    have hRne : vbytes sa ko.val kl.val ≠ K (order.val[mid.val]'hmo).val := by
      intro e
      apply hbf
      apply hb.mpr
      refine ⟨?_, hin, hb2, ?_⟩
      · have := congrArg List.length e
        rw [vbytes_len hin, ← hsb, vbytes_len hb2] at this; exact this
      · rw [e, hsb]
    split
    · rename_i hc0
      have hc0' : keyLe (vbytes sa ko.val kl.val) (K (order.val[mid.val]'hmo).val) = true := by
        rcases hc with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩
        · exact h
        · rw [hc0] at h; exact absurd h (by decide)
        · rw [hc0] at h; exact absurd h (by decide)
      have hlt : qs < mid.val := by
        by_contra hge
        rcases Nat.eq_or_lt_of_le (not_lt.mp hge) with e | e
        · apply hRne; rw [← hqR]; exact hqm _ _ _ _ e.symm
        · have := hsorted mid.val qs hmo hqs e
          apply hRne
          exact keyLe_antisymm hc0' (by rw [← hqR]; exact this)
      exact check_request_loop_true K hin hK hord hsorted hinj qs hqs hqR hgood lo mid hlo
        hlt (by omega)
    · rename_i hc0
      split
      · rename_i hc2
        have hc2' : keyLe (K (order.val[mid.val]'hmo).val) (vbytes sa ko.val kl.val) = true := by
          rcases hc with ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨h, -⟩
          · exact absurd h hc0
          · exact h
          · rw [hc2] at h; exact absurd h (by decide)
        have hlt : mid.val < qs := by
          by_contra hge
          rcases Nat.eq_or_lt_of_le (not_lt.mp hge) with e | e
          · apply hRne; rw [← hqR]; exact hqm _ _ _ _ e
          · have := hsorted qs mid.val hqs hmo e
            apply hRne
            exact (keyLe_antisymm hc2' (by rw [← hqR]; exact this)).symm
        step as ⟨lo1, hlo1⟩
        exact check_request_loop_true K hin hK hord hsorted hinj qs hqs hqR hgood lo1 hi
          (by scalar_tac) hhi hh
      · rename_i hc2
        exfalso
        rcases hc with ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h⟩
        · exact hc0 h
        · exact hc2 h
        · exact hRne h
termination_by hi.val - lo.val
decreasing_by all_goals scalar_tac

/-! ### The actions of a request that validates are distinct -/

theorem sortedBy_pairwise {α β} [LT α] [DecidableLT α] [StrictLT α] :
    ∀ {l : List (α × β)}, l.SortedBy Prod.fst → l.Pairwise (fun a b => a.1 < b.1)
  | [], _ => List.Pairwise.nil
  | _ :: _, h =>
    List.Pairwise.cons (fun y hy => List.sortedBy_implies_head_lt_tail h y hy)
      (sortedBy_pairwise (List.tail_sortedBy h))

/-- When `checkRequest` accepts a request, the actions of `cs` have distinct UIDs: the request
    validates, so some environment of `s` exists, and `validateWellFormed` holds in it. -/
theorem acts_distinct {s : Schema} {cs : CompiledSchema} (hcs : compileSchema s = .ok cs)
    {req : Request} (hc : Canonical (.record req.context)) (h : checkRequest cs req = true) :
    ∀ (i j : Nat) (hi : i < cs.acts.length) (hj : j < cs.acts.length),
      (cs.acts[i]).uid = (cs.acts[j]).uid → i = j := by
  obtain ⟨hwfS, -, hA⟩ := compileSchema_ok hcs
  have hv := (checkRequest_iff hcs hc).mp h
  have hany : s.environments.any (requestMatchesEnvironment · req) = true := by
    unfold validateRequest at hv
    split at hv
    · assumption
    · cases hv
  obtain ⟨env, henv, -⟩ := List.any_eq_true.mp hany
  unfold Schema.validateWellFormed at hwfS
  have hok := (forM_ok_iff _ _).mp hwfS env henv
  have hwfE := Cedar.Thm.env_validate_well_formed_is_sound hok
  have hwf : Map.WellFormed s.acts := by
    have := hwfE.2.1.1
    rwa [(Cedar.Thm.mem_environments henv).2.1] at this
  have hsrt := sortedBy_pairwise (Map.wf_iff_sorted.mp hwf)
  have hl := hA.length_eq
  rw [List.pairwise_iff_getElem] at hsrt
  have hu : ∀ (i : Nat) (hi : i < cs.acts.length),
      (cs.acts[i]).uid = (s.acts.toList[i]'(by omega)).1 := by
    intro i hi
    exact ((List.forall₂_iff_get.mp hA).2 i hi (by omega)).1
  intro i j hi hj e
  rw [hu i hi, hu j hj] at e
  rcases Nat.lt_trichotomy i j with hij | rfl | hij
  · exact absurd e (by have := hsrt i j (by omega) (by omega) hij; intro e'; rw [e'] at this; exact StrictLT.irreflexive _ this)
  · rfl
  · exact absurd e.symm (by have := hsrt j i (by omega) (by omega) hij; intro e'; rw [e'] at this; exact StrictLT.irreflexive _ this)

/-- `check_any` accepts a UID that is an instance of one of the entity nodes of the list. -/
theorem check_any_true (hplat : System.Platform.numBits = 64) {s : Schema} {cs : CompiledSchema}
    (hN : NodesR bf nodes cs.nodes) {is : List Nat} {ts : List EntityType}
    (he : EntNodes s cs.nodes is ts) {kis : alloc.vec.Vec Std.U32}
    (hk : kis.val.map (·.val) = is) {a : Std.U32} {u : EntityUID}
    (hu : OCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID u)) (toU32 a))
    (hany : is.any (chk cs · (.prim (.entityUID u))) = true) :
    schema.check_any st rq li wk bf nodes a kis ⦃ r => r = true ⦄ := by
  have hlen : kis.val.length = is.length := by simpa using congrArg List.length hk
  have hnode : ∀ (j : Nat) (hj : j < kis.val.length), ∃ t, cs.nodes[(kis.val[j]'hj).val]? =
      some (.entity t (eidsOf s t)) := by
    intro j hj
    have hf := (List.forall₂_iff_get.mp he).2 j (by omega) (by have := he.length_eq; omega)
    simp only [List.get_eq_getElem] at hf
    have hjk : is[j]'(by omega) = (kis.val[j]'hj).val := by
      have := congrArg (fun l => l[j]?) hk
      simp only [List.getElem?_map, List.getElem?_eq_getElem hj,
        List.getElem?_eq_getElem (show j < is.length by omega), Option.map_some, Option.some.injEq] at this
      exact this.symm
    rw [hjk] at hf
    exact ⟨_, hf⟩
  unfold schema.check_any
  obtain ⟨i0, hi0, hchk⟩ := List.any_eq_true.mp hany
  obtain ⟨j0, hj0, hj0e⟩ := List.mem_iff_getElem.mp hi0
  have hj0k : j0 < kis.val.length := by omega
  have hc0 : (kis.val[j0]'hj0k).val = i0 := by
    have := congrArg (fun l => l[j0]?) hk
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj0k,
      List.getElem?_eq_getElem hj0, Option.map_some, Option.some.injEq] at this
    rw [← hj0e]; exact this
  obtain ⟨t0, ht0⟩ := hnode j0 hj0k
  rw [hc0] at ht0
  have hd : Den s cs.nodes i0 (.entity t0) := .entity ht0
  have hI : instanceOfType (.prim (.entityUID u)) (.entity t0) s = true := by
    rw [← chk_correct hd (by simp [Canonical])]; exact hchk
  have hT : ∀ c, c ∈ kis.val → ∃ b, schema.check_value st rq li wk bf nodes a c = Result.ok b := by
    intro c hc
    obtain ⟨j, hj, hje⟩ := List.mem_iff_getElem.mp hc
    obtain ⟨t, ht⟩ := hnode j hj
    rw [hje] at ht
    obtain ⟨x, hx, hxy⟩ := NodesR.get' hN ht
    cases x <;> simp only [NodeR] at hxy
    exact check_value_entity_total st rq li wk bf nodes hplat hx hu
  refine check_any_loop_true st rq li wk bf nodes 0#usize hT j0 (by simp)
    (kis.val[j0]'hj0k) (List.getElem?_eq_getElem hj0k) ?_
  have hd' : Den s cs.nodes (kis.val[j0]'hj0k).val (.entity t0) := by rw [hc0]; exact hd
  exact check_value_complete st rq li wk bf nodes hplat hN ((kis.val[j0]'hj0k).val + 1)
    (kis.val[j0]'hj0k) (by omega) a (.prim (.entityUID u)) (.entity t0) hd' hu
    (by simp [Canonical]) hI

/-- The order of the actions the kernel searches (`order`) is the order `cedarc` writes
    (`actionOrder`). -/
def OrderR (ks : schema.KSchema) (cs : CompiledSchema) : Prop :=
  ks.order.val.map (·.val) = actionOrder cs.acts

/-- **The request check is complete.** If the Lean checker accepts the request, `check_request`
    accepts the packed request. -/
theorem check_request_complete (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs)
    {req : Request} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    (hc : Canonical (.record req.context))
    (h : checkRequest cs req = true) :
    schema.check_request ks st rq li wk vars = Result.ok true := by
  suffices H : schema.check_request ks st rq li wk vars ⦃ r => r = true ⦄ by
    obtain ⟨r, hr, hrt⟩ := of_spec H; rw [hr, hrt]
  obtain ⟨-, -, hA⟩ := compileSchema_ok hcs
  have hdist := acts_distinct hcs hc h
  -- the action that accepts
  unfold checkRequest at h
  obtain ⟨a, hamem, hacc⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, beq_iff_eq] at hacc
  obtain ⟨⟨⟨hua, hpr⟩, hrs⟩, hctx⟩ := hacc
  obtain ⟨p, hp, hpa⟩ := List.mem_iff_getElem.mp hamem
  have hlA := hA.length_eq
  have hlK := hK.2.2.length_eq
  have hlal : ks.acts.length = ks.acts.val.length := rfl
  have hlol : ks.order.length = ks.order.val.length := rfl
  -- the key of the request's action
  unfold schema.check_request
  step as ⟨sa, hsa⟩
  step as ⟨o, ho⟩
  subst hsa
  have hRa := (hR.action st li wk).mcorr
  step with uid_key_at st rq li wk hplat vars.action o req.action ho hRa as ⟨ko, kl, hKA⟩
  have hgetD : ∀ (x : Nat) (hx : x < cs.acts.length), cs.acts.getD x default = cs.acts[x] := by
    intro x hx; simp [List.getElem?_eq_getElem hx]
  -- the key of the action x
  let K : Nat → List UInt8 := fun x => ukb (cs.acts.getD x default).uid
  have hKa : ∀ (x : Nat) (hx : x < ks.acts.length), SpR ks.bytes (ks.acts.val[x]'hx).key (K x) := by
    intro x hx
    have hr := (List.forall₂_iff_get.mp hK.2.2).2 x hx (by omega)
    simp only [List.get_eq_getElem] at hr
    show SpR _ _ (ukb (cs.acts.getD x default).uid)
    rw [hgetD x (by omega)]
    exact hr.2.1
  -- the order
  have hOl : ks.order.val.length = (actionOrder cs.acts).length := by
    simpa using congrArg List.length hO
  have hlen' : (actionOrder cs.acts).length = cs.acts.length := by
    simpa using (actionOrder_perm cs.acts).length_eq
  have hOq : ∀ (q : Nat) (hq : q < ks.order.length), (ks.order.val[q]'hq).val =
      (actionOrder cs.acts)[q]'(by rw [← hOl]; exact hq) := by
    intro q hq
    have := congrArg (fun l => l[q]?) hO
    simp only [List.getElem?_map] at this
    rw [List.getElem?_eq_getElem hq, List.getElem?_eq_getElem (by rw [← hOl]; exact hq)] at this
    simpa using this
  have hmemO : ∀ x, x ∈ actionOrder cs.acts ↔ x < cs.acts.length := by
    intro x
    rw [(actionOrder_perm cs.acts).mem_iff, List.mem_range]
  have hord : ∀ (q : Nat) (hq : q < ks.order.length), (ks.order.val[q]'hq).val < ks.acts.length := by
    intro q hq
    rw [hOq q hq]
    have := (hmemO _).mp (List.getElem_mem (l := actionOrder cs.acts) (by rw [← hOl]; exact hq))
    omega
  have hsorted : ∀ (q1 q2 : Nat) (h1 : q1 < ks.order.length) (h2 : q2 < ks.order.length), q1 < q2 →
      keyLe (K (ks.order.val[q1]'h1).val) (K (ks.order.val[q2]'h2).val) = true := by
    intro q1 q2 h1 h2 hlt
    have := List.pairwise_iff_getElem.mp (actionOrder_pairwise cs.acts) q1 q2
      (by rw [← hOl]; exact h1) (by rw [← hOl]; exact h2) hlt
    rw [hOq q1 h1, hOq q2 h2]
    exact this
  have hnodup : (actionOrder cs.acts).Nodup :=
    (actionOrder_perm cs.acts).nodup_iff.mpr (List.nodup_range)
  have hinj : ∀ (q1 q2 : Nat) (h1 : q1 < ks.order.length) (h2 : q2 < ks.order.length),
      K (ks.order.val[q1]'h1).val = K (ks.order.val[q2]'h2).val → q1 = q2 := by
    intro q1 q2 h1 h2 hk
    have hx1 := hord q1 h1
    have hx2 := hord q2 h2
    have hr1 := (List.forall₂_iff_get.mp hK.2.2).2 (ks.order.val[q1]'h1).val hx1 (by omega)
    have hr2 := (List.forall₂_iff_get.mp hK.2.2).2 (ks.order.val[q2]'h2).val hx2 (by omega)
    simp only [List.get_eq_getElem] at hr1 hr2
    have hk' : ukb (cs.acts[(ks.order.val[q1]'h1).val]'(by omega)).uid =
        ukb (cs.acts[(ks.order.val[q2]'h2).val]'(by omega)).uid := by
      have e1 := hgetD (ks.order.val[q1]'h1).val (by omega)
      have e2 := hgetD (ks.order.val[q2]'h2).val (by omega)
      simp only [K] at hk
      rw [e1, e2] at hk; exact hk
    have hu := uid_of_key hr1.1 hr2.1 hk'
    have hxx := hdist _ _ (by omega) (by omega) hu
    rw [hOq q1 h1, hOq q2 h2] at hxx
    have := (hnodup.getElem_inj_iff).mp hxx
    exact this
  -- the action that accepts, in the order
  have hpr' : p ∈ actionOrder cs.acts := (hmemO p).mpr hp
  obtain ⟨qs, hqs', hqse⟩ := List.mem_iff_getElem.mp hpr'
  have hqs : qs < ks.order.length := by omega
  have hqsp : (ks.order.val[qs]'hqs).val = p := by rw [hOq qs hqs]; exact hqse
  have hqR : K (ks.order.val[qs]'hqs).val = vbytes (segOf st rq li wk vars.action) ko.val kl.val := by
    rw [hqsp]
    simp only [K]
    rw [hgetD p hp, hpa, hua]
    exact hKA.2.symm
  have hgood : ∀ act : schema.SAction, ks.acts.val[(ks.order.val[qs]'hqs).val]? = some act →
      schema.check_any st rq li wk ks.bytes ks.nodes vars.principal act.principals ⦃
        r => r = true ⦄ ∧
      schema.check_any st rq li wk ks.bytes ks.nodes vars.resource act.resources ⦃
        r => r = true ⦄ ∧
      schema.check_value st rq li wk ks.bytes ks.nodes vars.context act.context ⦃
        r => r = true ⦄ := by
    intro act hact
    rw [hqsp] at hact
    have hpk : p < ks.acts.val.length := by omega
    have hr := (List.forall₂_iff_get.mp hK.2.2).2 p hpk hp
    simp only [List.get_eq_getElem] at hr
    have hacte : ks.acts.val[p] = act := (List.getElem?_eq_some_iff.mp hact).2
    rw [hacte, hpa] at hr
    obtain ⟨-, -, -, hprE, hrsE, hcxE⟩ := hr
    have hrel := (List.forall₂_iff_get.mp hA).2 p hp (by omega)
    simp only [List.get_eq_getElem, hpa] at hrel
    obtain ⟨-, -, hpN, hrN, hcD, -⟩ := hrel
    refine ⟨?_, ?_, ?_⟩
    · exact check_any_true st rq li wk ks.bytes ks.nodes hplat hK.1 hpN hprE
        (hR.principal st li wk) hpr
    · exact check_any_true st rq li wk ks.bytes ks.nodes hplat hK.1 hrN hrsE
        (hR.resource st li wk) hrs
    · have hcO := hR.context st li wk
      rw [erase_of_canonical _ hc] at hcO
      have hI : instanceOfType (.record req.context) (.record (s.acts.toList[p]'(by omega)).2.context) s =
          true := by
        rw [← chk_correct hcD hc]; exact hctx
      exact check_value_complete st rq li wk ks.bytes ks.nodes hplat hK.1 (act.context.val + 1)
        act.context (by omega) vars.context _ _ (hcxE ▸ hcD) hcO hc hI
  exact check_request_loop_true st rq li wk ks.bytes ks.nodes K hKA.1 hKa hord hsorted hinj qs hqs
    hqR hgood 0#usize (alloc.vec.Vec.len ks.order) (by simp) (by simp [alloc.vec.Vec.len]; omega)
    (by simp [alloc.vec.Vec.len])

/-! ### The loops of `check_entities` -/

/-- The first match of a Lean `find?`, as an index of the related kernel list. -/
theorem find?_first {α β} {R : α → β → Prop} {ks : List α} {ls : List β}
    (hR : List.Forall₂ R ks ls) {P : α → Prop} {q : β → Bool}
    (hpq : ∀ k l, R k l → (P k ↔ q l = true)) {e : β} (he : ls.find? q = some e) :
    ∃ (y : Nat) (hy : y < ks.length), P ks[y] ∧ (∀ z (hz : z < y), ¬ P (ks[z]'(by omega))) ∧
      ∃ (hy' : y < ls.length), ls[y] = e ∧ R ks[y] ls[y] := by
  have hl := hR.length_eq
  have hr : ∀ z (h1 : z < ks.length) (h2 : z < ls.length), R ks[z] ls[z] :=
    fun z h1 h2 => (List.forall₂_iff_get.mp hR).2 z h1 h2
  obtain ⟨hq, y, hy, hye, hb⟩ := List.find?_eq_some_iff_getElem.mp he
  refine ⟨y, by omega, (hpq _ _ (hr y (by omega) hy)).mpr (by rw [hye]; exact hq),
    fun z hz hP => ?_, hy, hye, hr y (by omega) hy⟩
  have := hb z hz
  have hq' := (hpq _ _ (hr z (by omega) (by omega))).mp hP
  rw [hq'] at this
  simp at this

theorem find?_none {α β} {R : α → β → Prop} {ks : List α} {ls : List β}
    (hR : List.Forall₂ R ks ls) {P : α → Prop} {q : β → Bool}
    (hpq : ∀ k l, R k l → (P k ↔ q l = true)) (he : ls.find? q = none) :
    ∀ z (hz : z < ks.length), ¬ P ks[z] := by
  have hl := hR.length_eq
  intro z hz hP
  have hr := (List.forall₂_iff_get.mp hR).2 z hz (by omega)
  simp only [List.get_eq_getElem] at hr
  have := (hpq _ _ hr).mp hP
  rw [List.find?_eq_none] at he
  have := he _ (List.getElem_mem (l := ls) (show z < ls.length by omega))
  simp_all

theorem find_entry_loop_some {ets : alloc.vec.Vec schema.SEntry} {bf s : alloc.vec.Vec Std.U8}
    {ko kl : Std.Usize} (x : Std.Usize) (y : Nat) (hxy : x.val ≤ y) (e : schema.SEntry)
    (hy : ets.val[y]? = some e) (hye : schema.key_starts s ko kl bf e.tyk = Result.ok true)
    (hbef : ∀ z e', x.val ≤ z → z < y → ets.val[z]? = some e' →
      schema.key_starts s ko kl bf e'.tyk = Result.ok false) :
    schema.find_entry_loop ets bf s ko kl x ⦃ r => ∃ y' : Std.Usize, r = some y' ∧ y'.val = y ⦄ := by
  have hyl : y < ets.length := (List.getElem?_eq_some_iff.mp hy).1
  have hfl := ets.property
  unfold schema.find_entry_loop
  dsimp only
  split
  swap
  · exfalso; scalar_tac
  · step as ⟨s1, hs1⟩
    have hs1' : ets.val[x.val]? = some s1 := by
      rw [hs1]; exact List.getElem?_eq_getElem (by scalar_tac)
    by_cases hxy' : x.val = y
    · rw [hxy'] at hs1'
      rw [hy] at hs1'
      cases hs1'
      rw [hye]
      simp only [Std.bind_ok, ↓reduceIte, WP.spec_ok]
      exact ⟨x, rfl, hxy'⟩
    · have := hbef x.val s1 (le_refl _) (by omega) hs1'
      rw [this]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      step as ⟨x1, hx1⟩
      exact find_entry_loop_some x1 y (by scalar_tac) e hy hye
        (fun z e' h1 h2 h3 => hbef z e' (by scalar_tac) h2 h3)
termination_by ets.length - x.val
decreasing_by scalar_tac

theorem find_entry_loop_none {ets : alloc.vec.Vec schema.SEntry} {bf s : alloc.vec.Vec Std.U8}
    {ko kl : Std.Usize} (x : Std.Usize)
    (hall : ∀ z e', x.val ≤ z → ets.val[z]? = some e' →
      schema.key_starts s ko kl bf e'.tyk = Result.ok false) :
    schema.find_entry_loop ets bf s ko kl x ⦃ r => r = none ⦄ := by
  have hfl := ets.property
  unfold schema.find_entry_loop
  dsimp only
  split
  · step as ⟨s1, hs1⟩
    have hs1' : ets.val[x.val]? = some s1 := by
      rw [hs1]; exact List.getElem?_eq_getElem (by scalar_tac)
    rw [hall x.val s1 (le_refl _) hs1']
    simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
    step as ⟨x1, hx1⟩
    exact find_entry_loop_none x1 (fun z e' h1 h2 => hall z e' (by scalar_tac) h2)
  · simp
termination_by ets.length - x.val
decreasing_by scalar_tac

theorem find_action_loop_some {acts : alloc.vec.Vec schema.SAction} {bf s : alloc.vec.Vec Std.U8}
    {ko kl : Std.Usize} (x : Std.Usize) (y : Nat) (hxy : x.val ≤ y) (e : schema.SAction)
    (hy : acts.val[y]? = some e) (hye : schema.key_is s ko kl bf e.key = Result.ok true)
    (hbef : ∀ z e', x.val ≤ z → z < y → acts.val[z]? = some e' →
      schema.key_is s ko kl bf e'.key = Result.ok false) :
    schema.find_action_loop acts bf s ko kl x ⦃ r => ∃ y' : Std.Usize, r = some y' ∧ y'.val = y ⦄ := by
  have hyl : y < acts.length := (List.getElem?_eq_some_iff.mp hy).1
  have hfl := acts.property
  unfold schema.find_action_loop
  dsimp only
  split
  swap
  · exfalso; scalar_tac
  · step as ⟨s1, hs1⟩
    have hs1' : acts.val[x.val]? = some s1 := by
      rw [hs1]; exact List.getElem?_eq_getElem (by scalar_tac)
    by_cases hxy' : x.val = y
    · rw [hxy'] at hs1'
      rw [hy] at hs1'
      cases hs1'
      rw [hye]
      simp only [Std.bind_ok, ↓reduceIte, WP.spec_ok]
      exact ⟨x, rfl, hxy'⟩
    · have := hbef x.val s1 (le_refl _) (by omega) hs1'
      rw [this]
      simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte]
      step as ⟨x1, hx1⟩
      exact find_action_loop_some x1 y (by scalar_tac) e hy hye
        (fun z e' h1 h2 h3 => hbef z e' (by scalar_tac) h2 h3)
termination_by acts.length - x.val
decreasing_by scalar_tac

theorem key_node_total (bf : alloc.vec.Vec Std.U8) (nodes : alloc.vec.Vec schema.SNode)
    (i : Std.U32) (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize) :
    schema.key_node bf nodes i s ko kl ⦃ _ => True ⦄ := by
  unfold schema.key_node
  step as ⟨i1, hi1⟩
  split
  · simp
  · step as ⟨i3, hi3⟩
    have hilt : i.val < nodes.length := by
      have : i1.val = i.val := by rw [hi1, U32.cast_Usize_val_eq]
      scalar_tac
    step as ⟨s1, hs1⟩
    cases s1 <;> first | exact key_ok_total _ _ _ _ _ _ | simp

theorem key_any_loop_true {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {is : alloc.vec.Vec Std.U32} {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} (j : Std.Usize)
    (j' : Nat) (hj : j.val ≤ j') (c : Std.U32) (hc : is.val[j']? = some c)
    (hcv : schema.key_node bf nodes c s ko kl ⦃ r => r = true ⦄) :
    schema.key_any_loop bf nodes is s ko kl j ⦃ r => r = true ⦄ := by
  have hj' : j' < is.length := (List.getElem?_eq_some_iff.mp hc).1
  have hfl := is.property
  unfold schema.key_any_loop
  dsimp only
  split
  swap
  · exfalso; scalar_tac
  · step as ⟨ci, hci⟩
    have hci' : is.val[j.val]? = some ci := by
      rw [hci]; exact List.getElem?_eq_getElem (by scalar_tac)
    obtain ⟨b, hb, -⟩ := of_spec (key_node_total bf nodes ci s ko kl)
    rw [hb]
    simp only [Std.bind_ok]
    split
    · simp
    · rename_i hbf
      step as ⟨j1, hj1⟩
      rcases Nat.eq_or_lt_of_le hj with e | e
      · exfalso
        apply hbf
        rw [← e] at hc
        rw [hci'] at hc
        cases hc
        obtain ⟨r, hr, hrt⟩ := of_spec hcv
        rw [hb] at hr
        exact (ok_inj hr).trans hrt
      · exact key_any_loop_true j1 j' (by scalar_tac) c hc hcv
termination_by is.length - j.val
decreasing_by scalar_tac

/-! ### The ancestors of an entry -/

/-- The key of the entry `c` of the index, as `key` returns it. -/
theorem index_key_ok {ix : index.SortedIndex} (hix : IxOK ix) {c : Std.Usize}
    (hc : c.val < N ix) :
    index.SortedIndex.key ix c ⦃ r => r.1.val = Index.st ix c.val ∧ r.2.val = klen ix c.val ⦄ :=
  Index.key_spec ix c (by have := hix.small; omega)

theorem ancestors_ok_loop_true {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {is : alloc.vec.Vec Std.U32} {hi : Std.Usize} (j : Std.Usize)
    (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix)
    (hE : ∀ j', j.val ≤ j' → j' < hi.val → ∀ ko kl : Std.Usize,
      ko.val = Index.st ix (anc ix j') → kl.val = klen ix (anc ix j') →
      schema.key_any_loop bf nodes is ix.keys ko kl 0#usize ⦃ r => r = true ⦄) :
    schema.ancestors_ok_loop bf nodes ix.keys ix.starts ix.fps ix.has_data ix.attrs ix.tags
      ix.anc_start ix.ancs is hi j ⦃ r => r = true ⦄ := by
  unfold schema.ancestors_ok_loop
  split
  · rename_i hlt
    have hj : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hj
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    step with hE j.val (le_refl _) hj ko kl (by rw [hk1, hc1]) (by rw [hk2, hc1]) as ⟨b, hb⟩
    split
    · step as ⟨j1, hj1⟩
      exact ancestors_ok_loop_true hix j1 (fun j' h1 h2 => hN j' (by scalar_tac) h2)
        (fun j' h1 h2 => hE j' (by scalar_tac) h2)
    · rename_i hbf; exact absurd hb hbf
  · simp
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem anc_run {ix : index.SortedIndex} (hix : IxOK ix) {i : Nat} (hi : i < N ix) {j : Nat}
    (h1 : Index.ast ix i ≤ j) (h2 : j < Index.ast ix (i + 1)) : anc ix j < N ix :=
  (hix.ancs_ok i hi j h1 h2).1

theorem ancestors_ok_true {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {is : alloc.vec.Vec Std.U32} (i : Std.Usize) (hi : i.val < N ix)
    (hE : ∀ j, Index.ast ix i.val ≤ j → j < Index.ast ix (i.val + 1) → ∀ ko kl : Std.Usize,
      ko.val = Index.st ix (anc ix j) → kl.val = klen ix (anc ix j) →
      schema.key_any_loop bf nodes is ix.keys ko kl 0#usize ⦃ r => r = true ⦄) :
    schema.ancestors_ok bf nodes ix i is ⦃ r => r = true ⦄ := by
  unfold schema.ancestors_ok
  step with Index.rd_at_spec ix.anc_start i as ⟨i1, hi1⟩
  step as ⟨lo, hlo⟩
  have hsm := hix.small
  have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
  step as ⟨i2, hi2⟩
  step with Index.rd_at_spec ix.anc_start i2 as ⟨i3, hi3⟩
  step as ⟨hi', hhi⟩
  have e2 : i2.val = i.val + 1 := by scalar_tac
  have elo : lo.val = Index.ast ix i.val := by
    rw [hlo, U32.cast_Usize_val_eq, hi1]; rfl
  have ehi : hi'.val = Index.ast ix (i.val + 1) := by
    rw [hhi, U32.cast_Usize_val_eq, hi3, e2]; rfl
  exact ancestors_ok_loop_true hix lo
    (fun j h1 h2 => anc_run hix hi (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2))
    (fun j h1 h2 => hE j (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2))

theorem ancestors_in_loop_true {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span} {hi : Std.Usize}
    (j : Std.Usize) (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix)
    (hE : ∀ j', j.val ≤ j' → j' < hi.val → ∀ ko kl : Std.Usize,
      ko.val = Index.st ix (anc ix j') → kl.val = klen ix (anc ix j') →
      schema.key_in_loop ix.keys ko kl bf ks 0#usize ⦃ r => r = true ⦄) :
    schema.ancestors_in_loop ix hi bf ks j ⦃ r => r = true ⦄ := by
  unfold schema.ancestors_in_loop
  split
  · rename_i hlt
    have hj : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hj
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    step with hE j.val (le_refl _) hj ko kl (by rw [hk1, hc1]) (by rw [hk2, hc1]) as ⟨b, hb⟩
    split
    · step as ⟨j1, hj1⟩
      exact ancestors_in_loop_true hix j1 (fun j' h1 h2 => hN j' (by scalar_tac) h2)
        (fun j' h1 h2 => hE j' (by scalar_tac) h2)
    · rename_i hbf; exact absurd hb hbf
  · simp
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem has_ancestor_loop_true {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {k : schema.Span} {hi : Std.Usize}
    (j : Std.Usize) (hN : ∀ j', j.val ≤ j' → j' < hi.val → anc ix j' < N ix)
    (j' : Nat) (hj : j.val ≤ j') (hj' : j' < hi.val)
    (hE : ∀ ko kl : Std.Usize, ko.val = Index.st ix (anc ix j') → kl.val = klen ix (anc ix j') →
      schema.key_is ix.keys ko kl bf k ⦃ r => r = true ⦄) :
    schema.has_ancestor_loop ix hi bf k j ⦃ r => r = true ⦄ := by
  unfold schema.has_ancestor_loop
  split
  swap
  · exfalso; scalar_tac
  · rename_i hlt
    have hjh : j.val < hi.val := by scalar_tac
    step with Index.rd_at_spec ix.ancs j as ⟨a, ha⟩
    step as ⟨i1, hi1⟩
    have hc1 : i1.val = anc ix j.val := by
      rw [hi1, U32.cast_Usize_val_eq, ha]; rfl
    have hNj := hN j.val (le_refl _) hjh
    step with index_key_ok hix (c := i1) (by omega) as ⟨ko, kl, hk1, hk2⟩
    obtain ⟨b, hb, -⟩ := key_is_eq ix.keys ko kl bf k
    rw [hb]
    simp only [Std.bind_ok]
    split
    · simp
    · rename_i hbf
      step as ⟨j1, hj1⟩
      rcases Nat.eq_or_lt_of_le hj with e | e
      · exfalso
        apply hbf
        subst e
        obtain ⟨r, hr, hrt⟩ := of_spec (hE ko kl (by rw [hk1, hc1]) (by rw [hk2, hc1]))
        rw [hb] at hr
        exact (ok_inj hr).trans hrt
      · exact has_ancestor_loop_true hix j1 (fun j'' h1 h2 => hN j'' (by scalar_tac) h2) j'
          (by scalar_tac) hj' hE
termination_by hi.val - j.val
decreasing_by scalar_tac

theorem ancestors_cover_loop_true {ix : index.SortedIndex} {lo hi : Std.Usize}
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span} (x : Std.Usize)
    (hcov : ∀ (x' : Nat) (k : schema.Span), x.val ≤ x' → ks.val[x']? = some k →
      schema.has_ancestor_loop ix hi bf k lo ⦃ r => r = true ⦄) :
    schema.ancestors_cover_loop ix lo hi bf ks x ⦃ r => r = true ⦄ := by
  have hfl := ks.property
  unfold schema.ancestors_cover_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨k, hk⟩
    have hk' : ks.val[x.val]? = some k := by
      rw [hk]; exact List.getElem?_eq_getElem (by scalar_tac)
    unfold schema.has_ancestor
    step with hcov x.val k (le_refl _) hk' as ⟨b, hb⟩
    split
    · step as ⟨x1, hx1⟩
      exact ancestors_cover_loop_true x1 (fun x' k' h1 h2 => hcov x' k' (by scalar_tac) h2)
    · rename_i hbf; exact absurd hb hbf
  · simp
termination_by ks.length - x.val
decreasing_by scalar_tac

theorem ancestors_are_true {ix : index.SortedIndex} (hix : IxOK ix)
    {bf : alloc.vec.Vec Std.U8} {ks : alloc.vec.Vec schema.Span} (i : Std.Usize)
    (hi : i.val < N ix)
    (hin : ∀ j, Index.ast ix i.val ≤ j → j < Index.ast ix (i.val + 1) → ∀ ko kl : Std.Usize,
      ko.val = Index.st ix (anc ix j) → kl.val = klen ix (anc ix j) →
      schema.key_in_loop ix.keys ko kl bf ks 0#usize ⦃ r => r = true ⦄)
    (hcov : ∀ (x' : Nat) (k : schema.Span), ks.val[x']? = some k →
      ∃ j, Index.ast ix i.val ≤ j ∧ j < Index.ast ix (i.val + 1) ∧ ∀ ko kl : Std.Usize,
        ko.val = Index.st ix (anc ix j) → kl.val = klen ix (anc ix j) →
        schema.key_is ix.keys ko kl bf k ⦃ r => r = true ⦄) :
    schema.ancestors_are ix i bf ks ⦃ r => r = true ⦄ := by
  unfold schema.ancestors_are
  step with Index.rd_at_spec ix.anc_start i as ⟨i1, hi1⟩
  step as ⟨lo, hlo⟩
  have hsm := hix.small
  have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
  step as ⟨i2, hi2⟩
  step with Index.rd_at_spec ix.anc_start i2 as ⟨i3, hi3⟩
  step as ⟨hi', hhi⟩
  have e2 : i2.val = i.val + 1 := by scalar_tac
  have elo : lo.val = Index.ast ix i.val := by
    rw [hlo, U32.cast_Usize_val_eq, hi1]; rfl
  have ehi : hi'.val = Index.ast ix (i.val + 1) := by
    rw [hhi, U32.cast_Usize_val_eq, hi3, e2]; rfl
  unfold schema.ancestors_in
  step with ancestors_in_loop_true hix lo
    (fun j h1 h2 => anc_run hix hi (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2))
    (fun j h1 h2 => hin j (by rw [← elo]; exact h1) (by rw [← ehi]; exact h2)) as ⟨b, hb⟩
  split
  · unfold schema.ancestors_cover
    refine ancestors_cover_loop_true 0#usize (fun x' k _ hk => ?_)
    obtain ⟨j, h1, h2, hj⟩ := hcov x' k hk
    exact has_ancestor_loop_true hix lo
      (fun j'' g1 g2 => anc_run hix hi (by rw [← elo]; exact g1) (by rw [← ehi]; exact g2)) j
      (by rw [elo]; exact h1) (by rw [ehi]; exact h2) hj
  · rename_i hbf; exact absurd hb hbf

theorem keyAt_of_kb {ix : index.SortedIndex} (hix : IxOK ix) {c : Nat} (hc : c < N ix)
    {u : EntityUID} (hk : kb ix c = ukb u) {ko kl : Std.Usize}
    (h1 : ko.val = Index.st ix c) (h2 : kl.val = klen ix c) : KeyAt ix.keys ko kl u := by
  refine ⟨?_, ?_⟩
  · rw [h1, h2]; exact Index.key_in_of hix.starts_mono hix.starts_end hc
  · rw [h1, h2]; exact hk

theorem key_node_true {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {i : Std.U32} {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize} {tyk : schema.Span}
    {ke : schema.SEids} (hn : nodes.val[i.val]? = some (.Entity tyk ke))
    (hk : schema.key_ok s ko kl bf tyk ke ⦃ r => r = true ⦄) :
    schema.key_node bf nodes i s ko kl ⦃ r => r = true ⦄ := by
  have hilt : i.val < nodes.length := (List.getElem?_eq_some_iff.mp hn).1
  unfold schema.key_node
  step as ⟨i1, hi1⟩
  split
  · exfalso
    have : i1.val = i.val := by rw [hi1, U32.cast_Usize_val_eq]
    scalar_tac
  · step as ⟨i3, hi3⟩
    step as ⟨s1, hs1⟩
    have hs1x : s1 = .Entity tyk ke := by
      have e3 : i3.val = i.val := by rw [hi3, U32.cast_Usize_val_eq]
      rw [hs1]
      have := (List.getElem?_eq_some_iff.mp hn).2
      simpa [e3] using this
    subst hs1x
    exact hk

/-- `key_any` accepts the key of a UID that is an instance of one of the entity nodes. -/
theorem key_any_true {bf : alloc.vec.Vec Std.U8} {nodes : alloc.vec.Vec schema.SNode}
    {s : Schema} {cs : CompiledSchema} (hN : NodesR bf nodes cs.nodes) {is : List Nat}
    {ts : List EntityType} (he : EntNodes s cs.nodes is ts) {kis : alloc.vec.Vec Std.U32}
    (hk : kis.val.map (·.val) = is) {s' : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    {u : EntityUID} (hK : KeyAt s' ko kl u)
    (hany : is.any (chk cs · (.prim (.entityUID u))) = true) :
    schema.key_any_loop bf nodes kis s' ko kl 0#usize ⦃ r => r = true ⦄ := by
  have hlen : kis.val.length = is.length := by simpa using congrArg List.length hk
  obtain ⟨i0, hi0, hchk⟩ := List.any_eq_true.mp hany
  obtain ⟨j0, hj0, hj0e⟩ := List.mem_iff_getElem.mp hi0
  have hj0k : j0 < kis.val.length := by omega
  have hc0 : (kis.val[j0]'hj0k).val = i0 := by
    have := congrArg (fun l => l[j0]?) hk
    simp only [List.getElem?_map, List.getElem?_eq_getElem hj0k,
      List.getElem?_eq_getElem hj0, Option.map_some, Option.some.injEq] at this
    rw [← hj0e]; exact this
  have hf := (List.forall₂_iff_get.mp he).2 j0 hj0 (by have := he.length_eq; omega)
  simp only [List.get_eq_getElem] at hf
  rw [hj0e] at hf
  obtain ⟨x, hx, hxy⟩ := NodesR.get' hN hf
  have hd : Den s cs.nodes i0 (.entity (ts[j0]'(by have := he.length_eq; omega))) := .entity hf
  have hI := chk_correct hd (by simp [Canonical] : Canonical (.prim (.entityUID u)))
  rw [hchk] at hI
  replace hI := hI.symm
  simp only [instanceOfType, instanceOfEntityType_eq, Bool.and_eq_true, beq_iff_eq] at hI
  cases x <;> simp only [NodeR] at hxy
  obtain ⟨hty, htyk, hE⟩ := hxy
  refine key_any_loop_true 0#usize j0 (by simp) (kis.val[j0]'hj0k)
    (List.getElem?_eq_getElem hj0k) ?_
  refine key_node_true (by rw [hc0]; exact hx) ?_
  exact key_ok_true hty htyk hE hK hI.1 hI.2

theorem count_rec' {kvs : List (Attr × Value)} {a : Std.U32}
    (hv : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 a)) {o : Std.Usize}
    (ho : o.val = a.val % 2^30) {c : Std.U32}
    (hc : o.val + 5 ≤ (segOf st rq li wk a).length →
      toU32 c = readU32 (toBytes (segOf st rq li wk a)) (o.val + 1)) : c.val = kvs.length := by
  have hcv := hv
  simp only [OCorr] at hcv
  obtain ⟨-, hb, hcnt, -, -⟩ := hcv
  simp only [Mem.off, Mem.size, seg_ofVecs, toU32_toNat, toBytes_size, Mem.count] at hb hcnt
  rw [← ho] at hb hcnt
  have := hc (by omega)
  rw [← hcnt, ← this, toU32_toNat]

theorem tags_ok_loop_true (hplat : System.Platform.numBits = 64) {t n : Std.U32}
    {s : alloc.vec.Vec Std.U8} {o : Std.Usize} (ho : o.val < 2^30)
    (hb : o.val + 5 + 8 * n.val ≤ s.length) (k : Std.U32)
    (hE : ∀ (k' : Nat) (va : Std.U32), k.val ≤ k' → k' < n.val →
      toU32 va = readU32 (toBytes s) (o.val + 5 + k' * 8 + 4) →
      schema.check_value st rq li wk bf nodes va t ⦃ r => r = true ⦄) :
    schema.tags_ok_loop st rq li wk bf nodes t n s o k ⦃ r => r = true ⦄ := by
  unfold schema.tags_ok_loop
  split
  · rename_i hk
    have hk' : k.val < n.val := by scalar_tac
    step with rec_field_spec hplat s o k ho as ⟨ka, va, hkv⟩
    obtain ⟨-, hva⟩ := hkv (by omega)
    step with hE k.val va (le_refl _) hk' hva as ⟨b, hb'⟩
    split
    · have hkmax : k.val + (1#u32).val ≤ Std.U32.max := by scalar_tac
      step as ⟨k1, hk1⟩
      exact tags_ok_loop_true hplat ho hb k1
        (fun k' va' h1 h2 h3 => hE k' va' (by scalar_tac) h2 h3)
    · rename_i hbf; exact absurd hb' hbf
  · simp
termination_by n.val - k.val
decreasing_by scalar_tac

theorem tags_ok_true (hplat : System.Platform.numBits = 64) {a t n : Std.U32}
    {kvs : List (Attr × Value)}
    (hv : OCorr (Mem.ofVecs st rq li wk) (.record (.mk kvs)) (toU32 a)) (hn : n.val = kvs.length)
    (hel : ∀ (va : Std.U32) (kv : Attr × Value), kv ∈ kvs →
      OCorr (Mem.ofVecs st rq li wk) kv.2 (toU32 va) →
      schema.check_value st rq li wk bf nodes va t ⦃ r => r = true ⦄) :
    schema.tags_ok st rq li wk bf nodes a t n ⦃ r => r = true ⦄ := by
  unfold schema.tags_ok
  step as ⟨sg, hsg⟩
  step as ⟨o, ho⟩
  subst hsg
  have hob : o.val < 2^30 := by rw [ho]; exact mod_lt30 a
  have hcv := hv
  simp only [OCorr] at hcv
  obtain ⟨-, hbd, hcnt, -, hflds⟩ := hcv
  obtain ⟨hlr, hfl1⟩ := OFields_iff.mp hflds
  simp only [Mem.off, size_ofVecs, toU32_toNat] at hbd
  rw [hcnt, ← ho] at hbd
  refine tags_ok_loop_true st rq li wk bf nodes hplat hob (by omega) 0#u32 ?_
  intro k' va _ hk' hva
  have hk : k' < kvs.length := by omega
  have hrf := recField_ofVecs st rq li wk a k'
  rw [← ho, ← hva] at hrf
  have hf1 := hfl1 k' hk
  rw [getElem_recFields _ _ _ (by rw [hlr]; exact hk), hrf] at hf1
  exact hel va kvs[k'] (List.getElem_mem hk) hf1.2

theorem keyIs_of_keyAt {s : alloc.vec.Vec Std.U8} {ko kl : Std.Usize}
    {bf : alloc.vec.Vec Std.U8} {u : EntityUID} {k : schema.Span} (hK : KeyAt s ko kl u)
    (hk : SpR bf k (ukb u)) : KeyIs s ko kl bf k := by
  have hl : kl.val = (ukb u).length := by
    have h := vbytes_len hK.1
    rw [hK.2] at h
    exact h.symm
  exact ⟨by rw [hk.len, hl], hK.1, hk.1, by rw [hK.2, hk.2]⟩

/-- The key of every entry of the index with entity data, and of every entry in its ancestor run,
    is the key bytes of a UID. -/
def KeysUid (ix : index.SortedIndex) : Prop :=
  ∀ i, i < N ix → hasData ix i = true → (∃ u, kb ix i = ukb u) ∧
    ∀ j, Index.ast ix i ≤ j → j < Index.ast ix (i + 1) → ∃ u, kb ix (anc ix j) = ukb u

theorem key_starts_cases (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize)
    (bf : alloc.vec.Vec Std.U8) (p : schema.Span) :
    schema.key_starts s ko kl bf p = Result.ok true ∨
      schema.key_starts s ko kl bf p = Result.ok false := by
  obtain ⟨b, hb, -⟩ := key_starts_eq s ko kl bf p
  rw [hb]; cases b <;> simp

theorem key_is_cases (s : alloc.vec.Vec Std.U8) (ko kl : Std.Usize)
    (bf : alloc.vec.Vec Std.U8) (p : schema.Span) :
    schema.key_is s ko kl bf p = Result.ok true ∨
      schema.key_is s ko kl bf p = Result.ok false := by
  obtain ⟨b, hb, -⟩ := key_is_eq s ko kl bf p
  rw [hb]; cases b <;> simp

/-- **One entity.** If the Lean checker accepts the entity `(u, d)`, `check_entity` accepts the
    entry `i` of the index that holds it. -/
theorem check_entity_complete (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es)
    (hkeys : KeysUid ix)
    {i : Std.Usize} (hi : i.val < N ix) (hd : hasData ix i.val = true) {u : EntityUID}
    {d : EntityData} (hku : kb ix i.val = ukb u) (hf : es.find? u = some d)
    (h : checkEntity cs u d = true) :
    schema.check_entity ks st rq li wk ix i ⦃ r => r = true ⦄ := by
  obtain ⟨-, hER, hAR⟩ := compileSchema_ok hcs
  obtain ⟨k, hk, hk', hfk, hat, htg, hanc'⟩ := hS.sound i.val hi hd u hku
  have hdk : ds[k] = d := by rw [hf] at hfk; exact (Option.some.inj hfk).symm
  have hEk := Forall₂.getElem' hE k hk' hk
  rw [hdk] at hEk
  obtain ⟨hca, hct⟩ := hcan u d hf
  have hA : OCorr (Mem.ofVecs st rq li wk) (.record d.attrs) (toU32 addrs[k].1) := by
    have := held (rq := rq) (li := li) (wk := wk) hEk.1; rwa [erase_of_canonical _ hca] at this
  have hT : OCorr (Mem.ofVecs st rq li wk) (.record d.tags) (toU32 addrs[k].2) := by
    have := held (rq := rq) (li := li) (wk := wk) hEk.2; rwa [erase_of_canonical _ hct] at this
  have hsmall := hix.small
  have hTu : (utf8 (encName u.ty)).length < 2^32 :=
    utf8_ty_lt (hku ▸ IndexBuild.kb_length_lt ix i.val)
  unfold schema.check_entity
  step with index_key_ok hix (c := i) hi as ⟨ko, kl, hko, hkl⟩
  have hKA : KeyAt ix.keys ko kl u := keyAt_of_kb hix hi hku hko hkl
  step with Index.rd_at_spec ix.attrs i as ⟨at', hat'⟩
  rw [hat] at hat'
  subst hat'
  step with Index.rd_at_spec ix.tags i as ⟨tg, htg'⟩
  rw [htg] at htg'
  subst htg'
  step as ⟨sv, hsv⟩
  subst hsv
  step as ⟨i1, hi1⟩
  have hob1 : i1.val < 2^30 := by rw [hi1]; exact mod_lt30 _
  step with count_spec _ i1 hob1 as ⟨nt, hnt⟩
  have hnt' : nt.val = d.tags.toList.length := count_rec' st rq li wk hT hi1 hnt
  have hpq : ∀ (en : schema.SEntry) (e : Cedarc.Schema.EntityEntry), EntryR ks.bytes en e →
      (schema.key_starts ix.keys ko kl ks.bytes en.tyk = Result.ok true ↔
        (e.ety == u.ty) = true) := by
    intro en e hr
    obtain ⟨b, hb, -⟩ := key_starts_eq ix.keys ko kl ks.bytes en.tyk
    rw [hb, beq_iff_eq]
    rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
    rw [key_starts_uid hr.1 hr.2.1 hTu hKA.1 hKA.2 hb]
    exact eq_comm
  unfold checkEntity at h
  cases hfe : cs.ets.find? (·.ety == u.ty) with
  | some e =>
    rw [hfe] at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨⟨hok, hchkA⟩, hancs⟩, htagsC⟩ := h
    obtain ⟨y, hy, hPy, hbef, hy', hye, hRy⟩ :=
      find?_first (P := fun en : schema.SEntry =>
        schema.key_starts ix.keys ko kl ks.bytes en.tyk = Result.ok true) hK.2.1 hpq hfe
    have hfalse : ∀ z (e' : schema.SEntry), z < y → ks.ets.val[z]? = some e' →
        schema.key_starts ix.keys ko kl ks.bytes e'.tyk = Result.ok false := by
      intro z e' hz he'
      have hze : ks.ets.val[z]'(by omega) = e' := (List.getElem?_eq_some_iff.mp he').2
      rcases key_starts_cases ix.keys ko kl ks.bytes e'.tyk with h1 | h1
      · exfalso; apply hbef z hz; rw [hze]; exact h1
      · exact h1
    step with find_entry_loop_some (bf := ks.bytes) 0#usize y (by simp) (ks.ets.val[y]'hy)
      (List.getElem?_eq_getElem hy) hPy (fun z e' _ hz he' => hfalse z e' hz he') as ⟨o, y', ho, hy'v⟩
    subst ho
    dsimp only
    have hyl : y'.val < ks.ets.length := by rw [hy'v]; exact hy
    step as ⟨en, hen⟩
    have hen' : en = ks.ets.val[y]'hy := by rw [hen]; simp only [hy'v]
    obtain ⟨p, hp, hrel⟩ := forall₂_get hER (List.getElem?_eq_getElem hy')
    rw [hye] at hrel hRy
    rw [← hen'] at hRy
    obtain ⟨hety, htyk, hEids, hattrs, hancs_eq, htags_eq⟩ := hRy
    obtain ⟨hpe, -, hDa, hEN, hTR⟩ := hrel
    have hty_eq : e.ety = u.ty := by
      have := List.find?_some hfe; simpa using this
    step with key_ok_true hety htyk hEids hKA hty_eq.symm hok as ⟨b, hb⟩
    split
    swap
    · rename_i hbf; exact absurd hb hbf
    have hI : instanceOfType (.record d.attrs) (.record p.2.attrs) s = true := by
      rw [← chk_correct hDa hca]; exact hchkA
    step with check_value_complete st rq li wk ks.bytes ks.nodes hplat hK.1 (en.attrs.val + 1)
      en.attrs (by omega) addrs[k].1 (.record d.attrs) (.record p.2.attrs)
      (by rw [hattrs]; exact hDa) hA hca hI as ⟨b1, hb1⟩
    split
    swap
    · rename_i hbf; exact absurd hb1 hbf
    -- the ancestors
    have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
    have hancE : ∀ j, Index.ast ix i.val ≤ j → j < Index.ast ix (i.val + 1) →
        ∀ ko' kl' : Std.Usize, ko'.val = Index.st ix (anc ix j) →
        kl'.val = klen ix (anc ix j) →
        schema.key_any_loop ks.bytes ks.nodes en.ancestors ix.keys ko' kl' 0#usize ⦃
          r => r = true ⦄ := by
      intro j h1 h2 ko' kl' hk1 hk2
      obtain ⟨ua, hua⟩ := (hkeys i.val hi hd).2 j h1 h2
      have hmem : ua ∈ d.ancestors := by
        rw [← hdk]; exact (hanc' ua).mpr ⟨j, h1, h2, hua⟩
      have hany := (List.all_eq_true.mp hancs) ua ((Set.mem_elts_iff_mem_set _ _).mpr hmem)
      exact key_any_true hK.1 hEN hancs_eq (keyAt_of_kb hix (anc_run hix hi h1 h2) hua hk1 hk2)
        hany
    step with ancestors_ok_true hix i hi hancE as ⟨b2, hb2⟩
    split
    swap
    · rename_i hbf; exact absurd hb2 hbf
    cases hent : en.tags with
    | none =>
      have hnone : e.tags = none := by rw [← htags_eq, hent]; rfl
      rw [hnone] at htagsC
      dsimp only at htagsC ⊢
      rw [WP.spec_ok]
      simp only [decide_eq_true_eq]
      have h0 : nt.val = 0 := by
        rw [hnt']; simpa using htagsC
      exact UScalar.eq_of_val_eq (by simpa using h0)
    | some t =>
      have hsome : e.tags = some t.val := by rw [← htags_eq, hent]; rfl
      rw [hsome] at htagsC hTR
      dsimp only at htagsC ⊢
      cases hptags : p.2.tags? with
      | none => rw [hptags] at hTR; exact hTR.elim
      | some ty =>
        rw [hptags] at hTR
        have hDt : Den s cs.nodes t.val ty := hTR
        refine tags_ok_true st rq li wk ks.bytes ks.nodes hplat hT hnt' ?_
        intro va kv hkv hcv
        have hcf : CanonicalFields d.tags.toList := hct.2
        have hc' := (List.all_eq_true.mp htagsC) kv hkv
        have hcan' := CanonicalFields_iff.mp hcf kv hkv
        have hI : instanceOfType kv.2 ty s = true := by
          rw [← chk_correct hDt hcan']; exact hc'
        exact check_value_complete st rq li wk ks.bytes ks.nodes hplat hK.1 (t.val + 1) t
          (by omega) va kv.2 ty hDt hcv hcan' hI
  | none =>
    rw [hfe] at h
    dsimp only at h
    simp only [Bool.and_eq_true] at h
    obtain ⟨⟨hattrsE, htagsE⟩, hact⟩ := h
    have hall : ∀ z (e' : schema.SEntry), (0#usize).val ≤ z → ks.ets.val[z]? = some e' →
        schema.key_starts ix.keys ko kl ks.bytes e'.tyk = Result.ok false := by
      intro z e' _ he'
      have hz : z < ks.ets.val.length := (List.getElem?_eq_some_iff.mp he').1
      have hnp := find?_none (P := fun en : schema.SEntry =>
        schema.key_starts ix.keys ko kl ks.bytes en.tyk = Result.ok true) hK.2.1 hpq hfe z hz
      have he'e : ks.ets.val[z] = e' := (List.getElem?_eq_some_iff.mp he').2
      rcases key_starts_cases ix.keys ko kl ks.bytes e'.tyk with h1 | h1
      · exfalso; apply hnp; rw [he'e]; exact h1
      · exact h1
    step with find_entry_loop_none (bf := ks.bytes) 0#usize hall as ⟨o, ho⟩
    subst ho
    dsimp only
    step as ⟨v1, hv1⟩
    subst hv1
    step as ⟨i2, hi2⟩
    have hob2 : i2.val < 2^30 := by rw [hi2]; exact mod_lt30 _
    step with count_spec _ i2 hob2 as ⟨i3, hi3⟩
    have hna : i3.val = d.attrs.toList.length := count_rec' st rq li wk hA hi2 hi3
    have hna0 : i3 = 0#u32 := UScalar.eq_of_val_eq (by rw [hna]; simpa using hattrsE)
    have hnt0 : nt = 0#u32 := UScalar.eq_of_val_eq (by rw [hnt']; simpa using htagsE)
    simp only [hna0, hnt0, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    have hpqa : ∀ (ka : schema.SAction) (a : Cedarc.Schema.ActionEntry), ActR ks.bytes ka a →
        (schema.key_is ix.keys ko kl ks.bytes ka.key = Result.ok true ↔ (a.uid == u) = true) := by
      intro ka a hr
      obtain ⟨b, hb, -⟩ := key_is_eq ix.keys ko kl ks.bytes ka.key
      rw [hb, beq_iff_eq]
      rw [show (Result.ok b = Result.ok true) ↔ b = true by simp]
      rw [key_is_uid hTu hr.1 hr.2.1 hKA.1 hKA.2 hb]
      exact eq_comm
    cases hfa : cs.acts.find? (·.uid == u) with
    | none => rw [hfa] at hact; simp at hact
    | some a =>
      rw [hfa] at hact
      dsimp only at hact
      have hanc_eq : d.ancestors.toList = a.ancestors := by simpa using hact
      obtain ⟨x, hx, hPx, hbefx, hx', hxe, hRx⟩ :=
        find?_first (P := fun ka : schema.SAction =>
          schema.key_is ix.keys ko kl ks.bytes ka.key = Result.ok true) hK.2.2 hpqa hfa
      have hfalse : ∀ z (e' : schema.SAction), z < x → ks.acts.val[z]? = some e' →
          schema.key_is ix.keys ko kl ks.bytes e'.key = Result.ok false := by
        intro z e' hz he'
        have hze : ks.acts.val[z]'(by omega) = e' := (List.getElem?_eq_some_iff.mp he').2
        rcases key_is_cases ix.keys ko kl ks.bytes e'.key with h1 | h1
        · exfalso; apply hbefx z hz; rw [hze]; exact h1
        · exact h1
      step with find_action_loop_some (bf := ks.bytes) 0#usize x (by simp) (ks.acts.val[x]'hx)
        (List.getElem?_eq_getElem hx) hPx (fun z e' _ hz he' => hfalse z e' hz he')
        as ⟨o1, x', ho1, hx'v⟩
      subst ho1
      dsimp only
      have hxl : x'.val < ks.acts.length := by rw [hx'v]; exact hx
      step as ⟨act, hact'⟩
      have hact'' : act = ks.acts.val[x]'hx := by rw [hact']; simp only [hx'v]
      rw [hxe] at hRx
      rw [← hact''] at hRx
      obtain ⟨-, -, hAanc, -, -, -⟩ := hRx
      have hal := hAanc.length_eq
      refine ancestors_are_true hix i hi ?_ ?_
      · intro j h1 h2 ko' kl' hk1 hk2
        obtain ⟨ua, hua⟩ := (hkeys i.val hi hd).2 j h1 h2
        have hmem : ua ∈ d.ancestors := by
          rw [← hdk]; exact (hanc' ua).mpr ⟨j, h1, h2, hua⟩
        have hmem' : ua ∈ a.ancestors := by
          rw [← hanc_eq]; exact (Set.mem_elts_iff_mem_set _ _).mpr hmem
        obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.mp hmem'
        have hrq := (List.forall₂_iff_get.mp hAanc).2 q (by omega) hq
        simp only [List.get_eq_getElem, hqe] at hrq
        have hKI : KeyIs ix.keys ko' kl' ks.bytes (act.ancestors.val[q]'(by omega)) :=
          keyIs_of_keyAt (keyAt_of_kb hix (anc_run hix hi h1 h2) hua hk1 hk2) hrq.1
        have hqlt : q < act.ancestors.length := by
          show q < act.ancestors.val.length; omega
        exact key_in_loop_true 0#usize q (by simp) hqlt hKI
      · intro x' k hk
        have hxl' : x' < act.ancestors.val.length := (List.getElem?_eq_some_iff.mp hk).1
        have hke : act.ancestors.val[x'] = k := (List.getElem?_eq_some_iff.mp hk).2
        have hrq := (List.forall₂_iff_get.mp hAanc).2 x' hxl' (by omega)
        simp only [List.get_eq_getElem, hke] at hrq
        have hmem' : a.ancestors[x']'(by omega) ∈ d.ancestors := by
          have : a.ancestors[x']'(by omega) ∈ d.ancestors.toList := by
            rw [hanc_eq]; exact List.getElem_mem _
          exact (Set.mem_elts_iff_mem_set _ _).mp this
        obtain ⟨j, h1, h2, hj⟩ := (hanc' _).mp (by rw [hdk]; exact hmem')
        refine ⟨j, h1, h2, fun ko' kl' hk1 hk2 => ?_⟩
        have hKA' := keyAt_of_kb hix (anc_run hix hi h1 h2) hj hk1 hk2
        obtain ⟨b, hb, hP⟩ := key_is_eq ix.keys ko' kl' ks.bytes k
        rw [hb]; simp only [WP.spec_ok]
        exact hP.mpr (keyIs_of_keyAt hKA' hrq.1)

theorem entries_ok_loop_true {ks : schema.KSchema} {ix : index.SortedIndex} {n : Std.Usize}
    (hE : ∀ i' : Std.Usize, i'.val < n.val → ix.has_data.val.getD i'.val false = true →
      schema.check_entity ks st rq li wk ix i' ⦃ r => r = true ⦄) (i : Std.Usize) :
    schema.entries_ok_loop ks st rq li wk ix.keys ix.starts ix.fps ix.has_data ix.attrs
      ix.tags ix.anc_start ix.ancs n i ⦃ r => r = true ⦄ := by
  unfold schema.entries_ok_loop
  split
  · rename_i hlt
    have hlt' : i.val < n.val := by scalar_tac
    have h1v : (1#usize).val = 1 := rfl
    step with Index.flag_at_spec ix.has_data i as ⟨f, hf⟩
    have hmaxi : i.val + (1#usize).val ≤ Std.Usize.max := by scalar_tac
    split
    · rename_i hft
      step with hE i hlt' (by rw [← hf]; exact hft) as ⟨b, hb⟩
      split
      · step as ⟨i1, hi1⟩
        exact entries_ok_loop_true hE i1
      · rename_i hbf; exact absurd hb hbf
    · step as ⟨i1, hi1⟩
      exact entries_ok_loop_true hE i1
  · simp
termination_by n.val - i.val
decreasing_by all_goals (clear hf; scalar_tac)

theorem actions_present_loop_true {bf : alloc.vec.Vec Std.U8} {acts : alloc.vec.Vec schema.SAction}
    {ix : index.SortedIndex} (x : Std.Usize)
    (hE : ∀ (x' : Nat) (a : schema.SAction), x.val ≤ x' → acts.val[x']? = some a →
      ∃ j : Std.U32, index.SortedIndex.find ix bf a.key.o a.key.n = Result.ok (some j) ∧
        ix.has_data.val.getD j.val false = true) :
    schema.actions_present_loop bf acts ix x ⦃ r => r = true ⦄ := by
  have hfl := acts.property
  unfold schema.actions_present_loop
  dsimp only
  split
  · rename_i hlt
    step as ⟨a, ha⟩
    have ha' : acts.val[x.val]? = some a := by
      rw [ha]; exact List.getElem?_eq_getElem (by scalar_tac)
    obtain ⟨j, hj, hjd⟩ := hE x.val a (le_refl _) ha'
    rw [hj]
    simp only [Std.bind_ok]
    step as ⟨i1, hi1⟩
    step with Index.flag_at_spec ix.has_data i1 as ⟨f, hf⟩
    have hjv : i1.val = j.val := by rw [hi1, U32.cast_Usize_val_eq]
    split
    · step as ⟨x1, hx1⟩
      exact actions_present_loop_true x1 (fun x' a' h1 h2 => hE x' a' (by scalar_tac) h2)
    · rename_i hfl'
      exfalso; apply hfl'; rw [hf, hjv]; exact hjd
  · simp
termination_by acts.length - x.val
decreasing_by scalar_tac

end Value

/-- **The entity check is complete.** If the Lean checker accepts the entities the store
    holds, `check_entities` accepts the indexed store. `hkeys` (`KeysUid`): the key of every entry with
    data, and of every entry in its ancestor run, is the key of a UID. -/
theorem check_entities_complete (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hkeys : KeysUid ix)
    (h : Cedarc.Schema.checkEntities cs es = true) :
    schema.check_entities ks st ix = Result.ok true := by
  suffices H : schema.check_entities ks st ix ⦃ r => r = true ⦄ by
    obtain ⟨r, hr, hrt⟩ := of_spec H; rw [hr, hrt]
  simp only [Cedarc.Schema.checkEntities, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hall, hacts⟩ := h
  have hsmall := hix.small
  have hent : schema.entries_ok ks st (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) ix ⦃ r => r = true ⦄ := by
    unfold schema.entries_ok
    refine entries_ok_loop_true st (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) ?_ 0#usize
    intro i' hi' hd
    have hiN : i'.val < N ix := by simpa [N, alloc.vec.Vec.len] using hi'
    obtain ⟨u, hku⟩ := (hkeys i'.val hiN hd).1
    obtain ⟨k, hk, hk', hfk, -⟩ := hS.sound i'.val hiN hd u hku
    exact check_entity_complete st (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8)
      (alloc.vec.Vec.new Std.U8) hplat hcs hK hix hS hE hcan hkeys hiN hd hku hfk
      (hall (u, ds[k]) ((Map.in_list_iff_find?_some hwf).mpr hfk))
  have hact : schema.actions_present ks.bytes ks.acts ix ⦃ r => r = true ⦄ := by
    unfold schema.actions_present
    refine actions_present_loop_true 0#usize ?_
    intro x' a _ ha
    obtain ⟨y, hy, hr⟩ := forall₂_get hK.2.2 ha
    have hcont := hacts y (List.mem_of_getElem? hy)
    obtain ⟨d, hfd⟩ := Map.contains_iff_some_find?.mp hcont
    obtain ⟨i, hiN, hki, hdi⟩ := hS.complete y.uid d hfd
    have hkey := hr.2.1
    have h8 : 8 ≤ a.key.n.val := by
      rw [hkey.len]
      have h2 := Index.ukb_length y.uid
      omega
    obtain ⟨r, hrf, hP⟩ := of_spec (Index.find_spec ix hix ks.bytes a.key.o a.key.n hkey.1 h8)
    cases r with
    | none =>
      exfalso
      apply hP i hiN
      rw [hki]; exact hkey.2.symm
    | some j =>
      obtain ⟨hjN, hkj⟩ := hP
      have hkj' : kb ix j.val = kb ix i := by rw [hkj, hki]; exact hkey.2
      have hji : j.val = i := IndexBuild.kb_inj hix hjN hiN hkj'
      refine ⟨j, hrf, ?_⟩
      rw [hji]; exact hdi
  unfold schema.check_entities
  step with hent as ⟨b, hb⟩
  split
  · exact hact
  · rename_i hbf; exact absurd hb hbf


open KernelProofs.IndexBuild in
/-- The index `build_index` returns on a `KEntities` that holds the transitively closed entities
    `es` satisfies `KeysUid`: the keys of the entries with data are those of the entities, and
    those of their ancestor runs are keys of ancestors (`F.runs`). -/
theorem build_index_keys {fe : build_index.KEntities} {ix : index.SortedIndex}
    {es : Entities} {ds : List EntityData} {addrs : List (Std.U32 × Std.U32)}
    {us : List EntityUID} (h : build_index.build_index fe = Result.ok (core.result.Result.Ok ix))
    (hrel : KRel fe es ds addrs us) (htr : es.Transitive) : KeysUid ix := by
  obtain ⟨ks, ent, item_id, F⟩ := build_index_ok h
  have hok := F.ixok
  have hib : ∀ t, ib ks.buf ks.off t = ib fe.buf fe.off t := by intro t; rw [F.buf, F.off]
  let Gd : Nat → Nat → Prop := fun e x =>
    ∃ (he : e < ds.length), ∃ u ∈ (ds[e]'he).ancestors, kb ix x = ukb u
  have hpar : ∀ f (hf : f < fe.attrs.length), ∀ t, gv fe.pst f ≤ t → t < gv fe.pst (f + 1) →
      ∃ v ∈ (ds[f]'(by rw [hrel.len_ds]; exact hf)).ancestors, kb ix (gv item_id t) = ukb v := by
    intro f hf t ht1 ht2
    obtain ⟨-, -, hkb, -⟩ := F.pars f hf t ht1 ht2
    obtain ⟨v, hv, hvk⟩ := hrel.par_anc f hf t ht1 ht2
    exact ⟨v, hv, hkb.trans ((hib t).trans hvk)⟩
  have h1 : H1 Gd item_id fe.pst fe.attrs.length := by
    intro e he t ht1 ht2
    obtain ⟨v, hv, hk⟩ := hpar e he t ht1 ht2
    exact ⟨by rw [hrel.len_ds]; exact he, v, hv, hk⟩
  have h2 : H2 Gd ent item_id fe.pst fe.attrs.length := by
    intro e he p hp hG hpe t ht1 ht2
    obtain ⟨hed, u, hu, hku⟩ := hG
    have hE := (F.ents p (by rw [← F.ent_len]; exact hp)).ok rfl hpe
    have hkf : kb ix p = ukb (us[gv ent p]'(by rw [hrel.len_us]; exact hpe)) :=
      hE.key.trans ((hib _).trans (hrel.key _ hpe))
    have hu' : u = us[gv ent p]'(by rw [hrel.len_us]; exact hpe) :=
      ukb_inj (by rw [← hkf]; exact kb_length_lt ix p) (hku.symm.trans hkf)
    subst hu'
    have hsub := htr _ _ _ _ (hrel.find e he) (hrel.find _ hpe) hu
    obtain ⟨v, hv, hkv⟩ := hpar _ hpe t ht1 ht2
    exact ⟨hed, v, Cedar.Data.Set.mem_subset_mem hv hsub, hkv⟩
  intro i hi hd
  have hrow := F.ents i hi
  have hkl : gv ent i < fe.attrs.length := by
    by_contra hc
    rw [hrow.2 (by omega)] at hd; exact absurd hd (by simp)
  have hE := hrow.ok rfl hkl
  refine ⟨⟨_, hE.key.trans ((hib _).trans (hrel.key _ hkl))⟩, fun j hj1 hj2 => ?_⟩
  obtain ⟨hx, -, hed, u'', hu'', hk''⟩ := F.runs Gd h1 h2 i hi j hj1 hj2
  exact ⟨u'', hk''⟩

/-! ### Soundness and completeness -/

/-- **The request check is exact.** `check_request` accepts the packed request if and only if the
    Lean checker accepts the request (`check_request_sound`, `check_request_complete`). -/
theorem check_request_iff (st rq li wk : alloc.vec.Vec Std.U8)
    (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) {req : Request} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    (hc : Canonical (.record req.context)) :
    schema.check_request ks st rq li wk vars = Result.ok true ↔ checkRequest cs req = true :=
  ⟨check_request_sound st rq li wk hplat hcs hK hR hc,
    check_request_complete st rq li wk hplat hcs hK hO hR hc⟩

/-- `check_request` accepts the packed request if and only if Cedar's `validateRequest` does. -/
theorem check_request_iff_validate (st rq li wk : alloc.vec.Vec Std.U8)
    (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    (hO : OrderR ks cs) {req : Request} {vars : exec.Vars} (hR : Pack.ReqR rq req vars)
    (hc : Canonical (.record req.context)) :
    schema.check_request ks st rq li wk vars = Result.ok true ↔ validateRequest s req = .ok () :=
  (check_request_iff st rq li wk hplat hcs hK hO hR hc).trans (checkRequest_iff hcs hc)

/-- **The entity check is exact.** `check_entities` accepts the indexed store if and only if the
    Lean checker accepts the entities it holds (`check_entities_sound`,
    `check_entities_complete`). -/
theorem check_entities_iff (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (hkeys : KeysUid ix) :
    schema.check_entities ks st ix = Result.ok true ↔ Cedarc.Schema.checkEntities cs es = true :=
  ⟨check_entities_sound hplat hcs hK hix hS hE hcan hwf hanc,
    check_entities_complete hplat hcs hK hix hS hE hcan hwf hkeys⟩

/-- `check_entities` accepts the indexed store if and only if Cedar's `entitiesMatchEnvironment`
    holds of the entities, in any environment of the schema. -/
theorem check_entities_iff_env (hplat : System.Platform.numBits = 64) {s : Schema}
    {cs : CompiledSchema} (hcs : compileSchema s = .ok cs) {ks : schema.KSchema} (hK : KSR ks cs)
    {ix : index.SortedIndex} (hix : IxOK ix) {es : Entities} {ds : List EntityData}
    {addrs : List (Std.U32 × Std.U32)} (hS : IndexSem ix es ds addrs)
    {st : alloc.vec.Vec Std.U8} (hE : List.Forall₂ (Pack.EntAt 0 (toBytes st)) addrs ds)
    (hcan : Cedarc.Compiler.EsCanonical es) (hwf : Map.WellFormed es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (hkeys : KeysUid ix)
    {env : TypeEnv} (henv : env ∈ s.environments) :
    schema.check_entities ks st ix = Result.ok true ↔
      entitiesMatchEnvironment env es = .ok () :=
  (check_entities_iff hplat hcs hK hix hS hE hcan hwf hanc hkeys).trans
    (checkEntities_iff hcs henv (entities_canonical hcan hwf))

end KernelProofs.SchemaComplete
