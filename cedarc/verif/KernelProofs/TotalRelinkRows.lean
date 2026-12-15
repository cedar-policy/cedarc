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

import KernelProofs.TotalRelinkCheck

/-!
# Totality of the added rows of `relink.rs`

The converse of `RelinkCheck.lean` for `slot_uids`, `uids_valid`, `uid_types`, `added_row_of`,
`added_row` and `added_rows`: when the Lean function returns, the kernel function returns
`Ok`. The relations of the results are those of the forward lemmas.
-/
open Aeneas Aeneas.Std Result
open CommonProofs (usub_ok uadd_ok)
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema
open cedarc_kernel

namespace KernelProofs

theorem mapM_ok_mem {α β : Type} (F : α → Except String β) :
    ∀ (l : List α) (ys : List β), l.mapM F = .ok ys → ∀ x ∈ l, ∃ y, F x = .ok y := by
  intro l
  induction l with
  | nil => intro _ _ x hx; cases hx
  | cons a t ih =>
    intro ys h x hx
    rw [List.mapM_cons] at h
    cases hfa : F a with
    | error e => rw [hfa] at h; simp at h
    | ok y =>
      rw [hfa] at h
      cases ht : t.mapM F with
      | error e => rw [ht] at h; simp at h
      | ok zs =>
        cases hx with
        | head => exact ⟨y, hfa⟩
        | tail _ hx => exact ih zs ht x hx

theorem slot_uids_loop_tot {slots : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {slots' : List String}
    (hs : List.Forall₂ RStr slots.val slots')
    {env : alloc.vec.Vec (alloc.vec.Vec Std.U8 × types.Uid)} {σ : Cedar.Spec.SlotEnv} (he : RSlotEnv env σ)
    (hfind : ∀ s ∈ slots', ∃ u, σ.find? s = some u) (aid : alloc.vec.Vec Std.U8) :
    ∀ (m : Nat) (out : alloc.vec.Vec types.Uid) (i : Usize), slots.val.length - i.val = m →
      out.val.length ≤ i.val →
      ∃ r, relink.slot_uids_loop slots env aid out i = ok (.Ok r) := by
  have hl := hs.length_eq
  have hmax := vec_len_le slots
  intro m
  induction m with
  | zero =>
    intro out i hm ho
    rw [relink.slot_uids_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len slots := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro out i hm ho
    have hi : i.val < slots.val.length := by omega
    have hi' : i < alloc.vec.Vec.len slots := by rw [usize_lt_len]; exact hi
    rw [relink.slot_uids_loop.eq_1]
    simp only [hi', ↓reduceIte, index_ok slots i hi, Std.bind_ok]
    obtain ⟨o, ho', -⟩ := spec_ok_exists (slot_env_find_spec env (slots.val[i.val]'hi))
    have eo := slot_env_find_rel he (forall₂_get hs i.val hi (by omega)) ho'
    obtain ⟨u0, hu0⟩ := hfind _ (List.getElem_mem (by omega : i.val < slots'.length))
    rw [hu0] at eo
    cases o with
    | none => exact absurd eo id
    | some u =>
      obtain ⟨o1, ho1, eo1⟩ := push_ok out u (by omega)
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
      obtain ⟨r, hr⟩ := ih o1 i2 (by omega) (by rw [eo1]; simp; omega)
      exact ⟨r, by simp only [ho', Std.bind_ok, ho1, hi2, hr]⟩

theorem uids_valid_loop_tot {cs : schema_tables.CompiledSchema} {cs' : Cedarc.Schema.CompiledSchema}
    (hcs : RCompiledSchema cs cs') {uids : alloc.vec.Vec types.Uid} {uids' : List Cedar.Spec.EntityUID}
    (hu : List.Forall₂ RUid uids.val uids') (hv : ∀ x ∈ uids', uidValidIn cs' x = true)
    (aid : alloc.vec.Vec Std.U8) :
    ∀ (m : Nat) (i : Usize), uids.val.length - i.val = m →
      relink.uids_valid_loop cs uids aid i = ok (.Ok ()) := by
  have hl := hu.length_eq
  have hmax := vec_len_le uids
  intro m
  induction m with
  | zero =>
    intro i hm
    rw [relink.uids_valid_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len uids := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro i hm
    have hi : i.val < uids.val.length := by omega
    have hi' : i < alloc.vec.Vec.len uids := by rw [usize_lt_len]; exact hi
    rw [relink.uids_valid_loop.eq_1]
    simp only [hi', ↓reduceIte, index_ok uids i hi, Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (uid_valid_in_spec cs (uids.val[i.val]'hi))
    have eb := uid_valid_in_rel hcs (forall₂_get hu i.val hi (by omega)) hb
    have hbt : b = true := by rw [eb]; exact hv _ (List.getElem_mem (by omega))
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    simp only [hb, hbt, Std.bind_ok, ↓reduceIte, hi2]
    exact ih i2 (by omega)

theorem uid_types_loop_spec (uids : alloc.vec.Vec types.Uid) (out : alloc.vec.Vec types.Name)
    (i : Usize) (ho : out.val.length ≤ i.val) : relink.uid_types_loop uids out i ⦃ _ => True ⦄ := by
  have := vec_len_le uids
  induction hm : uids.val.length - i.val generalizing out i with
  | zero => rw [relink.uid_types_loop.eq_1]; tot
  | succ n ih => rw [relink.uid_types_loop.eq_1]; tot
attribute [step] uid_types_loop_spec

@[step] theorem uid_types_spec (uids : alloc.vec.Vec types.Uid) : relink.uid_types uids ⦃ _ => True ⦄ := by
  unfold relink.uid_types; tot

theorem added_row_tot {ts : alloc.vec.Vec relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {lt : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec types.Name))}
    {lt' : List (List Cedar.Spec.SlotID × List (List Cedar.Spec.EntityType))} (hlt : List.Forall₂ RTypesEntry lt.val lt')
    {cs : schema_tables.CompiledSchema} {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs')
    {a : tinput.TemplateLinkedPolicy} {a' : Cedar.Spec.TemplateLinkedPolicy} (ha : RLink a a') {r'}
    (h : addedRow ts' lt' cs' a' = .ok r') :
    ∃ r, relink.added_row ts lt cs a = ok (.Ok r) := by
  unfold addedRow at h
  obtain ⟨o, ho⟩ : ∃ o, List.findIdx? (fun x => x.id == a'.templateId) ts' = o := ⟨_, rfl⟩
  rw [ho] at h
  cases o with
  | none => simp at h
  | some i =>
  simp only at h
  have hlen := ht.length_eq
  obtain ⟨o2, ho2⟩ : ∃ o, lt'[i]? = o := ⟨_, rfl⟩
  rw [ho2] at h
  cases o2 with
  | none => simp at h
  | some e =>
  obtain ⟨slots', sigs'⟩ := e
  simp only at h
  have hil : i < ts'.length := by
    have := List.findIdx?_eq_some_iff_findIdx_eq.mp ho
    exact this.1
  have hil' : i < lt'.length := (List.getElem?_eq_some_iff.mp ho2).1
  have hlt_len := hlt.length_eq
  have el := forall₂_get hlt i (by omega) hil'
  have eg : lt'[i] = (slots', sigs') := (List.getElem?_eq_some_iff.mp ho2).2
  rw [eg] at el
  obtain ⟨uids, hmap, h⟩ := bind_ok_ex h
  obtain ⟨u1, hf1, h⟩ := bind_ok_ex h
  have hvalid : ∀ x ∈ uids, uidValidIn cs' x = true := by
    intro x hx
    have := forM_ok_all _ uids hf1 x hx
    by_contra hne
    simp [hne] at this
  have hc : sigs'.contains (List.map (fun x => x.ty) uids) = true := by
    by_contra hne
    rw [if_neg hne] at h
    cases h
  have hfind : ∀ s ∈ slots', ∃ u, a'.slotEnv.find? s = some u := by
    intro s hs
    obtain ⟨y, hy⟩ := mapM_ok_mem _ slots' uids hmap s hs
    cases hfs : a'.slotEnv.find? s with
    | none => simp [hfs] at hy
    | some u => exact ⟨u, rfl⟩
  -- the kernel
  unfold relink.added_row
  obtain ⟨o, hfo, -⟩ := spec_ok_exists (find_raw_template_spec ts a.template_id)
  have ef := find_raw_template_rel ht ha.2.1 hfo
  rw [ho] at ef
  cases o with
  | none => simp at ef
  | some j =>
  simp only [Option.map_some, Option.some.injEq] at ef
  subst ef
  have hj : j.val < lt.val.length := by omega
  have hj' : j < alloc.vec.Vec.len lt := by rw [usize_lt_len]; exact hj
  have elj : RTypesEntry lt.val[j.val] (slots', sigs') := el
  obtain ⟨⟨slots, sigs⟩, hx⟩ : ∃ x, lt.val[j.val] = x := ⟨_, rfl⟩
  rw [hx] at elj
  have hidx : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice _) lt j = ok (slots, sigs) := by
    rw [index_ok lt j hj]; exact congrArg ok hx
  simp only [hfo, Std.bind_ok, hj', ↓reduceIte, hidx, Std.uncurry_apply_pair]
  unfold relink.added_row_of
  obtain ⟨ur, hur⟩ := slot_uids_loop_tot elj.1 ha.2.2 hfind a.id slots.val.length
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
  have hsu : relink.slot_uids slots a.slot_env a.id = ok (.Ok ur) := hur
  obtain ⟨ys, hys, hu⟩ := slot_uids_ok elj.1 ha.2.2 a.id hsu
  have hys' : slots'.mapM (findOk a'.slotEnv) = .ok uids := by
    have := mapM_agree hmap (F := findOk a'.slotEnv) (by
      intro x y e
      cases hfs : a'.slotEnv.find? x with
      | none => simp [hfs] at e
      | some u => simp only [hfs, Except.ok.injEq] at e; subst e; simp [findOk, hfs])
    exact this
  rw [hys'] at hys
  cases hys
  have hvr := uids_valid_loop_tot hcs hu hvalid a.id ur.val.length 0#usize (by simp)
  have hvr' : relink.uids_valid cs ur a.id = ok (.Ok ()) := hvr
  obtain ⟨v, hv, -⟩ := spec_ok_exists (uid_types_spec ur)
  obtain ⟨b, hb, -⟩ := spec_ok_exists (sigs_contain_spec sigs v)
  have eb := sigs_contain_rel elj.2 (uid_types_rel hu hv) hb
  have hbt : b = true := by rw [eb]; exact hc
  obtain ⟨c, hcl, -⟩ := spec_ok_exists (clone_bytes_spec a.id)
  exact ⟨({ id := c, tpl := j, uids := ur } : bytecode.PLink), by
    simp only [hsu, Std.bind_ok, hvr', hv, hb, hbt, ↓reduceIte, hcl]⟩

theorem added_rows_loop_tot {ts : alloc.vec.Vec relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {lt : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec types.Name))}
    {lt' : List (List Cedar.Spec.SlotID × List (List Cedar.Spec.EntityType))}
    (hlt : List.Forall₂ RTypesEntry lt.val lt')
    {cs : schema_tables.CompiledSchema} {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs')
    {a : alloc.vec.Vec tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) (hall : ∀ x ∈ A, ∃ y, addedRow ts' lt' cs' x = .ok y) :
    ∀ (m : Nat) (out : alloc.vec.Vec bytecode.PLink) (i : Usize), a.val.length - i.val = m →
      out.val.length ≤ i.val → ∃ r, relink.added_rows_loop ts lt cs a out i = ok (.Ok r) := by
  have hl := ha.length_eq
  have hmax := vec_len_le a
  intro m
  induction m with
  | zero =>
    intro out i hm ho
    rw [relink.added_rows_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len a := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro out i hm ho
    have hi : i.val < a.val.length := by omega
    have hi' : i < alloc.vec.Vec.len a := by rw [usize_lt_len]; exact hi
    rw [relink.added_rows_loop.eq_1]
    simp only [hi', ↓reduceIte, index_ok a i hi, Std.bind_ok]
    have hrl := forall₂_get ha i.val hi (by omega)
    obtain ⟨y, hy⟩ := hall _ (List.getElem_mem (by omega : i.val < A.length))
    obtain ⟨r1, hr1⟩ := added_row_tot ht hlt hcs hrl hy
    obtain ⟨o1, ho1, eo1⟩ := push_ok out r1 (by omega)
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    obtain ⟨r, hr⟩ := ih o1 i2 (by omega) (by rw [eo1]; simp; omega)
    exact ⟨r, by simp only [hr1, Std.bind_ok, ho1, hi2, hr]⟩

theorem added_rows_tot {ts : alloc.vec.Vec relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {lt : alloc.vec.Vec (alloc.vec.Vec (alloc.vec.Vec Std.U8) × alloc.vec.Vec (alloc.vec.Vec types.Name))}
    {lt' : List (List Cedar.Spec.SlotID × List (List Cedar.Spec.EntityType))}
    (hlt : List.Forall₂ RTypesEntry lt.val lt')
    {cs : schema_tables.CompiledSchema} {cs' : Cedarc.Schema.CompiledSchema} (hcs : RCompiledSchema cs cs')
    {a : alloc.vec.Vec tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {ys} (h : A.mapM (addedRow ts' lt' cs') = .ok ys) :
    ∃ r, relink.added_rows ts lt cs a = ok (.Ok r) := by
  obtain ⟨r, hr⟩ := added_rows_loop_tot ht hlt hcs ha (mapM_ok_mem _ A ys h) a.val.length
    (alloc.vec.Vec.new _) 0#usize (by simp) (by simp)
  exact ⟨r, hr⟩

@[step] theorem clone_plink_spec (r : bytecode.PLink) : relink.clone_plink r ⦃ _ => True ⦄ := by
  unfold relink.clone_plink; tot

theorem new_rows_loop0_spec (rows : alloc.vec.Vec bytecode.PLink) (rm : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (out : alloc.vec.Vec bytecode.PLink) (i : Usize) (ho : out.val.length ≤ i.val)
    (hile : i.val ≤ rows.val.length) :
    relink.new_rows_loop0 rows rm out i ⦃ r => r.val.length ≤ rows.val.length ⦄ := by
  have hmax := vec_len_le rows
  induction hm : rows.val.length - i.val generalizing out i with
  | zero =>
    rw [relink.new_rows_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; omega
    simp [this]; omega
  | succ n ih =>
    have hi : i.val < rows.val.length := by omega
    have hi' : i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; exact hi
    rw [relink.new_rows_loop0.eq_1]
    simp only [hi', ↓reduceIte, index_ok rows i hi, Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (contains_bytes_spec rm (rows.val[i.val]'hi).id)
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    cases b with
    | true =>
      simp only [hb, Std.bind_ok, ↓reduceIte, hi2]
      exact ih out i2 (by omega) (by omega) (by omega)
    | false =>
      obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_plink_spec (rows.val[i.val]'hi))
      obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
      simp only [hb, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hv, ho1, hi2]
      exact ih o1 i2 (by rw [eo1]; simp; omega) (by omega) (by omega)

theorem new_rows_loop1_spec (added : alloc.vec.Vec bytecode.PLink) (R : Nat)
    (hsum : R + added.val.length ≤ Usize.max)
    (out : alloc.vec.Vec bytecode.PLink) (j : Usize) (ho : out.val.length ≤ R + j.val) :
    relink.new_rows_loop1 added out j ⦃ _ => True ⦄ := by
  have hmax := vec_len_le added
  induction hm : added.val.length - j.val generalizing out j with
  | zero => rw [relink.new_rows_loop1.eq_1]; tot
  | succ n ih => rw [relink.new_rows_loop1.eq_1]; tot

theorem new_rows_tot (rows : alloc.vec.Vec bytecode.PLink) (rm : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (added : alloc.vec.Vec bytecode.PLink) (hsum : rows.val.length + added.val.length ≤ Usize.max) :
    ∃ r, relink.new_rows rows rm added = ok r := by
  unfold relink.new_rows
  obtain ⟨out, hout, hl⟩ := spec_ok_exists (new_rows_loop0_spec rows rm (alloc.vec.Vec.new _) 0#usize (by simp) (by simp))
  obtain ⟨r, hr, -⟩ := spec_ok_exists (new_rows_loop1_spec added rows.val.length hsum out 0#usize (by simpa using hl))
  exact ⟨r, by simp only [hout, Std.bind_ok, hr]⟩

theorem new_rows_loop0_ex (rows : alloc.vec.Vec bytecode.PLink) (rm : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    {rows' : List PLink} (hr : List.Forall₂ RPLink rows.val rows') {R : List String}
    (hR : List.Forall₂ RStr rm.val R) :
    ∀ (k : Nat) (out : alloc.vec.Vec bytecode.PLink) (i : Usize), rows.val.length - i.val = k →
      out.val.length ≤ i.val → i.val ≤ rows.val.length →
      ∃ r, relink.new_rows_loop0 rows rm out i = ok r ∧
        r.val.length = out.val.length + ((rows'.drop i.val).filter (fun x => !R.contains x.id)).length := by
  have hmax := vec_len_le rows
  have hl := hr.length_eq
  intro k
  induction k with
  | zero =>
    intro out i hk ho hile
    rw [relink.new_rows_loop0.eq_1]
    have : ¬ i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; omega
    have hd : rows'.drop i.val = [] := List.drop_eq_nil_of_le (by omega)
    simp [this, hd]
  | succ k ih =>
    intro out i hk ho hile
    have hi : i.val < rows.val.length := by omega
    have hi' : i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; exact hi
    have hil : i.val < rows'.length := by omega
    have ep := forall₂_get hr i.val hi hil
    rw [relink.new_rows_loop0.eq_1]
    simp only [hi', ↓reduceIte, index_ok rows i hi, Std.bind_ok]
    obtain ⟨b, hb, -⟩ := spec_ok_exists (contains_bytes_spec rm (rows.val[i.val]'hi).id)
    have eb := contains_bytes_rel hR ep.1 hb
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by omega)
    have hdrop : rows'.drop i.val = rows'[i.val] :: rows'.drop (i.val + 1) := List.drop_eq_getElem_cons hil
    cases b with
    | true =>
      simp only [hb, Std.bind_ok, ↓reduceIte, hi2]
      obtain ⟨r, hr', e⟩ := ih out i2 (by omega) (by omega) (by omega)
      refine ⟨r, hr', ?_⟩
      rw [e, ei2, hdrop, List.filter_cons, show (!R.contains rows'[i.val].id) = false by rw [← eb]; rfl]
      simp
    | false =>
      obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_plink_spec (rows.val[i.val]'hi))
      obtain ⟨o1, ho1, eo1⟩ := push_ok out v (by omega)
      simp only [hb, Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hv, ho1, hi2]
      obtain ⟨r, hr', e⟩ := ih o1 i2 (by omega) (by rw [eo1]; simp; omega) (by omega)
      refine ⟨r, hr', ?_⟩
      rw [e, eo1, ei2, hdrop, List.filter_cons, show (!R.contains rows'[i.val].id) = true by rw [← eb]; rfl]
      simp
      omega

theorem new_rows_tot' (rows : alloc.vec.Vec bytecode.PLink) (rm : alloc.vec.Vec (alloc.vec.Vec Std.U8))
    (added : alloc.vec.Vec bytecode.PLink) {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') {R : List String} (hR : List.Forall₂ RStr rm.val R)
    (hsum : (rows'.filter (fun x => !R.contains x.id)).length + added.val.length ≤ Usize.max) :
    ∃ r, relink.new_rows rows rm added = ok r := by
  unfold relink.new_rows
  obtain ⟨out, hout, hl⟩ := new_rows_loop0_ex rows rm hr hR _ (alloc.vec.Vec.new _) 0#usize rfl (by simp) (by simp)
  obtain ⟨r, hr2, -⟩ := spec_ok_exists (new_rows_loop1_spec added _ hsum out 0#usize (by simp at hl ⊢; omega))
  exact ⟨r, by simp only [hout, Std.bind_ok, hr2]⟩

theorem relink_digest_rows_loop_tot {ts : alloc.vec.Vec relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {rows : alloc.vec.Vec bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') (hall : ∀ x ∈ rows', x.tpl < ts'.length) :
    ∀ (m : Nat) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8 × alloc.vec.Vec types.Uid))
      (i : Usize), rows.val.length - i.val = m → out.val.length ≤ i.val →
      ∃ r, relink.relink_digest_rows_loop ts rows out i = ok (.Ok r) := by
  have hl := hr.length_eq
  have htl := ht.length_eq
  have hmax := vec_len_le rows
  intro m
  induction m with
  | zero =>
    intro out i hm ho
    rw [relink.relink_digest_rows_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; omega
    simp [this]
  | succ n ih =>
    intro out i hm ho
    have hi : i.val < rows.val.length := by omega
    have hi' : i < alloc.vec.Vec.len rows := by rw [usize_lt_len]; exact hi
    have hrl := forall₂_get hr i.val hi (by omega)
    have hx := hall _ (List.getElem_mem (by omega : i.val < rows'.length))
    have htpl : (rows.val[i.val]'hi).tpl.val < ts.val.length := by
      have := hrl.2.1
      omega
    have hlt : (rows.val[i.val]'hi).tpl < alloc.vec.Vec.len ts := by rw [usize_lt_len]; exact htpl
    rw [relink.relink_digest_rows_loop.eq_1]
    simp only [hi', ↓reduceIte, index_ok rows i hi, Std.bind_ok, hlt]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_bytes_spec (rows.val[i.val]'hi).id)
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (clone_bytes_spec (ts.val[(rows.val[i.val]'hi).tpl.val]'htpl).id)
    obtain ⟨v2, hv2, -⟩ := spec_ok_exists (clone_uids_spec (rows.val[i.val]'hi).uids)
    obtain ⟨o1, ho1, eo1⟩ := push_ok out (v, v1, v2) (by omega)
    obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by omega)
    obtain ⟨r, hr'⟩ := ih o1 i3 (by omega) (by rw [eo1]; simp; omega)
    exact ⟨r, by simp only [hv, index_ok ts (rows.val[i.val]'hi).tpl htpl, hv1, hv2, Std.bind_ok, ho1, hi3, hr']⟩

theorem relink_digest_rows_tot {ts : alloc.vec.Vec relink.RawTemplate} {ts' : List RawTemplate}
    (ht : List.Forall₂ RRawTemplate ts.val ts')
    {rows : alloc.vec.Vec bytecode.PLink} {rows' : List PLink}
    (hr : List.Forall₂ RPLink rows.val rows') (hall : ∀ x ∈ rows', x.tpl < ts'.length) :
    ∃ r, relink.relink_digest_rows ts rows = ok (.Ok r) := by
  obtain ⟨r, hr⟩ := relink_digest_rows_loop_tot ht hr hall rows.val.length (alloc.vec.Vec.new _) 0#usize
    (by simp) (by simp)
  exact ⟨r, hr⟩

end KernelProofs
