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

import CedarcProofs.AtypeAll
import CedarcProofs.Classes
import CedarcProofs.Validate

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged


/-!
# `atype_all_c` refines `Merged.atypeC`

`atype_all_c_rel`: if `atype_all_c x vt ea nenv canon idx sts mem` returns `ok (m, rs)` on inputs
related to the Lean inputs `sts'` (`RSts`, with `ea` the environments of the entries), with `vt`
the tree of `varsOf` of `x` (`RVT`) and `canon` the table `canon'` (`RCanon`), then `m` is
related to the `MTypedExpr` of `atypeC canon' x' sts' idx mem`
(`spec/CedarcSpec/Exec/MergedTyping.lean`) and `rs` to its results, one per entry. The proof is
by induction on the size `esz` of the Rust expression, as `atype_all_rel_n`
(`CedarcProofs/AtypeAll.lean`).

`atypeC` groups the entries of each node and then runs the cases of `atypeAll` on the
representatives (`nodeC`, `atypeC_split`). The kernel splits the same way: `atype_all_c` groups
(`group_first_fit_rel`), and `atype_node_c` runs the cases, with the per-environment loops of
`walk.rs` on the representatives (`atype_node_c_rel`, which reuses the `*_outs_rel` lemmas of
`CedarcProofs/Walk.lean`). The kernel skips the copies when every entry is its own class, and
skips the grouping for at most one entry; `groupFirstFit` gives `reps = own = range n` then
(`gff_ident`, `gff_small`), so the class table is the entries themselves (`group_ident`).
Otherwise the representatives are moved out of the entries (`select_reps_rel`), and the results
are copied back to the entries of each class (`expand_outs_eq`, which is `classRes`).
-/

namespace CedarcProofs

/-! ### The cases of `atypeC` after the grouping -/

/-- The cases of `atypeC` after the grouping of the node: `sts` are the representatives. -/
def nodeC (canon : List (List Nat)) :
    Expr → List (AIn Expr) → List Nat → List Nat → MTypedExpr × List (Option ResultType)
  | .lit p, sts, _, mem =>
    let rs := sts.map (leafOut (typeOfLit p))
    (.lit p (classAnns mem rs), rs)
  | .var .action, sts, _, mem =>
    let rs := sts.map (leafOut fun env => typeOfLit (.entityUID env.reqty.action) env)
    (.var .action (classAnns mem rs), rs)
  | .var v, sts, _, mem =>
    let rs := sts.map (leafOut (typeOfVar v))
    (.var v (classAnns mem rs), rs)
  | .ite x₁ x₂ x₃, sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let (m₂, rs₂) := atypeC canon x₂ (List.zipWith (ffIn kid1E) sts rs₁) idx mem
    let (m₃, rs₃) := atypeC canon x₃ (List.zipWith (ttIn kid2E) sts rs₁) idx mem
    let rs := List.zipWith (fun ((s, r₁), r₂) r₃ => iteOut s r₁ r₂ r₃) ((sts.zip rs₁).zip rs₂) rs₃
    (.ite m₁ m₂ m₃ (classAnns mem rs), rs)
  | .and x₁ x₂, sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let (m₂, rs₂) := atypeC canon x₂ (List.zipWith (ffIn kid1E) sts rs₁) idx mem
    let rs := List.zipWith (fun (s, r₁) r₂ => andOut s r₁ r₂) (sts.zip rs₁) rs₂
    (.and m₁ m₂ (classAnns mem rs), rs)
  | .or x₁ x₂, sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let (m₂, rs₂) := atypeC canon x₂ (List.zipWith (ttIn kid1E) sts rs₁) idx mem
    let rs := List.zipWith (fun (s, r₁) r₂ => orOut s r₁ r₂) (sts.zip rs₁) rs₂
    (.or m₁ m₂ (classAnns mem rs), rs)
  | .unaryApp op x₁, sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let rs := List.zipWith (unaryOut op) sts rs₁
    (.unaryApp op m₁ (classAnns mem rs), rs)
  | .binaryApp op x₁ x₂, sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let (m₂, rs₂) := atypeC canon x₂ (downE kid1E sts) idx mem
    let rs := List.zipWith (fun (s, r₁) r₂ => binaryOut op s r₁ r₂) (sts.zip rs₁) rs₂
    (.binaryApp op m₁ m₂ (classAnns mem rs), rs)
  | .hasAttr x₁ a, sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let rs := List.zipWith (hasAttrOut a) sts rs₁
    (.hasAttr m₁ a (classAnns mem rs), rs)
  | .extHasAttr x₁ a as', sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let rs := List.zipWith (extHasAttrOut a as') sts rs₁
    (.extHasAttr m₁ a as' (classAnns mem rs), rs)
  | .getAttr x₁ a, sts, idx, mem =>
    let (m₁, rs₁) := atypeC canon x₁ (downE kid0E sts) idx mem
    let rs := List.zipWith (getAttrOut a) sts rs₁
    (.getAttr m₁ a (classAnns mem rs), rs)
  | .set xs, sts, idx, mem =>
    let (ms, rss) := atypeCList canon xs (downE elemsE sts) idx mem
    let rs := rss.map setOut
    (.set ms (classAnns mem rs), rs)
  | .record axs, sts, idx, mem =>
    let (ms, rss) := atypeCRec canon axs (downE fieldsE sts) idx mem
    let rs := rss.map recordOut
    (.record ms (classAnns mem rs), rs)
  | .call xfn xs, sts, idx, mem =>
    let (ms, rss) := atypeCList canon xs (downE elemsE sts) idx mem
    let rs := List.zipWith (callOut xfn) sts rss
    (.call xfn ms (classAnns mem rs), rs)

theorem atypeC_split (canon : List (List Nat)) (x : Expr) (sts : List (AIn Expr)) (idx mem : List Nat) :
    atypeC canon x sts idx mem =
      ((nodeC canon x (group (varsOf x) canon sts idx mem).sts (group (varsOf x) canon sts idx mem).idx
          (group (varsOf x) canon sts idx mem).mem).1,
        classRes (group (varsOf x) canon sts idx mem).own
          (nodeC canon x (group (varsOf x) canon sts idx mem).sts (group (varsOf x) canon sts idx mem).idx
            (group (varsOf x) canon sts idx mem).mem).2) := by
  cases x with
  | var v => cases v <;> simp only [atypeC, nodeC]
  | _ => simp only [atypeC, nodeC]

theorem group_own_len (vs : VarSet) (canon : List (List Nat)) (sts : List (AIn Expr)) (idx mem : List Nat) :
    (group vs canon sts idx mem).own.length = min sts.length idx.length := by
  simp [group, groupFirstFit, firstOcc, keysOf]

theorem atypeC_len (canon : List (List Nat)) (x : Expr) (sts : List (AIn Expr)) (idx mem : List Nat) :
    (atypeC canon x sts idx mem).2.length = min sts.length idx.length := by
  rw [atypeC_split]; simp [classRes, group_own_len]

theorem atypeCList_len (canon : List (List Nat)) : ∀ (xs : List Expr) (sts : List (AIn (List Expr)))
    (idx mem : List Nat), idx.length = sts.length → (atypeCList canon xs sts idx mem).2.length = sts.length
  | [], sts, _, _, _ => by simp [atypeCList]
  | x :: xs, sts, idx, mem, h => by
    have := atypeCList_len canon xs (downE List.tail sts) idx mem (by simp [downE, h])
    simp only [downE] at this
    simp [atypeCList, atypeC_len, this, downE, h]

theorem atypeCRec_len (canon : List (List Nat)) : ∀ (axs : List (Attr × Expr))
    (sts : List (AIn (List (Attr × Expr)))) (idx mem : List Nat), idx.length = sts.length →
    (atypeCRec canon axs sts idx mem).2.length = sts.length
  | [], sts, _, _, _ => by simp [atypeCRec]
  | (_, x) :: axs, sts, idx, mem, h => by
    have := atypeCRec_len canon axs (downE List.tail sts) idx mem (by simp [downE, h])
    simp only [downE] at this
    simp [atypeCRec, atypeC_len, this, downE, h]

theorem nodeC_len (canon : List (List Nat)) (x : Expr) (sts : List (AIn Expr)) (idx mem : List Nat)
    (h : idx.length = sts.length) : (nodeC canon x sts idx mem).2.length = sts.length := by
  cases x with
  | var v => cases v <;> simp [nodeC]
  | set xs =>
    have := atypeCList_len canon xs (downE elemsE sts) idx mem (by simp [downE, h])
    simp only [downE] at this; simp [nodeC, this, downE]
  | record axs =>
    have := atypeCRec_len canon axs (downE fieldsE sts) idx mem (by simp [downE, h])
    simp only [downE] at this; simp [nodeC, this, downE]
  | call f xs =>
    have := atypeCList_len canon xs (downE elemsE sts) idx mem (by simp [downE, h])
    simp only [downE] at this; simp [nodeC, this, downE]
  | _ => simp [nodeC, atypeC_len, downE, h]

/-! ### Facts on `groupFirstFit` -/

theorem gff_reps (K : List CKey) :
    (groupFirstFit K).1 = (List.range K.length).filter (fun p => lf K p == p) := by
  rw [← ffFold_eq]; exact (ffFold_inv K K.length (Nat.le_refl _)).1

theorem gff_own (K : List CKey) :
    (groupFirstFit K).2 = (List.range K.length).map (fun p => (groupFirstFit K).1.findIdx (· == lf K p)) := by
  have := (ffFold_inv K K.length (Nat.le_refl _)).2
  rw [ffFold_eq] at this; exact this

theorem gff_sorted (K : List CKey) : (groupFirstFit K).1.Pairwise (· < ·) := by
  rw [gff_reps]; exact filter_range_pairwise _ _

theorem gff_reps_lt (K : List CKey) : ∀ r ∈ (groupFirstFit K).1, r < K.length := by
  intro r hr; rw [gff_reps] at hr; exact List.mem_range.1 (List.mem_filter.1 hr).1

theorem gff_own_len (K : List CKey) : (groupFirstFit K).2.length = K.length := by
  rw [gff_own]; simp

theorem gff_own_lt (K : List CKey) (i : Nat) (hi : i < K.length) :
    (groupFirstFit K).2.getD i 0 < (groupFirstFit K).1.length :=
  (Cedarc.Proof.Merged.groupFirstFit_agree K i hi).1

theorem findIdx_sorted (l : List Nat) (hs : l.Pairwise (· < ·)) (c : Nat) (hc : c < l.length) :
    l.findIdx (· == l[c]) = c := by
  rw [List.findIdx_eq hc]
  refine ⟨by simp, fun j hj => ?_⟩
  have := List.pairwise_iff_getElem.1 hs j c (by omega) hc hj
  simp only [beq_eq_false_iff_ne, ne_eq]; omega

theorem gff_own_rep (K : List CKey) (c : Nat) (hc : c < (groupFirstFit K).1.length) :
    (groupFirstFit K).1[c] < K.length ∧ (groupFirstFit K).2.getD (groupFirstFit K).1[c] 0 = c := by
  have hmem := List.getElem_mem hc
  have hlt := gff_reps_lt K _ hmem
  refine ⟨hlt, ?_⟩
  have hfix : lf K (groupFirstFit K).1[c] = (groupFirstFit K).1[c] := by
    generalize (groupFirstFit K).1[c] = r at hmem ⊢
    rw [gff_reps] at hmem
    simpa using (List.mem_filter.1 hmem).2
  have e := gff_own K
  rw [List.getD_eq_getElem _ _ (by rw [gff_own_len]; exact hlt)]
  simp only [e, List.getElem_map, List.getElem_range]
  rw [hfix]
  exact findIdx_sorted _ (gff_sorted K) c hc

theorem gff_ident (K : List CKey) (h : (groupFirstFit K).1.length = K.length) :
    (groupFirstFit K).1 = List.range K.length ∧ (groupFirstFit K).2 = List.range K.length := by
  have hr := gff_reps K
  have hall : ∀ p ∈ List.range K.length, (lf K p == p) = true := by
    have h' : ((List.range K.length).filter (fun p => lf K p == p)).length = (List.range K.length).length := by
      rw [← hr, h]; simp
    exact List.length_filter_eq_length_iff.1 h'
  have hrr : (groupFirstFit K).1 = List.range K.length := by
    rw [hr]; exact List.filter_eq_self.2 hall
  refine ⟨hrr, ?_⟩
  rw [gff_own, hrr]
  apply List.ext_getElem (by simp)
  intro p h1 h2
  simp only [List.getElem_map, List.getElem_range]
  have hp : p < K.length := by simpa using h2
  have : lf K p = p := by simpa using hall p (List.mem_range.2 hp)
  rw [this]
  have := findIdx_sorted (List.range K.length) List.pairwise_lt_range p (by simpa using hp)
  simpa using this

theorem gff_small (K : List CKey) (h : K.length ≤ 1) : (groupFirstFit K).1.length = K.length := by
  rw [gff_reps]
  rcases K with _ | ⟨k, _ | ⟨k', K⟩⟩
  · rfl
  · have : lf [k] 0 = 0 := by have := lf_le [k] 0 (by simp); omega
    simp [List.range_one, this]
  · simp at h

/-! ### The helpers of `walk_c.rs` -/

/-- A vector of `usize` as a list of numbers. -/
def nats (v : alloc.vec.Vec Usize) : List Nat := v.val.map (·.val)

theorem nats_len (v : alloc.vec.Vec Usize) : (nats v).length = v.val.length := by simp [nats]

theorem mem_below_rel {mem : alloc.vec.Vec Usize} {n : Usize} {b}
    (h : cedarc_kernel.walk_c.mem_below mem n = ok b) : b = true ↔ ∀ k ∈ nats mem, k < n.val := by
  unfold cedarc_kernel.walk_c.mem_below at h
  have := all_loop mem.val.length (fun j => ∃ hj : j < mem.val.length, (mem.val[j]).val < n.val)
    (cedarc_kernel.walk_c.mem_below_loop mem n) (by
      intro i r h
      rw [cedarc_kernel.walk_c.mem_below_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨k, hk, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hk
        refine Or.inl ⟨hi, ?_⟩
        split at h1
        · rename_i hge
          simp only [Result.ok.injEq] at h1; subst h1
          refine Or.inl ⟨fun ⟨_, hlt⟩ => ?_, rfl⟩
          have := (UScalar.le_equiv _ _).mp hge; omega
        · rename_i hge
          obtain ⟨i3, hi3, h2⟩ := bind_eq_ok h1
          refine Or.inr ⟨⟨hi, by
            have : ¬ n.val ≤ (mem.val[i.val]).val := fun h' => hge ((UScalar.le_equiv _ _).mpr h')
            omega⟩, i3, add1_eq_ok hi3, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize b h
  rw [this]
  constructor
  · intro hall k hk
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hk
    have hj' : j < mem.val.length := by simpa [nats] using hj
    obtain ⟨_, h2⟩ := hall j (Nat.zero_le _) hj'
    simpa [nats] using h2
  · intro hall j _ hj
    exact ⟨hj, hall _ (by simp [nats]; exact ⟨mem.val[j], List.getElem_mem hj, rfl⟩)⟩

theorem get0_nats {v : alloc.vec.Vec Usize} {i x : Usize}
    (h : cedarc_kernel.classes.get0 v i = ok x) : x.val = (nats v).getD i.val 0 := get0_val h

theorem compose_mem_rel {mem own : alloc.vec.Vec Usize} {r}
    (h : cedarc_kernel.walk_c.compose_mem mem own = ok r) :
    nats r = (nats mem).map (fun k => (nats own).getD k 0) := by
  unfold cedarc_kernel.walk_c.compose_mem at h
  simp only [alloc.vec.Vec.with_capacity] at h
  have := imap_loop mem.val.length mem.val rfl (fun (y k : Usize) => y.val = (nats own).getD k.val 0)
    (cedarc_kernel.walk_c.compose_mem_loop mem own) (by
      intro out i r h
      rw [cedarc_kernel.walk_c.compose_mem_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨k, hk, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hk
        obtain ⟨k1, hk1, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i4, hi4, h4⟩ := bind_eq_ok h3
        exact Or.inl ⟨hi, k1, out1, i4, ⟨hi, get0_nats hk1⟩, push_eq_ok ho, add1_eq_ok hi4, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) r h
  unfold nats
  rw [List.map_map]
  exact forall₂_map_eq (F := fun (y : Usize) => y.val) (G := fun (k : Usize) => (nats own).getD k.val 0) this

theorem anns_via_rel {mem : alloc.vec.Vec Usize} {rs : alloc.vec.Vec cedarc_kernel.types.Out}
    {rs' : List (Option ResultType)} (hr : List.Forall₂ ROut rs.val rs') {a}
    (h : cedarc_kernel.walk_c.anns_via mem rs = ok a) : RAnns a (classAnns (nats mem) rs') := by
  have hl := hr.length_eq
  unfold cedarc_kernel.walk_c.anns_via at h
  simp only [alloc.vec.Vec.with_capacity] at h
  unfold classAnns nats
  rw [List.map_map]
  refine imap_loop mem.val.length _ (by simp) RAnn (cedarc_kernel.walk_c.anns_via_loop mem rs) ?_ a h
  intro out i r h
  rw [cedarc_kernel.walk_c.anns_via_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨k, hk, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hk
    obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
    refine Or.inl ⟨hi, ?_⟩
    split at ho
    · rename_i hkl; rw [usize_lt_len] at hkl
      obtain ⟨o, hoi, h4⟩ := bind_eq_ok ho
      obtain ⟨_, rfl⟩ := index_eq_ok hoi
      obtain ⟨a1, ha1, h5⟩ := bind_eq_ok h4
      refine ⟨a1, out1, i3, ⟨by simpa using hi, ?_⟩, push_eq_ok h5, add1_eq_ok hi3, h3⟩
      simp only [List.getElem_map, Function.comp]
      rw [List.getD_eq_getElem _ _ (by omega)]
      exact slim_ann_rel (forall₂_get hr _ hkl (by omega)) ha1
    · rename_i hkl; rw [usize_lt_len] at hkl
      refine ⟨_, out1, i3, ⟨by simpa using hi, ?_⟩, push_eq_ok ho, add1_eq_ok hi3, h3⟩
      simp only [List.getElem_map, Function.comp]
      rw [List.getD_eq_default _ _ (by omega)]
      simp [slimAnn, RAnn]
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem clone_out_ok {o o' : cedarc_kernel.types.Out} (h : cedarc_kernel.walk_c.clone_out o = ok o') :
    o' = o := by
  unfold cedarc_kernel.walk_c.clone_out at h
  cases o with
  | Dead => simp only [Result.ok.injEq] at h; exact h.symm
  | Error => simp only [Result.ok.injEq] at h; exact h.symm
  | Typed s e c =>
    simp only [rc_clone_bind] at h
    obtain ⟨e1, he1, h1⟩ := bind_eq_ok h
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_expr_ok _ _ he1, clone_caps_ok _ _ hv]

theorem take_in_ok {sts : alloc.vec.Vec cedarc_kernel.types.In} {i : Usize} {o sts1}
    (h : cedarc_kernel.walk_c.take_in sts i = ok (o, sts1)) :
    ∃ hi : i.val < sts.val.length, o = sts.val[i.val] ∧ sts1.val = sts.val.set i.val .Dead := by
  unfold cedarc_kernel.walk_c.take_in at h
  obtain ⟨⟨p, back⟩, hm, h1⟩ := bind_eq_ok h
  simp only [core.mem.swap] at h1
  change ok (p, back .Dead) = ok (o, sts1) at h1
  simp only [Result.ok.injEq, Prod.mk.injEq] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain ⟨hi, rfl, hback⟩ := index_mut_eq_ok hm
  exact ⟨hi, rfl, hback _⟩

theorem take_succ_map {α β : Type} (R : List α) (f : α → β) (j : Nat) (hj : j < R.length) :
    (R.take (j + 1)).map f = (R.take j).map f ++ [f R[j]] := by
  rw [List.take_succ_eq_append_getElem hj, List.map_append]; simp

theorem select_reps_loop_spec {ea : alloc.vec.Vec cedarc_kernel.types.Env}
    {sts0 : alloc.vec.Vec cedarc_kernel.types.In} {sts' : List (AIn Expr)} (hs : RSts ea sts0 sts')
    {reps idx : alloc.vec.Vec Usize} (hsrt : (nats reps).Pairwise (· < ·))
    (hR : ∀ r ∈ nats reps, r < sts'.length) (hI : (nats idx).length = sts'.length) :
    ∀ (m : Nat) (j : Usize) (sts idx_c : alloc.vec.Vec Usize) (sts_c : alloc.vec.Vec cedarc_kernel.types.In)
      (envs_c : alloc.vec.Vec cedarc_kernel.types.Env) (stsc : alloc.vec.Vec cedarc_kernel.types.In) r,
      reps.val.length - j.val = m → j.val ≤ reps.val.length →
      stsc.val.length = sts0.val.length →
      (∀ p (hp : p < sts0.val.length) (hp' : p < stsc.val.length), p ∉ (nats reps).take j.val →
        stsc.val[p] = sts0.val[p]) →
      nats idx_c = ((nats reps).take j.val).map (fun r => (nats idx).getD r 0) →
      List.Forall₂ RIn sts_c.val (((nats reps).take j.val).map (fun r => (sts'.getD r default).2)) →
      List.Forall₂ REnv envs_c.val (((nats reps).take j.val).map (fun r => (sts'.getD r default).1)) →
      cedarc_kernel.walk_c.select_reps_loop reps idx stsc ea idx_c sts_c envs_c j = ok r →
      nats r.1 = (nats reps).map (fun r => (nats idx).getD r 0) ∧
      List.Forall₂ RIn r.2.1.val ((nats reps).map (fun r => (sts'.getD r default).2)) ∧
      List.Forall₂ REnv r.2.2.val ((nats reps).map (fun r => (sts'.getD r default).1)) := by
  have hls := hs.len_sts
  have hle := hs.len_envs
  have hRl : (nats reps).length = reps.val.length := nats_len reps
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro j _ idx_c sts_c envs_c stsc r hm hj hlen hagree hidx hsts henv h
  rw [cedarc_kernel.walk_c.select_reps_loop.eq_1] at h
  split at h
  · rename_i hjl; rw [usize_lt_len] at hjl
    obtain ⟨rr, hrr, h1⟩ := bind_eq_ok h
    obtain ⟨_, hrre⟩ := index_eq_ok hrr
    have hRj : (nats reps)[j.val]'(by omega) = rr.val := by simp [nats, hrre]
    have hrlt : rr.val < sts'.length := hR _ (by rw [← hRj]; exact List.getElem_mem _)
    obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
    obtain ⟨hil, hi1e⟩ := index_eq_ok hi1
    obtain ⟨idx_c1, hic, h3⟩ := bind_eq_ok h2
    obtain ⟨e, he, h4⟩ := bind_eq_ok h3
    obtain ⟨hel, hee⟩ := index_eq_ok he
    obtain ⟨e1, he1, h5⟩ := bind_eq_ok h4
    obtain ⟨envs_c1, hec, h6⟩ := bind_eq_ok h5
    obtain ⟨⟨i2, sts1⟩, ht, h7⟩ := bind_eq_ok h6
    obtain ⟨sts_c1, hsc, h8⟩ := bind_eq_ok h7
    obtain ⟨j1, hj1, h9⟩ := bind_eq_ok h8
    have hj1v := add1_eq_ok hj1
    obtain ⟨htl, rfl, hst1⟩ := take_in_ok ht
    rw [clone_env_ok _ _ he1] at hec
    have hnot : rr.val ∉ (nats reps).take j.val := by
      intro hm'
      obtain ⟨q, hq, hqe⟩ := List.mem_iff_getElem.1 hm'
      simp only [List.getElem_take, List.length_take] at hq hqe
      have := List.pairwise_iff_getElem.1 hsrt q j.val (by omega) (by omega) (by omega)
      omega
    have hstv : stsc.val[rr.val] = sts0.val[rr.val]'(by omega) := hagree _ (by omega) htl hnot
    refine ihm (reps.val.length - j1.val) (by omega) j1 idx idx_c1 sts_c1 envs_c1 sts1 r rfl (by omega)
      (by rw [hst1]; simp [hlen]) ?_ ?_ ?_ ?_ h9
    · intro p hp hp' hpn
      have hpn' : p ∉ (nats reps).take j.val := fun hh => hpn (by
        rw [hj1v]; exact List.take_subset_take_left _ (by omega) hh)
      have hpr : p ≠ rr.val := by
        intro e; apply hpn; rw [hj1v, e, ← hRj]
        exact List.mem_iff_getElem.2 ⟨j.val, by simp; omega, by simp⟩
      simp only [hst1, List.getElem_set, Ne.symm hpr, ↓reduceIte]
      exact hagree p hp (by omega) hpn'
    · rw [hj1v, take_succ_map _ _ _ (by omega), ← hidx, nats, push_eq_ok hic, List.map_append, hRj]
      simp [nats, hi1e, List.getElem?_eq_getElem hil]
    · rw [hj1v, take_succ_map _ _ _ (by omega), push_eq_ok hsc, hRj, hstv]
      refine forall₂_snoc hsts ?_
      rw [List.getD_eq_getElem _ _ hrlt]
      exact hs.st _ (by omega) hrlt
    · rw [hj1v, take_succ_map _ _ _ (by omega), push_eq_ok hec, hRj, hee]
      refine forall₂_snoc henv ?_
      rw [List.getD_eq_getElem _ _ hrlt]
      exact hs.env _ hel hrlt
  · rename_i hjl; rw [usize_lt_len] at hjl
    simp only [Result.ok.injEq] at h; subst h
    have : j.val = (nats reps).length := by omega
    rw [this, List.take_length] at hidx hsts henv
    exact ⟨hidx, hsts, henv⟩

theorem select_reps_rel {ea : alloc.vec.Vec cedarc_kernel.types.Env}
    {sts : alloc.vec.Vec cedarc_kernel.types.In} {sts' : List (AIn Expr)} (hs : RSts ea sts sts')
    {reps idx : alloc.vec.Vec Usize} (hsrt : (nats reps).Pairwise (· < ·))
    (hR : ∀ r ∈ nats reps, r < sts'.length) (hI : (nats idx).length = sts'.length) {r}
    (h : cedarc_kernel.walk_c.select_reps reps idx sts ea = ok r) :
    nats r.1 = (nats reps).map (fun r => (nats idx).getD r 0) ∧
    RSts r.2.2 r.2.1 ((nats reps).map (fun r => sts'.getD r default)) := by
  unfold cedarc_kernel.walk_c.select_reps at h
  simp only [alloc.vec.Vec.with_capacity] at h
  obtain ⟨e1, e2, e3⟩ := select_reps_loop_spec hs hsrt hR hI _ 0#usize idx _ _ _ sts r rfl (by simp) rfl
    (fun _ _ _ _ => rfl) (by simp [nats, alloc.vec.Vec.new]) (by simp [alloc.vec.Vec.new])
    (by simp [alloc.vec.Vec.new]) h
  refine ⟨e1, ?_, ?_⟩
  · rw [List.map_map]; exact e3
  · rw [List.map_map]; exact e2

theorem expand_loop0_spec {own reps : alloc.vec.Vec Usize} {rs : alloc.vec.Vec cedarc_kernel.types.Out}
    (h1 : ∀ k ∈ nats own, k < rs.val.length) {r}
    (h : cedarc_kernel.walk_c.expand_outs_loop0 own reps rs (alloc.vec.Vec.new _) 0#usize = ok r) :
    r.val.length = own.val.length ∧ ∀ i (hi : i < r.val.length),
      r.val[i] = if (nats reps).getD ((nats own).getD i 0) 0 ≠ i then rs.val.getD ((nats own).getD i 0) .Dead
        else .Dead := by
  obtain ⟨ys, hr, hf⟩ := map_loop own.val.length (fun i (y : cedarc_kernel.types.Out) =>
      y = if (nats reps).getD ((nats own).getD i 0) 0 ≠ i then rs.val.getD ((nats own).getD i 0) .Dead
        else .Dead) (cedarc_kernel.walk_c.expand_outs_loop0 own reps rs) (by
    intro out i r h
    rw [cedarc_kernel.walk_c.expand_outs_loop0.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h2⟩ := bind_eq_ok h
      obtain ⟨_, hce⟩ := index_eq_ok hc
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨i3, hi3, h4⟩ := bind_eq_ok h3
      have hO : (nats own).getD i.val 0 = c.val := by
        rw [List.getD_eq_getElem _ _ (by rw [nats_len]; exact hi)]; simp [nats, hce]
      have hcl : c.val < rs.val.length := by
        rw [← hO]; exact h1 _ (Cedarc.Proof.Merged.getD_mem _ _ _ (by rw [nats_len]; exact hi))
      refine Or.inl ⟨hi, ?_⟩
      rw [ite_eq_left (by rw [usize_lt_len]; exact hcl)] at ho
      obtain ⟨p, hp, h5⟩ := bind_eq_ok ho
      have hpv := get0_nats hp
      by_cases hne : p ≠ i
      · rw [ite_eq_left (by simpa using hne)] at h5
        obtain ⟨o, hoi, h6⟩ := bind_eq_ok h5
        obtain ⟨_, rfl⟩ := index_eq_ok hoi
        obtain ⟨o1, ho1, h7⟩ := bind_eq_ok h6
        rw [clone_out_ok ho1] at h7
        refine ⟨_, out1, i3, ?_, push_eq_ok h7, add1_eq_ok hi3, h4⟩
        have : (nats reps).getD c.val 0 ≠ i.val := by
          rw [← hpv]; intro e; exact hne (UScalar.eq_of_val_eq e)
        rw [hO, ite_eq_left this, List.getD_eq_getElem _ _ hcl]
      · rw [ite_eq_right (by simpa using hne)] at h5
        refine ⟨_, out1, i3, ?_, push_eq_ok h5, add1_eq_ok hi3, h4⟩
        have : (nats reps).getD c.val 0 = i.val := by
          rw [← hpv]; simp at hne; rw [hne]
        rw [hO, ite_eq_right (by simpa using this)]
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ r h
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hr hf
  obtain ⟨hl, hq⟩ := forall₂_range' hf
  rw [hr]
  exact ⟨by simpa using hl, fun i hi => by simpa using hq i hi⟩

theorem mem_take_succ {l : List Nat} {c p : Nat} (hc : c < l.length) :
    p ∈ l.take (c + 1) ↔ p ∈ l.take c ∨ p = l[c] := by
  rw [List.take_succ_eq_append_getElem hc, List.mem_append, List.mem_singleton]

theorem expand_loop1_spec {own reps : alloc.vec.Vec Usize} {rs0 : alloc.vec.Vec cedarc_kernel.types.Out}
    (hRl : (nats reps).length = rs0.val.length)
    (h3 : ∀ c (hc : c < (nats reps).length), (nats reps)[c] < (nats own).length ∧
      (nats own).getD (nats reps)[c] 0 = c)
    (out0 : List cedarc_kernel.types.Out) :
    ∀ (m : Nat) (c : Usize) (rs : alloc.vec.Vec cedarc_kernel.types.Out) (out : alloc.vec.Vec cedarc_kernel.types.Out) r,
      rs0.val.length - c.val = m → c.val ≤ rs0.val.length → RFrom c.val rs rs0 →
      out.val.length = own.val.length →
      (∀ p (hp : p < out.val.length), out.val[p] =
        if p ∈ (nats reps).take c.val then rs0.val.getD ((nats own).getD p 0) .Dead else out0.getD p .Dead) →
      cedarc_kernel.walk_c.expand_outs_loop1 reps rs out c = ok r →
      r.val.length = own.val.length ∧ ∀ p (hp : p < r.val.length), r.val[p] =
        if p ∈ nats reps then rs0.val.getD ((nats own).getD p 0) .Dead else out0.getD p .Dead := by
  have hOl := nats_len own
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro c rs out r hm hc hrf hol hout h
  rw [cedarc_kernel.walk_c.expand_outs_loop1.eq_1] at h
  split at h
  · rename_i hcl; rw [usize_lt_len] at hcl
    have hcl0 : c.val < rs0.val.length := by have := hrf.1; omega
    have hcR : c.val < (nats reps).length := by omega
    obtain ⟨p0, hp0, h1⟩ := bind_eq_ok h
    have hp0v := get0_nats hp0
    rw [List.getD_eq_getElem _ _ hcR] at hp0v
    obtain ⟨hp0l, hOp0⟩ := h3 c.val hcR
    dsimp only at h1
    rw [ite_eq_left (by rw [usize_lt_len]; omega)] at h1
    obtain ⟨⟨rs1, out1⟩, hpair, h2⟩ := bind_eq_ok h1
    obtain ⟨⟨o, rs2⟩, hto, h4⟩ := bind_eq_ok hpair
    obtain ⟨⟨_, back⟩, hm', h5⟩ := bind_eq_ok h4
    change ok (rs2, back o) = ok (rs1, out1) at h5
    simp only [Result.ok.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    obtain ⟨_, _, hback⟩ := index_mut_eq_ok hm'
    obtain ⟨hcb, rfl, hrf2⟩ := take_out_from' hrf hto
    obtain ⟨c1, hc1, h6⟩ := bind_eq_ok h2
    have hc1v := add1_eq_ok hc1
    refine ihm (rs0.val.length - c1.val) (by omega) c1 rs2 (back rs0.val[c.val]) r rfl (by omega)
      (by rw [hc1v]; exact hrf2) (by rw [hback]; simp [hol]) ?_ h6
    intro p hp
    rw [hc1v]
    have hpl : p < out.val.length := by rw [hback] at hp; simpa using hp
    simp only [hback, List.getElem_set]
    by_cases hpp : p0.val = p
    · subst hpp
      rw [ite_eq_left rfl, ite_eq_left ((mem_take_succ hcR).2 (Or.inr hp0v))]
      rw [hp0v, hOp0, List.getD_eq_getElem _ _ hcl0]
    · rw [ite_eq_right hpp, hout p hpl]
      have : ¬ p = (nats reps)[c.val] := by rw [← hp0v]; exact fun e => hpp e.symm
      have hiff : p ∈ (nats reps).take (c.val + 1) ↔ p ∈ (nats reps).take c.val := by
        rw [mem_take_succ hcR]; simp [this]
      by_cases hm2 : p ∈ (nats reps).take c.val
      · rw [ite_eq_left hm2, ite_eq_left (hiff.2 hm2)]
      · rw [ite_eq_right hm2, ite_eq_right (fun h' => hm2 (hiff.1 h'))]
  · rename_i hcl; rw [usize_lt_len] at hcl
    simp only [Result.ok.injEq] at h; subst h
    have hce : c.val = (nats reps).length := by have := hrf.1; omega
    rw [hce, List.take_length] at hout
    exact ⟨hol, hout⟩

/-- `expand_outs own reps rs` is `own.map (rs[·])`, when `reps` are the representatives of the
    classes `own`. -/
theorem expand_outs_eq {own reps : alloc.vec.Vec Usize} {rs : alloc.vec.Vec cedarc_kernel.types.Out}
    (h1 : ∀ k ∈ nats own, k < rs.val.length) (hRl : (nats reps).length = rs.val.length)
    (h3 : ∀ c (hc : c < (nats reps).length), (nats reps)[c] < (nats own).length ∧
      (nats own).getD (nats reps)[c] 0 = c) {r}
    (h : cedarc_kernel.walk_c.expand_outs own reps rs = ok r) :
    r.val = (nats own).map (fun c => rs.val.getD c .Dead) := by
  unfold cedarc_kernel.walk_c.expand_outs at h
  simp only [alloc.vec.Vec.with_capacity] at h
  obtain ⟨out0, h0, h2⟩ := bind_eq_ok h
  obtain ⟨hl0, hq0⟩ := expand_loop0_spec h1 h0
  obtain ⟨hl, hq⟩ := expand_loop1_spec hRl h3 out0.val _ 0#usize rs out0 r rfl (by simp) (RFrom.refl _)
    hl0 (fun p hp => by
      simp only [show (0#usize : Usize).val = 0 from rfl, List.take_zero, List.not_mem_nil, ↓reduceIte]
      rw [List.getD_eq_getElem _ _ hp]) h2
  have hOl := nats_len own
  apply List.ext_getElem (by simp [hl, hOl])
  intro p hp1 hp2
  rw [hq p hp1]
  have hpO : p < (nats own).length := by simpa using hp2
  simp only [List.getElem_map]
  have hOp : (nats own).getD p 0 = (nats own)[p] := List.getD_eq_getElem _ _ hpO
  split
  · rw [hOp]
  · rename_i hnm
    rw [List.getD_eq_getElem _ _ (by omega), hq0 p (by omega)]
    have hk := h1 _ (List.getElem_mem hpO)
    have hne : (nats reps).getD ((nats own).getD p 0) 0 ≠ p := by
      rw [hOp, List.getD_eq_getElem _ _ (by omega)]
      intro e; exact hnm (e ▸ List.getElem_mem _)
    rw [ite_eq_left hne, hOp]

theorem classRes_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {rs' : List (Option ResultType)}
    (hr : List.Forall₂ ROut rs.val rs') (own : List Nat) (h1 : ∀ k ∈ own, k < rs.val.length) :
    List.Forall₂ ROut (own.map (fun c => rs.val.getD c .Dead)) (classRes own rs') := by
  unfold classRes
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  apply List.forall₂_same.2
  intro k hk
  have hkl := h1 k hk
  rw [List.getD_eq_getElem _ _ hkl, List.getD_eq_getElem _ _ (by rw [← hr.length_eq]; exact hkl)]
  exact forall₂_get hr k hkl _

/-! ### The walk -/

section Walk

variable {canon : alloc.vec.Vec (alloc.vec.Vec Usize)} {canon' : List (List Nat)}

/-- The conclusion of `atype_all_c_rel` for one expression. -/
def WalkRelC (canon : alloc.vec.Vec (alloc.vec.Vec Usize)) (canon' : List (List Nat))
    (x : cedarc_kernel.types.Expr) (x' : Expr) : Prop :=
  ∀ vt ea nenv idx sts mem (sts' : List (AIn Expr)), RVT vt x' → RSts ea sts sts' →
    (nats idx).length = sts'.length →
    ∀ r, cedarc_kernel.walk_c.atype_all_c x vt ea nenv canon idx sts mem = ok r →
      RMExpr r.1 (atypeC canon' x' sts' (nats idx) (nats mem)).1 ∧
      List.Forall₂ ROut r.2.val (atypeC canon' x' sts' (nats idx) (nats mem)).2

theorem atypeC_len' (canon' : List (List Nat)) (x : Expr) (sts : List (AIn Expr)) (idx mem : List Nat) (h : idx.length = sts.length) :
    (atypeC canon' x sts idx mem).2.length = sts.length := by
  rw [atypeC_len, h]; simp

/-- The loop of `atype_all_list_c` from index `j` against `atypeCList` on the elements from `j`. -/
theorem atype_all_list_c_loop_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRelC canon canon' x x')
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {vts : alloc.vec.Vec cedarc_kernel.classes.VTree}
    (hv : List.Forall₂ RVT vts.val xs') {ea sts sts'} (hs : RSts ea sts sts') {nenv idx mem leaf}
    (hidx : (nats idx).length = sts'.length) :
    ∀ (m : Nat) (j : Usize) ms cols r, xs.val.length - j.val = m →
      cedarc_kernel.walk_c.atype_all_list_c_loop xs vts ea nenv canon idx sts mem leaf ms cols j = ok r →
      ∃ mt ct, r.1.val = ms.val ++ mt ∧ r.2.val = cols.val ++ ct ∧
        RMExprs mt (atypeCList canon' (xs'.drop j.val) (downE (fun y => (elemsE y).drop j.val) sts')
          (nats idx) (nats mem)).1 ∧
        RColsG RCol sts ct (atypeCList canon' (xs'.drop j.val) (downE (fun y => (elemsE y).drop j.val) sts')
          (nats idx) (nats mem)).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro j ms cols r hm h
  have hl := hx.length_eq
  rw [cedarc_kernel.walk_c.atype_all_list_c_loop.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨vj, hvj, h1'⟩ := bind_eq_ok h1
    obtain ⟨v, hv1, h3⟩ := bind_eq_ok h1'
    obtain ⟨⟨mm, rs⟩, hp, h4⟩ := bind_eq_ok h3
    obtain ⟨ms1, hms1, h5⟩ := bind_eq_ok h4
    obtain ⟨cols1, hcols1, h6⟩ := bind_eq_ok h5
    obtain ⟨j1, hj1, h7⟩ := bind_eq_ok h6
    obtain ⟨_, rfl⟩ := index_eq_ok he
    have hj' : j.val < xs'.length := by omega
    have hvl : j.val < vts.val.length := by rw [hv.length_eq]; exact hj'
    obtain rfl := vt_at_eq hvl hvj
    have hxj := forall₂_get hx j.val hj hj'
    have hv' := elem_ins_rel j hs hv1
    obtain ⟨em, er⟩ := ih _ (by have := evsz_get xs j.val hj; omega) hxj _ _ _ _ _ _ _
      (forall₂_get hv j.val hvl hj') hv' (by rw [downE_len]; exact hidx) _ hp
    have hj1' := add1_eq_ok hj1
    obtain ⟨mt, ct, hr1, hr2, hmt, hct⟩ :=
      ihm (xs.val.length - j1.val) (by omega) j1 ms1 cols1 r rfl h7
    rw [hj1'] at hmt hct
    have er_len : (atypeC canon' xs'[j.val] (downE (fun y => headE ((elemsE y).drop j.val)) sts')
        (nats idx) (nats mem)).2.length = sts.val.length := by
      rw [atypeC_len' canon' _ _ _ _ (by rw [downE_len]; exact hidx), downE_len, hs.len_sts]
    refine ⟨mm :: mt, rs :: ct, by simp [hr1, push_eq_ok hms1], by simp [hr2, push_eq_ok hcols1], ?_⟩
    rw [List.drop_eq_getElem_cons hj']
    simp only [atypeCList, downE_head_drop, downE_tail_drop]
    refine ⟨⟨em, hmt⟩, RColsG_cons resOf er_len
      (fun i hi => ⟨by have := er.length_eq; dsimp only at this ⊢; omega,
        fun o ho => res_of_rel (forall₂_get er i (by have := er.length_eq; dsimp only at this ⊢; omega) hi) ho⟩) hct⟩
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h; subst h
    refine ⟨[], [], by simp, by simp, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [atypeCList]
    exact ⟨trivial, RColsG_nil RCol (rlive_downE hs _)⟩

theorem atype_all_list_c_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRelC canon canon' x x')
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {vts : alloc.vec.Vec cedarc_kernel.classes.VTree}
    (hv : List.Forall₂ RVT vts.val xs') {ea sts sts'} (hs : RSts ea sts sts') {nenv idx mem}
    (hidx : (nats idx).length = sts'.length) {r}
    (h : cedarc_kernel.walk_c.atype_all_list_c xs vts ea nenv canon idx sts mem = ok r) :
    RMExprs r.1.val (atypeCList canon' xs' (downE elemsE sts') (nats idx) (nats mem)).1 ∧
    RColsG RCol sts r.2.val (atypeCList canon' xs' (downE elemsE sts') (nats idx) (nats mem)).2 := by
  rw [cedarc_kernel.walk_c.atype_all_list_c.eq_def] at h
  replace h := leaf_ok h
  obtain ⟨mt, ct, h1, h2, h3, h4⟩ := atype_all_list_c_loop_rel n ih xs hn hx hv hs hidx _ 0#usize _ _ r rfl h
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at h1 h2
  have e0 : (0#usize : Usize).val = 0 := rfl
  simp only [e0, List.drop_zero] at h3 h4
  rw [h1, h2]
  exact ⟨h3, h4⟩

/-- The loop of `atype_all_rec_c` from index `j` against `atypeCRec` on the fields from `j`. -/
theorem atype_all_rec_c_loop_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRelC canon canon' x x')
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : List.Forall₂ RAttrExpr axs.val axs')
    {vts : alloc.vec.Vec cedarc_kernel.classes.VTree}
    (hv : List.Forall₂ (fun k (p : Attr × Expr) => RVT k p.2) vts.val axs') {ea sts sts'}
    (hs : RSts ea sts sts') {nenv idx mem leaf} (hidx : (nats idx).length = sts'.length) :
    ∀ (m : Nat) (j : Usize) ms cols r, axs.val.length - j.val = m →
      cedarc_kernel.walk_c.atype_all_rec_c_loop axs vts ea nenv canon idx sts mem leaf ms cols j = ok r →
      ∃ mt ct, r.1.val = ms.val ++ mt ∧ r.2.val = cols.val ++ ct ∧ ct.length = axs.val.length - j.val ∧
        RAttrMExprs mt (atypeCRec canon' (axs'.drop j.val) (downE (fun y => (fieldsE y).drop j.val) sts')
          (nats idx) (nats mem)).1 ∧
        RColsG RColF sts (((axs.val.drop j.val).map Prod.fst).zip ct)
          (atypeCRec canon' (axs'.drop j.val) (downE (fun y => (fieldsE y).drop j.val) sts')
            (nats idx) (nats mem)).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro j ms cols r hm h
  have hl := hx.length_eq
  rw [cedarc_kernel.walk_c.atype_all_rec_c_loop.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨p, hp0, h1⟩ := bind_eq_ok h
    obtain ⟨_, hpe⟩ := index_eq_ok hp0
    obtain ⟨a, e⟩ := p
    obtain ⟨vj, hvj, h1'⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h1'
    obtain ⟨⟨mm, rs⟩, hp, h4⟩ := bind_eq_ok h3
    obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4
    obtain ⟨ms1, hms1, h6⟩ := bind_eq_ok h5
    obtain ⟨cols1, hcols1, h7⟩ := bind_eq_ok h6
    obtain ⟨j1, hj1, h8⟩ := bind_eq_ok h7
    rw [clone_bytes_ok _ _ hv2] at hms1
    have hj' : j.val < axs'.length := by omega
    have hvl : j.val < vts.val.length := by rw [hv.length_eq]; exact hj'
    obtain rfl := vt_at_eq hvl hvj
    have hvk := forall₂_get hv j.val hvl hj'
    have hxj := forall₂_get hx j.val hj hj'
    rw [← hpe] at hxj
    dsimp only [RAttrExpr] at hxj
    have hsz := avsz_get axs j.val hj
    rw [← hpe] at hsz
    have hv' := field_ins_rel j hs hv1
    have hj1' := add1_eq_ok hj1
    obtain ⟨mt, ct, hr1, hr2, hct_len, hmt, hct⟩ :=
      ihm (axs.val.length - j1.val) (by omega) j1 ms1 cols1 r rfl h8
    rw [hj1'] at hmt hct hct_len
    refine ⟨(a, mm) :: mt, rs :: ct, by simp [hr1, push_eq_ok hms1], by simp [hr2, push_eq_ok hcols1],
      by simp [hct_len]; omega, ?_⟩
    rw [List.drop_eq_getElem_cons hj', List.drop_eq_getElem_cons hj, ← hpe]
    generalize axs'[j.val] = q at hxj hvk ⊢
    obtain ⟨a', x'⟩ := q
    obtain ⟨em, er⟩ := ih e (by simp at hsz; omega) hxj.2 _ _ _ _ _ _ _ hvk hv'
      (by rw [downE_len]; exact hidx) _ hp
    have er_len : (atypeC canon' x' (downE (fun y => headRE ((fieldsE y).drop j.val)) sts')
        (nats idx) (nats mem)).2.length = sts.val.length := by
      rw [atypeC_len' canon' _ _ _ _ (by rw [downE_len]; exact hidx), downE_len, hs.len_sts]
    simp only [atypeCRec, downE_headR_drop, downE_tailR_drop, List.map_cons, List.zip_cons_cons]
    refine ⟨⟨hxj.1, em, hmt⟩, RColsG_cons (fun r => (a', resOf r)) er_len
      (fun i hi => ⟨hxj.1, by have := er.length_eq; dsimp only at this ⊢; omega,
        fun o ho => res_of_rel (forall₂_get er i (by have := er.length_eq; dsimp only at this ⊢; omega) hi) ho⟩) hct⟩
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h; subst h
    refine ⟨[], [], by simp, by simp, by simp; omega, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [atypeCRec, List.zip_nil_right]
    exact ⟨trivial, RColsG_nil RColF (rlive_downE hs _)⟩

theorem atype_all_rec_c_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRelC canon canon' x x')
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : List.Forall₂ RAttrExpr axs.val axs')
    {vts : alloc.vec.Vec cedarc_kernel.classes.VTree}
    (hv : List.Forall₂ (fun k (p : Attr × Expr) => RVT k p.2) vts.val axs') {ea sts sts'}
    (hs : RSts ea sts sts') {nenv idx mem} (hidx : (nats idx).length = sts'.length) {r}
    (h : cedarc_kernel.walk_c.atype_all_rec_c axs vts ea nenv canon idx sts mem = ok r) :
    RAttrMExprs r.1.val (atypeCRec canon' axs' (downE fieldsE sts') (nats idx) (nats mem)).1 ∧
    axs.val.length = r.2.val.length ∧
    RColsG RColF sts ((axs.val.map Prod.fst).zip r.2.val)
      (atypeCRec canon' axs' (downE fieldsE sts') (nats idx) (nats mem)).2 := by
  rw [cedarc_kernel.walk_c.atype_all_rec_c.eq_def] at h
  replace h := leaf_ok h
  obtain ⟨mt, ct, h1, h2, h3, h4, h5⟩ := atype_all_rec_c_loop_rel n ih axs hn hx hv hs hidx _ 0#usize _ _ r rfl h
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at h1 h2
  have e0 : (0#usize : Usize).val = 0 := rfl
  simp only [e0, List.drop_zero, Nat.sub_zero] at h3 h4 h5
  rw [h1, h2]
  exact ⟨h4, h3.symm, h5⟩

theorem nodeC_var (v : Var) (sts : List (AIn Expr)) (idx mem : List Nat) :
    nodeC canon' (.var v) sts idx mem =
      (.var v (classAnns mem (atypeAll (.var v) sts).2), (atypeAll (.var v) sts).2) := by
  cases v <;> rfl

/-- The cases of `atype_node_c` are those of `nodeC`, given the walk on the children. -/
theorem atype_node_c_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRelC canon canon' x x')
    (x : cedarc_kernel.types.Expr) (hn : esz x < n + 1) {x' : Expr} (hx : RExpr x x') {vt} (hvt : RVT vt x')
    {ea sts sts'} (hs : RSts ea sts sts') {nenv idx mem} (hidx : (nats idx).length = sts'.length) {r}
    (h : cedarc_kernel.walk_c.atype_node_c x vt ea nenv canon idx sts mem = ok r) :
    RMExpr r.1 (nodeC canon' x' sts' (nats idx) (nats mem)).1 ∧
    List.Forall₂ ROut r.2.val (nodeC canon' x' sts' (nats idx) (nats mem)).2 := by
  rw [cedarc_kernel.walk_c.atype_node_c.eq_def] at h
  replace h := leaf_ok h
  have hl0 : ∀ (f : Expr → Expr), (nats idx).length = (downE f sts').length := by
    intro f; rw [downE_len]; exact hidx
  cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn <;> simp only [RVT] at hvt
  case Lit.lit p p' =>
    obtain ⟨rs, hrs, h1⟩ := bind_eq_ok h
    obtain ⟨anns, hanns, h2⟩ := bind_eq_ok h1
    obtain ⟨p1, hp1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_prim_ok _ _ hp1]
    have hr := lit_outs_rel hx hs hrs
    have ha := anns_via_rel hr hanns
    simp only [nodeC, RMExpr]
    exact ⟨⟨hx, ha⟩, hr⟩
  case Var.var v v' =>
    subst hx
    obtain ⟨rs, hrs, h1⟩ := bind_eq_ok h
    obtain ⟨anns, hanns, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_var_ok _ _ hv1]
    have hr := var_outs_rel v hs hrs
    have ha := anns_via_rel hr hanns
    rw [nodeC_var]
    simp only [RMExpr]
    exact ⟨⟨trivial, ha⟩, hr⟩
  case Ite.ite a b c a' b' c' =>
    obtain ⟨_, ka, kb, kc, hk, rka, rkb, rkc⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨vb, hvb, h2'⟩ := bind_eq_ok h2
    obtain rfl := vt_kid1 hk hvb
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2'
    obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
    obtain ⟨vc, hvc, h4'⟩ := bind_eq_ok h4
    obtain rfl := vt_kid2 hk hvc
    obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4'
    obtain ⟨⟨m3, rs3⟩, hp3, h6⟩ := bind_eq_ok h5
    obtain ⟨rs, hrs, h7⟩ := bind_eq_ok h6
    obtain ⟨anns, hanns, h8⟩ := bind_eq_ok h7
    simp only [Result.ok.injEq] at h8; subst h8
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.1 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hS2 : RSts ea v1 (List.zipWith (ffIn kid1E) sts' rs₁) :=
      ff_ins_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs e1r l1 hv1
    have hz2 : (nats idx).length = (List.zipWith (ffIn kid1E) sts' rs₁).length := by simp [l1, hidx]
    obtain ⟨e2m, e2r⟩ := ih b (by omega) hx.2.1 _ _ _ _ _ _ _ rkb hS2 hz2 _ hp2
    have l2 := atypeC_len' canon' b' (List.zipWith (ffIn kid1E) sts' rs₁) (nats idx) (nats mem) hz2
    simp only [List.length_zipWith, l1, Nat.min_self] at l2
    generalize atypeC canon' b' (List.zipWith (ffIn kid1E) sts' rs₁) (nats idx) (nats mem) = A2 at e2m e2r l2 ⊢
    obtain ⟨m₂, rs₂⟩ := A2
    dsimp only at e2m e2r l2 ⊢
    have hS3 : RSts ea v2 (List.zipWith (ttIn kid2E) sts' rs₁) :=
      tt_ins_rel (n := 2) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hs e1r l1 hv2
    have hz3 : (nats idx).length = (List.zipWith (ttIn kid2E) sts' rs₁).length := by simp [l1, hidx]
    obtain ⟨e3m, e3r⟩ := ih c (by omega) hx.2.2 _ _ _ _ _ _ _ rkc hS3 hz3 _ hp3
    have l3 := atypeC_len' canon' c' (List.zipWith (ttIn kid2E) sts' rs₁) (nats idx) (nats mem) hz3
    simp only [List.length_zipWith, l1, Nat.min_self] at l3
    generalize atypeC canon' c' (List.zipWith (ttIn kid2E) sts' rs₁) (nats idx) (nats mem) = A3 at e3m e3r l3 ⊢
    obtain ⟨m₃, rs₃⟩ := A3
    dsimp only at e3m e3r l3 ⊢
    have hr := ite_outs_rel hs e1r e2r e3r l1 l2 l3 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨e1m, e2m, e3m, ha⟩, hr⟩
  case And.and a b a' b' =>
    obtain ⟨_, ka, kb, hk, rka, rkb⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨vb, hvb, h2'⟩ := bind_eq_ok h2
    obtain rfl := vt_kid1 hk hvb
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2'
    obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
    obtain ⟨rs, hrs, h5⟩ := bind_eq_ok h4
    obtain ⟨anns, hanns, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq] at h6; subst h6
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.1 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hS2 : RSts ea v1 (List.zipWith (ffIn kid1E) sts' rs₁) :=
      ff_ins_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs e1r l1 hv1
    have hz2 : (nats idx).length = (List.zipWith (ffIn kid1E) sts' rs₁).length := by simp [l1, hidx]
    obtain ⟨e2m, e2r⟩ := ih b (by omega) hx.2 _ _ _ _ _ _ _ rkb hS2 hz2 _ hp2
    have l2 := atypeC_len' canon' b' (List.zipWith (ffIn kid1E) sts' rs₁) (nats idx) (nats mem) hz2
    simp only [List.length_zipWith, l1, Nat.min_self] at l2
    generalize atypeC canon' b' (List.zipWith (ffIn kid1E) sts' rs₁) (nats idx) (nats mem) = A2 at e2m e2r l2 ⊢
    obtain ⟨m₂, rs₂⟩ := A2
    dsimp only at e2m e2r l2 ⊢
    have hr := and_outs_rel hs e1r e2r l1 l2 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨e1m, e2m, ha⟩, hr⟩
  case Or.or a b a' b' =>
    obtain ⟨_, ka, kb, hk, rka, rkb⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨vb, hvb, h2'⟩ := bind_eq_ok h2
    obtain rfl := vt_kid1 hk hvb
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2'
    obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
    obtain ⟨rs, hrs, h5⟩ := bind_eq_ok h4
    obtain ⟨anns, hanns, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq] at h6; subst h6
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.1 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hS2 : RSts ea v1 (List.zipWith (ttIn kid1E) sts' rs₁) :=
      tt_ins_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs e1r l1 hv1
    have hz2 : (nats idx).length = (List.zipWith (ttIn kid1E) sts' rs₁).length := by simp [l1, hidx]
    obtain ⟨e2m, e2r⟩ := ih b (by omega) hx.2 _ _ _ _ _ _ _ rkb hS2 hz2 _ hp2
    have l2 := atypeC_len' canon' b' (List.zipWith (ttIn kid1E) sts' rs₁) (nats idx) (nats mem) hz2
    simp only [List.length_zipWith, l1, Nat.min_self] at l2
    generalize atypeC canon' b' (List.zipWith (ttIn kid1E) sts' rs₁) (nats idx) (nats mem) = A2 at e2m e2r l2 ⊢
    obtain ⟨m₂, rs₂⟩ := A2
    dsimp only at e2m e2r l2 ⊢
    have hr := or_outs_rel hs e1r e2r l1 l2 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨e1m, e2m, ha⟩, hr⟩
  case UnaryApp.unaryApp o a o' a' =>
    obtain ⟨_, ka, hk, rka⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
    obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
    obtain ⟨uo, huo, h5⟩ := bind_eq_ok h4
    simp only [Result.ok.injEq] at h5; subst h5
    rw [clone_unary_op_ok _ _ huo]
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.2 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hr := unary_outs_rel hx.1 hs e1r l1 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨hx.1, e1m, ha⟩, hr⟩
  case BinaryApp.binaryApp o a b o' a' b' =>
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨_, ka, kb, hk, rka, rkb⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨vb, hvb, h2'⟩ := bind_eq_ok h2
    obtain rfl := vt_kid1 hk hvb
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2'
    obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
    obtain ⟨rs, hrs, h5⟩ := bind_eq_ok h4
    obtain ⟨anns, hanns, h6⟩ := bind_eq_ok h5
    obtain ⟨bo, hbo, h7⟩ := bind_eq_ok h6
    simp only [Result.ok.injEq] at h7; subst h7
    rw [clone_binary_op_ok _ _ hbo]
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.1 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hS2 : RSts ea v1 (downE kid1E sts') := down_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs hv1
    obtain ⟨e2m, e2r⟩ := ih b (by omega) hx.2 _ _ _ _ _ _ _ rkb hS2 (hl0 _) _ hp2
    have l2 := atypeC_len' canon' b' (downE kid1E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l2
    generalize atypeC canon' b' (downE kid1E sts') (nats idx) (nats mem) = A2 at e2m e2r l2 ⊢
    obtain ⟨m₂, rs₂⟩ := A2
    dsimp only at e2m e2r l2 ⊢
    have hr := binary_outs_rel o hs e1r e2r l1 l2 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨trivial, e1m, e2m, ha⟩, hr⟩
  case GetAttr.getAttr a s a' s' =>
    obtain ⟨_, ka, hk, rka⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
    obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
    obtain ⟨sb, hsb, h5⟩ := bind_eq_ok h4
    simp only [Result.ok.injEq] at h5; subst h5
    rw [clone_bytes_ok _ _ hsb]
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.1 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hr := get_attr_outs_rel hx.2 hs e1r l1 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨e1m, hx.2, ha⟩, hr⟩
  case HasAttr.hasAttr a s a' s' =>
    obtain ⟨_, ka, hk, rka⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
    obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
    obtain ⟨sb, hsb, h5⟩ := bind_eq_ok h4
    simp only [Result.ok.injEq] at h5; subst h5
    rw [clone_bytes_ok _ _ hsb]
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.1 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hr := has_attr_outs_rel hx.2 hs e1r l1 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨e1m, hx.2, ha⟩, hr⟩
  case ExtHasAttr.extHasAttr a s l a' s' l' =>
    obtain ⟨_, ka, hk, rka⟩ := hvt
    simp only [deref_bind] at h
    obtain ⟨va, hva, h0⟩ := bind_eq_ok h
    obtain rfl := vt_kid0 hk hva
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h0
    obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
    obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
    obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
    obtain ⟨sb, hsb, h5⟩ := bind_eq_ok h4
    obtain ⟨pb, hpb, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq] at h6; subst h6
    rw [clone_bytes_ok _ _ hsb, clone_path_ok _ _ hpb]
    have hS1 : RSts ea v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
    obtain ⟨e1m, e1r⟩ := ih a (by omega) hx.1 _ _ _ _ _ _ _ rka hS1 (hl0 _) _ hp1
    have l1 := atypeC_len' canon' a' (downE kid0E sts') (nats idx) (nats mem) (hl0 _)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeC canon' a' (downE kid0E sts') (nats idx) (nats mem) = A1 at e1m e1r l1 ⊢
    obtain ⟨m₁, rs₁⟩ := A1
    dsimp only at e1m e1r l1 ⊢
    have hr := ext_has_attr_outs_rel hx.2.1 hx.2.2 hs e1r l1 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨e1m, hx.2.1, hx.2.2, ha⟩, hr⟩
  case Set.set xs xs' =>
    obtain ⟨_, hk⟩ := hvt
    obtain ⟨⟨ms, cols⟩, hp, h1⟩ := bind_eq_ok h
    obtain ⟨rss, hrss, h2⟩ := bind_eq_ok h1
    obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
    obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq] at h4; subst h4
    obtain ⟨em, ec⟩ := atype_all_list_c_rel n ih xs (by omega) ((RExprs_iff _ _).mp hx)
      ((RVTs_iff _ _).1 hk) hs hidx hp
    simp only [nodeC]
    generalize atypeCList canon' xs' (downE elemsE sts') (nats idx) (nats mem) = A at em ec ⊢
    obtain ⟨ms', rss'⟩ := A
    dsimp only at em ec ⊢
    have hr := set_outs_rel (list_rss_rel ec hrss) hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨em, ha⟩, hr⟩
  case Record.record axs axs' =>
    obtain ⟨_, hk⟩ := hvt
    obtain ⟨⟨ms, cols⟩, hp, h1⟩ := bind_eq_ok h
    obtain ⟨rss, hrss, h2⟩ := bind_eq_ok h1
    obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
    obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq] at h4; subst h4
    obtain ⟨em, hlc, ec⟩ := atype_all_rec_c_rel n ih axs (by omega) ((RAttrExprs_iff _ _).mp hx)
      ((RVTr_iff _ _).1 hk) hs hidx hp
    simp only [nodeC]
    generalize atypeCRec canon' axs' (downE fieldsE sts') (nats idx) (nats mem) = A at em ec ⊢
    obtain ⟨ms', rss'⟩ := A
    dsimp only at em hlc ec ⊢
    have hr := record_outs_rel (rec_rss_rel hlc ec hrss) hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨em, ha⟩, hr⟩
  case Call.call f xs f' xs' =>
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨_, hk⟩ := hvt
    obtain ⟨⟨ms, cols⟩, hp, h1⟩ := bind_eq_ok h
    obtain ⟨rss, hrss, h2⟩ := bind_eq_ok h1
    obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
    obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
    obtain ⟨ef, hef, h5⟩ := bind_eq_ok h4
    simp only [Result.ok.injEq] at h5; subst h5
    rw [clone_ext_fun_ok _ _ hef]
    obtain ⟨em, ec⟩ := atype_all_list_c_rel n ih xs (by omega) ((RExprs_iff _ _).mp hx)
      ((RVTs_iff _ _).1 hk) hs hidx hp
    have l1 := atypeCList_len canon' xs' (downE elemsE sts') (nats idx) (nats mem) (by rw [downE_len]; exact hidx)
    rw [downE_len] at l1
    simp only [nodeC]
    generalize atypeCList canon' xs' (downE elemsE sts') (nats idx) (nats mem) = A at em ec l1 ⊢
    obtain ⟨ms', rss'⟩ := A
    dsimp only at em ec l1 ⊢
    have hr := call_outs_rel f hs (list_rss_rel ec hrss) l1 hrs
    have ha := anns_via_rel hr hanns
    simp only [RMExpr]
    exact ⟨⟨trivial, em, ha⟩, hr⟩

theorem keysOf_len' (row : List Nat) (sts : List (AIn Expr)) (idx : List Nat) (h : idx.length = sts.length) :
    (keysOf row sts idx).length = sts.length := by
  simp [keysOf, h]

theorem map_range_getD' {α : Type} [Inhabited α] (l : List α) :
    (List.range l.length).map (fun r => l.getD r default) = l := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h2]

theorem map_range_getD0 (l : List Nat) :
    (List.range l.length).map (fun r => l.getD r 0) = l := by
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h2]

theorem map_getD_range (mem : List Nat) (n : Nat) (h : ∀ k ∈ mem, k < n) :
    mem.map (fun k => (List.range n).getD k 0) = mem := by
  conv => rhs; rw [← List.map_id mem]
  apply List.map_congr_left
  intro k hk
  rw [List.getD_eq_getElem _ _ (by simpa using h k hk)]; simp

theorem classRes_range {β : Type} (rs : List (Option β)) :
    classRes (List.range rs.length) rs = rs := by
  unfold classRes
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp only [List.getElem_map, List.getElem_range]
  rw [List.getD_eq_getElem _ _ h2]

/-- The grouping of a node when every entry is its own class. -/
theorem group_ident (vs : VarSet) (sts : List (AIn Expr)) (idx mem : List Nat) (hl : idx.length = sts.length)
    (h : (groupFirstFit (keysOf (canonRow canon' vs) sts idx)).1.length = sts.length) :
    (group vs canon' sts idx mem).sts = sts ∧ (group vs canon' sts idx mem).idx = idx ∧
    (group vs canon' sts idx mem).mem = mem.map (fun k => (List.range sts.length).getD k 0) ∧
    (group vs canon' sts idx mem).own = List.range sts.length := by
  have hK := keysOf_len' (canonRow canon' vs) sts idx hl
  obtain ⟨h1, h2⟩ := gff_ident _ (by rw [hK]; exact h)
  rw [hK] at h1 h2
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [group, h1, h2]
  · exact map_range_getD' sts
  · rw [← hl]; exact map_range_getD0 idx

theorem rin_k {sts : alloc.vec.Vec cedarc_kernel.types.In} {sts' : List (AIn Expr)} {ea}
    (hs : RSts ea sts sts') : List.Forall₂ RInK sts.val (sts'.map (·.2)) :=
  hs.2.imp fun _ _ e => RIn.toK e

/-- The walk on one node when the entries are grouped (`group_first_fit` returned `(reps, own)`). -/
theorem atype_all_c_grouped (hc : RCanon canon canon') (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRelC canon canon' x x')
    (x : cedarc_kernel.types.Expr) (hn : esz x < n + 1) {x' : Expr} (hx : RExpr x x') {vt} (hvt : RVT vt x')
    {ea sts sts'} (hs : RSts ea sts sts') {nenv idx mem} (hidx : (nats idx).length = sts'.length)
    {reps own : alloc.vec.Vec Usize}
    (hg : cedarc_kernel.classes.group_first_fit vt.vs canon nenv idx sts = ok (reps, own)) {r}
    (h : (if alloc.vec.Vec.len reps = alloc.vec.Vec.len sts then do
          let b ← cedarc_kernel.walk_c.mem_below mem (alloc.vec.Vec.len sts)
          if b = true then cedarc_kernel.walk_c.atype_node_c x vt ea nenv canon idx sts mem
          else do
            let mem2 ← cedarc_kernel.walk_c.compose_mem mem own
            cedarc_kernel.walk_c.atype_node_c x vt ea nenv canon idx sts mem2
        else do
          let (idx_c, sts_c, ea_c) ← cedarc_kernel.walk_c.select_reps reps idx sts ea
          let mem2 ← cedarc_kernel.walk_c.compose_mem mem own
          let (m, rs) ← cedarc_kernel.walk_c.atype_node_c x vt ea_c nenv canon idx_c sts_c mem2
          let v ← cedarc_kernel.walk_c.expand_outs own reps rs
          ok (m, v)) = ok r) :
    RMExpr r.1 (atypeC canon' x' sts' (nats idx) (nats mem)).1 ∧
    List.Forall₂ ROut r.2.val (atypeC canon' x' sts' (nats idx) (nats mem)).2 := by
  have hvs := RVT_vs hvt
  have hls := hs.len_sts
  obtain ⟨er0, eo0⟩ := group_first_fit_rel hc rfl (rin_k hs) hidx hg
  have er : nats reps = (groupFirstFit (keysOf (canonRow canon' (varsOf x')) sts' (nats idx))).1 := by
    rw [← hvs]; exact er0
  have eo : nats own = (groupFirstFit (keysOf (canonRow canon' (varsOf x')) sts' (nats idx))).2 := by
    rw [← hvs]; exact eo0
  clear er0 eo0
  rw [atypeC_split]
  have hK := keysOf_len' (canonRow canon' (varsOf x')) sts' (nats idx) hidx
  have hgs : (group (varsOf x') canon' sts' (nats idx) (nats mem)).sts =
      (nats reps).map (fun r => sts'.getD r default) := by simp only [group, er]
  have hgi : (group (varsOf x') canon' sts' (nats idx) (nats mem)).idx =
      (nats reps).map (fun r => (nats idx).getD r 0) := by simp only [group, er]
  have hgm : (group (varsOf x') canon' sts' (nats idx) (nats mem)).mem =
      (nats mem).map (fun k => (nats own).getD k 0) := by simp only [group, eo]
  have hgo : (group (varsOf x') canon' sts' (nats idx) (nats mem)).own = nats own := by
    simp only [group, eo]
  split at h
  · rename_i hlen
    have hlen' : (nats reps).length = sts'.length := by
      have := congrArg UScalar.val hlen; simp only [alloc.vec.Vec.len] at this
      rw [nats_len]; simpa [hls] using this
    obtain ⟨g1, g2, g3, g4⟩ := group_ident (canon' := canon') (varsOf x') sts' (nats idx) (nats mem) hidx
      (by rw [← er]; exact hlen')
    rw [g1, g2, g3, g4]
    obtain ⟨b, hb, h1⟩ := bind_eq_ok h
    have eb := mem_below_rel hb
    rw [len_val, hls] at eb
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte] at h1
      obtain ⟨mem2, hm2, h2⟩ := bind_eq_ok h1
      have em2 := compose_mem_rel hm2
      obtain ⟨n1, n2⟩ := atype_node_c_rel n ih x hn hx hvt hs hidx h2
      have hown : nats own = List.range sts'.length := by
        rw [eo, (gff_ident _ (by rw [hK, ← er]; exact hlen')).2, hK]
      rw [em2, hown] at n1 n2
      have hl := nodeC_len canon' x' sts' (nats idx) ((nats mem).map fun k => (List.range sts'.length).getD k 0) hidx
      have hcr := classRes_range (nodeC canon' x' sts' (nats idx) ((nats mem).map fun k => (List.range sts'.length).getD k 0)).2
      rw [hl] at hcr
      refine ⟨n1, ?_⟩
      rw [hcr]; exact n2
    · simp only [↓reduceIte] at h1
      have hall := eb.1 rfl
      rw [map_getD_range _ _ hall]
      obtain ⟨n1, n2⟩ := atype_node_c_rel n ih x hn hx hvt hs hidx h1
      have hl := nodeC_len canon' x' sts' (nats idx) (nats mem) hidx
      have hcr := classRes_range (nodeC canon' x' sts' (nats idx) (nats mem)).2
      rw [hl] at hcr
      refine ⟨n1, ?_⟩
      rw [hcr]; exact n2
  · rename_i hlen
    obtain ⟨⟨idx_c, sts_c, ea_c⟩, hsel, h1⟩ := bind_eq_ok h
    obtain ⟨mem2, hm2, h2⟩ := bind_eq_ok h1
    obtain ⟨⟨m, rs⟩, hnode, h3⟩ := bind_eq_ok h2
    obtain ⟨v, hv, h4⟩ := bind_eq_ok h3
    simp only [Result.ok.injEq] at h4; subst h4
    have hsrt : (nats reps).Pairwise (· < ·) := by rw [er]; exact gff_sorted _
    have hRlt : ∀ r ∈ nats reps, r < sts'.length := by
      intro r hr; rw [er] at hr; have := gff_reps_lt _ r hr; omega
    obtain ⟨ei, esel⟩ := select_reps_rel hs hsrt hRlt hidx hsel
    have em2 := compose_mem_rel hm2
    have hidc : (nats idx_c).length = ((nats reps).map (fun r => sts'.getD r default)).length := by
      rw [ei]; simp
    obtain ⟨n1, n2⟩ := atype_node_c_rel n ih x hn hx hvt esel hidc hnode
    rw [ei, em2] at n1 n2
    rw [hgs, hgi, hgm, hgo]
    refine ⟨n1, ?_⟩
    have hnl := nodeC_len canon' x' ((nats reps).map (fun r => sts'.getD r default))
      ((nats reps).map (fun r => (nats idx).getD r 0)) ((nats mem).map fun k => (nats own).getD k 0) (by simp)
    have hrsl : rs.val.length = (nats reps).length := by rw [n2.length_eq, hnl]; simp
    have hOl : (nats own).length = sts'.length := by rw [eo, gff_own_len, hK]
    have hown_lt : ∀ k ∈ nats own, k < rs.val.length := by
      intro k hk
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hk
      have := gff_own_lt (keysOf (canonRow canon' (varsOf x')) sts' (nats idx)) i (by rw [hK]; omega)
      rw [← eo, ← er, List.getD_eq_getElem _ _ hi] at this
      omega
    have h3' : ∀ c (hc : c < (nats reps).length), (nats reps)[c] < (nats own).length ∧
        (nats own).getD (nats reps)[c] 0 = c := by
      intro c hc'
      have hc2 : c < (groupFirstFit (keysOf (canonRow canon' (varsOf x')) sts' (nats idx))).1.length := by
        rw [← er]; exact hc'
      obtain ⟨a1, a2⟩ := gff_own_rep _ c hc2
      have e1 : (nats reps)[c] = (groupFirstFit (keysOf (canonRow canon' (varsOf x')) sts' (nats idx))).1[c] := by
        simp only [er]
      rw [e1, eo]
      exact ⟨by rw [gff_own_len]; exact a1, a2⟩
    rw [expand_outs_eq hown_lt hrsl.symm h3' hv]
    exact classRes_rel n2 _ hown_lt

theorem atype_all_c_rel_n (hc : RCanon canon canon') :
    ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRelC canon canon' x x'
  | 0, _, h, _, _ => by omega
  | n + 1, x, hn, x', hx => by
    intro vt ea nenv idx sts mem sts' hvt hs hidx r h
    have hls := hs.len_sts
    rw [cedarc_kernel.walk_c.atype_all_c.eq_def] at h
    dsimp only at h
    split at h
    · rename_i hle
      obtain ⟨b, hb, h1⟩ := bind_eq_ok h
      have eb := mem_below_rel hb
      rw [len_val, hls] at eb
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h1
        obtain ⟨⟨reps, own⟩, hg, h2⟩ := bind_eq_ok h1
        exact atype_all_c_grouped hc n (atype_all_c_rel_n hc n) x hn hx hvt hs hidx hg h2
      · simp only [↓reduceIte] at h1
        have hle' : sts'.length ≤ 1 := by
          have := (UScalar.le_equiv _ _).mp hle; simp [alloc.vec.Vec.len] at this; omega
        have hK := keysOf_len' (canonRow canon' (varsOf x')) sts' (nats idx) hidx
        obtain ⟨g1, g2, g3, g4⟩ := group_ident (canon' := canon') (varsOf x') sts' (nats idx) (nats mem) hidx
          (by rw [gff_small _ (by omega), hK])
        rw [atypeC_split, g1, g2, g3, g4, map_getD_range _ _ (eb.1 rfl)]
        obtain ⟨n1, n2⟩ := atype_node_c_rel n (atype_all_c_rel_n hc n) x hn hx hvt hs hidx h1
        have hl := nodeC_len canon' x' sts' (nats idx) (nats mem) hidx
        have hcr := classRes_range (nodeC canon' x' sts' (nats idx) (nats mem)).2
        rw [hl] at hcr
        refine ⟨n1, ?_⟩
        rw [hcr]; exact n2
    · obtain ⟨⟨reps, own⟩, hg, h1⟩ := bind_eq_ok h
      exact atype_all_c_grouped hc n (atype_all_c_rel_n hc n) x hn hx hvt hs hidx hg h1

/-- The class walk (`walk_c.rs`) refines `Merged.atypeC` (`MergedTyping.lean`): on related inputs
    (`RSts` for the entries and their environments, `RVT` for the tree of `x`, `RCanon` for the
    canon table, the positions `idx` and the map `mem` as numbers), when `atype_all_c` returns
    `ok (m, rs)`, `m` is related to the `MTypedExpr` of `atypeC` and `rs` to its results, entry by
    entry. -/
theorem atype_all_c_rel (hc : RCanon canon canon') {x : cedarc_kernel.types.Expr} {x' : Expr}
    (hx : RExpr x x') {vt} (hvt : RVT vt x') {ea sts} {sts' : List (AIn Expr)} (hs : RSts ea sts sts')
    {nenv idx mem} (hidx : (nats idx).length = sts'.length) {r}
    (h : cedarc_kernel.walk_c.atype_all_c x vt ea nenv canon idx sts mem = ok r) :
    RMExpr r.1 (atypeC canon' x' sts' (nats idx) (nats mem)).1 ∧
    List.Forall₂ ROut r.2.val (atypeC canon' x' sts' (nats idx) (nats mem)).2 :=
  atype_all_c_rel_n hc (esz x + 1) x (by omega) hx vt ea nenv idx sts mem sts' hvt hs hidx r h

end Walk

end CedarcProofs
