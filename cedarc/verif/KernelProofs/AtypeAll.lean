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

import KernelProofs.Walk

/-!
# `atype_all` refines `Merged.atypeAll`

`atype_all_rel`: if `atype_all x envs sts` returns `ok (m, rs)` on inputs related to the Lean
inputs `sts'` (`RSts`) and `x` is related to `x'`, then `m` is related to the `MTypedExpr` of
`atypeAll x' sts'` (`spec/CedarcSpec/Exec/MergedTyping.lean:464`) and `rs` to its results, one
per environment. The proof is by induction on the size `esz` of the Rust expression, as
`substitute_action_rel_n` (`KernelProofs/Subst.lean`).

The list forms differ in shape. `atype_all_list` and `atype_all_rec` loop over the
element index `j`, give element `j` the inputs `elem_ins rec j sts`, and collect its results
per element (`cols[j]`); `atypeAllList` takes `downE headE` and `downE List.tail` once per element
and prepends to per-environment lists. At index `j` the loop is related to
`atypeAllList (xs'.drop j) (downE (fun y => (elemsE y).drop j) sts')`; the per-element results
are related to the per-environment lists by `RColsG`, which `list_rss` and `rec_rss` turn into
the relations `ROptRes` and `ROptFields` of `set_outs_rel`, `record_outs_rel` and
`call_outs_rel` (`KernelProofs/Walk.lean`).
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace KernelProofs

/-! ### Lengths -/

mutual
/-- `atypeAll` has one result per input. -/
theorem atypeAll_len : ∀ (x : Expr) (sts : List (AIn Expr)), (atypeAll x sts).2.length = sts.length
  | .lit _, _ => by simp [atypeAll]
  | .var v, sts => by cases v <;> simp [atypeAll]
  | .ite x₁ x₂ x₃, sts => by
    simp [atypeAll, atypeAll_len x₁, atypeAll_len x₂, atypeAll_len x₃, downE]
  | .and x₁ x₂, sts => by simp [atypeAll, atypeAll_len x₁, atypeAll_len x₂, downE]
  | .or x₁ x₂, sts => by simp [atypeAll, atypeAll_len x₁, atypeAll_len x₂, downE]
  | .unaryApp _ x₁, sts => by simp [atypeAll, atypeAll_len x₁, downE]
  | .binaryApp _ x₁ x₂, sts => by simp [atypeAll, atypeAll_len x₁, atypeAll_len x₂, downE]
  | .getAttr x₁ _, sts => by simp [atypeAll, atypeAll_len x₁, downE]
  | .hasAttr x₁ _, sts => by simp [atypeAll, atypeAll_len x₁, downE]
  | .extHasAttr x₁ _ _, sts => by simp [atypeAll, atypeAll_len x₁, downE]
  | .set xs, sts => by simp [atypeAll, atypeAllList_len xs, downE]
  | .record axs, sts => by simp [atypeAll, atypeAllRec_len axs, downE]
  | .call _ xs, sts => by simp [atypeAll, atypeAllList_len xs, downE]

theorem atypeAllList_len : ∀ (xs : List Expr) (sts : List (AIn (List Expr))),
    (atypeAllList xs sts).2.length = sts.length
  | [], sts => by simp [atypeAllList]
  | x :: xs, sts => by simp [atypeAllList, atypeAll_len x, atypeAllList_len xs, downE]

theorem atypeAllRec_len : ∀ (axs : List (Attr × Expr)) (sts : List (AIn (List (Attr × Expr)))),
    (atypeAllRec axs sts).2.length = sts.length
  | [], sts => by simp [atypeAllRec]
  | (_, x) :: axs, sts => by simp [atypeAllRec, atypeAll_len x, atypeAllRec_len axs, downE]
end

theorem downE_len {α β : Type} (f : α → β) (sts : List (AIn α)) : (downE f sts).length = sts.length := by
  simp [downE]

/-! ### `resOf` -/

theorem res_of_rel {o : cedarc_kernel.types.Out} {r : Option ResultType} (h : ROut o r) {o'}
    (h' : cedarc_kernel.walk.res_of o = ok o') : RRes o' (resOf r) := by
  have e := RRes_resOf h
  unfold cedarc_kernel.walk.res_of at h'
  cases o <;> dsimp only at h' <;> simp only [Result.ok.injEq] at h' <;> subst h'
  · rcases r with _ | _ | _ <;> simp_all [ROut, RRes, resOf]
  · rcases r with _ | _ | _ <;> simp_all [ROut, RRes, resOf]
  · exact e

/-! ### Element inputs -/

theorem elem_at_rel {j : Usize} {xs : alloc.vec.Vec cedarc_kernel.types.Expr} {l : List Expr}
    (hl : List.Forall₂ RExpr xs.val l) {r} (h : cedarc_kernel.walk.elem_at j xs = ok r) :
    RExpr r (headE (l.drop j.val)) := by
  unfold cedarc_kernel.walk.elem_at at h
  dsimp only at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok he
    rw [clone_expr_ok _ _ h1]
    have hj' : j.val < l.length := by rw [← hl.length_eq]; exact hj
    rw [List.drop_eq_getElem_cons hj']
    simpa [headE] using forall₂_get hl j.val hj hj'
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by rw [← hl.length_eq]; omega)]
    simp [headE, RExpr, RPrim]

theorem elem_e_rel (j : Usize) {y : cedarc_kernel.types.Expr} {y' : Expr} (hy : RExpr y y') {r}
    (h : cedarc_kernel.walk.elem_e j y = ok r) : RExpr r (headE ((elemsE y').drop j.val)) := by
  unfold cedarc_kernel.walk.elem_e at h
  cases y <;> cases y' <;> simp only [RExpr] at hy <;> dsimp only at h <;>
    first
    | (simp only [Result.ok.injEq] at h; subst h; simp [elemsE, headE, RExpr, RPrim])
    | exact elem_at_rel ((RExprs_iff _ _).mp hy) h
    | exact elem_at_rel ((RExprs_iff _ _).mp hy.2) h

theorem field_e_rel (j : Usize) {y : cedarc_kernel.types.Expr} {y' : Expr} (hy : RExpr y y') {r}
    (h : cedarc_kernel.walk.field_e j y = ok r) : RExpr r (headRE ((fieldsE y').drop j.val)) := by
  unfold cedarc_kernel.walk.field_e at h
  cases y <;> cases y' <;> simp only [RExpr] at hy <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; simp [fieldsE, headRE, RExpr, RPrim]))
  rename_i axs axs'
  have hl := (RAttrExprs_iff _ _).mp hy
  simp only [fieldsE]
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨_, hpe⟩ := index_eq_ok hp
    obtain ⟨a, e⟩ := p
    rw [clone_expr_ok _ _ h1]
    have hj' : j.val < axs'.length := by rw [← hl.length_eq]; exact hj
    rw [List.drop_eq_getElem_cons hj']
    have hR := forall₂_get hl j.val hj hj'
    rw [← hpe] at hR
    generalize axs'[j.val] = q at hR ⊢
    obtain ⟨a', x'⟩ := q
    simpa [headRE] using hR.2
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h; subst h
    rw [List.drop_eq_nil_of_le (by rw [← hl.length_eq]; omega)]
    simp [headRE, RExpr, RPrim]

theorem elem_ins_gen (rec : Bool) (j : Usize) (F : Expr → Expr)
    (hF : ∀ st s o, RIn st s → cedarc_kernel.walk.elem_in rec j st = ok o →
      RIn o (s.map fun (y, c) => (F y, c)))
    {envs sts sts'} (hs : RSts envs sts sts') {r} (h : cedarc_kernel.walk.elem_ins rec j sts = ok r) :
    RSts envs r (downE F sts') := by
  refine ⟨by simpa [downE, Function.comp_def] using hs.1, ?_⟩
  have hl := hs.len_sts
  refine imap_loop sts.val.length _ (by simp [downE, hl]) RIn (cedarc_kernel.walk.elem_ins_loop rec j sts) ?_ r h
  intro out i r h
  rw [cedarc_kernel.walk.elem_ins_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    refine Or.inl ⟨hi, _, out1, i1, ⟨by simp [downE]; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h4⟩
    simp only [downE, List.map_map, List.getElem_map, Function.comp_def]
    exact hF _ _ _ (hs.st i.val hi (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- The inputs of element `j` of a set or call. -/
theorem elem_ins_rel (j : Usize) {envs sts sts'} (hs : RSts envs sts sts') {r}
    (h : cedarc_kernel.walk.elem_ins false j sts = ok r) :
    RSts envs r (downE (fun y => headE ((elemsE y).drop j.val)) sts') := by
  refine elem_ins_gen false j _ (fun st s o hst ho => ?_) hs h
  unfold cedarc_kernel.walk.elem_in at ho
  cases st <;> rcases s with _ | ⟨y', c'⟩ <;> simp only [RIn] at hst <;> dsimp only at ho
  · simp only [Result.ok.injEq] at ho; subst ho; simp [RIn]
  · simp only [Bool.false_eq_true, ↓reduceIte] at ho
    obtain ⟨e, he, h1⟩ := bind_eq_ok ho
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_caps_ok _ _ hv]
    exact ⟨elem_e_rel j hst.1 he, hst.2⟩

/-- The inputs of field `j` of a record. -/
theorem field_ins_rel (j : Usize) {envs sts sts'} (hs : RSts envs sts sts') {r}
    (h : cedarc_kernel.walk.elem_ins true j sts = ok r) :
    RSts envs r (downE (fun y => headRE ((fieldsE y).drop j.val)) sts') := by
  refine elem_ins_gen true j _ (fun st s o hst ho => ?_) hs h
  unfold cedarc_kernel.walk.elem_in at ho
  cases st <;> rcases s with _ | ⟨y', c'⟩ <;> simp only [RIn] at hst <;> dsimp only at ho
  · simp only [Result.ok.injEq] at ho; subst ho; simp [RIn]
  · simp only [↓reduceIte] at ho
    obtain ⟨e, he, h1⟩ := bind_eq_ok ho
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_caps_ok _ _ hv]
    exact ⟨field_e_rel j hst.1 he, hst.2⟩

/-! ### Per-element results against per-environment lists -/

/-- An input is dead exactly where the Lean input is `none`. -/
def RLive {α : Type} : cedarc_kernel.types.In → Option α → Prop
  | .Dead, none => True
  | .Live _ _, some _ => True
  | _, _ => False

theorem rlive_downE {α : Type} {envs sts sts'} (hs : RSts envs sts sts') (f : Expr → α) :
    List.Forall₂ (fun st (s : AIn α) => RLive st s.2) sts.val (downE f sts') := by
  have h := hs.2
  rw [List.forall₂_map_right_iff] at h
  simp only [downE, List.forall₂_map_right_iff]
  exact h.imp fun a b hab => by
    rcases b with ⟨_, _ | _⟩ <;> cases a <;> simp_all [RIn, RLive]

/-- Environment `i` of the per-environment lists: `none` where dead, otherwise the list of the
    elements' results, related element by element to the columns. -/
def RColAt {α β : Type} (E : α → β → Prop) : cedarc_kernel.types.In → List α → Option (List β) → Prop
  | .Dead, _, none => True
  | .Live _ _, cols, some l => List.Forall₂ E cols l
  | _, _, _ => False

/-- The columns `cols` (one per element, each with one entry per environment) against Lean's
    per-environment lists `rss`, `E i` relating the column of an element to its entry in
    environment `i`. -/
def RColsG {α β : Type} (E : Nat → α → β → Prop) (sts : alloc.vec.Vec cedarc_kernel.types.In)
    (cols : List α) (rss : List (Option (List β))) : Prop :=
  rss.length = sts.val.length ∧
  ∀ i (h1 : i < sts.val.length) (h2 : i < rss.length), RColAt (E i) sts.val[i] cols rss[i]

/-- The column of an element in environment `i`: its result there, after `res_of`. -/
def RCol (i : Nat) (col : alloc.vec.Vec cedarc_kernel.types.Out) (x : ResultType) : Prop :=
  ∃ h : i < col.val.length, ∀ o, cedarc_kernel.walk.res_of col.val[i] = ok o → RRes o x

/-- The column of a record field, with the field's attribute. -/
def RColF (i : Nat) (p : alloc.vec.Vec Std.U8 × alloc.vec.Vec cedarc_kernel.types.Out)
    (q : Attr × ResultType) : Prop :=
  RStr p.1 q.1 ∧ RCol i p.2 q.2

theorem RColsG_nil {α β γ : Type} (E : Nat → α → β → Prop) {sts : alloc.vec.Vec cedarc_kernel.types.In}
    {S : List (AIn γ)} (hS : List.Forall₂ (fun st (s : AIn γ) => RLive st s.2) sts.val S) :
    RColsG E sts [] (S.map fun s => s.2.map fun _ => ([] : List β)) := by
  refine ⟨by simp [hS.length_eq], fun i h1 h2 => ?_⟩
  have hi : i < S.length := by simpa using h2
  have := forall₂_get hS i h1 hi
  simp only [List.getElem_map]
  revert this
  generalize S[i] = s
  cases sts.val[i] <;> rcases s with ⟨_, _ | _⟩ <;> simp [RLive, RColAt]

theorem RColsG_cons {α β γ : Type} {E : Nat → α → β → Prop} {sts : alloc.vec.Vec cedarc_kernel.types.In}
    {c : α} {ct : List α} {rs : List γ} {rss : List (Option (List β))} (g : γ → β)
    (hl : rs.length = sts.val.length) (hc : ∀ i (h : i < rs.length), E i c (g rs[i]))
    (h : RColsG E sts ct rss) :
    RColsG E sts (c :: ct) (List.zipWith (fun r rs => rs.map (g r :: ·)) rs rss) := by
  obtain ⟨hl2, h⟩ := h
  refine ⟨by simp [hl, hl2], fun i h1 h2 => ?_⟩
  have := h i h1 (by omega)
  have hci := hc i (by omega)
  simp only [List.getElem_zipWith]
  revert this hci
  generalize rss[i] = q
  generalize rs[i] = x
  cases sts.val[i] <;> cases q <;> simp only [RColAt, Option.map_none, Option.map_some] <;>
    intro hq hx
  · trivial
  · exact hq.elim
  · exact hq.elim
  · exact List.Forall₂.cons hx hq

/-- The columns while `column` moves environment `i` out of them: columns before `k` are
    moved past `i`, the others still agree with `cols` from `i` on. -/
def RColsAt (i k : Nat) (a b : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)) : Prop :=
  a.val.length = b.val.length ∧ ∀ q (h1 : q < a.val.length) (h2 : q < b.val.length),
    (q < k → RFrom (i + 1) a.val[q] b.val[q]) ∧ (k ≤ q → RFrom i a.val[q] b.val[q])

/-- One step of `column`/`rec_column`: column `k` moves environment `i` out. -/
theorem RColsAt.step {i : Usize} {k k1 : Usize} {a b : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)}
    (hI : RColsAt i.val k.val a b) (hk : k.val < a.val.length) {v back}
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (alloc.vec.Vec cedarc_kernel.types.Out))
      a k = ok (v, back)) {o v1} (ho : cedarc_kernel.walk.take_out v i = ok (o, v1)) (hk1 : k1.val = k.val + 1) :
    ∃ hkb : k.val < b.val.length, ∃ hib : i.val < b.val[k.val].val.length, o = b.val[k.val].val[i.val] ∧
      RColsAt i.val k1.val (back v1) b := by
  obtain ⟨_, rfl, hback⟩ := index_mut_eq_ok hm
  have hkb : k.val < b.val.length := hI.1 ▸ hk
  obtain ⟨hib, rfl, g⟩ := take_out_from' ((hI.2 k.val hk hkb).2 (Nat.le_refl _)) ho
  refine ⟨hkb, hib, rfl, by rw [hback]; simp [hI.1], fun q h1 h2 => ?_⟩
  have h1' : q < a.val.length := by rw [hback] at h1; simpa using h1
  have e := hI.2 q h1' h2
  simp only [hback, List.getElem_set]
  by_cases hq : k.val = q
  · subst hq; simp only [↓reduceIte]; exact ⟨fun _ => g, fun _ => by omega⟩
  · simp only [hq, ↓reduceIte]
    exact ⟨fun h => e.1 (by omega), fun h => e.2 (by omega)⟩

theorem RColsAt.start {i : Nat} {a b : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)}
    (h : RCols i a b) : RColsAt i 0 a b :=
  ⟨h.1, fun q h1 h2 => ⟨fun h => absurd h (Nat.not_lt_zero _), fun _ => h.2 q h1 h2⟩⟩

theorem RColsAt.done {i k : Nat} {a b : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)}
    (h : RColsAt i k a b) (hk : b.val.length ≤ k) : RCols (i + 1) a b :=
  ⟨h.1, fun q h1 h2 => (h.2 q h1 h2).1 (by omega)⟩

/-- One column of a set's or call's elements: `column` in environment `i`, moving the results
    out of the columns. -/
theorem column_rel {i : Usize} {cols0 cols : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)}
    {l : List ResultType} (h : List.Forall₂ (RCol i.val) cols0.val l) (hc : RCols i.val cols cols0) {r}
    (hr : cedarc_kernel.walk.column i cols = ok r) :
    List.Forall₂ RRes r.1.val l ∧ RCols (i.val + 1) r.2 cols0 := by
  have hl := h.length_eq
  have H := imap_loop_st2 cols0.val.length _ hl RRes (fun k s => RColsAt i.val k s cols0)
    (fun s => cedarc_kernel.walk.column_loop i s) ?step cols r (RColsAt.start hc) hr
  · obtain ⟨hf, j, hj, hJ⟩ := H
    exact ⟨hf, hJ.done hj⟩
  case step =>
  intro a out k r hI h'
  rw [cedarc_kernel.walk.column_loop.eq_1] at h'
  split at h'
  · rename_i hk; rw [usize_lt_len] at hk
    obtain ⟨⟨v, back⟩, hv, h1⟩ := bind_eq_ok h'
    obtain ⟨⟨o, v1⟩, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨out1, hout, h4⟩ := bind_eq_ok h3
    obtain ⟨k1, hk1, h5⟩ := bind_eq_ok h4
    have hk1v := add1_eq_ok hk1
    obtain ⟨hkb, hib, rfl, hI1⟩ := hI.step hk hv ho hk1v
    refine Or.inl ⟨hkb, _, _, out1, k1, ⟨by omega, ?_⟩, push_eq_ok hout, hk1v, hI1, h5⟩
    obtain ⟨_, hc⟩ := forall₂_get h k.val hkb (by omega)
    exact hc _ ho1
  · rename_i hk; rw [usize_lt_len] at hk
    simp only [Result.ok.injEq] at h'
    exact Or.inr ⟨by have := hI.1; omega, h'.symm⟩

/-- `list_rss`: the per-environment lists of a set's or call's elements. -/
theorem list_rss_rel {sts : alloc.vec.Vec cedarc_kernel.types.In}
    {cols : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)} {rss' : List (Option (List ResultType))}
    (h : RColsG RCol sts cols.val rss') {r} (hr : cedarc_kernel.walk.list_rss sts cols = ok r) :
    List.Forall₂ ROptRes r.val rss' := by
  obtain ⟨hl, hc⟩ := h
  refine imap_loop_st sts.val.length _ hl.symm ROptRes (fun j s => RCols j s cols)
    (fun s => cedarc_kernel.walk.list_rss_loop sts s) ?_ cols r (RCols.refl _) hr
  intro a out i r hI h'
  rw [cedarc_kernel.walk.list_rss_loop.eq_1] at h'
  split at h'
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h'
    obtain ⟨⟨a1, out1⟩, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    have ec := hc i.val hi (by omega)
    refine Or.inl ⟨hi, ?_⟩
    revert ho1 ec
    cases sts.val[i.val] <;> intro ho1 ec <;> dsimp only at ho1
    · obtain ⟨out2, ho2, h4⟩ := bind_eq_ok ho1
      simp only [Result.ok.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
      refine ⟨_, a, out2, i1, ⟨by omega, ?_⟩, push_eq_ok ho2, hi1v, hi1v ▸ hI.succ, h3⟩
      revert ec; generalize rss'[i.val] = q; cases q <;> simp [RColAt, ROptRes]
    · obtain ⟨⟨v, a2⟩, hv, h4⟩ := bind_eq_ok ho1
      obtain ⟨out2, ho2, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq, Prod.mk.injEq] at h5; obtain ⟨rfl, rfl⟩ := h5
      obtain ⟨l, hq, ec'⟩ : ∃ l, rss'[i.val] = some l ∧ List.Forall₂ (RCol i.val) cols.val l := by
        revert ec; generalize rss'[i.val] = q; cases q <;> simp [RColAt]
      obtain ⟨ev, ea⟩ := column_rel ec' hI hv
      refine ⟨_, a2, out2, i1, ⟨by omega, ?_⟩, push_eq_ok ho2, hi1v, hi1v ▸ ea, h3⟩
      simp only [hq, ROptRes]; exact ev
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h'
    exact Or.inr ⟨by omega, h'.symm⟩

/-- One column of a record's fields: `rec_column` in environment `i`, moving the results out
    of the columns. -/
theorem rec_column_rel {i : Usize} {axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)}
    {cols0 cols : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)} {l : List (Attr × ResultType)}
    (hlc : axs.val.length = cols0.val.length)
    (h : List.Forall₂ (RColF i.val) ((axs.val.map Prod.fst).zip cols0.val) l) (hc : RCols i.val cols cols0) {r}
    (hr : cedarc_kernel.walk.rec_column i axs cols = ok r) :
    List.Forall₂ RFieldRes r.1.val l ∧ RCols (i.val + 1) r.2 cols0 := by
  have hl := h.length_eq
  simp only [List.length_zip, List.length_map, hlc, Nat.min_self] at hl
  have H := imap_loop_st2 cols0.val.length _ hl RFieldRes (fun k s => RColsAt i.val k s cols0)
    (fun s => cedarc_kernel.walk.rec_column_loop i axs s) ?step cols r (RColsAt.start hc) hr
  · obtain ⟨hf, j, hj, hJ⟩ := H
    exact ⟨hf, hJ.done hj⟩
  case step =>
  intro a out k r hI h'
  rw [cedarc_kernel.walk.rec_column_loop.eq_1] at h'
  split at h'
  · rename_i hk; rw [usize_lt_len] at hk
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h'
    obtain ⟨hka, hpe⟩ := index_eq_ok hp
    obtain ⟨a', e⟩ := p
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    obtain ⟨⟨v2, back⟩, hv2, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨o, v3⟩, ho, h4⟩ := bind_eq_ok h3
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
    obtain ⟨out1, hout, h6⟩ := bind_eq_ok h5
    obtain ⟨k1, hk1, h7⟩ := bind_eq_ok h6
    have hk1v := add1_eq_ok hk1
    obtain ⟨hkb, hib, rfl, hI1⟩ := hI.step hk hv2 ho hk1v
    rw [clone_bytes_ok _ _ hv1] at hout
    refine Or.inl ⟨hkb, _, _, out1, k1, ⟨by omega, ?_⟩, push_eq_ok hout, hk1v, hI1, h7⟩
    have hz := forall₂_get h k.val (by simp [hlc]; omega) (by omega)
    simp only [List.getElem_zip, List.getElem_map, ← hpe] at hz
    exact ⟨hz.1, hz.2.2 _ ho1⟩
  · rename_i hk; rw [usize_lt_len] at hk
    simp only [Result.ok.injEq] at h'
    exact Or.inr ⟨by have := hI.1; omega, h'.symm⟩

/-- `rec_rss`: the per-environment lists of a record's fields. -/
theorem rec_rss_rel {sts : alloc.vec.Vec cedarc_kernel.types.In}
    {axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)}
    {cols : alloc.vec.Vec (alloc.vec.Vec cedarc_kernel.types.Out)} {rss' : List (Option (List (Attr × ResultType)))}
    (hlc : axs.val.length = cols.val.length)
    (h : RColsG RColF sts ((axs.val.map Prod.fst).zip cols.val) rss') {r}
    (hr : cedarc_kernel.walk.rec_rss sts axs cols = ok r) : List.Forall₂ ROptFields r.val rss' := by
  obtain ⟨hl, hc⟩ := h
  refine imap_loop_st sts.val.length _ hl.symm ROptFields (fun j s => RCols j s cols)
    (fun s => cedarc_kernel.walk.rec_rss_loop sts axs s) ?_ cols r (RCols.refl _) hr
  intro a out i r hI h'
  rw [cedarc_kernel.walk.rec_rss_loop.eq_1] at h'
  split at h'
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h'
    obtain ⟨⟨a1, out1⟩, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    have ec := hc i.val hi (by omega)
    refine Or.inl ⟨hi, ?_⟩
    revert ho1 ec
    cases sts.val[i.val] <;> intro ho1 ec <;> dsimp only at ho1
    · obtain ⟨out2, ho2, h4⟩ := bind_eq_ok ho1
      simp only [Result.ok.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl⟩ := h4
      refine ⟨_, a, out2, i1, ⟨by omega, ?_⟩, push_eq_ok ho2, hi1v, hi1v ▸ hI.succ, h3⟩
      revert ec; generalize rss'[i.val] = q; cases q <;> simp [RColAt, ROptFields]
    · obtain ⟨⟨v, a2⟩, hv, h4⟩ := bind_eq_ok ho1
      obtain ⟨out2, ho2, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq, Prod.mk.injEq] at h5; obtain ⟨rfl, rfl⟩ := h5
      obtain ⟨l, hq, ec'⟩ : ∃ l, rss'[i.val] = some l ∧
          List.Forall₂ (RColF i.val) ((axs.val.map Prod.fst).zip cols.val) l := by
        revert ec; generalize rss'[i.val] = q; cases q <;> simp [RColAt]
      obtain ⟨ev, ea⟩ := rec_column_rel hlc ec' hI hv
      refine ⟨_, a2, out2, i1, ⟨by omega, ?_⟩, push_eq_ok ho2, hi1v, hi1v ▸ ea, h3⟩
      simp only [hq, ROptFields]; exact ev
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h'
    exact Or.inr ⟨by omega, h'.symm⟩

/-! ### The list forms -/

/-- The conclusion of `atype_all_rel` for one expression. -/
def WalkRel (x : cedarc_kernel.types.Expr) (x' : Expr) : Prop :=
  ∀ envs sts (sts' : List (AIn Expr)), RSts envs sts sts' →
    ∀ r, cedarc_kernel.walk.atype_all x envs sts = ok r →
      RMExpr r.1 (atypeAll x' sts').1 ∧ List.Forall₂ ROut r.2.val (atypeAll x' sts').2

theorem downE_head_drop (j : Nat) (sts' : List (AIn Expr)) :
    downE headE (downE (fun y => (elemsE y).drop j) sts') = downE (fun y => headE ((elemsE y).drop j)) sts' := by
  simp [downE, Function.comp_def]

theorem downE_tail_drop (j : Nat) (sts' : List (AIn Expr)) :
    downE List.tail (downE (fun y => (elemsE y).drop j) sts') = downE (fun y => (elemsE y).drop (j + 1)) sts' := by
  simp [downE, Function.comp_def, List.tail_drop]

theorem downE_headR_drop (j : Nat) (sts' : List (AIn Expr)) :
    downE headRE (downE (fun y => (fieldsE y).drop j) sts') = downE (fun y => headRE ((fieldsE y).drop j)) sts' := by
  simp [downE, Function.comp_def]

theorem downE_tailR_drop (j : Nat) (sts' : List (AIn Expr)) :
    downE List.tail (downE (fun y => (fieldsE y).drop j) sts') = downE (fun y => (fieldsE y).drop (j + 1)) sts' := by
  simp [downE, Function.comp_def, List.tail_drop]

/-- The loop of `atype_all_list` from index `j` against `atypeAllList` on the elements from `j`. -/
theorem atype_all_list_loop_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRel x x')
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {envs sts sts'} (hs : RSts envs sts sts') :
    ∀ (m : Nat) (j : Usize) ms cols r, xs.val.length - j.val = m →
      cedarc_kernel.walk.atype_all_list_loop xs envs sts ms cols j = ok r →
      ∃ mt ct, r.1.val = ms.val ++ mt ∧ r.2.val = cols.val ++ ct ∧
        RMExprs mt (atypeAllList (xs'.drop j.val) (downE (fun y => (elemsE y).drop j.val) sts')).1 ∧
        RColsG RCol sts ct (atypeAllList (xs'.drop j.val) (downE (fun y => (elemsE y).drop j.val) sts')).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro j ms cols r hm h
  have hl := hx.length_eq
  rw [cedarc_kernel.walk.atype_all_list_loop.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨e, he, h1⟩ := bind_eq_ok h
    obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨mm, rs⟩, hp, h4⟩ := bind_eq_ok h3
    obtain ⟨ms1, hms1, h5⟩ := bind_eq_ok h4
    obtain ⟨cols1, hcols1, h6⟩ := bind_eq_ok h5
    obtain ⟨j1, hj1, h7⟩ := bind_eq_ok h6
    obtain ⟨_, rfl⟩ := index_eq_ok he
    rw [clone_expr_ok _ _ he1] at hp
    have hj' : j.val < xs'.length := by omega
    have hxj := forall₂_get hx j.val hj hj'
    have hv' := elem_ins_rel j hs hv
    obtain ⟨em, er⟩ := ih _ (by have := evsz_get xs j.val hj; omega) hxj _ _ _ hv' _ hp
    have hj1' := add1_eq_ok hj1
    obtain ⟨mt, ct, hr1, hr2, hmt, hct⟩ :=
      ihm (xs.val.length - j1.val) (by omega) j1 ms1 cols1 r rfl h7
    rw [hj1'] at hmt hct
    have er_len : (atypeAll xs'[j.val] (downE (fun y => headE ((elemsE y).drop j.val)) sts')).2.length =
        sts.val.length := by
      rw [atypeAll_len, downE_len, hs.len_sts]
    refine ⟨mm :: mt, rs :: ct, by simp [hr1, push_eq_ok hms1], by simp [hr2, push_eq_ok hcols1], ?_⟩
    rw [List.drop_eq_getElem_cons hj']
    simp only [atypeAllList, downE_head_drop, downE_tail_drop]
    refine ⟨⟨em, hmt⟩, RColsG_cons resOf er_len
      (fun i hi => ⟨by have := er.length_eq; dsimp only at this ⊢; omega,
        fun o ho => res_of_rel (forall₂_get er i (by have := er.length_eq; dsimp only at this ⊢; omega) hi) ho⟩) hct⟩
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h; subst h
    refine ⟨[], [], by simp, by simp, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [atypeAllList]
    exact ⟨trivial, RColsG_nil RCol (rlive_downE hs _)⟩

theorem atype_all_list_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRel x x')
    (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (hn : evsz xs < n) {xs' : List Expr}
    (hx : List.Forall₂ RExpr xs.val xs') {envs sts sts'} (hs : RSts envs sts sts') {r}
    (h : cedarc_kernel.walk.atype_all_list xs envs sts = ok r) :
    RMExprs r.1.val (atypeAllList xs' (downE elemsE sts')).1 ∧
    RColsG RCol sts r.2.val (atypeAllList xs' (downE elemsE sts')).2 := by
  rw [cedarc_kernel.walk.atype_all_list.eq_def] at h
  obtain ⟨mt, ct, h1, h2, h3, h4⟩ := atype_all_list_loop_rel n ih xs hn hx hs _ 0#usize _ _ r rfl h
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at h1 h2
  have e0 : (0#usize : Usize).val = 0 := rfl
  simp only [e0, List.drop_zero] at h3 h4
  rw [h1, h2]
  exact ⟨h3, h4⟩

/-- The loop of `atype_all_rec` from index `j` against `atypeAllRec` on the fields from `j`. -/
theorem atype_all_rec_loop_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRel x x')
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : List.Forall₂ RAttrExpr axs.val axs') {envs sts sts'}
    (hs : RSts envs sts sts') :
    ∀ (m : Nat) (j : Usize) ms cols r, axs.val.length - j.val = m →
      cedarc_kernel.walk.atype_all_rec_loop axs envs sts ms cols j = ok r →
      ∃ mt ct, r.1.val = ms.val ++ mt ∧ r.2.val = cols.val ++ ct ∧ ct.length = axs.val.length - j.val ∧
        RAttrMExprs mt (atypeAllRec (axs'.drop j.val) (downE (fun y => (fieldsE y).drop j.val) sts')).1 ∧
        RColsG RColF sts (((axs.val.drop j.val).map Prod.fst).zip ct)
          (atypeAllRec (axs'.drop j.val) (downE (fun y => (fieldsE y).drop j.val) sts')).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ihm =>
  intro j ms cols r hm h
  have hl := hx.length_eq
  rw [cedarc_kernel.walk.atype_all_rec_loop.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    obtain ⟨p, hp0, h1⟩ := bind_eq_ok h
    obtain ⟨_, hpe⟩ := index_eq_ok hp0
    obtain ⟨a, e⟩ := p
    obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
    obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨mm, rs⟩, hp, h4⟩ := bind_eq_ok h3
    obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4
    obtain ⟨ms1, hms1, h6⟩ := bind_eq_ok h5
    obtain ⟨cols1, hcols1, h7⟩ := bind_eq_ok h6
    obtain ⟨j1, hj1, h8⟩ := bind_eq_ok h7
    rw [clone_expr_ok _ _ he1] at hp
    rw [clone_bytes_ok _ _ hv2] at hms1
    have hj' : j.val < axs'.length := by omega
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
    generalize axs'[j.val] = q at hxj ⊢
    obtain ⟨a', x'⟩ := q
    obtain ⟨em, er⟩ := ih e (by simp at hsz; omega) hxj.2 _ _ _ hv' _ hp
    have er_len : (atypeAll x' (downE (fun y => headRE ((fieldsE y).drop j.val)) sts')).2.length =
        sts.val.length := by
      rw [atypeAll_len, downE_len, hs.len_sts]
    simp only [atypeAllRec, downE_headR_drop, downE_tailR_drop, List.map_cons, List.zip_cons_cons]
    refine ⟨⟨hxj.1, em, hmt⟩, RColsG_cons (fun r => (a', resOf r)) er_len
      (fun i hi => ⟨hxj.1, by have := er.length_eq; dsimp only at this ⊢; omega,
        fun o ho => res_of_rel (forall₂_get er i (by have := er.length_eq; dsimp only at this ⊢; omega) hi) ho⟩) hct⟩
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h; subst h
    refine ⟨[], [], by simp, by simp, by simp; omega, ?_⟩
    rw [List.drop_eq_nil_of_le (by omega)]
    simp only [atypeAllRec, List.zip_nil_right]
    exact ⟨trivial, RColsG_nil RColF (rlive_downE hs _)⟩

theorem atype_all_rec_rel (n : Nat)
    (ih : ∀ (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' → WalkRel x x')
    (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr)) (hn : avsz axs < n)
    {axs' : List (Attr × Expr)} (hx : List.Forall₂ RAttrExpr axs.val axs') {envs sts sts'}
    (hs : RSts envs sts sts') {r} (h : cedarc_kernel.walk.atype_all_rec axs envs sts = ok r) :
    RAttrMExprs r.1.val (atypeAllRec axs' (downE fieldsE sts')).1 ∧ axs.val.length = r.2.val.length ∧
    RColsG RColF sts ((axs.val.map Prod.fst).zip r.2.val) (atypeAllRec axs' (downE fieldsE sts')).2 := by
  rw [cedarc_kernel.walk.atype_all_rec.eq_def] at h
  obtain ⟨mt, ct, h1, h2, h3, h4, h5⟩ := atype_all_rec_loop_rel n ih axs hn hx hs _ 0#usize _ _ r rfl h
  simp only [alloc.vec.Vec.with_capacity, alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append] at h1 h2
  have e0 : (0#usize : Usize).val = 0 := rfl
  simp only [e0, List.drop_zero, Nat.sub_zero] at h3 h4 h5
  rw [h1, h2]
  exact ⟨h4, h3.symm, h5⟩

/-! ### The walk -/

/-- `clone_expr` returns its argument, so a bind on it can be dropped. -/
theorem bind_clone_expr {β : Type} (x : cedarc_kernel.types.Expr)
    (f : cedarc_kernel.types.Expr → Std.Result β) (r : β)
    (h : (do let e ← cedarc_kernel.clone.clone_expr x; f e) = ok r) : f x = ok r := by
  obtain ⟨e, he, h1⟩ := bind_eq_ok h
  rw [clone_expr_ok _ _ he] at h1; exact h1

theorem atype_all_rel_n : ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr},
    RExpr x x' → WalkRel x x'
  | 0, _, h, _, _ => by omega
  | n + 1, x, hn, x', hx => by
    intro envs sts sts' hs r h
    rw [cedarc_kernel.walk.atype_all.eq_def] at h
    have hls := hs.len_sts
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn <;> dsimp only at h
    case Lit.lit p p' =>
      obtain ⟨rs, hrs, h1⟩ := bind_eq_ok h
      obtain ⟨anns, hanns, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      have hr := lit_outs_rel hx hs hrs
      have ha := anns_of_rel hr hanns
      simp only [atypeAll, RMExpr]
      exact ⟨⟨hx, ha⟩, hr⟩
    case Var.var v v' =>
      obtain ⟨rs, hrs, h1⟩ := bind_eq_ok h
      obtain ⟨anns, hanns, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2 hx
      have hr := var_outs_rel v hs hrs
      have ha := anns_of_rel hr hanns
      refine ⟨?_, hr⟩
      cases v <;> simp only [atypeAll, absVar, RMExpr] at ha ⊢ <;> exact ⟨trivial, ha⟩
    case Ite.ite a b c a' b' c' =>
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      replace h2 := bind_clone_expr _ _ _ h2
      beta_reduce at h2
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
      replace h4 := bind_clone_expr _ _ _ h4
      beta_reduce at h4
      obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4
      obtain ⟨⟨m3, rs3⟩, hp3, h6⟩ := bind_eq_ok h5
      obtain ⟨rs, hrs, h7⟩ := bind_eq_ok h6
      obtain ⟨anns, hanns, h8⟩ := bind_eq_ok h7
      simp only [Result.ok.injEq] at h8; subst h8
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.1 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hS2 : RSts envs v1 (List.zipWith (ffIn kid1E) sts' rs₁) :=
        ff_ins_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs e1r l1 hv1
      obtain ⟨e2m, e2r⟩ := atype_all_rel_n n b (by omega) hx.2.1 _ _ _ hS2 _ hp2
      have l2 := atypeAll_len b' (List.zipWith (ffIn kid1E) sts' rs₁)
      simp only [List.length_zipWith, l1, Nat.min_self] at l2
      generalize atypeAll b' (List.zipWith (ffIn kid1E) sts' rs₁) = A2 at e2m e2r l2 ⊢
      obtain ⟨m₂, rs₂⟩ := A2
      dsimp only at e2m e2r l2 ⊢
      have hS3 : RSts envs v2 (List.zipWith (ttIn kid2E) sts' rs₁) :=
        tt_ins_rel (n := 2) (Or.inr (Or.inr ⟨rfl, rfl⟩)) hs e1r l1 hv2
      obtain ⟨e3m, e3r⟩ := atype_all_rel_n n c (by omega) hx.2.2 _ _ _ hS3 _ hp3
      have l3 := atypeAll_len c' (List.zipWith (ttIn kid2E) sts' rs₁)
      simp only [List.length_zipWith, l1, Nat.min_self] at l3
      generalize atypeAll c' (List.zipWith (ttIn kid2E) sts' rs₁) = A3 at e3m e3r l3 ⊢
      obtain ⟨m₃, rs₃⟩ := A3
      dsimp only at e3m e3r l3 ⊢
      have hr := ite_outs_rel hs e1r e2r e3r l1 l2 l3 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨e1m, e2m, e3m, ha⟩, hr⟩
    case And.and a b a' b' =>
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      replace h2 := bind_clone_expr _ _ _ h2
      beta_reduce at h2
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
      obtain ⟨rs, hrs, h5⟩ := bind_eq_ok h4
      obtain ⟨anns, hanns, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.1 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hS2 : RSts envs v1 (List.zipWith (ffIn kid1E) sts' rs₁) := ff_ins_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs e1r l1 hv1
      obtain ⟨e2m, e2r⟩ := atype_all_rel_n n b (by omega) hx.2 _ _ _ hS2 _ hp2
      have l2 := atypeAll_len b' (List.zipWith (ffIn kid1E) sts' rs₁)
      simp only [List.length_zipWith, l1, Nat.min_self] at l2
      generalize atypeAll b' (List.zipWith (ffIn kid1E) sts' rs₁) = A2 at e2m e2r l2 ⊢
      obtain ⟨m₂, rs₂⟩ := A2
      dsimp only at e2m e2r l2 ⊢
      have hr := and_outs_rel hs e1r e2r l1 l2 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨e1m, e2m, ha⟩, hr⟩
    case Or.or a b a' b' =>
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      replace h2 := bind_clone_expr _ _ _ h2
      beta_reduce at h2
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
      obtain ⟨rs, hrs, h5⟩ := bind_eq_ok h4
      obtain ⟨anns, hanns, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.1 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hS2 : RSts envs v1 (List.zipWith (ttIn kid1E) sts' rs₁) := tt_ins_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs e1r l1 hv1
      obtain ⟨e2m, e2r⟩ := atype_all_rel_n n b (by omega) hx.2 _ _ _ hS2 _ hp2
      have l2 := atypeAll_len b' (List.zipWith (ttIn kid1E) sts' rs₁)
      simp only [List.length_zipWith, l1, Nat.min_self] at l2
      generalize atypeAll b' (List.zipWith (ttIn kid1E) sts' rs₁) = A2 at e2m e2r l2 ⊢
      obtain ⟨m₂, rs₂⟩ := A2
      dsimp only at e2m e2r l2 ⊢
      have hr := or_outs_rel hs e1r e2r l1 l2 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨e1m, e2m, ha⟩, hr⟩
    case UnaryApp.unaryApp o a o' a' =>
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
      obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.2 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hr := unary_outs_rel hx.1 hs e1r l1 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨hx.1, e1m, ha⟩, hr⟩
    case BinaryApp.binaryApp o a b o' a' b' =>
      obtain ⟨rfl, hx⟩ := hx
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      replace h2 := bind_clone_expr _ _ _ h2
      beta_reduce at h2
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      obtain ⟨⟨m2, rs2⟩, hp2, h4⟩ := bind_eq_ok h3
      obtain ⟨rs, hrs, h5⟩ := bind_eq_ok h4
      obtain ⟨anns, hanns, h6⟩ := bind_eq_ok h5
      simp only [Result.ok.injEq] at h6; subst h6
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.1 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hS2 : RSts envs v1 (downE kid1E sts') := down_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hs hv1
      obtain ⟨e2m, e2r⟩ := atype_all_rel_n n b (by omega) hx.2 _ _ _ hS2 _ hp2
      have l2 := atypeAll_len b' (downE kid1E sts')
      rw [downE_len] at l2
      generalize atypeAll b' (downE kid1E sts') = A2 at e2m e2r l2 ⊢
      obtain ⟨m₂, rs₂⟩ := A2
      dsimp only at e2m e2r l2 ⊢
      have hr := binary_outs_rel o hs e1r e2r l1 l2 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨trivial, e1m, e2m, ha⟩, hr⟩
    case GetAttr.getAttr a s a' s' =>
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
      obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.1 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hr := get_attr_outs_rel hx.2 hs e1r l1 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨e1m, hx.2, ha⟩, hr⟩
    case HasAttr.hasAttr a s a' s' =>
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
      obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.1 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hr := has_attr_outs_rel hx.2 hs e1r l1 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨e1m, hx.2, ha⟩, hr⟩
    case ExtHasAttr.extHasAttr a s l a' s' l' =>
      simp only [deref_bind] at h
      replace h := bind_clone_expr _ _ _ h
      beta_reduce at h
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨⟨m1, rs1⟩, hp1, h2⟩ := bind_eq_ok h1
      obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
      obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      have hS1 : RSts envs v (downE kid0E sts') := down_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hs hv
      obtain ⟨e1m, e1r⟩ := atype_all_rel_n n a (by omega) hx.1 _ _ _ hS1 _ hp1
      have l1 := atypeAll_len a' (downE kid0E sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAll a' (downE kid0E sts') = A1 at e1m e1r l1 ⊢
      obtain ⟨m₁, rs₁⟩ := A1
      dsimp only at e1m e1r l1 ⊢
      have hr := ext_has_attr_outs_rel hx.2.1 hx.2.2 hs e1r l1 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨e1m, hx.2.1, hx.2.2, ha⟩, hr⟩
    case Set.set xs xs' =>
      obtain ⟨⟨ms, cols⟩, hp, h1⟩ := bind_eq_ok h
      obtain ⟨rss, hrss, h2⟩ := bind_eq_ok h1
      obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
      obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      obtain ⟨em, ec⟩ := atype_all_list_rel n (atype_all_rel_n n) xs (by omega) ((RExprs_iff _ _).mp hx) hs hp
      simp only [atypeAll]
      generalize atypeAllList xs' (downE elemsE sts') = A at em ec ⊢
      obtain ⟨ms', rss'⟩ := A
      dsimp only at em ec ⊢
      have hr := set_outs_rel (list_rss_rel ec hrss) hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨em, ha⟩, hr⟩
    case Record.record axs axs' =>
      obtain ⟨⟨ms, cols⟩, hp, h1⟩ := bind_eq_ok h
      obtain ⟨rss, hrss, h2⟩ := bind_eq_ok h1
      obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
      obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      obtain ⟨em, hlc, ec⟩ :=
        atype_all_rec_rel n (atype_all_rel_n n) axs (by omega) ((RAttrExprs_iff _ _).mp hx) hs hp
      simp only [atypeAll]
      generalize atypeAllRec axs' (downE fieldsE sts') = A at em ec ⊢
      obtain ⟨ms', rss'⟩ := A
      dsimp only at em hlc ec ⊢
      have hr := record_outs_rel (rec_rss_rel hlc ec hrss) hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨em, ha⟩, hr⟩
    case Call.call f xs f' xs' =>
      obtain ⟨rfl, hx⟩ := hx
      obtain ⟨⟨ms, cols⟩, hp, h1⟩ := bind_eq_ok h
      obtain ⟨rss, hrss, h2⟩ := bind_eq_ok h1
      obtain ⟨rs, hrs, h3⟩ := bind_eq_ok h2
      obtain ⟨anns, hanns, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      obtain ⟨em, ec⟩ := atype_all_list_rel n (atype_all_rel_n n) xs (by omega) ((RExprs_iff _ _).mp hx) hs hp
      have l1 := atypeAllList_len xs' (downE elemsE sts')
      rw [downE_len] at l1
      simp only [atypeAll]
      generalize atypeAllList xs' (downE elemsE sts') = A at em ec l1 ⊢
      obtain ⟨ms', rss'⟩ := A
      dsimp only at em ec l1 ⊢
      have hr := call_outs_rel f hs (list_rss_rel ec hrss) l1 hrs
      have ha := anns_of_rel hr hanns
      simp only [RMExpr]
      exact ⟨⟨trivial, em, ha⟩, hr⟩

/-- The walk (`walk.rs`) refines `Merged.atypeAll` (`MergedTyping.lean:448`): on related
    inputs, when `atype_all` returns `ok (m, rs)`, `m` is related to the `MTypedExpr` of `atypeAll`
    and `rs` to its results, environment by environment. -/
theorem atype_all_rel {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {envs sts}
    {sts' : List (AIn Expr)} (hs : RSts envs sts sts') {r}
    (h : cedarc_kernel.walk.atype_all x envs sts = ok r) :
    RMExpr r.1 (atypeAll x' sts').1 ∧ List.Forall₂ ROut r.2.val (atypeAll x' sts').2 :=
  atype_all_rel_n (esz x + 1) x (by omega) hx envs sts sts' hs r h

end KernelProofs
