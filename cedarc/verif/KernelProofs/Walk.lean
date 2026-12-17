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

import KernelProofs.CombCall
import KernelProofs.Subst

/-!
# The walk: `atype_all` refines `Merged.atypeAll`

The per-environment loops of `atype_all` (`down`, `ff_ins`, `tt_ins`, `lit_outs`, `var_outs`,
`and_outs`, `ite_outs`, `get_attr_outs`, `or_outs`, `unary_outs`, `binary_outs`,
`has_attr_outs`, `ext_has_attr_outs`, `set_outs`, `record_outs`, `call_outs`, `anns_of`) are
the `map`s and `zipWith`s of `atypeAll` (`MergedTyping.lean:448`), element by element.
`atype_all_rel` (`KernelProofs/AtypeAll.lean`) composes them.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Merged

namespace KernelProofs

/-- The inputs of a node: environment `i` of `sts'` is `envs[i]`, its input `sts[i]`. -/
def RSts (envs : alloc.vec.Vec cedarc_kernel.types.Env) (sts : alloc.vec.Vec cedarc_kernel.types.In)
    (sts' : List (AIn Expr)) : Prop :=
  List.Forall₂ REnv envs.val (sts'.map Prod.fst) ∧ List.Forall₂ RIn sts.val (sts'.map Prod.snd)

theorem RSts.len_sts {envs sts sts'} (h : RSts envs sts sts') : sts.val.length = sts'.length := by
  have := h.2.length_eq; simpa using this

theorem RSts.len_envs {envs sts sts'} (h : RSts envs sts sts') : envs.val.length = sts'.length := by
  have := h.1.length_eq; simpa using this

theorem RSts.env {envs sts sts'} (h : RSts envs sts sts') (i : Nat) (h1 : i < envs.val.length)
    (h2 : i < sts'.length) : REnv envs.val[i] sts'[i].1 := by
  have := h.1.get h1 (by simpa using h2)
  simpa using this

theorem RSts.st {envs sts sts'} (h : RSts envs sts sts') (i : Nat) (h1 : i < sts.val.length)
    (h2 : i < sts'.length) : RIn sts.val[i] sts'[i].2 := by
  have := h.2.get h1 (by simpa using h2)
  simpa using this

theorem forall₂_get {α β : Type} {R : α → β → Prop} {l : List α} {l' : List β} (h : List.Forall₂ R l l')
    (i : Nat) (h1 : i < l.length) (h2 : i < l'.length) : R l[i] l'[i] := by
  have := h.get h1 h2; simpa using this

/-! ### Children -/

def kidE : Nat → Expr → Expr
  | 0 => kid0E
  | 1 => kid1E
  | _ => kid2E

theorem kid_rel {k : Std.U8} {n : Nat} (hk : k = 0#u8 ∧ n = 0 ∨ k = 1#u8 ∧ n = 1 ∨ k = 2#u8 ∧ n = 2)
    {y : cedarc_kernel.types.Expr} {y' : Expr} (hy : RExpr y y') {z} (h : cedarc_kernel.walk.kid k y = ok z) :
    RExpr z (kidE n y') := by
  unfold cedarc_kernel.walk.kid at h
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases y <;> cases y' <;> simp only [RExpr] at hy <;> (try dsimp only at h) <;> (try simp only [deref_bind] at h) <;>
    (try simp (config := { decide := true }) only [↓reduceIte] at h) <;>
    rw [clone_expr_ok _ _ h] <;> simp_all [kidE, kid0E, kid1E, kid2E, RExpr]

theorem kid_ref_rel {k : Std.U8} {n : Nat} (hk : k = 0#u8 ∧ n = 0 ∨ k = 1#u8 ∧ n = 1 ∨ k = 2#u8 ∧ n = 2)
    {y : cedarc_kernel.types.Expr} {y' : Expr} (hy : RExpr y y') {z} (h : cedarc_kernel.walk.kid_ref k y = ok z) :
    RExpr z (kidE n y') := by
  unfold cedarc_kernel.walk.kid_ref at h
  rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    cases y <;> cases y' <;> simp only [RExpr] at hy <;> (try dsimp only at h) <;> (try simp only [deref_bind] at h) <;>
    (try simp (config := { decide := true }) only [↓reduceIte] at h) <;>
    (try simp only [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref, Result.ok.injEq] at h) <;> subst h <;> simp_all [kidE, kid0E, kid1E, kid2E, RExpr]

/-- `downE (kidE k) sts'`. -/
theorem down_rel {k : Std.U8} {n : Nat} (hk : k = 0#u8 ∧ n = 0 ∨ k = 1#u8 ∧ n = 1 ∨ k = 2#u8 ∧ n = 2)
    {envs sts sts'} (hs : RSts envs sts sts') {r} (h : cedarc_kernel.walk.down k sts = ok r) :
    RSts envs r (downE (kidE n) sts') := by
  refine ⟨by simpa [downE, Function.comp_def] using hs.1, ?_⟩
  have hl := hs.len_sts
  refine imap_loop sts.val.length _ (by simp [downE, hl]) RIn (cedarc_kernel.walk.down_loop k sts) ?_ r h
  intro out i r h
  rw [cedarc_kernel.walk.down_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h
    obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have est := hs.st i.val hi (by omega)
    refine Or.inl ⟨hi, ?_⟩
    have hil : i.val < ((downE (kidE n) sts').map Prod.snd).length := by simp [downE]; omega
    revert ho1 est
    cases sts.val[i.val] <;> intro ho1 est <;> dsimp only at ho1
    · refine ⟨_, out1, i1, ⟨hil, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h3⟩
      simp only [downE, List.map_map, List.getElem_map, Function.comp_def]
      revert est; cases sts'[i.val].2 <;> simp [RIn]
    · rename_i y c
      obtain ⟨e, he, h4⟩ := bind_eq_ok ho1
      obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
      rw [clone_caps_ok _ _ hv] at h5
      refine ⟨_, out1, i1, ⟨hil, ?_⟩, push_eq_ok h5, add1_eq_ok hi1, h3⟩
      simp only [downE, List.map_map, List.getElem_map, Function.comp_def]
      revert est; cases sts'[i.val].2 <;> simp only [RIn] <;> intro est
      · exact est.elim
      · simp only [Option.map_some, RIn]
        exact ⟨kid_rel hk est.1 he, est.2⟩
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩


theorem ff_in_rel {k : Std.U8} {n : Nat} (hk : k = 0#u8 ∧ n = 0 ∨ k = 1#u8 ∧ n = 1 ∨ k = 2#u8 ∧ n = 2)
    {st : cedarc_kernel.types.In} {env : TypeEnv} {st' : Option (Expr × Capabilities)} (hst : RIn st st')
    {r1 : cedarc_kernel.types.Out} {r₁ : Option ResultType} (hr : ROut r1 r₁) {o}
    (h : cedarc_kernel.walk.ff_in k st r1 = ok o) : RIn o (ffIn (kidE n) (env, st') r₁).2 := by
  have hres := RRes_resOf hr
  unfold cedarc_kernel.walk.ff_in at h
  simp only [deref_bind] at h
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [ffIn, RIn]
  · rename_i y c p
    obtain ⟨y', c'⟩ := p
    simp only [ffIn]
    revert hres h
    generalize resOf r₁ = q
    intro hres h
    cases r1 <;> cases q <;> simp only [RRes] at hres <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [RIn]; done))
    rename_i s1 _ c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
    have eb := as_bool_rel hres.1.1 hob
    simp only [slimT] at eb
    dsimp only
    have hlive : ∀ o, (do
        let e ← cedarc_kernel.walk.kid k y
        let v ← cedarc_kernel.caps.caps_union c c1
        ok (cedarc_kernel.types.In.Live e v)) = ok o → RIn o (some (kidE n y', c' ∪ c₁)) := by
      intro o h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      exact ⟨kid_rel hk hst.1 he, caps_union_rel hst.2 hres.2.2 hv⟩
    revert eb
    generalize tx1.typeOf = t
    intro eb
    cases ob with
    | none =>
      cases t <;> simp [boolOf] at eb <;> exact hlive o h1
    | some bt =>
      cases t <;> simp [boolOf] at eb
      subst eb
      cases bt <;> simp only [absBT] <;> dsimp only at h1
      · exact hlive o h1
      · exact hlive o h1
      · simp only [Result.ok.injEq] at h1; subst h1; simp [RIn]

theorem tt_in_rel {k : Std.U8} {n : Nat} (hk : k = 0#u8 ∧ n = 0 ∨ k = 1#u8 ∧ n = 1 ∨ k = 2#u8 ∧ n = 2)
    {st : cedarc_kernel.types.In} {env : TypeEnv} {st' : Option (Expr × Capabilities)} (hst : RIn st st')
    {r1 : cedarc_kernel.types.Out} {r₁ : Option ResultType} (hr : ROut r1 r₁) {o}
    (h : cedarc_kernel.walk.tt_in k st r1 = ok o) : RIn o (ttIn (kidE n) (env, st') r₁).2 := by
  have hres := RRes_resOf hr
  unfold cedarc_kernel.walk.tt_in at h
  simp only [deref_bind] at h
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [ttIn, RIn]
  · rename_i y c p
    obtain ⟨y', c'⟩ := p
    simp only [ttIn]
    revert hres h
    generalize resOf r₁ = q
    intro hres h
    cases r1 <;> cases q <;> simp only [RRes] at hres <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [RIn]; done))
    rename_i s1 _ c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    obtain ⟨ob, hob, h1⟩ := bind_eq_ok h
    have eb := as_bool_rel hres.1.1 hob
    simp only [slimT] at eb
    dsimp only
    have hlive : ∀ o, (do
        let e ← cedarc_kernel.walk.kid k y
        let v ← cedarc_kernel.clone.clone_caps c
        ok (cedarc_kernel.types.In.Live e v)) = ok o → RIn o (some (kidE n y', c')) := by
      intro o h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_caps_ok _ _ hv]
      exact ⟨kid_rel hk hst.1 he, hst.2⟩
    revert eb
    generalize tx1.typeOf = t
    intro eb
    cases ob with
    | none =>
      cases t <;> simp [boolOf] at eb <;> exact hlive o h1
    | some bt =>
      cases t <;> simp [boolOf] at eb
      subst eb
      cases bt <;> simp only [absBT] <;> dsimp only at h1
      · exact hlive o h1
      · simp only [Result.ok.injEq] at h1; subst h1; simp [RIn]
      · exact hlive o h1

theorem zipWith_fst {f : AIn Expr → Option ResultType → AIn Expr} (hf : ∀ s r, (f s r).1 = s.1)
    (sts : List (AIn Expr)) (rs : List (Option ResultType)) (hl : rs.length = sts.length) :
    (List.zipWith f sts rs).map Prod.fst = sts.map Prod.fst := by
  induction sts generalizing rs with
  | nil => simp
  | cons s sts ih => cases rs with
    | nil => simp at hl
    | cons r rs => simp [hf, ih rs (by simpa using hl)]

theorem ff_ins_rel {k : Std.U8} {n : Nat} (hk : k = 0#u8 ∧ n = 0 ∨ k = 1#u8 ∧ n = 1 ∨ k = 2#u8 ∧ n = 2)
    {envs sts sts'} (hs : RSts envs sts sts') {rs1 : alloc.vec.Vec cedarc_kernel.types.Out}
    {rs₁ : List (Option ResultType)} (hr : List.Forall₂ ROut rs1.val rs₁) (hl : rs₁.length = sts'.length)
    {r} (h : cedarc_kernel.walk.ff_ins k sts rs1 = ok r) :
    RSts envs r (List.zipWith (ffIn (kidE n)) sts' rs₁) := by
  refine ⟨?_, ?_⟩
  · rw [zipWith_fst (fun s r => by rcases s with ⟨_, _ | _⟩ <;> rfl) sts' rs₁ hl]; exact hs.1
  have hls := hs.len_sts
  have hlr := hr.length_eq
  refine imap_loop sts.val.length _ (by simp [hls, hl]) RIn (cedarc_kernel.walk.ff_ins_loop k sts rs1) ?_ r h
  intro out i r h
  rw [cedarc_kernel.walk.ff_ins_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨st1, hst1, h3⟩ := bind_eq_ok h2
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    obtain ⟨hi', rfl⟩ := index_eq_ok ho
    have est := hs.st i.val hi (by omega)
    have er := forall₂_get hr i.val hi' (by omega)
    refine Or.inl ⟨hi, _, out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h5⟩
    simp only [List.getElem_map, List.getElem_zipWith]
    exact ff_in_rel hk est er hst1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem tt_ins_rel {k : Std.U8} {n : Nat} (hk : k = 0#u8 ∧ n = 0 ∨ k = 1#u8 ∧ n = 1 ∨ k = 2#u8 ∧ n = 2)
    {envs sts sts'} (hs : RSts envs sts sts') {rs1 : alloc.vec.Vec cedarc_kernel.types.Out}
    {rs₁ : List (Option ResultType)} (hr : List.Forall₂ ROut rs1.val rs₁) (hl : rs₁.length = sts'.length)
    {r} (h : cedarc_kernel.walk.tt_ins k sts rs1 = ok r) :
    RSts envs r (List.zipWith (ttIn (kidE n)) sts' rs₁) := by
  refine ⟨?_, ?_⟩
  · rw [zipWith_fst (fun s r => by rcases s with ⟨_, _ | _⟩ <;> rfl) sts' rs₁ hl]; exact hs.1
  have hls := hs.len_sts
  have hlr := hr.length_eq
  refine imap_loop sts.val.length _ (by simp [hls, hl]) RIn (cedarc_kernel.walk.tt_ins_loop k sts rs1) ?_ r h
  intro out i r h
  rw [cedarc_kernel.walk.tt_ins_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h
    obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    obtain ⟨st1, hst1, h3⟩ := bind_eq_ok h2
    obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
    obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    obtain ⟨hi', rfl⟩ := index_eq_ok ho
    have est := hs.st i.val hi (by omega)
    have er := forall₂_get hr i.val hi' (by omega)
    refine Or.inl ⟨hi, _, out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h5⟩
    simp only [List.getElem_map, List.getElem_zipWith]
    exact tt_in_rel hk est er hst1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩


/-! ### Annotations and leaves -/

theorem slim_ann_rel {o : cedarc_kernel.types.Out} {r : Option ResultType} (h : ROut o r) {a}
    (ha : cedarc_kernel.walk.slim_ann o = ok a) : RAnn a (slimAnn r) := by
  unfold cedarc_kernel.walk.slim_ann at ha
  cases o <;> rcases r with _ | _ | ⟨tx, c⟩ <;> simp only [ROut] at h <;> dsimp only at ha
  · simp only [Result.ok.injEq] at ha; subst ha; simp [slimAnn, RAnn]
  · simp only [Result.ok.injEq] at ha; subst ha; simp [slimAnn, slimRes, RAnn]
  · simp only [rc_clone_bind, Result.ok.injEq] at ha; subst ha
    simpa [slimAnn, slimRes, RAnn] using h.1

theorem anns_of_rel {rs : alloc.vec.Vec cedarc_kernel.types.Out} {rs' : List (Option ResultType)}
    (hr : List.Forall₂ ROut rs.val rs') {a} (h : cedarc_kernel.walk.anns_of rs = ok a) :
    RAnns a (rs'.map slimAnn) := by
  have hl := hr.length_eq
  refine imap_loop rs.val.length _ (by simp [hl]) RAnn (cedarc_kernel.walk.anns_of_loop rs) ?_ a h
  intro out i r h
  rw [cedarc_kernel.walk.anns_of_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨a1, ha1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok ho
    refine Or.inl ⟨hi, _, out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h4⟩
    simp only [List.getElem_map]
    exact slim_ann_rel (forall₂_get hr i.val hi (by omega)) ha1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-- A leaf loop: dead where the input is dead, `f env` where it is live. -/
theorem leaf_loop_rel {envs sts sts'} (hs : RSts envs sts sts') (f : TypeEnv → ResultType)
    (g : cedarc_kernel.types.Env → Aeneas.Std.Result cedarc_kernel.types.Out)
    (hg : ∀ e e' o, REnv e e' → g e = ok o → ROut o (some (f e')))
    (L : alloc.vec.Vec cedarc_kernel.types.Out → Usize → Aeneas.Std.Result (alloc.vec.Vec cedarc_kernel.types.Out))
    (hL : ∀ out i, L out i = if i < alloc.vec.Vec.len sts then (do
        let i2 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice cedarc_kernel.types.In) sts i
        let out1 ← match i2 with
          | cedarc_kernel.types.In.Dead => alloc.vec.Vec.push out cedarc_kernel.types.Out.Dead
          | cedarc_kernel.types.In.Live _ _ => do
            let e ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice cedarc_kernel.types.Env) envs i
            let o ← g e
            alloc.vec.Vec.push out o
        let i3 ← i + 1#usize
        L out1 i3) else ok out)
    {r} (h : L (alloc.vec.Vec.new cedarc_kernel.types.Out) 0#usize = ok r) :
    List.Forall₂ ROut r.val (sts'.map (leafOut f)) := by
  have hls := hs.len_sts
  have hle := hs.len_envs
  refine imap_loop sts.val.length _ (by simp [hls]) ROut L ?_ r h
  intro out i r h
  rw [hL] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h1⟩ := bind_eq_ok h
    obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have est := hs.st i.val hi (by omega)
    refine Or.inl ⟨hi, ?_⟩
    have hil : i.val < (sts'.map (leafOut f)).length := by simp; omega
    revert ho1 est
    cases sts.val[i.val] <;> intro ho1 est <;> dsimp only at ho1
    · refine ⟨_, out1, i1, ⟨hil, ?_⟩, push_eq_ok ho1, add1_eq_ok hi1, h3⟩
      simp only [List.getElem_map]
      revert est; rcases sts'[i.val] with ⟨_, _ | _⟩ <;> simp [RIn, leafOut, ROut]
    · obtain ⟨e, he, h4⟩ := bind_eq_ok ho1
      obtain ⟨o, ho, h5⟩ := bind_eq_ok h4
      obtain ⟨hie, rfl⟩ := index_eq_ok he
      refine ⟨_, out1, i1, ⟨hil, ?_⟩, push_eq_ok h5, add1_eq_ok hi1, h3⟩
      simp only [List.getElem_map]
      have eenv := hs.env i.val hie (by omega)
      revert est eenv; rcases sts'[i.val] with ⟨env', _ | _⟩ <;> simp only [RIn] <;> intro est eenv
      · exact est.elim
      · simpa [leafOut] using hg _ _ _ eenv ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem lit_outs_rel {p : cedarc_kernel.types.Prim} {p' : Prim} (hp : RPrim p p') {envs sts sts'}
    (hs : RSts envs sts sts') {r} (h : cedarc_kernel.walk.lit_outs p envs sts = ok r) :
    List.Forall₂ ROut r.val (sts'.map (leafOut (typeOfLit p'))) :=
  leaf_loop_rel hs _ (cedarc_kernel.comb.type_of_lit p) (fun _ _ _ he h => type_of_lit_rel hp he h)
    (cedarc_kernel.walk.lit_outs_loop p envs sts) (fun out i => by rw [cedarc_kernel.walk.lit_outs_loop.eq_1]; rfl) h

theorem var_outs_rel (v : cedarc_kernel.types.Var) {envs sts sts'} (hs : RSts envs sts sts') {r}
    (h : cedarc_kernel.walk.var_outs v envs sts = ok r) :
    List.Forall₂ ROut r.val (atypeAll (.var (absVar v)) sts').2 := by
  have := leaf_loop_rel hs
    (match v with
     | .Action => fun env => typeOfLit (.entityUID env.reqty.action) env
     | _ => typeOfVar (absVar v))
    (cedarc_kernel.walk.var_out v) (fun e e' o he h => by
      unfold cedarc_kernel.walk.var_out at h
      cases v <;> dsimp only at h ⊢
      · exact type_of_var_rel _ he h
      · simp only [deref_bind] at h
        obtain ⟨u, hu, h1⟩ := bind_eq_ok h
        rw [clone_uid_ok _ _ hu] at h1
        exact type_of_lit_rel (p' := .entityUID e'.reqty.action) (show RPrim (.Uid _) (.entityUID _) from he.2.2.2.1) he h1
      · exact type_of_var_rel _ he h
      · exact type_of_var_rel _ he h)
    (cedarc_kernel.walk.var_outs_loop v envs sts) (fun out i => by rw [cedarc_kernel.walk.var_outs_loop.eq_1]; rfl) h
  cases v <;> simpa [atypeAll, absVar] using this


/-! ### Inner nodes -/

theorem and_out_rel {st : cedarc_kernel.types.In} {s : AIn Expr} (hst : RIn st s.2)
    {r1 r2 : cedarc_kernel.types.Out} {r₁ r₂ : Option ResultType} (h1 : ROut r1 r₁) (h2 : ROut r2 r₂) {o}
    (h : cedarc_kernel.walk.and_out st r1 r2 = ok o) : ROut o (andOut s r₁ r₂) := by
  unfold cedarc_kernel.walk.and_out at h
  have e1 := RRes_resOf h1
  have e2 := RRes_resOf h2
  obtain ⟨env, st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [andOut, ROut]
  · simp only [andOut]
    revert e1 h
    generalize resOf r₁ = q
    intro e1 h
    cases r1 <;> cases q <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    exact type_of_and_rel e1.1 e1.2.1 e1.2.2 e2 h

theorem ite_out_rel {st : cedarc_kernel.types.In} {s : AIn Expr} (hst : RIn st s.2)
    {r1 r2 r3 : cedarc_kernel.types.Out} {r₁ r₂ r₃ : Option ResultType} (h1 : ROut r1 r₁) (h2 : ROut r2 r₂)
    (h3 : ROut r3 r₃) {o}
    (h : cedarc_kernel.walk.ite_out st r1 r2 r3 = ok o) : ROut o (iteOut s r₁ r₂ r₃) := by
  unfold cedarc_kernel.walk.ite_out at h
  simp only [deref_bind] at h
  have e1 := RRes_resOf h1
  have e2 := RRes_resOf h2
  have e3 := RRes_resOf h3
  obtain ⟨env, st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [iteOut, ROut]
  · simp only [iteOut]
    revert e1 h
    generalize resOf r₁ = q
    intro e1 h
    cases r1 <;> cases q <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    exact type_of_if_rel e1.1 e1.2.1 e1.2.2 e2 e3 h

theorem get_attr_out_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {env : cedarc_kernel.types.Env} {st : cedarc_kernel.types.In} {s : AIn Expr} (henv : REnv env s.1) (hst : RIn st s.2)
    {r1 : cedarc_kernel.types.Out} {r₁ : Option ResultType} (h1 : ROut r1 r₁) {o}
    (h : cedarc_kernel.walk.get_attr_out a env st r1 = ok o) : ROut o (getAttrOut a' s r₁) := by
  unfold cedarc_kernel.walk.get_attr_out at h
  simp only [deref_bind] at h
  have e1 := RRes_resOf h1
  obtain ⟨env', st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [getAttrOut, ROut]
  · rename_i y c p
    obtain ⟨y', c'⟩ := p
    simp only [getAttrOut]
    revert e1 h
    generalize resOf r₁ = q
    intro e1 h
    cases r1 <;> cases q <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut, Bind.bind, Except.bind]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    obtain ⟨x, hx, h2⟩ := bind_eq_ok h
    have ex := kid_ref_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hst.1 hx
    simp only [Bind.bind, Except.bind]
    exact type_of_get_attr_rel e1.1 e1.2.1 ex ha hst.2 henv h2

theorem and_outs_rel {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 rs2 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ rs₂ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (h2 : List.Forall₂ ROut rs2.val rs₂)
    (hl1 : rs₁.length = sts'.length) (hl2 : rs₂.length = sts'.length)
    {r} (h : cedarc_kernel.walk.and_outs sts rs1 rs2 = ok r) :
    List.Forall₂ ROut r.val (List.zipWith (fun (s, r₁) r₂ => andOut s r₁ r₂) (sts'.zip rs₁) rs₂) := by
  have hls := hs.len_sts
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1, hl2]) ROut
    (fun j s => RFrom j s.1 rs1 ∧ RFrom j s.2 rs2)
    (fun s => cedarc_kernel.walk.and_outs_loop sts s.1 s.2) ?_ (rs1, rs2) r ⟨RFrom.refl _, RFrom.refl _⟩ (show cedarc_kernel.walk.and_outs_loop sts rs1 rs2 (alloc.vec.Vec.new _) 0#usize = ok r from h)
  rintro ⟨a1, a2⟩ out i r ⟨f1, f2⟩ h
  dsimp only at h
  rw [cedarc_kernel.walk.and_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨⟨o2, a2'⟩, ho2, q3⟩ := bind_eq_ok q2
    obtain ⟨st, hst, q4⟩ := bind_eq_ok q3
    obtain ⟨o, ho, q5⟩ := bind_eq_ok q4
    obtain ⟨out1, hout, q6⟩ := bind_eq_ok q5
    obtain ⟨i1, hi1, q7⟩ := bind_eq_ok q6
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨hi2', rfl, g2⟩ := take_out_from f2 ho2
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, (a1', a2'), out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, ⟨g1 i1 hi1v, g2 i1 hi1v⟩, q7⟩
    simp only [List.getElem_zipWith, List.getElem_zip]
    exact and_out_rel (hs.st i.val hi (by omega)) (forall₂_get h1 i.val hi1' (by omega))
      (forall₂_get h2 i.val hi2' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem ite_outs_rel {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 rs2 rs3 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ rs₂ rs₃ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (h2 : List.Forall₂ ROut rs2.val rs₂)
    (h3 : List.Forall₂ ROut rs3.val rs₃)
    (hl1 : rs₁.length = sts'.length) (hl2 : rs₂.length = sts'.length) (hl3 : rs₃.length = sts'.length)
    {r} (h : cedarc_kernel.walk.ite_outs sts rs1 rs2 rs3 = ok r) :
    List.Forall₂ ROut r.val
      (List.zipWith (fun ((s, r₁), r₂) r₃ => iteOut s r₁ r₂ r₃) ((sts'.zip rs₁).zip rs₂) rs₃) := by
  have hls := hs.len_sts
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  have l3 := h3.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1, hl2, hl3]) ROut
    (fun j s => RFrom j s.1 rs1 ∧ RFrom j s.2.1 rs2 ∧ RFrom j s.2.2 rs3)
    (fun s => cedarc_kernel.walk.ite_outs_loop sts s.1 s.2.1 s.2.2) ?_ (rs1, rs2, rs3) r ⟨RFrom.refl _, RFrom.refl _, RFrom.refl _⟩ (show cedarc_kernel.walk.ite_outs_loop sts rs1 rs2 rs3 (alloc.vec.Vec.new _) 0#usize = ok r from h)
  rintro ⟨a1, a2, a3⟩ out i r ⟨f1, f2, f3⟩ h
  dsimp only at h
  rw [cedarc_kernel.walk.ite_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨⟨o2, a2'⟩, ho2, q3⟩ := bind_eq_ok q2
    obtain ⟨⟨o3, a3'⟩, ho3, q4⟩ := bind_eq_ok q3
    obtain ⟨st, hst, q5⟩ := bind_eq_ok q4
    obtain ⟨o, ho, q6⟩ := bind_eq_ok q5
    obtain ⟨out1, hout, q7⟩ := bind_eq_ok q6
    obtain ⟨i1, hi1, q8⟩ := bind_eq_ok q7
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨hi2', rfl, g2⟩ := take_out_from f2 ho2
    obtain ⟨hi3', rfl, g3⟩ := take_out_from f3 ho3
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, (a1', a2', a3'), out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, ⟨g1 i1 hi1v, g2 i1 hi1v, g3 i1 hi1v⟩, q8⟩
    simp only [List.getElem_zipWith, List.getElem_zip]
    exact ite_out_rel (hs.st i.val hi (by omega)) (forall₂_get h1 i.val hi1' (by omega))
      (forall₂_get h2 i.val hi2' (by omega)) (forall₂_get h3 i.val hi3' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem get_attr_outs_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (hl1 : rs₁.length = sts'.length)
    {r} (h : cedarc_kernel.walk.get_attr_outs a envs sts rs1 = ok r) :
    List.Forall₂ ROut r.val (List.zipWith (getAttrOut a') sts' rs₁) := by
  have hls := hs.len_sts
  have hle := hs.len_envs
  have l1 := h1.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1]) ROut
    (fun j s => RFrom j s rs1)
    (fun s => cedarc_kernel.walk.get_attr_outs_loop a envs sts s) ?_ rs1 r (RFrom.refl _) h
  rintro a1 out i r f1 h
  rw [cedarc_kernel.walk.get_attr_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨e, he, q3⟩ := bind_eq_ok q2
    obtain ⟨st, hst, q4⟩ := bind_eq_ok q3
    obtain ⟨o, ho, q5⟩ := bind_eq_ok q4
    obtain ⟨out1, hout, q6⟩ := bind_eq_ok q5
    obtain ⟨i1, hi1, q7⟩ := bind_eq_ok q6
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨hie, rfl⟩ := index_eq_ok he
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, a1', out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, g1 i1 hi1v, q7⟩
    simp only [List.getElem_zipWith]
    exact get_attr_out_rel ha (hs.env i.val hie (by omega)) (hs.st i.val hi (by omega))
      (forall₂_get h1 i.val hi1' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

/-! ### `||`, unary and binary operators, `has` -/

theorem or_out_rel {st : cedarc_kernel.types.In} {s : AIn Expr} (hst : RIn st s.2)
    {r1 r2 : cedarc_kernel.types.Out} {r₁ r₂ : Option ResultType} (h1 : ROut r1 r₁) (h2 : ROut r2 r₂) {o}
    (h : cedarc_kernel.walk.or_out st r1 r2 = ok o) : ROut o (orOut s r₁ r₂) := by
  unfold cedarc_kernel.walk.or_out at h
  have e1 := RRes_resOf h1
  have e2 := RRes_resOf h2
  obtain ⟨env, st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [orOut, ROut]
  · simp only [orOut]
    revert e1 h
    generalize resOf r₁ = q
    intro e1 h
    cases r1 <;> cases q <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    exact type_of_or_rel e1.1 e1.2.1 e1.2.2 e2 h

theorem unary_out_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (hop : RUnaryOp op op')
    {st : cedarc_kernel.types.In} {s : AIn Expr} (hst : RIn st s.2)
    {r1 : cedarc_kernel.types.Out} {r₁ : Option ResultType} (h1 : ROut r1 r₁) {o}
    (h : cedarc_kernel.walk.unary_out op st r1 = ok o) : ROut o (unaryOut op' s r₁) := by
  unfold cedarc_kernel.walk.unary_out at h
  simp only [deref_bind] at h
  have e1 := RRes_resOf h1
  obtain ⟨env, st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [unaryOut, ROut]
  · simp only [unaryOut]
    revert e1 h
    generalize resOf r₁ = q
    intro e1 h
    cases r1 <;> cases q <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut, Bind.bind, Except.bind]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    simp only [Bind.bind, Except.bind]
    exact type_of_unary_app_rel hop e1.1 e1.2.1 h

theorem binary_out_rel (op : cedarc_kernel.types.BinaryOp)
    {env : cedarc_kernel.types.Env} {st : cedarc_kernel.types.In} {s : AIn Expr} (henv : REnv env s.1)
    (hst : RIn st s.2)
    {r1 r2 : cedarc_kernel.types.Out} {r₁ r₂ : Option ResultType} (h1 : ROut r1 r₁) (h2 : ROut r2 r₂) {o}
    (h : cedarc_kernel.walk.binary_out op env st r1 r2 = ok o) :
    ROut o (binaryOut (absBinOp op) s r₁ r₂) := by
  unfold cedarc_kernel.walk.binary_out at h
  simp only [deref_bind] at h
  have e1 := RRes_resOf h1
  have e2 := RRes_resOf h2
  obtain ⟨env', st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [binaryOut, ROut]
  · rename_i y c p
    obtain ⟨y', c'⟩ := p
    simp only [binaryOut]
    revert e1 e2 h
    generalize resOf r₁ = q1
    generalize resOf r₂ = q2
    intro e1 e2 h
    cases r1 <;> cases q1 <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut, Bind.bind, Except.bind]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    cases r2 <;> cases q2 <;> simp only [RRes] at e2 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut, Bind.bind, Except.bind]; done))
    rename_i s2 e' c2 p2
    obtain ⟨tx2, c₂⟩ := p2
    obtain ⟨x1, hx1, h3⟩ := bind_eq_ok h
    obtain ⟨x2, hx2, h4⟩ := bind_eq_ok h3
    have ex1 := kid_ref_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hst.1 hx1
    have ex2 := kid_ref_rel (n := 1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hst.1 hx2
    simp only [Bind.bind, Except.bind]
    exact type_of_binary_app_rel henv op e1.1 e1.2.1 e2.1 e2.2.1 ex1 ex2 hst.2 h4

theorem has_attr_out_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {env : cedarc_kernel.types.Env} {st : cedarc_kernel.types.In} {s : AIn Expr} (henv : REnv env s.1) (hst : RIn st s.2)
    {r1 : cedarc_kernel.types.Out} {r₁ : Option ResultType} (h1 : ROut r1 r₁) {o}
    (h : cedarc_kernel.walk.has_attr_out a env st r1 = ok o) : ROut o (hasAttrOut a' s r₁) := by
  unfold cedarc_kernel.walk.has_attr_out at h
  simp only [deref_bind] at h
  have e1 := RRes_resOf h1
  obtain ⟨env', st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [hasAttrOut, ROut]
  · rename_i y c p
    obtain ⟨y', c'⟩ := p
    simp only [hasAttrOut]
    revert e1 h
    generalize resOf r₁ = q
    intro e1 h
    cases r1 <;> cases q <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut, Bind.bind, Except.bind]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    obtain ⟨x, hx, h2⟩ := bind_eq_ok h
    have ex := kid_ref_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hst.1 hx
    simp only [Bind.bind, Except.bind]
    exact type_of_has_attr_rel e1.1 e1.2.1 ex ha hst.2 henv h2

theorem ext_has_attr_out_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {rest : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {rest' : List Attr} (hrest : List.Forall₂ RStr rest.val rest')
    {env : cedarc_kernel.types.Env} {st : cedarc_kernel.types.In} {s : AIn Expr} (henv : REnv env s.1) (hst : RIn st s.2)
    {r1 : cedarc_kernel.types.Out} {r₁ : Option ResultType} (h1 : ROut r1 r₁) {o}
    (h : cedarc_kernel.walk.ext_has_attr_out a rest env st r1 = ok o) :
    ROut o (extHasAttrOut a' rest' s r₁) := by
  unfold cedarc_kernel.walk.ext_has_attr_out at h
  simp only [deref_bind] at h
  have e1 := RRes_resOf h1
  obtain ⟨env', st'⟩ := s
  cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [extHasAttrOut, ROut]
  · rename_i y c p
    obtain ⟨y', c'⟩ := p
    simp only [extHasAttrOut]
    revert e1 h
    generalize resOf r₁ = q
    intro e1 h
    cases r1 <;> cases q <;> simp only [RRes] at e1 <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; simp [ROut, Bind.bind, Except.bind]; done))
    rename_i s1 e c1 p1
    obtain ⟨tx1, c₁⟩ := p1
    obtain ⟨x, hx, h2⟩ := bind_eq_ok h
    have ex := kid_ref_rel (n := 0) (Or.inl ⟨rfl, rfl⟩) hst.1 hx
    exact type_of_ext_has_attr_node_rel e1.1 e1.2.1 ex ha hrest hst.2 henv h2

/-! ### Sets, records and calls -/

/-- The results of the elements of a set or call in one environment: `none` where it is dead. -/
def ROptRes : Option (alloc.vec.Vec cedarc_kernel.types.Out) → Option (List ResultType) → Prop
  | none, none => True
  | some rs, some rs' => List.Forall₂ RRes rs.val rs'
  | _, _ => False

/-- The results of the fields of a record in one environment: `none` where it is dead. -/
def ROptFields : Option (alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)) →
    Option (List (Attr × ResultType)) → Prop
  | none, none => True
  | some ars, some ars' => List.Forall₂ RFieldRes ars.val ars'
  | _, _ => False

theorem set_out_rel {r : Option (alloc.vec.Vec cedarc_kernel.types.Out)} {r' : Option (List ResultType)}
    (hr : ROptRes r r') {o} (h : cedarc_kernel.walk.set_out r = ok o) : ROut o (setOut r') := by
  unfold cedarc_kernel.walk.set_out at h
  cases r <;> cases r' <;> simp only [ROptRes] at hr <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [setOut, ROut]
  · rw [setOut_some]; exact type_of_set_rel hr h

theorem record_out_rel {r : Option (alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out))}
    {r' : Option (List (Attr × ResultType))}
    (hr : ROptFields r r') {o} (h : cedarc_kernel.walk.record_out r = ok o) : ROut o (recordOut r') := by
  unfold cedarc_kernel.walk.record_out at h
  cases r <;> cases r' <;> simp only [ROptFields] at hr <;> dsimp only at h
  · simp only [Result.ok.injEq] at h; subst h; simp [recordOut, ROut]
  · rw [recordOut_some]; exact type_of_record_rel hr h

theorem call_out_rel (f : cedarc_kernel.types.ExtFun) {st : cedarc_kernel.types.In} {s : AIn Expr}
    (hst : RIn st s.2) {r : Option (alloc.vec.Vec cedarc_kernel.types.Out)} {r' : Option (List ResultType)}
    (hr : ROptRes r r') {o} (h : cedarc_kernel.walk.call_out f st r = ok o) :
    ROut o (callOut (absExtFun f) s r') := by
  unfold cedarc_kernel.walk.call_out at h
  obtain ⟨env, st'⟩ := s
  cases r <;> cases r' <;> simp only [ROptRes] at hr <;>
    cases st <;> cases st' <;> simp only [RIn] at hst <;> dsimp only at h <;>
    (try (simp only [Result.ok.injEq] at h; subst h; simp [callOut, ROut]; done))
  rename_i rs rs' y c p
  obtain ⟨y', c'⟩ := p
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have ev := elems_e_rel hst.1 hv
  rw [callOut_some]
  exact type_of_call_rel f hr ((RExprs_iff _ _).mp ev) h1

/-! ### The loops -/

theorem or_outs_rel {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 rs2 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ rs₂ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (h2 : List.Forall₂ ROut rs2.val rs₂)
    (hl1 : rs₁.length = sts'.length) (hl2 : rs₂.length = sts'.length)
    {r} (h : cedarc_kernel.walk.or_outs sts rs1 rs2 = ok r) :
    List.Forall₂ ROut r.val (List.zipWith (fun (s, r₁) r₂ => orOut s r₁ r₂) (sts'.zip rs₁) rs₂) := by
  have hls := hs.len_sts
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1, hl2]) ROut
    (fun j s => RFrom j s.1 rs1 ∧ RFrom j s.2 rs2)
    (fun s => cedarc_kernel.walk.or_outs_loop sts s.1 s.2) ?_ (rs1, rs2) r ⟨RFrom.refl _, RFrom.refl _⟩ (show cedarc_kernel.walk.or_outs_loop sts rs1 rs2 (alloc.vec.Vec.new _) 0#usize = ok r from h)
  rintro ⟨a1, a2⟩ out i r ⟨f1, f2⟩ h
  dsimp only at h
  rw [cedarc_kernel.walk.or_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨⟨o2, a2'⟩, ho2, q3⟩ := bind_eq_ok q2
    obtain ⟨st, hst, q4⟩ := bind_eq_ok q3
    obtain ⟨o, ho, q5⟩ := bind_eq_ok q4
    obtain ⟨out1, hout, q6⟩ := bind_eq_ok q5
    obtain ⟨i1, hi1, q7⟩ := bind_eq_ok q6
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨hi2', rfl, g2⟩ := take_out_from f2 ho2
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, (a1', a2'), out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, ⟨g1 i1 hi1v, g2 i1 hi1v⟩, q7⟩
    simp only [List.getElem_zipWith, List.getElem_zip]
    exact or_out_rel (hs.st i.val hi (by omega)) (forall₂_get h1 i.val hi1' (by omega))
      (forall₂_get h2 i.val hi2' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem unary_outs_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (hop : RUnaryOp op op')
    {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (hl1 : rs₁.length = sts'.length)
    {r} (h : cedarc_kernel.walk.unary_outs op sts rs1 = ok r) :
    List.Forall₂ ROut r.val (List.zipWith (unaryOut op') sts' rs₁) := by
  have hls := hs.len_sts
  have l1 := h1.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1]) ROut
    (fun j s => RFrom j s rs1)
    (fun s => cedarc_kernel.walk.unary_outs_loop op sts s) ?_ rs1 r (RFrom.refl _) h
  rintro a1 out i r f1 h
  rw [cedarc_kernel.walk.unary_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨st, hst, q3⟩ := bind_eq_ok q2
    obtain ⟨o, ho, q4⟩ := bind_eq_ok q3
    obtain ⟨out1, hout, q5⟩ := bind_eq_ok q4
    obtain ⟨i1, hi1, q6⟩ := bind_eq_ok q5
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, a1', out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, g1 i1 hi1v, q6⟩
    simp only [List.getElem_zipWith]
    exact unary_out_rel hop (hs.st i.val hi (by omega)) (forall₂_get h1 i.val hi1' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem binary_outs_rel (op : cedarc_kernel.types.BinaryOp) {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 rs2 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ rs₂ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (h2 : List.Forall₂ ROut rs2.val rs₂)
    (hl1 : rs₁.length = sts'.length) (hl2 : rs₂.length = sts'.length)
    {r} (h : cedarc_kernel.walk.binary_outs op envs sts rs1 rs2 = ok r) :
    List.Forall₂ ROut r.val
      (List.zipWith (fun (s, r₁) r₂ => binaryOut (absBinOp op) s r₁ r₂) (sts'.zip rs₁) rs₂) := by
  have hls := hs.len_sts
  have hle := hs.len_envs
  have l1 := h1.length_eq
  have l2 := h2.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1, hl2]) ROut
    (fun j s => RFrom j s.1 rs1 ∧ RFrom j s.2 rs2)
    (fun s => cedarc_kernel.walk.binary_outs_loop op envs sts s.1 s.2) ?_ (rs1, rs2) r ⟨RFrom.refl _, RFrom.refl _⟩ (show cedarc_kernel.walk.binary_outs_loop op envs sts rs1 rs2 (alloc.vec.Vec.new _) 0#usize = ok r from h)
  rintro ⟨a1, a2⟩ out i r ⟨f1, f2⟩ h
  dsimp only at h
  rw [cedarc_kernel.walk.binary_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨⟨o2, a2'⟩, ho2, q3⟩ := bind_eq_ok q2
    obtain ⟨e, he, q4⟩ := bind_eq_ok q3
    obtain ⟨st, hst, q5⟩ := bind_eq_ok q4
    obtain ⟨o, ho, q6⟩ := bind_eq_ok q5
    obtain ⟨out1, hout, q7⟩ := bind_eq_ok q6
    obtain ⟨i1, hi1, q8⟩ := bind_eq_ok q7
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨hi2', rfl, g2⟩ := take_out_from f2 ho2
    obtain ⟨hie, rfl⟩ := index_eq_ok he
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, (a1', a2'), out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, ⟨g1 i1 hi1v, g2 i1 hi1v⟩, q8⟩
    simp only [List.getElem_zipWith, List.getElem_zip]
    exact binary_out_rel op (hs.env i.val hie (by omega)) (hs.st i.val hi (by omega))
      (forall₂_get h1 i.val hi1' (by omega)) (forall₂_get h2 i.val hi2' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem has_attr_outs_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (hl1 : rs₁.length = sts'.length)
    {r} (h : cedarc_kernel.walk.has_attr_outs a envs sts rs1 = ok r) :
    List.Forall₂ ROut r.val (List.zipWith (hasAttrOut a') sts' rs₁) := by
  have hls := hs.len_sts
  have hle := hs.len_envs
  have l1 := h1.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1]) ROut
    (fun j s => RFrom j s rs1)
    (fun s => cedarc_kernel.walk.has_attr_outs_loop a envs sts s) ?_ rs1 r (RFrom.refl _) h
  rintro a1 out i r f1 h
  rw [cedarc_kernel.walk.has_attr_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨e, he, q3⟩ := bind_eq_ok q2
    obtain ⟨st, hst, q4⟩ := bind_eq_ok q3
    obtain ⟨o, ho, q5⟩ := bind_eq_ok q4
    obtain ⟨out1, hout, q6⟩ := bind_eq_ok q5
    obtain ⟨i1, hi1, q7⟩ := bind_eq_ok q6
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨hie, rfl⟩ := index_eq_ok he
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, a1', out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, g1 i1 hi1v, q7⟩
    simp only [List.getElem_zipWith]
    exact has_attr_out_rel ha (hs.env i.val hie (by omega)) (hs.st i.val hi (by omega))
      (forall₂_get h1 i.val hi1' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem ext_has_attr_outs_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {rest : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {rest' : List Attr} (hrest : List.Forall₂ RStr rest.val rest')
    {envs sts sts'} (hs : RSts envs sts sts')
    {rs1 : alloc.vec.Vec cedarc_kernel.types.Out} {rs₁ : List (Option ResultType)}
    (h1 : List.Forall₂ ROut rs1.val rs₁) (hl1 : rs₁.length = sts'.length)
    {r} (h : cedarc_kernel.walk.ext_has_attr_outs a rest envs sts rs1 = ok r) :
    List.Forall₂ ROut r.val (List.zipWith (extHasAttrOut a' rest') sts' rs₁) := by
  have hls := hs.len_sts
  have hle := hs.len_envs
  have l1 := h1.length_eq
  refine imap_loop_st sts.val.length _ (by simp [hls, hl1]) ROut
    (fun j s => RFrom j s rs1)
    (fun s => cedarc_kernel.walk.ext_has_attr_outs_loop a rest envs sts s) ?_ rs1 r (RFrom.refl _) h
  rintro a1 out i r f1 h
  rw [cedarc_kernel.walk.ext_has_attr_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o1, a1'⟩, ho1, q2⟩ := bind_eq_ok h
    obtain ⟨e, he, q3⟩ := bind_eq_ok q2
    obtain ⟨st, hst, q4⟩ := bind_eq_ok q3
    obtain ⟨o, ho, q5⟩ := bind_eq_ok q4
    obtain ⟨out1, hout, q6⟩ := bind_eq_ok q5
    obtain ⟨i1, hi1, q7⟩ := bind_eq_ok q6
    obtain ⟨hi1', rfl, g1⟩ := take_out_from f1 ho1
    obtain ⟨hie, rfl⟩ := index_eq_ok he
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi, _, a1', out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, g1 i1 hi1v, q7⟩
    simp only [List.getElem_zipWith]
    exact ext_has_attr_out_rel ha hrest (hs.env i.val hie (by omega)) (hs.st i.val hi (by omega))
      (forall₂_get h1 i.val hi1' (by omega)) ho
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem set_outs_rel {rss : alloc.vec.Vec (Option (alloc.vec.Vec cedarc_kernel.types.Out))}
    {rss' : List (Option (List ResultType))} (hr : List.Forall₂ ROptRes rss.val rss')
    {r} (h : cedarc_kernel.walk.set_outs rss = ok r) : List.Forall₂ ROut r.val (rss'.map setOut) := by
  have hl := hr.length_eq
  refine imap_loop_st rss.val.length _ (by simp [hl]) ROut (fun j s => RFrom j s rss)
    (fun s => cedarc_kernel.walk.set_outs_loop s) ?_ rss r (RFrom.refl _) h
  intro a out i r f h
  rw [cedarc_kernel.walk.set_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨⟨o, a'⟩, ho, h1⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, hout, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨hi', rfl, g⟩ := take_opt_outs_from f ho
    have hi1v := add1_eq_ok hi1
    refine Or.inl ⟨hi', _, a', out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, hi1v, hi1v ▸ g, h4⟩
    simp only [List.getElem_map]
    exact set_out_rel (forall₂_get hr i.val hi' (by omega)) ho1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by have := f.1; omega, h.symm⟩

theorem record_outs_rel
    {rss : alloc.vec.Vec (Option (alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Out)))}
    {rss' : List (Option (List (Attr × ResultType)))} (hr : List.Forall₂ ROptFields rss.val rss')
    {r} (h : cedarc_kernel.walk.record_outs rss = ok r) : List.Forall₂ ROut r.val (rss'.map recordOut) := by
  have hl := hr.length_eq
  refine imap_loop rss.val.length _ (by simp [hl]) ROut (cedarc_kernel.walk.record_outs_loop rss) ?_ r h
  intro out i r h
  rw [cedarc_kernel.walk.record_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
    obtain ⟨out1, hout, h3⟩ := bind_eq_ok h2
    obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
    obtain ⟨_, rfl⟩ := index_eq_ok ho
    refine Or.inl ⟨hi, _, out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, add1_eq_ok hi1, h4⟩
    simp only [List.getElem_map]
    exact record_out_rel (forall₂_get hr i.val hi (by omega)) ho1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem call_outs_rel (f : cedarc_kernel.types.ExtFun) {envs sts sts'} (hs : RSts envs sts sts')
    {rss : alloc.vec.Vec (Option (alloc.vec.Vec cedarc_kernel.types.Out))}
    {rss' : List (Option (List ResultType))} (hr : List.Forall₂ ROptRes rss.val rss')
    (hl1 : rss'.length = sts'.length)
    {r} (h : cedarc_kernel.walk.call_outs f sts rss = ok r) :
    List.Forall₂ ROut r.val (List.zipWith (callOut (absExtFun f)) sts' rss') := by
  have hls := hs.len_sts
  have l1 := hr.length_eq
  refine imap_loop sts.val.length _ (by simp [hls, hl1]) ROut
    (cedarc_kernel.walk.call_outs_loop f sts rss) ?_ r h
  intro out i r h
  rw [cedarc_kernel.walk.call_outs_loop.eq_1] at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨st, hst, h3⟩ := bind_eq_ok h
    obtain ⟨o, ho, h4⟩ := bind_eq_ok h3
    obtain ⟨o1, ho1, h5⟩ := bind_eq_ok h4
    obtain ⟨out1, hout, h6⟩ := bind_eq_ok h5
    obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
    obtain ⟨_, rfl⟩ := index_eq_ok hst
    obtain ⟨hi1', rfl⟩ := index_eq_ok ho
    refine Or.inl ⟨hi, _, out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok hout, add1_eq_ok hi1, h7⟩
    simp only [List.getElem_zipWith]
    exact call_out_rel f (hs.st i.val hi (by omega)) (forall₂_get hr i.val hi1' (by omega)) ho1
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

end KernelProofs
