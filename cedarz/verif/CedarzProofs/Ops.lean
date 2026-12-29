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

import CedarzProofs.Fold

/-!
# The operators on terms

`sym_op` and its cases (`sym_exists`, `sym_has_attr`, `sym_get_attr`, `sym_has_tag`,
`sym_get_tag`, `sym_in`, `sym_is_type`, `sym_eq`, `pure_op`) build the Lean `symOp` result
(`OBuilt`): an `OpRes` that decodes, to the Lean one when the final machine is `MOk`.

`CtxR` relates the read-only context of a run: the memory, the partial store and the request.
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open CedarxProofs

namespace CedarzProofs

variable {I : Type} {inst : index.Index I} {view : I → Std.U64 → List Std.U32}

/-- The context of a run: the memory `m`, the partial store and the request, in the memory `M`
    and the arena `nodes`. -/
structure CtxR (view : I → Std.U64 → List Std.U32) (m : term.Mem) (c : vm.Ctx I)
    (C : Cedarz.Ctx) (M : CedarxProofs.Mem) (nodes : List term.Node) : Prop where
  mem : c.m = m
  store : PStoreR view M nodes c.store C.store
  principal : TR M nodes c.req.principal.val C.req.principal
  action : TR M nodes c.req.action.val C.req.action
  resource : TR M nodes c.req.resource.val C.req.resource
  context : TR M nodes c.req.context.val C.req.context

theorem CtxR.mono {m : term.Mem} {c : vm.Ctx I} {C : Cedarz.Ctx} {M M' : CedarxProofs.Mem}
    {nodes nodes' : List term.Node} (hT : ∀ i u, TR M nodes i u → TR M' nodes' i u)
    (h : CtxR view m c C M nodes) : CtxR view m c C M' nodes' :=
  ⟨h.mem, h.store.mono hT, hT _ _ h.principal, hT _ _ h.action, hT _ _ h.resource,
    hT _ _ h.context⟩

/-- An operator result built from `x`. -/
structure OBuilt (inst : index.Index I) (view : I → Std.U64 → List Std.U32) (m : term.Mem)
    (x x' : vm.Mach I) (r : vm.OpRes) (R : Cedarz.OpRes) : Prop where
  grows : MGrows inst view m x x'
  dec : Dec (OpResR (memOf m x'.wk) x'.t.nodes.val r) (MOk x') R

theorem OBuilt.of_res {m : term.Mem} {x : vm.Mach I} (hA : ArenaOK inst view m x.wk x.t)
    {r : vm.OpRes} {R : Cedarz.OpRes} (h : OpResR (memOf m x.wk) x.t.nodes.val r R) :
    OBuilt inst view m x x r R :=
  ⟨MGrows.refl hA, Dec.of h⟩

theorem OBuilt.val {m : term.Mem} {x x' : vm.Mach I} {r : Std.U32} {u : Term}
    (h : MBuilt inst view m x x' r u) : OBuilt inst view m x x' (.Val r) (.val u) := by
  refine ⟨h.grows, ?_⟩
  obtain ⟨v, hv, e⟩ := h.dec
  exact ⟨.val v, hv, fun hok => by rw [e hok]⟩

theorem OBuilt.of_grows {m : term.Mem} {x0 x x' : vm.Mach I} {r : vm.OpRes} {R : Cedarz.OpRes}
    (hg : MGrows inst view m x0 x) (h : OBuilt inst view m x x' r R) : OBuilt inst view m x0 x' r R :=
  ⟨hg.trans h.grows, h.dec⟩

/-- The Lean result can be replaced by one equal to it when `x'` is `MOk`. -/
theorem OBuilt.congr {m : term.Mem} {x x' : vm.Mach I} {r : vm.OpRes} {R R' : Cedarz.OpRes}
    (h : OBuilt inst view m x x' r R) (e : MOk x' → R = R') : OBuilt inst view m x x' r R' := by
  refine ⟨h.grows, ?_⟩
  obtain ⟨a, ha, ea⟩ := h.dec
  exact ⟨a, ha, fun hok => (ea hok).trans (e hok)⟩

/-! ### Clones -/

/-! ### `lits` -/

theorem lits?_some_iff : ∀ {l : List Term} {vs : List Value},
    Cedarz.Term.lits? l = some vs ↔ List.Forall₂ (fun t v => t = .lit v) l vs
  | [], vs => by cases vs <;> simp [Cedarz.Term.lits?]
  | t :: l, vs => by
    cases t <;> simp only [Cedarz.Term.lits?, reduceCtorEq, false_iff]
    all_goals try (intro h; cases h; contradiction)
    rename_i v
    cases vs with
    | nil => simp
    | cons w ws =>
      simp only [Option.map_eq_some_iff, List.cons.injEq, List.forall₂_cons, Term.lit.injEq]
      constructor
      · rintro ⟨ws', h1, rfl, rfl⟩; exact ⟨rfl, lits?_some_iff.mp h1⟩
      · rintro ⟨rfl, h⟩; exact ⟨ws, lits?_some_iff.mpr h, rfl, rfl⟩

theorem lits?_none_iff : ∀ {l : List Term},
    Cedarz.Term.lits? l = none ↔ ∃ t ∈ l, t.isLit = false
  | [] => by simp [Cedarz.Term.lits?]
  | t :: l => by
    cases t <;> simp [Cedarz.Term.lits?, Term.isLit, lits?_none_iff (l := l)]

theorem lits_loop_ok {M : CedarxProofs.Mem} {t : term.Terms I} (ts : alloc.vec.Vec Std.U32)
    {lts : List Term} (hts : IdsR (TR M t.nodes.val) ts.val lts) :
    ∀ (k : Nat) (cs : alloc.vec.Vec prog.Cell) (i : Std.Usize) {r}, ts.val.length - i.val = k →
      i.val ≤ ts.val.length → (∃ vs, List.Forall₂ (fun t v => t = .lit v) (lts.take i.val) vs ∧
        List.Forall₂ (CellO M) vs cs.val ∧ ∀ v ∈ vs, Canonical v) →
      vm.lits_loop t ts cs i = ok r →
      match (generalizing := false) r with
      | some cs' => ∃ vs, Cedarz.Term.lits? lts = some vs ∧ List.Forall₂ (CellO M) vs cs'.val ∧
          ∀ v ∈ vs, Canonical v
      | none => Cedarz.Term.lits? lts = none := by
  have hc : ts.val.length ≤ Usize.max := ts.property
  have hlen := hts.length_eq
  intro k
  induction k with
  | zero =>
    intro cs i r hk hi hinv h
    rw [vm.lits_loop] at h
    have : ¬ i < alloc.vec.Vec.len ts := by rw [lt_len]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    obtain ⟨vs, h1, h2, h3⟩ := hinv
    rw [List.take_of_length_le (by omega)] at h1
    exact ⟨vs, lits?_some_iff.mpr h1, h2, h3⟩
  | succ k ih =>
    intro cs i r hk hi hinv h
    rw [vm.lits_loop] at h
    have hlt' : i.val < ts.val.length := by omega
    have hlt : i < alloc.vec.Vec.len ts := (lt_len _ _).mpr hlt'
    simp only [hlt, ↓reduceIte, index_ok ts i hlt', bind_ok] at h
    have hx := hts.get hlt' (by omega)
    simp only [List.get_eq_getElem] at hx
    have hmem : lts[i.val]'(by omega) ∈ lts := List.getElem_mem _
    have htake : lts.take (i.val + 1) = lts.take i.val ++ [lts[i.val]'(by omega)] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]; simp
    generalize hli : lts[i.val]'(by omega) = li at hx hmem htake
    rw [as_lit_some hx, bind_ok] at h
    have hn := hx.node
    generalize hnd : t.nodes.val[(ts.val[i.val]).val]'hx.lt = nd at hn h
    obtain ⟨vs, h1, h2, h3⟩ := hinv
    cases hn
    case lit cell v hcv hcan =>
      simp only at h
      obtain ⟨cs1, hcs1, h⟩ := bind_eq_ok.mp h
      obtain ⟨i3, hi3, hiv⟩ := usize_succ i (by omega)
      rw [hi3, bind_ok] at h
      refine ih cs1 i3 (by omega) (by omega) ⟨vs ++ [v], ?_, ?_, ?_⟩ h
      · rw [hiv, htake]
        exact List.rel_append h1 (.cons rfl .nil)
      · rw [push_ok hcs1]; exact List.rel_append h2 (.cons hcv .nil)
      · intro w hw; rcases List.mem_append.mp hw with hw | hw
        · exact h3 w hw
        · simp at hw; subst hw; exact hcan
    all_goals
      simp only [ok.injEq] at h; subst h
      exact lits?_none_iff.mpr ⟨_, hmem, rfl⟩

theorem lits_ok {M : CedarxProofs.Mem} {t : term.Terms I} {ts : alloc.vec.Vec Std.U32}
    {lts : List Term} (hts : IdsR (TR M t.nodes.val) ts.val lts) {r}
    (h : vm.lits t ts = ok r) :
    match (generalizing := false) r with
    | some cs' => ∃ vs, Cedarz.Term.lits? lts = some vs ∧ List.Forall₂ (CellO M) vs cs'.val ∧
        ∀ v ∈ vs, Canonical v
    | none => Cedarz.Term.lits? lts = none :=
  lits_loop_ok ts hts _ _ 0#usize rfl (by simp) ⟨[], by simp, by simp [alloc.vec.Vec.new], by simp⟩ h

/-! ### `generic`, `fold_op`, `pure_op` -/

theorem op_errors_spec {o : term.SOp} {lo : Cedarz.Op} (ho : OpR o lo) {n : Std.U32}
    {e1 e2 : prog.CedarError} (h : term.op_errors o = ok (n, e1, e2)) :
    (n = 0#u32 ∧ lo.errors = []) ∨ (n = 1#u32 ∧ lo.errors = [toCedarError e1]) ∨
      (n = 2#u32 ∧ lo.errors = [toCedarError e1, toCedarError e2]) := by
  cases ho <;> simp only [term.op_errors, ok.injEq, Prod.mk.injEq] at h <;>
    obtain ⟨rfl, rfl, rfl⟩ := h <;> simp [Cedarz.Op.errors, toCedarError]

section Gen
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem generic_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {o : term.SOp} {lo : Cedarz.Op} (ho : OpR o lo)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.generic inst c x o ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.generic lo lts) := by
  unfold vm.generic at h
  obtain ⟨⟨n, e1, e2⟩, hoe, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
  rw [clone_sop_ok hs] at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  rw [clone_vec_ok _ (fun _ => rfl) hv] at h
  obtain ⟨⟨v1, x1⟩, hv1, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  have B1 := app_spec hplat hS hc hA ho hts hv1
  obtain ⟨w1, hw1, ew1⟩ := B1.dec
  have hE := op_errors_spec ho hoe
  unfold Cedarz.generic
  rcases hE with ⟨rfl, he⟩ | ⟨rfl, he⟩ | ⟨rfl, he⟩ <;> rw [he]
  · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact OBuilt.val B1
  · simp only [show ¬ (1#u32 = 0#u32) by decide, ↓reduceIte, show ¬ (1#u32 = 2#u32) by decide] at h
    obtain ⟨⟨f1, x2⟩, hf1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨conds, hconds, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have B2 := mk_spec hplat hS hc B1.grows.ok
      (.fails o lo ts lts e1 ho (hts.monoT B1.grows.tr_fun)) hf1
    obtain ⟨w2, hw2, ew2⟩ := B2.dec
    refine ⟨B1.grows.trans B2.grows, .split w1 [(w2, toCedarError e1)], ⟨B2.grows.tr hw1, ?_⟩,
      fun hok => by rw [ew1 (B2.grows.ok_back hok), ew2 hok]; rfl⟩
    rw [push_ok hconds]
    exact .cons ⟨hw2, rfl⟩ .nil
  · simp only [show ¬ (2#u32 = 0#u32) by decide, ↓reduceIte] at h
    obtain ⟨⟨f1, x2⟩, hf1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨conds, hconds, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨f2, x3⟩, hf2, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨conds1, hconds1, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have B2 := mk_spec hplat hS hc B1.grows.ok
      (.fails o lo ts lts e1 ho (hts.monoT B1.grows.tr_fun)) hf1
    obtain ⟨w2, hw2, ew2⟩ := B2.dec
    have B3 := mk_spec hplat hS hc B2.grows.ok
      (.fails o lo ts lts e2 ho (hts.monoT (fun _ _ h => B2.grows.tr (B1.grows.tr h)))) hf2
    obtain ⟨w3, hw3, ew3⟩ := B3.dec
    have G := (B1.grows.trans B2.grows).trans B3.grows
    refine ⟨G, .split w1 [(w2, toCedarError e1), (w3, toCedarError e2)],
      ⟨B3.grows.tr (B2.grows.tr hw1), ?_⟩, fun hok => ?_⟩
    · rw [push_ok hconds1, push_ok hconds]
      exact .cons ⟨B3.grows.tr hw2, rfl⟩ (.cons ⟨hw3, rfl⟩ .nil)
    · have hok2 := B3.grows.ok_back hok
      rw [ew1 (B2.grows.ok_back hok2), ew2 hok2, ew3 hok]; rfl

theorem fold_op_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {o : term.SOp} {lo : Cedarz.Op} (ho : OpR o lo)
    (hfo : Folds lo) {cs : alloc.vec.Vec prog.Cell} {vs : List Value}
    (hcs : List.Forall₂ (CellO (memOf m x.wk)) vs cs.val) (hcan : ∀ v ∈ vs, Canonical v)
    (hn : ∀ k, lo = .ext (.isInRange k) → vs.length = k)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.fold_op inst c x o cs = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.fold lo vs) := by
  subst hc
  unfold vm.fold_op at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok.mp h
  have hF := fold_spec hplat ho hfo hcs hcan hn hf
  unfold Cedarz.fold
  generalize Cedarz.evalOp Map.empty lo vs = R at hF
  rcases f with cell | e | _ | _ <;> simp only at h
  · obtain ⟨⟨i, x1⟩, hi, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases R with
    | error e' => cases e' <;> simp [FoldR] at hF
    | ok v => exact OBuilt.val (mk_lit_spec hplat hS rfl hA hF.1 hF.2 hi)
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases R with
    | ok v => simp [FoldR] at hF
    | error e' =>
      cases e' <;> simp only [FoldR] at hF <;> (try exact absurd rfl hF.1) <;>
        exact OBuilt.of_res hA hF.2
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases R with
    | ok v => simp [FoldR] at hF
    | error e' =>
      cases e' <;> simp only [FoldR] at hF
      exact OBuilt.of_res hA trivial
  · simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨⟨⟨[], by simp⟩, hA, ⟨[], by simp⟩, id, fun _ => rfl⟩, .fault, trivial, ?_⟩
    intro hok; exact absurd hok.2 (by simp)

theorem pure_op_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {o : term.SOp} {lo : Cedarz.Op} (ho : OpR o lo)
    (hfo : Folds lo) {ts : alloc.vec.Vec Std.U32} {lts : List Term}
    (hts : IdsR (MTR m x) ts.val lts) (hn : ∀ k, lo = .ext (.isInRange k) → lts.length = k)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.pure_op inst c x o ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.pureOp lo lts) := by
  unfold vm.pure_op at h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
  have hl := lits_ok hts ho1
  unfold Cedarz.pureOp
  cases o1 with
  | none =>
    simp only at hl h
    rw [hl]
    exact generic_spec hplat hS hc hA ho hts h
  | some cs =>
    simp only at hl h
    obtain ⟨vs, hvs, hcs, hcan⟩ := hl
    rw [hvs]
    have hlen : vs.length = lts.length := by
      have := lits?_some_iff.mp hvs; exact this.length_eq.symm
    exact fold_op_spec hplat hS hc hA ho hfo hcs hcan (fun k hk => by rw [hlen]; exact hn k hk) h

end Gen

/-! ### Fields of a record literal -/

theorem str_key_ok {m : term.Mem} {wk : alloc.vec.Vec Std.U8} {k : Std.U32} {str : String}
    (hm : MStrAt (memOf m wk) (toU32 k) str) {sg : alloc.vec.Vec Std.U8} {o p n : Std.Usize}
    {key : alloc.vec.Vec Std.U8} (hs : mem.seg m.st m.rq m.li wk k = ok sg) (ho : mem.off k = ok o)
    (hv : mem.str_view sg o = ok (p, n)) (hcp : input.copy_bytes sg p n = ok key) :
    BytesR key str := by
  have hs' := spec_ok_imp (seg_spec _ _ _ _ k) hs; subst hs'
  have ho' := spec_ok_imp (off_spec k) ho
  simp only [MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs, bytesAt_toBytes] at hm
  obtain ⟨hl, hb⟩ := hm
  have hSl : alloc.vec.Vec.length (segOf m.st m.rq m.li wk k) =
      (segOf m.st m.rq m.li wk k).val.length := rfl
  have h30 : o.val < 2^30 := by rw [ho']; omega
  have hsv := spec_ok_imp (str_view_spec _ o h30) hv
  simp only [WP.uncurry'] at hsv
  obtain ⟨hp1, hn1⟩ := hsv
  rw [← ho'] at hl hb
  have hn1 := hn1 (by omega)
  have hcv := copy_bytes_ok (by rw [hp1, hn1]; omega) hcp
  simp only [BytesR, hcv, hp1, hn1]
  exact hb

/-- The term of a field of a record literal. -/
def litField (kv : Attr × Value) : String × Term := (kv.1, .lit kv.2)

section LitFields
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem lit_fields_loop_ok {c : vm.Ctx I} (hc : c.m = m) {a n : Std.U32}
    {kvs : List (Attr × Value)} (wk0 : alloc.vec.Vec Std.U8)
    (ho : OCorr (memOf m wk0) (.record (.mk kvs)) (toU32 a)) (hcan : CanonicalFields kvs)
    (hn : n.val = kvs.length) :
    ∀ (k : Nat) (x : vm.Mach I) (fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32))
      (i : Std.U32) {r x'}, n.val - i.val = k → i.val ≤ n.val → x.wk = wk0 →
      ArenaOK inst view m x.wk x.t →
      (∃ lfs, FieldsR (MTR m x) fs.val lfs ∧ (MOk x → lfs = (kvs.take i.val).map litField)) →
      vm.lit_fields_loop inst c.prog c.m.st c.m.rq c.m.li c.store c.req x a n fs i = ok (r, x') →
      MGrows inst view m x x' ∧ x'.wk = x.wk ∧
        ∃ lfs, FieldsR (MTR m x') r.val lfs ∧ (MOk x' → lfs = kvs.map litField) := by
  subst hc
  have hcanf := CanonicalFields_iff.mp hcan
  simp only [OCorr] at ho
  obtain ⟨_, hsz, hcnt, _, hfs⟩ := ho
  obtain ⟨hfl, hfi⟩ := OFields_iff.mp hfs
  intro k
  induction k with
  | zero =>
    intro x fs i r x' hk hi hwk hA hinv h
    rw [vm.lit_fields_loop] at h
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨lfs, h1, h2⟩ := hinv
    refine ⟨MGrows.refl hA, rfl, lfs, h1, fun hok => ?_⟩
    rw [h2 hok, List.take_of_length_le (by omega)]
  | succ k ih =>
    intro x fs i r x' hk hi hwk hA hinv h
    subst hwk
    rw [vm.lit_fields_loop] at h
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    have hik : i.val < kvs.length := by omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨v3, hv3, h⟩ := bind_eq_ok.mp h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨kk, vv⟩, hkv, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨ks, hks, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨p3, kn⟩, hp3, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨key, hkey, h⟩ := bind_eq_ok.mp h
    obtain ⟨cell, hcell, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨vt, x1⟩, hvt, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨fs1, hfs1, h⟩ := bind_eq_ok.mp h
    -- the field
    have hv3' := spec_ok_imp (seg_spec _ _ _ _ a) hv3; rw [hv3'] at hkv
    have hi1' := spec_ok_imp (off_spec a) hi1
    have h30 : i1.val < 2^30 := by rw [hi1']; omega
    have hrf := spec_ok_imp (rec_field_spec hplat _ i1 i h30) hkv
    simp only [WP.uncurry'] at hrf
    simp only [Mem.count, seg_ofVecs, off_toU32, size_ofVecs] at hsz hcnt
    have hSl : alloc.vec.Vec.length (segOf c.m.st c.m.rq c.m.li x.wk a) =
        (segOf c.m.st c.m.rq c.m.li x.wk a).val.length := rfl
    have hrf := hrf (by rw [hi1']; omega)
    obtain ⟨hk1, hv1⟩ := hrf
    have hfl' : i.val < ((memOf c.m x.wk).recFields (toU32 a)).length := by rw [hfl]; exact hik
    obtain ⟨hstr, hval⟩ := hfi i.val hik
    have hrec : ((memOf c.m x.wk).recFields (toU32 a))[i.val]'hfl' = (toU32 kk, toU32 vv) := by
      simp only [Mem.recFields, List.getElem_map, List.getElem_range, Mem.recField,
        seg_ofVecs, off_toU32]
      rw [hk1, hv1, hi1']
    rw [hrec] at hstr hval
    have hkb := str_key_ok hstr hks hi2 hp3 hkey
    have hcv := spec_ok_imp (cell_from_ocorr c.m.st c.m.rq c.m.li x.wk vv _ hval) hcell
    have hcan' := hcanf (kvs[i.val]) (List.getElem_mem _)
    let c' : vm.Ctx I := ⟨c.prog, ⟨c.m.st, c.m.rq, c.m.li⟩, c.store, c.req⟩
    have B := mk_lit_spec hplat hS (c := c') rfl hA hcv hcan' hvt
    have hwk1 : x1.wk = x.wk := by
      unfold vm.mk_lit at hvt
      obtain ⟨⟨_, _⟩, _, hvt⟩ := bind_eq_ok.mp hvt
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hvt
      rw [← hvt.2]
    obtain ⟨w, hw, ew⟩ := B.dec
    obtain ⟨lfs, h1, h2⟩ := hinv
    obtain ⟨i3, hi3, hiv⟩ : ∃ i3 : Std.U32, i + 1#u32 = ok i3 ∧ i3.val = i.val + 1 := by
      obtain ⟨j, hj, hv⟩ := spec_exists (UScalar.add_spec (x := i) (y := 1#u32) (by scalar_tac))
      exact ⟨j, hj, by simpa using hv⟩
    rw [hi3, bind_ok] at h
    have := ih x1 fs1 i3 (by omega) (by omega) hwk1 B.grows.ok
      ⟨lfs ++ [(kvs[i.val].1, w)], by
        rw [push_ok hfs1]
        exact List.rel_append (h1.imp fun _ _ hf => ⟨hf.1, B.grows.tr hf.2⟩)
          (.cons ⟨hkb, hw⟩ .nil),
       fun hok => by
        rw [h2 (B.grows.ok_back hok), ew hok, hiv, List.take_add_one,
          List.getElem?_eq_getElem hik]
        simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil]
        rfl⟩ h
    obtain ⟨G, hw2, rest⟩ := this
    exact ⟨B.grows.trans G, by rw [hw2, hwk1], rest⟩

theorem lit_fields_ok {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {a : Std.U32} {kvs : List (Attr × Value)}
    (ho : OCorr (memOf m x.wk) (.record (.mk kvs)) (toU32 a)) (hcan : CanonicalFields kvs)
    {r : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32)} {x' : vm.Mach I}
    (h : vm.lit_fields inst c x a = ok (r, x')) :
    MGrows inst view m x x' ∧ x'.wk = x.wk ∧
      ∃ lfs, FieldsR (MTR m x') r.val lfs ∧ (MOk x' → lfs = kvs.map litField) := by
  have ho' := ho
  subst hc
  unfold vm.lit_fields at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  obtain ⟨i, hi, h⟩ := bind_eq_ok.mp h
  obtain ⟨n, hn, h⟩ := bind_eq_ok.mp h
  have hv' := spec_ok_imp (seg_spec _ _ _ _ a) hv
  rw [hv'] at hn
  have hi' := spec_ok_imp (off_spec a) hi
  have h30 : i.val < 2^30 := by rw [hi']; omega
  have hn' := spec_ok_imp (count_spec _ i h30) hn
  simp only [OCorr, Mem.count, seg_ofVecs, off_toU32, size_ofVecs] at ho'
  obtain ⟨_, hsz, hcnt, _, _⟩ := ho'
  have hSl : alloc.vec.Vec.length (segOf c.m.st c.m.rq c.m.li x.wk a) =
      (segOf c.m.st c.m.rq c.m.li x.wk a).val.length := rfl
  have hn'' := hn' (by rw [hi']; omega)
  have hnk : n.val = kvs.length := by rw [← hcnt, ← toU32_toNat, hn'', hi']
  exact lit_fields_loop_ok hplat hS rfl x.wk ho hcan hnk _ x _ 0#u32 rfl (by simp) rfl hA
    ⟨[], by simp [FieldsR, alloc.vec.Vec.new], fun _ => by simp⟩ h

end LitFields

/-! ### The fields a term is known to have -/

theorem clone_builtin {T : Type} (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone (BuiltinClone T) v = ok v := by
  have : ∃ w, alloc.vec.CloneVec.clone (BuiltinClone T) v = ok w := by
    unfold alloc.vec.CloneVec.clone Slice.clone
    obtain ⟨w, hw, hP⟩ := spec_exists (List.clone_spec (clone := (BuiltinClone T).clone)
      (l := v.slice.val) (fun _ _ => rfl))
    simp [hw]
  obtain ⟨w, hw⟩ := this
  rw [hw, clone_vec_ok _ (fun _ => rfl) hw]

/-- What `rec_node` reads from a node. -/
def recNodeOf : term.Node → Option (alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32) × Bool)
  | .Record fs => some (fs, false)
  | .Orec _ fs => some (fs, true)
  | _ => none

theorem rec_node_eq {t : term.Terms I} {x : Std.U32} (hl : x.val < t.nodes.val.length) :
    term.rec_node t x = ok (recNodeOf (t.nodes.val[x.val]'hl)) := by
  unfold term.rec_node
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte, index_cast_ok t.nodes _ hl]
  generalize t.nodes.val[x.val]'hl = nd
  rcases nd with c | n | ⟨n, ty⟩ | ⟨n, fs⟩ | fs | ts | ⟨o, ts⟩ |
    ⟨o, ts, er⟩ | ⟨a, b, c⟩ | a | ⟨a, b⟩ | ⟨a, b⟩ <;> try rfl
  all_goals simp only [recNodeOf, clone_builtin, bind_ok]

/-- An optional list of fields. -/
def FOptR (M : CedarxProofs.Mem) (nodes : List term.Node) :
    Option (alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32) × Bool) →
    Option (List (String × Term) × Bool) → Prop
  | some (fs, b), some (lfs, b') => FieldsR (TR M nodes) fs.val lfs ∧ b = b'
  | none, none => True
  | _, _ => False

theorem map_litField (kvs : List (Attr × Value)) :
    kvs.map litField = kvs.map (fun (k, v) => (k, Term.lit v)) := by
  congr 1

section FieldsOf
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem fields_of_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {t : Std.U32} {u : Term} (ht : MTR m x t.val u)
    {r : Option (alloc.vec.Vec (alloc.vec.Vec Std.U8 × Std.U32) × Bool)} {x' : vm.Mach I}
    (h : vm.fields_of inst c x t = ok (r, x')) :
    MGrows inst view m x x' ∧ x'.wk = x.wk ∧
      Dec (FOptR (memOf m x'.wk) x'.t.nodes.val r) (MOk x') (Cedarz.fieldsOf? u) := by
  unfold vm.fields_of at h
  have hrn := rec_node_eq ht.lt
  rw [as_lit_some ht, bind_ok] at h
  have hn := ht.node
  generalize x.t.nodes.val[t.val]'ht.lt = nd at hn h hrn
  cases hn
  case lit cell v h1 h2 =>
    simp only at h
    split at h
    · rename_i htag
      have hv : valTag v = TAG_REC := by rw [← h1.tag, htag, toU8_TAG_REC]
      obtain ⟨kvs, rfl⟩ := valTag_rec hv
      rw [cellO_ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)] at h1
      obtain ⟨hp, -, ho⟩ := h1
      obtain ⟨a, ha, hav⟩ := lift_cast_u32 hp
      rw [ha, bind_ok] at h
      obtain ⟨⟨fs, x1⟩, hfs, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have ho' : OCorr (memOf m x.wk) (.record (.mk kvs)) (toU32 a) := by
        rw [toU32_of_val hav]; exact ho
      have hcan : CanonicalFields kvs := by simp only [Canonical] at h2; exact h2.2
      obtain ⟨G, hw, lfs, hl, el⟩ := lit_fields_ok hplat hS hc hA ho' hcan hfs
      refine ⟨G, hw, some (lfs, false), ⟨hl, rfl⟩, fun hok => ?_⟩
      rw [el hok, map_litField]; rfl
    · rename_i htag
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨MGrows.refl hA, rfl, none, trivial, fun _ => ?_⟩
      unfold Cedarz.fieldsOf?
      split
      · rename_i mm he
        cases he
        exact absurd (toU8_inj (h1.tag.trans (by simp [valTag]; exact toU8_TAG_REC.symm))) htag
      all_goals first | rfl | (rename_i he; cases he)
  case record fs lfs hf =>
    rw [hrn] at h
    simp only [recNodeOf, bind_ok, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨MGrows.refl hA, rfl, Dec.of ⟨hf, rfl⟩⟩
  case orec n fs lfs hf =>
    rw [hrn] at h
    simp only [recNodeOf, bind_ok, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨MGrows.refl hA, rfl, Dec.of ⟨hf, rfl⟩⟩
  all_goals
    rw [hrn] at h
    simp only [recNodeOf, bind_ok, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨MGrows.refl hA, rfl, Dec.of trivial⟩

end FieldsOf

/-! ### `hasT`, `attrT`, `hasChainT` -/

/-- `hasT` once the fields of a term are known. -/
def hasTF (st : Cedarz.PStore) (t : Term) (a : String) :
    Option (List (String × Term) × Bool) → Term
  | some (fs, isOpen) =>
    if fs.any (·.1 == a) then Term.bool true
    else if isOpen then .app (.hasatr a) [t] else Term.bool false
  | none =>
    match Cedarz.uidhHas? st t a with
    | some h => h
    | none => .app (.hasatr a) [t]

theorem hasT_eq (st : Cedarz.PStore) (t : Term) (a : String) :
    Cedarz.hasT st t a = match Cedarz.entityOf? t with
      | some u => st.hasAttrT u a
      | none => hasTF st t a (Cedarz.fieldsOf? t) := by
  unfold Cedarz.hasT hasTF; rfl

/-- `attrT` once the fields of a term are known. -/
def attrTF (t : Term) (a : String) (F : Option (List (String × Term) × Bool)) : Term :=
  match F >>= fun (fs, _) => (fs.find? (·.1 == a)).map (·.2) with
  | some v => v
  | none => .app (.getatr a) [t]

theorem attrT_eq (st : Cedarz.PStore) (t : Term) (a : String) :
    Cedarz.attrT st t a = match Cedarz.entityOf? t with
      | some u => st.attrT u a
      | none => attrTF t a (Cedarz.fieldsOf? t) := by
  unfold Cedarz.attrT attrTF; rfl

/-- The type bytes of a `Uidh` node. -/
def uidhOf : term.Node → Option (alloc.vec.Vec Std.U8)
  | .Uidh _ ty => some ty
  | _ => none

theorem uidh_ty_ok {t : term.Terms I} {x : Std.U32} (hl : x.val < t.nodes.val.length) {r}
    (h : term.uidh_ty t x = ok r) : r = uidhOf (t.nodes.val[x.val]'hl) := by
  unfold term.uidh_ty at h
  simp only [lift, bind_ok, (cast_lt_len _ _).mpr hl, ↓reduceIte,
    index_cast_ok t.nodes _ hl] at h
  generalize t.nodes.val[x.val]'hl = nd at h
  rcases nd with c | n | ⟨n, ty⟩ | ⟨n, fs⟩ | fs | ts | ⟨o, ts⟩ |
    ⟨o, ts, er⟩ | ⟨a, b, c⟩ | a | ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp only [ok.injEq] at h <;> try (subst h; rfl)
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  rw [clone_u8_ok hv] at h
  simp only [ok.injEq] at h; subst h; rfl

theorem uidh_ty_spec {M : CedarxProofs.Mem} {t : term.Terms I} {x : Std.U32} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r} (h : term.uidh_ty t x = ok r) :
    match (generalizing := false) r with
    | some ty => ∃ n T, u = .uidh n T ∧ BytesR ty (encName T)
    | none => ∀ n T, u ≠ .uidh n T := by
  have e := uidh_ty_ok hx.lt h
  subst e
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn
  cases hn
  case uidh n ty T hb => exact ⟨n.val, T, rfl, hb⟩
  all_goals (intro n T e; cases e)

/-! ### The schema reads of a `uidh` -/

section Uidh
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem uidh_has_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {t : Std.U32} {u : Term} (ht : MTR m x t.val u) {a : alloc.vec.Vec Std.U8} {an : String}
    (ha : BytesR a an) {o : Option Std.U32} {x' : vm.Mach I}
    (h : vm.uidh_has inst c x t a = ok (o, x')) :
    match o with
    | none => x' = x ∧ Cedarz.uidhHas? C.store u an = none
    | some r => ∃ H, Cedarz.uidhHas? C.store u an = some H ∧ MBuilt inst view m x x' r H := by
  have hc := hctx.mem
  unfold vm.uidh_has at h
  obtain ⟨oty, hoty, h⟩ := bind_eq_ok.mp h
  have hu := uidh_ty_spec ht hoty
  cases oty with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    unfold Cedarz.uidhHas?
    cases u <;> first | rfl | exact absurd rfl (hu _ _)
  | some ty =>
    simp only at hu h
    obtain ⟨n, T, rfl, hb⟩ := hu
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
    have e := ty_by_attrs hplat hctx.store.schema hb ha ho2
    simp only [Cedarz.uidhHas?]
    rw [← e]
    cases o2 with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, by simp⟩
    | some b =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, MBuilt.refl hA hA.false'⟩
      · simp only [↓reduceIte] at h
        obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
        obtain ⟨⟨i, x1⟩, hi, h⟩ := bind_eq_ok.mp h
        simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, rfl, app_spec hplat hS hc hA .exists_
          (by rw [one_ok hv]; exact .cons ht .nil) hi⟩

omit hS in
theorem uidh_tag_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val)
    {t : Std.U32} {u : Term} (ht : MTR m x t.val u) {o : Option Std.U32}
    (h : vm.uidh_tag inst c x t = ok o) :
    match o with
    | none => Cedarz.uidhTag? C.store u = none
    | some r => r = term.FALSE ∧ Cedarz.uidhTag? C.store u = some (Term.bool false) := by
  unfold vm.uidh_tag at h
  obtain ⟨oty, hoty, h⟩ := bind_eq_ok.mp h
  have hu := uidh_ty_spec ht hoty
  cases oty with
  | none =>
    simp only [ok.injEq] at h; subst h
    unfold Cedarz.uidhTag?
    cases u <;> first | rfl | exact absurd rfl (hu _ _)
  | some ty =>
    simp only at hu h
    obtain ⟨n, T, rfl, hb⟩ := hu
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
    have e := ty_by_tags hplat hctx.store.schema hb ho2
    simp only [Cedarz.uidhTag?]
    rw [← e]
    cases o2 with
    | none => simp only [ok.injEq] at h; subst h; simp
    | some b =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq] at h; subst h; simp
      · simp only [↓reduceIte, ok.injEq] at h; subst h; simp

theorem uidh_get_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {t : Std.U32} {u : Term} (ht : MTR m x t.val u) {a : alloc.vec.Vec Std.U8} {an : String}
    (ha : BytesR a an) {o : Option vm.OpRes} {x' : vm.Mach I}
    (h : vm.uidh_get inst c x t a = ok (o, x')) :
    match o with
    | none => x' = x ∧ Cedarz.uidhGet? C.store u an = none
    | some r => ∃ v errs, Cedarz.uidhGet? C.store u an = some (v, errs) ∧
        OBuilt inst view m x x' r (.split v errs) := by
  have hc := hctx.mem
  unfold vm.uidh_get at h
  obtain ⟨oty, hoty, h⟩ := bind_eq_ok.mp h
  have hu := uidh_ty_spec ht hoty
  cases oty with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    unfold Cedarz.uidhGet?
    cases u <;> first | rfl | exact absurd rfl (hu _ _)
  | some ty =>
    simp only at hu h
    obtain ⟨n, T, rfl, hb⟩ := hu
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
    have e := ty_by_attrs hplat hctx.store.schema hb ha ho2
    simp only [Cedarz.uidhGet?]
    rw [← e]
    cases o2 with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, by simp⟩
    | some b =>
      simp only at h
      obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨ex, x1⟩, hex, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨nex, t1⟩, hnex, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
      rw [clone_u8_ok hv1] at h
      obtain ⟨⟨v2, x2⟩, hv2, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨conds, hconds, h⟩ := bind_eq_ok.mp h
      have hargs : IdsR (MTR m x) v.val [Term.uidh n T] := by
        rw [one_ok hv]; exact .cons ht .nil
      have B1 := app_spec hplat hS hc hA .exists_ hargs hex
      obtain ⟨w1, hw1, ew1⟩ := B1.dec
      rw [hc] at hnex
      have B2 := MBuilt.of_built (x := x1) (mk_not_spec hplat hS B1.grows.ok hw1 hnex)
      have B3 := app_spec hplat hS hc B2.grows.ok (.getAttr a an ha)
        (hargs.monoT (fun _ _ h => B2.grows.tr (B1.grows.tr h))) hv2
      obtain ⟨w2, hw2, ew2⟩ := B2.dec
      obtain ⟨w3, hw3, ew3⟩ := B3.dec
      have G := (B1.grows.trans B2.grows).trans B3.grows
      have hT2 : MTR m x2 term.FALSE.val (Term.bool false) := B3.grows.ok.false'
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨conds1, hconds1, h⟩ := bind_eq_ok.mp h
        simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, _, rfl, G, .split w3 [(w2, .entityDoesNotExist), (Term.bool true, .attrDoesNotExist)],
          ⟨hw3, ?_⟩, fun hok => ?_⟩
        · rw [push_ok hconds1, push_ok hconds]
          exact .cons ⟨B3.grows.tr hw2, rfl⟩ (.cons ⟨B3.grows.ok.true', rfl⟩ .nil)
        · have ok2 := B3.grows.ok_back hok
          have ok1 := B2.grows.ok_back ok2
          simp only [Bool.false_eq_true, ↓reduceIte]
          rw [ew3 hok, ew2 ok2, ew1 ok1]
      · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        refine ⟨_, _, rfl, G, .split w3 [(w2, .entityDoesNotExist)], ⟨hw3, ?_⟩, fun hok => ?_⟩
        · rw [push_ok hconds]
          exact .cons ⟨B3.grows.tr hw2, rfl⟩ .nil
        · have ok2 := B3.grows.ok_back hok
          have ok1 := B2.grows.ok_back ok2
          simp only [↓reduceIte]
          rw [ew3 hok, ew2 ok2, ew1 ok1]

end Uidh

section Attrs
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem has_t_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {t : Std.U32} {u : Term} (ht : MTR m x t.val u) {a : alloc.vec.Vec Std.U8} {an : String}
    (ha : BytesR a an) {r : Std.U32} {x' : vm.Mach I} (h : vm.has_t inst c x t a = ok (r, x')) :
    MBuilt inst view m x x' r (Cedarz.hasT C.store u an) := by
  have hc := hctx.mem
  unfold vm.has_t at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rw [hc] at ho
  have he := entity_of_spec hplat ht ho
  rw [hasT_eq]
  cases o with
  | some k =>
    simp only at he h
    obtain ⟨uid, rfl, hk⟩ := he
    obtain ⟨⟨i, t1⟩, hi, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hc] at hi
    simp only [Cedarz.entityOf?]
    exact MBuilt.of_built (has_attr_t_spec hplat hS hA hctx.store hk ht ha hi)
  | none =>
    simp only at he h
    rw [he]; simp only
    obtain ⟨⟨o1, x1⟩, ho1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨G1, hw1, F', hF', eF'⟩ := fields_of_spec hplat hS hc hA ht ho1
    have ht1 := G1.tr ht
    suffices MBuilt inst view m x1 x' r (hasTF C.store u an F') by
      refine ⟨G1.trans this.grows, ?_⟩
      obtain ⟨v, hv, ev⟩ := this.dec
      exact ⟨v, hv, fun hok => by rw [ev hok, eF' (this.grows.ok_back hok)]⟩
    have happ : ∀ {r x'} (h : (do
        let v ← alloc.vec.CloneVec.clone core.clone.CloneU8 a
        let v1 ← term.one t
        vm.app inst c x1 (term.SOp.HasAttr v) v1) = ok (r, x')),
        MBuilt inst view m x1 x' r (.app (.hasatr an) [u]) := by
      intro r x' h
      obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
      rw [clone_u8_ok hv] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
      exact app_spec hplat hS hc G1.ok (.hasAttr a an ha)
        (by rw [one_ok hv1]; exact .cons ht1 .nil) h
    cases o1 with
    | none =>
      cases F' with
      | some _ => exact hF'.elim
      | none =>
        simp only at h
        obtain ⟨⟨o2, x2⟩, ho2, h2⟩ := bind_eq_ok.mp h
        simp only [uncurry_apply_pair] at h2
        have hu := uidh_has_spec hplat hS (hctx.mono G1.tr_fun) G1.ok ht1 ha ho2
        simp only [hasTF]
        cases o2 with
        | none =>
          simp only at hu h2
          obtain ⟨e2, hn⟩ := hu
          subst e2
          rw [hn]; exact happ h2
        | some hh =>
          simp only at hu h2
          obtain ⟨H, hH, B⟩ := hu
          simp only [ok.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl⟩ := h2
          rw [hH]; exact B
    | some p =>
      obtain ⟨fs, op⟩ := p
      cases F' with
      | none => exact hF'.elim
      | some q =>
        obtain ⟨lfs, op'⟩ := q
        obtain ⟨hfs, rfl⟩ := hF'
        simp only at h
        obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
        have hb' := has_field_ok ha hfs hb
        subst hb'
        simp only [hasTF]
        split at h
        · rename_i hany
          simp only [hany, ↓reduceIte]
          simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          exact MBuilt.refl G1.ok G1.ok.true'
        · rename_i hany
          simp only [hany, Bool.false_eq_true, ↓reduceIte]
          split at h
          · rename_i hop; simp only [hop, ↓reduceIte]; exact happ h
          · rename_i hop; simp only [hop, Bool.false_eq_true, ↓reduceIte]
            simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            exact MBuilt.refl G1.ok G1.ok.false'

theorem attr_tt_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {t : Std.U32} {u : Term} (ht : MTR m x t.val u) {a : alloc.vec.Vec Std.U8} {an : String}
    (ha : BytesR a an) {r : Std.U32} {x' : vm.Mach I} (h : vm.attr_tt inst c x t a = ok (r, x')) :
    MBuilt inst view m x x' r (Cedarz.attrT C.store u an) := by
  have hc := hctx.mem
  unfold vm.attr_tt at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  rw [hc] at ho
  have he := entity_of_spec hplat ht ho
  rw [attrT_eq]
  cases o with
  | some k =>
    simp only at he h
    obtain ⟨uid, rfl, hk⟩ := he
    obtain ⟨⟨i, t1⟩, hi, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hc] at hi
    simp only [Cedarz.entityOf?]
    exact MBuilt.of_built (attr_t_spec hplat hS hA hctx.store hk ht ha hi)
  | none =>
    simp only at he h
    rw [he]; simp only
    obtain ⟨⟨o1, x1⟩, ho1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨G1, hw1, F', hF', eF'⟩ := fields_of_spec hplat hS hc hA ht ho1
    have ht1 := G1.tr ht
    suffices MBuilt inst view m x1 x' r (attrTF u an F') by
      refine ⟨G1.trans this.grows, ?_⟩
      obtain ⟨v, hv, ev⟩ := this.dec
      exact ⟨v, hv, fun hok => by rw [ev hok, eF' (this.grows.ok_back hok)]⟩
    obtain ⟨found, hfound, h⟩ := bind_eq_ok.mp h
    -- what was found, against the Lean fields
    have hF : match (generalizing := false) found with
        | some v => ∃ tm, (F' >>= fun (fs, _) => (fs.find? (·.1 == an)).map (·.2)) = some tm ∧
            MTR m x1 v.val tm
        | none => (F' >>= fun (fs, _) => (fs.find? (·.1 == an)).map (·.2)) = none := by
      cases o1 with
      | none =>
        cases F' with
        | some _ => exact hF'.elim
        | none => simp only [ok.injEq] at hfound; subst hfound; rfl
      | some p =>
        obtain ⟨fs, op⟩ := p
        cases F' with
        | none => exact hF'.elim
        | some q =>
          obtain ⟨lfs, op'⟩ := q
          obtain ⟨hfs, -⟩ := hF'
          simp only at hfound
          have := find_field_ok ha hfs hfound
          cases found <;> simpa [FieldFound] using this
    unfold attrTF
    cases found with
    | some v =>
      simp only at hF h
      obtain ⟨tm, htm, hv⟩ := hF
      rw [htm]
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
      exact MBuilt.refl G1.ok hv
    | none =>
      simp only at hF h
      rw [hF]
      obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
      rw [clone_u8_ok hv] at h
      obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
      exact app_spec hplat hS hc G1.ok (.getAttr a an ha)
        (by rw [one_ok hv1]; exact .cons ht1 .nil) h

omit hplat hS in
theorem iteDepth_eq : vm.ITE_DEPTH.val = Cedarz.iteDepth := by unfold vm.ITE_DEPTH; rfl

theorem rec_tree_spec {c : vm.Ctx I} (hc : c.m = m) :
    ∀ (k : Nat) (n : Std.Usize) (x : vm.Mach I) (t : Std.U32) (u : Term) {b : Bool}
      {x' : vm.Mach I}, n.val = k → ArenaOK inst view m x.wk x.t → MTR m x t.val u →
      vm.rec_tree inst c x n t = ok (b, x') →
      MGrows inst view m x x' ∧ (MOk x' → b = Cedarz.recTree k u) := by
  have leaf : ∀ {x : vm.Mach I} {t : Std.U32} {u : Term} {o x1} {b : Bool} {x' : vm.Mach I},
      ArenaOK inst view m x.wk x.t → MTR m x t.val u →
      vm.fields_of inst c x t = ok (o, x1) →
      (match o with
        | none => ok (false, x1)
        | some _ => ok (true, x1) : Std.Result (Bool × vm.Mach I)) = ok (b, x') →
      MGrows inst view m x x' ∧ (MOk x' → b = (Cedarz.fieldsOf? u).isSome) := by
    intro x t u o x1 b x' hA ht ho h
    obtain ⟨G, -, F', hF', eF'⟩ := fields_of_spec hplat hS hc hA ht ho
    have hb : b = o.isSome := by cases o <;> simp_all
    have hx : x' = x1 := by cases o <;> simp_all
    subst hx
    refine ⟨G, fun hok => ?_⟩
    rw [hb, ← eF' hok]
    cases o <;> cases F' <;> simp [FOptR] at hF' ⊢
  intro k
  induction k with
  | zero =>
    intro n x t u b x' hn hA ht h
    unfold vm.rec_tree at h
    have hz : ¬ n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hz, ↓reduceIte] at h
    obtain ⟨⟨o, x1⟩, ho, h⟩ := bind_eq_ok.mp h
    obtain ⟨G, e⟩ := leaf hA ht ho h
    exact ⟨G, fun hok => by rw [e hok]; cases u <;> rfl⟩
  | succ k ih =>
    intro n x t u b x' hn hA ht h
    unfold vm.rec_tree at h
    have hpos : n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hi := ite_args_spec ht ho
    cases o with
    | none =>
      simp only at h hi
      obtain ⟨⟨o1, x1⟩, ho1, h⟩ := bind_eq_ok.mp h
      obtain ⟨G, e⟩ := leaf hA ht ho1 h
      refine ⟨G, fun hok => ?_⟩
      rw [e hok]
      cases u with
      | ite tc ty tz => exact (hi tc ty tz rfl).elim
      | _ => rfl
    | some p =>
      obtain ⟨kc, pp, qq⟩ := p
      simp only at h hi
      obtain ⟨tc, ty, tz, rfl, -, hy, hz⟩ := hi
      obtain ⟨i, hi1, hiv⟩ := usize_pred n (by omega)
      simp only [hi1, bind_ok] at h
      obtain ⟨⟨b1, x1⟩, hb1, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨G1, e1⟩ := ih i x pp ty (by omega) hA hy hb1
      cases b1
      · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨G1, fun hok => by simp [Cedarz.recTree, ← e1 hok]⟩
      · simp only [↓reduceIte] at h
        obtain ⟨G2, e2⟩ := ih i x1 qq tz (by omega) G1.ok (G1.tr hz) h
        refine ⟨G1.trans G2, fun hok => ?_⟩
        simp [Cedarz.recTree, ← e1 (G2.ok_back hok), ← e2 hok]

theorem has_tree_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {a : alloc.vec.Vec Std.U8} {an : String}
    (ha : BytesR a an) :
    ∀ (k : Nat) (n : Std.Usize) (x : vm.Mach I) (t : Std.U32) (u : Term) {r : Std.U32}
      {x' : vm.Mach I}, n.val = k →
      CtxR view m c C (memOf m x.wk) x.t.nodes.val → ArenaOK inst view m x.wk x.t →
      MTR m x t.val u → vm.has_tree inst c x a n t = ok (r, x') →
      MBuilt inst view m x x' r (Cedarz.hasTree C.store an k u) := by
  intro k
  induction k with
  | zero =>
    intro n x t u r x' hn hctx hA ht h
    unfold vm.has_tree at h
    have hz : ¬ n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hz, ↓reduceIte] at h
    have e : Cedarz.hasTree C.store an 0 u = Cedarz.hasT C.store u an := by cases u <;> rfl
    rw [e]; exact has_t_spec hplat hS hctx hA ht ha h
  | succ k ih =>
    intro n x t u r x' hn hctx hA ht h
    unfold vm.has_tree at h
    have hpos : n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hi := ite_args_spec ht ho
    cases o with
    | none =>
      simp only at h hi
      have e : Cedarz.hasTree C.store an (k + 1) u = Cedarz.hasT C.store u an := by
        cases u with
        | ite tc ty tz => exact (hi tc ty tz rfl).elim
        | _ => rfl
      rw [e]; exact has_t_spec hplat hS hctx hA ht ha h
    | some p =>
      obtain ⟨kc, pp, qq⟩ := p
      simp only at h hi
      obtain ⟨tc, ty, tz, rfl, hc, hy, hz⟩ := hi
      obtain ⟨i, hi1, hiv⟩ := usize_pred n (by omega)
      simp only [hi1, bind_ok] at h
      obtain ⟨⟨w1, x1⟩, hw1, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨w2, x2⟩, hw2, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨i3, t3⟩, hi3, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have B1 := ih i x pp ty (by omega) hctx hA hy hw1
      have B2 := ih i x1 qq tz (by omega) (hctx.mono B1.grows.tr_fun) B1.grows.ok
        (B1.grows.tr hz) hw2
      obtain ⟨v1, hv1, ev1⟩ := B1.dec
      obtain ⟨v2, hv2, ev2⟩ := B2.dec
      rw [hctx.mem] at hi3
      have B3 := mk_ite_spec hplat hS B2.grows.ok (B2.grows.tr (B1.grows.tr hc)) (B2.grows.tr hv1)
        hv2 hi3
      have B := MBuilt.of_built (x := x2) B3
      refine ⟨(B1.grows.trans B2.grows).trans B.grows, ?_⟩
      obtain ⟨v, hv, ev⟩ := B.dec
      refine ⟨v, hv, fun hok => ?_⟩
      have ok2 := B.grows.ok_back hok
      have ok1 := B2.grows.ok_back ok2
      rw [ev hok, ev1 ok1, ev2 ok2]; rfl

theorem attr_tree_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {a : alloc.vec.Vec Std.U8} {an : String}
    (ha : BytesR a an) :
    ∀ (k : Nat) (n : Std.Usize) (x : vm.Mach I) (t : Std.U32) (u : Term) {r : Std.U32}
      {x' : vm.Mach I}, n.val = k →
      CtxR view m c C (memOf m x.wk) x.t.nodes.val → ArenaOK inst view m x.wk x.t →
      MTR m x t.val u → vm.attr_tree inst c x a n t = ok (r, x') →
      MBuilt inst view m x x' r (Cedarz.attrTree C.store an k u) := by
  intro k
  induction k with
  | zero =>
    intro n x t u r x' hn hctx hA ht h
    unfold vm.attr_tree at h
    have hz : ¬ n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hz, ↓reduceIte] at h
    have e : Cedarz.attrTree C.store an 0 u = Cedarz.attrT C.store u an := by cases u <;> rfl
    rw [e]; exact attr_tt_spec hplat hS hctx hA ht ha h
  | succ k ih =>
    intro n x t u r x' hn hctx hA ht h
    unfold vm.attr_tree at h
    have hpos : n > 0#usize := by rw [gt_iff_lt, UScalar.lt_equiv]; simp; omega
    simp only [hpos, ↓reduceIte] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hi := ite_args_spec ht ho
    cases o with
    | none =>
      simp only at h hi
      have e : Cedarz.attrTree C.store an (k + 1) u = Cedarz.attrT C.store u an := by
        cases u with
        | ite tc ty tz => exact (hi tc ty tz rfl).elim
        | _ => rfl
      rw [e]; exact attr_tt_spec hplat hS hctx hA ht ha h
    | some p =>
      obtain ⟨kc, pp, qq⟩ := p
      simp only at h hi
      obtain ⟨tc, ty, tz, rfl, hc, hy, hz⟩ := hi
      obtain ⟨i, hi1, hiv⟩ := usize_pred n (by omega)
      simp only [hi1, bind_ok] at h
      obtain ⟨⟨w1, x1⟩, hw1, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨w2, x2⟩, hw2, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨i3, t3⟩, hi3, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have B1 := ih i x pp ty (by omega) hctx hA hy hw1
      have B2 := ih i x1 qq tz (by omega) (hctx.mono B1.grows.tr_fun) B1.grows.ok
        (B1.grows.tr hz) hw2
      obtain ⟨v1, hv1, ev1⟩ := B1.dec
      obtain ⟨v2, hv2, ev2⟩ := B2.dec
      rw [hctx.mem] at hi3
      have B3 := mk_ite_spec hplat hS B2.grows.ok (B2.grows.tr (B1.grows.tr hc)) (B2.grows.tr hv1)
        hv2 hi3
      have B := MBuilt.of_built (x := x2) B3
      refine ⟨(B1.grows.trans B2.grows).trans B.grows, ?_⟩
      obtain ⟨v, hv, ev⟩ := B.dec
      refine ⟨v, hv, fun hok => ?_⟩
      have ok2 := B.grows.ok_back hok
      have ok1 := B2.grows.ok_back ok2
      rw [ev hok, ev1 ok1, ev2 ok2]; rfl

theorem has_chain_t_spec {c : vm.Ctx I} {C : Cedarz.Ctx}
    {chain : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {names : List String}
    (hch : List.Forall₂ BytesR chain.val names) :
    ∀ (k : Nat) (i : Std.Usize) (x : vm.Mach I) (t : Std.U32) (u : Term) {r x'},
      chain.val.length - i.val = k → i.val ≤ chain.val.length →
      CtxR view m c C (memOf m x.wk) x.t.nodes.val → ArenaOK inst view m x.wk x.t →
      MTR m x t.val u →
      vm.has_chain_t inst c x t chain i = ok (r, x') →
      MBuilt inst view m x x' r (Cedarz.hasChainT C.store u (names.drop i.val)) := by
  have hlen := hch.length_eq
  have hcl : chain.val.length ≤ Usize.max := chain.property
  intro k
  induction k with
  | zero =>
    intro i x t u r x' hk hi hctx hA ht h
    rw [vm.has_chain_t] at h
    have : i ≥ alloc.vec.Vec.len chain := by
      rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
    simp only [this, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [List.drop_eq_nil_of_le (by omega)]
    exact MBuilt.refl hA hA.true'
  | succ k ih =>
    intro i x t u r x' hk hi hctx hA ht h
    rw [vm.has_chain_t] at h
    have hlt : ¬ i ≥ alloc.vec.Vec.len chain := by
      rw [ge_iff_le, UScalar.le_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
    have hil : i.val < chain.val.length := by omega
    simp only [hlt, ↓reduceIte, index_ok chain i hil, bind_ok] at h
    have hx := hch.get hil (by omega)
    simp only [List.get_eq_getElem] at hx
    rw [List.drop_eq_getElem_cons (by omega : i.val < names.length)]
    simp only [Cedarz.hasChainT]
    obtain ⟨⟨hh, x1⟩, hhh, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨v1, x2⟩, hv1, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨i2, hi2, hiv⟩ := usize_succ i (by omega)
    rw [hi2, bind_ok] at h
    obtain ⟨⟨rr, x3⟩, hrr, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨i3, t1⟩, hi3, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    have B1 := has_tree_spec hplat hS hx _ _ x t u iteDepth_eq hctx hA ht hhh
    have B2 := attr_tree_spec hplat hS hx _ _ x1 t u iteDepth_eq (hctx.mono B1.grows.tr_fun)
      B1.grows.ok (B1.grows.tr ht) hv1
    obtain ⟨w, hw, ew⟩ := B2.dec
    have B3 := ih i2 x2 v1 w (by omega) (by omega)
      (hctx.mono (fun _ _ h => B2.grows.tr (B1.grows.tr h))) B2.grows.ok hw hrr
    rw [hiv] at B3
    obtain ⟨w1, hw1, ew1⟩ := B1.dec
    obtain ⟨w3, hw3, ew3⟩ := B3.dec
    rw [hctx.mem] at hi3
    have B4 := mk_and_spec hplat hS B3.grows.ok (B3.grows.tr (B2.grows.tr hw1)) hw3 hi3
    have B := MBuilt.of_built (x := x3) B4
    refine ⟨((B1.grows.trans B2.grows).trans B3.grows).trans B.grows, ?_⟩
    obtain ⟨v, hv, ev⟩ := B.dec
    refine ⟨v, hv, fun hok => ?_⟩
    have ok3 := B.grows.ok_back hok
    have ok2 := B3.grows.ok_back ok3
    have ok1 := B2.grows.ok_back ok2
    rw [ev hok, ew1 ok1, ew3 ok3, ew ok2]

end Attrs

/-! ### `in` on a set literal

The Lean `inSetK` and the Rust loop both compute what the set of the answers for the elements
gives (`charAns`): `some true` if one is `some true`, else `none` if one is `none`, else
`some false`. The Rust loop walks the elements in memory order, Lean in the order of the set's
list; the two lists of answers have the same members. -/

def inStep : Option Bool → Option Bool → Option Bool
  | some true, _ => some true
  | _, some true => some true
  | some false, k => k
  | none, _ => none

def charAns (l : List (Option Bool)) : Option Bool :=
  if some true ∈ l then some true else if none ∈ l then none else some false

theorem inStep_char (r k : Option Bool) : inStep r k = charAns [r, k] := by
  rcases r with _ | _ | _ <;> rcases k with _ | _ | _ <;> simp [inStep, charAns]

theorem charAns_cons (r : Option Bool) (l : List (Option Bool)) :
    charAns (r :: l) = inStep r (charAns l) := by
  rw [inStep_char]
  unfold charAns
  by_cases h1 : some true ∈ l <;> by_cases h2 : none ∈ l <;>
    rcases r with _ | _ | _ <;> simp_all

theorem charAns_cons_false (l : List (Option Bool)) : charAns (some false :: l) = charAns l := by
  unfold charAns; simp

/-- What the store says of `u in v`, for an element of a set. -/
def ansOf (st : Cedarz.PStore) (u : EntityUID) : Value → Option Bool
  | .prim (.entityUID w) => (st.inT u w).asBool?
  | _ => none

def isUid : Value → Prop
  | .prim (.entityUID _) => True
  | _ => False

instance : DecidablePred isUid := fun v => by
  unfold isUid; split <;> infer_instance

theorem inSetK_char (st : Cedarz.PStore) (u : EntityUID) :
    ∀ vs : List Value, Cedarz.inSetK st u vs =
      if ∀ v ∈ vs, isUid v then some (charAns (vs.map (ansOf st u))) else none
  | [] => by simp [Cedarz.inSetK, charAns]
  | v :: vs => by
    have ih := inSetK_char st u vs
    rcases v with ⟨_ | _ | _ | w⟩ | _ | _ | _
    all_goals try (simp [Cedarz.inSetK, isUid]; done)
    have hw : isUid (.prim (.entityUID w)) := trivial
    simp only [Cedarz.inSetK, ih, List.mem_cons, forall_eq_or_imp, List.map_cons, charAns_cons]
    by_cases hall : ∀ v ∈ vs, isUid v
    · rw [ite_eq_left hall, ite_eq_left ⟨hw, hall⟩]
      simp only [Option.map_some, Option.some.injEq, ansOf]
      rcases ((st.inT u w).asBool?) with _ | _ | _ <;>
        rcases charAns (List.map (ansOf st u) vs) with _ | _ | _ <;> rfl
    · rw [ite_eq_right hall, ite_eq_right (fun h => hall h.2)]; rfl

/-- `charAns` depends only on the members. -/
theorem charAns_congr {l1 l2 : List (Option Bool)} (h : ∀ r, r ∈ l1 ↔ r ∈ l2) :
    charAns l1 = charAns l2 := by
  unfold charAns; simp only [h]

theorem isUid_tag {v : Value} (h : isUid v) : valTag v = TAG_UID := by
  rcases v with ⟨_ | _ | _ | w⟩ | _ | _ | _ <;> simp [isUid] at h; rfl

theorem in_set_step_eq (r k : Option Bool) : vm.in_set_step r k = ok (inStep r k) := by
  rcases r with _ | _ | _ <;> rcases k with _ | _ | _ <;> simp [vm.in_set_step, inStep, massert]

section InSet
variable (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem in_set_k_loop_ok {m0 : term.Mem} {wk0 : alloc.vec.Vec Std.U8} {t0 : term.Terms I}
    {st : input.PStore I}
    {S : Cedarz.PStore} (hR : PStoreR view (memOf m0 wk0) t0.nodes.val st S) {k : alloc.vec.Vec Std.U8}
    {u : EntityUID} (hk : KeyR k u) (m : term.Mem) (wk : alloc.vec.Vec Std.U8) {a : Std.U32}
    {o : Std.Usize} (ho : o.val = a.val % 2^30) {n : Std.U32} {E : List UInt32}
    (hE : E = (memOf m wk).setElems (toU32 a)) (hn : n.val = E.length)
    (hsz : Mem.off (toU32 a) + 5 + 4 * (memOf m wk).count (toU32 a) ≤
      (memOf m wk).size (toU32 a))
    {ws : List Value} (hws : List.Forall₂ (fun e v => OCorr (memOf m wk) v e) E ws) :
    ∀ (kk : Nat) (i : Std.U32) (acc : Option Bool) {r}, n.val - i.val = kk → i.val ≤ n.val →
      (∀ v ∈ ws.take i.val, isUid v) →
      acc = charAns (some false :: (ws.take i.val).map (ansOf S u)) →
      vm.in_set_k_loop inst m.st m.rq m.li st wk k (segOf m.st m.rq m.li wk a) o n acc i =
        ok r →
      r = if ∀ v ∈ ws, isUid v then some (charAns (ws.map (ansOf S u))) else none := by
  have hlen := hws.length_eq
  intro kk
  induction kk with
  | zero =>
    intro i acc r hk' hi hu hacc h
    rw [vm.in_set_k_loop] at h
    have : ¬ i < n := by rw [UScalar.lt_equiv]; omega
    simp only [this, ↓reduceIte, ok.injEq] at h
    subst h
    rw [List.take_of_length_le (by omega)] at hu hacc
    rw [ite_eq_left hu, hacc, charAns_cons_false]
  | succ kk ih =>
    intro i acc r hk' hi hu hacc h
    rw [vm.in_set_k_loop] at h
    have hlt : i < n := by rw [UScalar.lt_equiv]; omega
    have hiE : i.val < E.length := by omega
    have hiw : i.val < ws.length := by omega
    simp only [hlt, ↓reduceIte] at h
    obtain ⟨e, he, h⟩ := bind_eq_ok.mp h
    obtain ⟨se, hse, h⟩ := bind_eq_ok.mp h
    obtain ⟨oe, hoe, h⟩ := bind_eq_ok.mp h
    obtain ⟨tg, htg, h⟩ := bind_eq_ok.mp h
    -- the element
    have h30 : o.val < 2^30 := by rw [ho]; omega
    have hel := spec_ok_imp (set_elem_spec hplat _ o i h30) he
    simp only [Mem.count, seg_ofVecs, off_toU32, size_ofVecs] at hsz
    have hSl : alloc.vec.Vec.length (segOf m.st m.rq m.li wk a) =
        (segOf m.st m.rq m.li wk a).val.length := rfl
    have hcnt : (readU32 (toBytes (segOf m.st m.rq m.li wk a)) (a.val % 2^30 + 1)).toNat =
        E.length := by
      rw [hE]; simp [Mem.setElems, Mem.count, seg_ofVecs, off_toU32]
    have hel := hel (by rw [ho]; omega)
    have heE : toU32 e = E[i.val] := by
      rw [hel]; subst hE
      simp [Mem.setElems, Mem.setElem, seg_ofVecs, off_toU32, ho]
    have hcv := hws.get hiE hiw
    simp only [List.get_eq_getElem] at hcv
    rw [← heE] at hcv
    have hse' := spec_ok_imp (seg_spec _ _ _ _ e) hse
    have hoe' := spec_ok_imp (off_spec e) hoe
    have htg' := spec_ok_imp (tag_at_spec se oe) htg
    have htag : toU8 tg = valTag ws[i.val] := by
      rw [htg'.1, hse', hoe', ← hcv.tag]
      simp [Mem.tag, seg_ofVecs, off_toU32]
    have hdrop : ws.take (i.val + 1) = ws.take i.val ++ [ws[i.val]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hiw]; simp
    by_cases hu1 : tg = mem.TAG_UID
    · have hne : (tg != mem.TAG_UID) = false := by simp [hu1]
      simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
      have hvt : valTag ws[i.val] = TAG_UID := by rw [← htag, hu1, toU8_TAG_UID]
      obtain ⟨w, hw⟩ := valTag_uid hvt
      obtain ⟨⟨p1, kn⟩, hp1, h⟩ := bind_eq_ok.mp h
      obtain ⟨kv, hkv, h⟩ := bind_eq_ok.mp h
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
      obtain ⟨acc1, hacc1, h⟩ := bind_eq_ok.mp h
      rw [in_set_step_eq] at hacc1; obtain rfl := ok_inj' hacc1
      obtain ⟨i3, hi3, hiv⟩ : ∃ i3 : Std.U32, i + 1#u32 = ok i3 ∧ i3.val = i.val + 1 := by
        obtain ⟨j, hj, hv⟩ := spec_exists (UScalar.add_spec (x := i) (y := 1#u32) (by scalar_tac))
        exact ⟨j, hj, by simpa using hv⟩
      rw [hi3, bind_ok] at h
      -- the key of the element
      rw [hw] at hcv
      have hm := hcv.mcorr
      rw [hse'] at hp1 hkv
      have hK := spec_ok_imp (uid_key_at m.st m.rq m.li wk hplat e oe w hoe' hm) hp1
      simp only [WP.uncurry'] at hK
      obtain ⟨hl, hb⟩ := hK
      have hcvb := copy_bytes_ok hl hkv
      have hkvw : KeyR kv w := ⟨by rw [hcvb]; exact hb, JmpAct.mcorr_uid_tl hm⟩
      have hans := in_k_spec hS hR hk hkvw ho1
      refine ih i3 _ (by omega) (by omega) ?_ ?_ h
      · rw [hiv, hdrop]
        intro v hv; rcases List.mem_append.mp hv with hv | hv
        · exact hu v hv
        · simp at hv; rw [hv, hw]; trivial
      · rw [hiv, hdrop, hacc, hans, ← charAns_cons]
        apply charAns_congr
        intro rr
        simp [hw, ansOf]
        tauto
    · have hne : (tg != mem.TAG_UID) = true := by simp [hu1]
      simp only [hne, ↓reduceIte, ok.injEq] at h
      subst h
      have hnu : ¬ isUid ws[i.val] := by
        intro hu2
        apply hu1; apply toU8_inj; rw [htag, toU8_TAG_UID]
        exact isUid_tag hu2
      rw [ite_eq_right (fun hall => hnu (hall _ (List.getElem_mem _)))]

omit hplat hS in
theorem forall₂_choose {α β : Type} {P : α → β → Prop} :
    ∀ (E : List α), (∀ e ∈ E, ∃ y, P e y) → ∃ ws, List.Forall₂ P E ws
  | [], _ => ⟨[], .nil⟩
  | e :: E, h => by
    obtain ⟨y, hy⟩ := h e (by simp)
    obtain ⟨ws, hws⟩ := forall₂_choose E (fun e' he' => h e' (by simp [he']))
    exact ⟨y :: ws, .cons hy hws⟩

omit hplat hS in
theorem forall₂_mem_left {α β : Type} {P : α → β → Prop} :
    ∀ {E : List α} {ws : List β}, List.Forall₂ P E ws → ∀ e ∈ E, ∃ w ∈ ws, P e w
  | _, _, .nil => by simp
  | _, _, .cons h1 h2 => by
    intro e he
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨_, by simp, h1⟩
    · obtain ⟨w, hw, hp⟩ := forall₂_mem_left h2 e he
      exact ⟨w, by simp [hw], hp⟩

omit hplat hS in
theorem forall₂_mem_right {α β : Type} {P : α → β → Prop} :
    ∀ {E : List α} {ws : List β}, List.Forall₂ P E ws → ∀ w ∈ ws, ∃ e ∈ E, P e w
  | _, _, .nil => by simp
  | _, _, .cons h1 h2 => by
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨_, by simp, h1⟩
    · obtain ⟨e, he, hp⟩ := forall₂_mem_right h2 w hw
      exact ⟨e, by simp [he], hp⟩

/-- `in_set_k` on the set literal `.set vs`: Lean's `inSetK`. The Rust walks the elements in
    memory; `ws` lists their values in that order, with the members of `vs`. -/
theorem in_set_k_spec {c : vm.Ctx I} {x : vm.Mach I} {S : Cedarz.PStore} {m : term.Mem}
    (hc : c.m = m) (hR : PStoreR view (memOf m x.wk) x.t.nodes.val c.store S)
    {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {vs : List Value}
    (hcan : Canonical (.set (.mk vs))) {cw : prog.Cell}
    (hcv : CellO (memOf m x.wk) (.set (.mk vs)) cw) {a : Std.U32}
    (ha : lift (UScalar.cast .U32 cw.pay) = ok a) {r}
    (h : vm.in_set_k inst c x k a = ok r) : r = Cedarz.inSetK S u vs := by
  subst hc
  obtain ⟨hp1, hv1⟩ := hcv.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  have hae : a = UScalar.cast .U32 cw.pay := (ok_inj' ha).symm
  rw [← toU32_addr hp1, ← hae] at hv1
  simp only [OCorr] at hv1
  obtain ⟨-, hb, hcnt, -, hall, hin⟩ := hv1
  simp only [Canonical] at hcan
  have hcvs := CanonicalList_iff.mp hcan.2
  unfold vm.in_set_k at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  obtain ⟨n, hn, h⟩ := bind_eq_ok.mp h
  have hs' := spec_ok_imp (seg_spec _ _ _ _ a) hs
  have ho' := spec_ok_imp (off_spec a) ho
  subst hs'
  have h30 : o.val < 2^30 := by rw [ho']; omega
  have hn' := spec_ok_imp (count_spec _ o h30) hn
  have hb' := hb
  rw [size_ofVecs, off_toU32] at hb'
  have hnE : n.val = ((memOf c.m x.wk).setElems (toU32 a)).length := by
    simp only [Mem.setElems, List.length_map, List.length_range]
    rw [← toU32_toNat, hn' (by rw [ho']; simp only [alloc.vec.Vec.length] at hb' ⊢; omega), ho']
    simp only [Mem.count, seg_ofVecs, off_toU32]
  obtain ⟨ws, hws⟩ := forall₂_choose (P := fun e v => v ∈ vs ∧ OCorr (memOf c.m x.wk) v e)
    _ (fun e he => by
      obtain ⟨y, hy, hyv⟩ := OInVals_iff.mp (hin e he); exact ⟨y, hy, hyv⟩)
  have hmem : ∀ v, v ∈ ws ↔ v ∈ vs := by
    intro v; constructor
    · intro hv; obtain ⟨_, _, hp, _⟩ := forall₂_mem_right hws v hv; exact hp
    · intro hv
      obtain ⟨e, he, hve⟩ := OAllIn_iff.mp hall v hv
      obtain ⟨w, hw, hwvs, hwe⟩ := forall₂_mem_left hws e he
      rw [OCorr.unique (hcvs v hv) (hcvs w hwvs) hve hwe]; exact hw
  have hr := in_set_k_loop_ok hplat hS hR hk c.m x.wk ho' rfl hnE hb
    (hws.imp fun _ _ h => h.2) _ 0#u32 (some false) rfl (by simp) (by simp)
    (by simp [charAns]) h
  rw [hr, inSetK_char]
  have hu : (∀ v ∈ ws, isUid v) ↔ (∀ v ∈ vs, isUid v) := by simp only [hmem]
  have hm : ∀ q, q ∈ ws.map (ansOf S u) ↔ q ∈ vs.map (ansOf S u) := by
    intro q; simp only [List.mem_map, hmem]
  by_cases hU : ∀ v ∈ vs, isUid v
  · rw [ite_eq_left (hu.mpr hU), ite_eq_left hU, charAns_congr hm]
  · rw [ite_eq_right (fun h => hU (hu.mp h)), ite_eq_right hU]

end InSet

/-! ### The operators that read the store -/

theorem len_ne_one_lts {α : Type} {ts : alloc.vec.Vec Std.U32} {lts : List α}
    (hl : ts.val.length = lts.length) (h : ¬ alloc.vec.Vec.len ts = 1#usize) :
    ∀ t, lts ≠ [t] := by
  intro t e; subst e; apply h; rw [len_eq_one]; simpa using hl

theorem lts_one {α : Type} {ts : alloc.vec.Vec Std.U32} {lts : List α}
    (hl : ts.val.length = lts.length) (h : alloc.vec.Vec.len ts = 1#usize) :
    ∃ t u, ts.val = [t] ∧ lts = [u] := by
  rw [len_eq_one] at h
  obtain ⟨t, ht⟩ := List.length_eq_one_iff.mp h
  obtain ⟨u, hu⟩ := List.length_eq_one_iff.mp (show lts.length = 1 by rw [← hl, h])
  exact ⟨t, u, ht, hu⟩

section Syms
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem sym_exists_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_exists inst c x ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symExists C.store lts) := by
  have hc := hctx.mem
  have hl := hts.length_eq
  unfold vm.sym_exists at h
  by_cases h1 : alloc.vec.Vec.len ts = 1#usize
  · obtain ⟨t, u, ht, rfl⟩ := lts_one hl h1
    rw [ht] at hts
    have htu : MTR m x t.val u := by rcases hts with _ | ⟨h, -⟩; exact h
    simp only [h1, ↓reduceIte, index0 ht, bind_ok] at h
    obtain ⟨⟨x1, k⟩, hk, h⟩ := bind_eq_ok.mp h
    obtain ⟨k1, hk1, hk⟩ := bind_eq_ok.mp hk
    simp only [ok.injEq, Prod.mk.injEq] at hk
    obtain ⟨rfl, rfl⟩ := hk
    rw [hc] at hk1
    have he := entity_of_spec hplat htu hk1
    simp only [uncurry_apply_pair] at h
    simp only [Cedarz.symExists]
    cases k1 with
    | none =>
      simp only at he h; rw [he]
      exact generic_spec hplat hS hc hA .exists_ (by rw [ht]; exact .cons htu .nil) h
    | some k =>
      simp only at he h
      obtain ⟨uid, rfl, hku⟩ := he
      obtain ⟨⟨i2, t2⟩, hi2, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hc] at hi2
      simp only [Cedarz.entityOf?]
      exact OBuilt.val (MBuilt.of_built (exists_t_spec hplat hS hA hctx.store hku htu hi2))
  · simp only [h1, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    have hne := len_ne_one_lts hl h1
    have : Cedarz.symExists C.store lts = Cedarz.generic .exists_ lts := by
      unfold Cedarz.symExists; split
      · rename_i t; exact absurd rfl (hne t)
      · rfl
    rw [this]
    exact generic_spec hplat hS hc hA .exists_ hts h

end Syms

/-! ### Reading literals and records -/

theorem as_lit_spec {M : CedarxProofs.Mem} {t : term.Terms I} {x : Std.U32} {u : Term}
    (hx : TR M t.nodes.val x.val u) {r : Option prog.Cell} (h : term.as_lit t x = ok r) :
    match (generalizing := false) r with
    | some c => ∃ v, u = .lit v ∧ CellO M v c ∧ Canonical v
    | none => ∀ v, u ≠ .lit v := by
  rw [as_lit_some hx, ok.injEq] at h
  subst h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn
  cases hn
  case lit c v h1 h2 => exact ⟨v, rfl, h1, h2⟩
  all_goals (intro v e; cases e)

theorem rec_node_spec {M : CedarxProofs.Mem} {t : term.Terms I} {x : Std.U32} {u : Term}
    (hx : TR M t.nodes.val x.val u) (hnl : ∀ v, u ≠ .lit v) {r}
    (h : term.rec_node t x = ok r) : FOptR M t.nodes.val r (Cedarz.fieldsOf? u) := by
  rw [rec_node_eq hx.lt, ok.injEq] at h
  subst h
  have hn := hx.node
  generalize t.nodes.val[x.val]'hx.lt = nd at hn
  cases hn
  case lit c v _ _ => exact absurd rfl (hnl v)
  case record fs lfs hf => exact ⟨hf, rfl⟩
  case orec n fs lfs hf => exact ⟨hf, rfl⟩
  all_goals trivial

theorem symHasAttr_nonlit (st : Cedarz.PStore) (a : String) {u : Term} (hnl : ∀ v, u ≠ .lit v)
    (he : Cedarz.entityOf? u = none) :
    Cedarz.symHasAttr st a [u] = match Cedarz.fieldsOf? u with
      | some _ => .val (Cedarz.hasT st u a)
      | none =>
        if Cedarz.recTree Cedarz.iteDepth u then .val (Cedarz.hasTree st a Cedarz.iteDepth u)
        else match Cedarz.uidhHas? st u a with
          | some h => .val h
          | none => Cedarz.generic (.hasatr a) [u] := by
  cases u <;> simp_all [Cedarz.symHasAttr, Cedarz.entityOf?] <;> rfl

/-- `symGetAttr` on a tree of records. -/
def getTreeR (st : Cedarz.PStore) (a : String) (u : Term) : Cedarz.OpRes :=
  match (Cedarz.hasTree st a Cedarz.iteDepth u).asBool? with
  | some true => .val (Cedarz.attrTree st a Cedarz.iteDepth u)
  | some false => .err .attrDoesNotExist
  | none => .split (Cedarz.attrTree st a Cedarz.iteDepth u)
      [(Cedarz.mkNot (Cedarz.hasTree st a Cedarz.iteDepth u), .attrDoesNotExist)]

theorem symGetAttr_nonlit (st : Cedarz.PStore) (a : String) {u : Term} (hnl : ∀ v, u ≠ .lit v)
    (he : Cedarz.entityOf? u = none) :
    Cedarz.symGetAttr st a [u] = match Cedarz.fieldsOf? u with
      | some (fs, isOpen) =>
        match fs.find? (·.1 == a) with
        | some (_, v) => .val v
        | none =>
          if isOpen then
            .split (.app (.getatr a) [u]) [(.fails (.getatr a) [u] .attrDoesNotExist, .attrDoesNotExist)]
          else .err .attrDoesNotExist
      | none =>
        if Cedarz.recTree Cedarz.iteDepth u then getTreeR st a u
        else match Cedarz.uidhGet? st u a with
          | some (v, errs) => .split v errs
          | none => Cedarz.generic (.getatr a) [u] := by
  cases u <;> simp_all [Cedarz.symGetAttr, Cedarz.entityOf?, getTreeR] <;> rfl

theorem symHasAttr_lit (st : Cedarz.PStore) (a : String) {v : Value}
    (he : Cedarz.entityOf? (.lit v) = none) :
    Cedarz.symHasAttr st a [.lit v] = Cedarz.fold (.hasatr a) [v] := by
  simp only [Cedarz.symHasAttr, he]

theorem symGetAttr_lit (st : Cedarz.PStore) (a : String) {v : Value}
    (he : Cedarz.entityOf? (.lit v) = none) :
    Cedarz.symGetAttr st a [.lit v] = Cedarz.fold (.getatr a) [v] := by
  simp only [Cedarz.symGetAttr, he]

theorem symHasAttr_many (st : Cedarz.PStore) (a : String) {lts : List Term}
    (hne : ∀ t, lts ≠ [t]) : Cedarz.symHasAttr st a lts = Cedarz.generic (.hasatr a) lts := by
  unfold Cedarz.symHasAttr; split
  · rename_i t; exact absurd rfl (hne t)
  · rfl

theorem symGetAttr_many (st : Cedarz.PStore) (a : String) {lts : List Term}
    (hne : ∀ t, lts ≠ [t]) : Cedarz.symGetAttr st a lts = Cedarz.generic (.getatr a) lts := by
  unfold Cedarz.symGetAttr; split
  · rename_i t; exact absurd rfl (hne t)
  · rfl

section Syms2
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)
include hplat hS

theorem sym_has_attr_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {a : alloc.vec.Vec Std.U8} {an : String} (ha : BytesR a an)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_has_attr inst c x a ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symHasAttr C.store an lts) := by
  have hc := hctx.mem
  have hl := hts.length_eq
  unfold vm.sym_has_attr at h
  by_cases h1 : alloc.vec.Vec.len ts = 1#usize
  · obtain ⟨t, u, ht, rfl⟩ := lts_one hl h1
    rw [ht] at hts
    have htu : MTR m x t.val u := by rcases hts with _ | ⟨h, -⟩; exact h
    simp only [h1, ↓reduceIte, index0 ht, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rw [hc] at ho
    have he := entity_of_spec hplat htu ho
    cases o with
    | some k =>
      simp only at he h
      obtain ⟨uid, rfl, hku⟩ := he
      obtain ⟨⟨i1, t1⟩, hi1, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hc] at hi1
      simp only [Cedarz.symHasAttr, Cedarz.entityOf?]
      exact OBuilt.val (MBuilt.of_built (has_attr_t_spec hplat hS hA hctx.store hku htu ha hi1))
    | none =>
      simp only at he h
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
      have hal := as_lit_spec htu ho1
      cases o1 with
      | some cell =>
        simp only at hal h
        obtain ⟨v, rfl, hcv, hcan⟩ := hal
        rw [symHasAttr_lit _ _ he]
        obtain ⟨cs, hcs, h⟩ := bind_eq_ok.mp h
        obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
        rw [clone_u8_ok hv1] at h
        exact fold_op_spec hplat hS hc hA (.hasAttr a an ha) trivial
          (by rw [vec1_ok hcs]; exact .cons hcv .nil) (by simpa using hcan) (by simp) h
      | none =>
        simp only at hal h
        rw [symHasAttr_nonlit _ _ hal he]
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
        have hrn := rec_node_spec htu hal ho2
        cases o2 with
        | none =>
          cases hF : Cedarz.fieldsOf? u with
          | some _ => rw [hF] at hrn; exact hrn.elim
          | none =>
            simp only at h ⊢
            obtain ⟨⟨b, x1⟩, hb, h⟩ := bind_eq_ok.mp h
            simp only [uncurry_apply_pair] at h
            obtain ⟨G1, eb⟩ := rec_tree_spec hplat hS hc _ _ x t u iteDepth_eq hA htu hb
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨⟨o3, x3⟩, ho3, h3⟩ := bind_eq_ok.mp h
              simp only [uncurry_apply_pair] at h3
              have hu := uidh_has_spec hplat hS (hctx.mono G1.tr_fun) G1.ok (G1.tr htu) ha ho3
              cases o3 with
              | none =>
                simp only at hu h3
                obtain ⟨e3, hn⟩ := hu
                subst e3
                obtain ⟨v1, hv1, h3⟩ := bind_eq_ok.mp h3
                rw [clone_u8_ok hv1] at h3
                have B := generic_spec hplat hS hc G1.ok (.hasAttr a an ha)
                  (by rw [ht]; exact .cons (G1.tr htu) .nil) h3
                refine (OBuilt.of_grows G1 B).congr (fun hok => ?_)
                rw [← eb (B.grows.ok_back hok)]; simp [hn]
              | some hh =>
                simp only at hu h3
                obtain ⟨H, hH, B⟩ := hu
                simp only [ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
                refine (OBuilt.of_grows G1 (OBuilt.val B)).congr (fun hok => ?_)
                rw [← eb (B.grows.ok_back hok)]; simp [hH]
            · simp only [↓reduceIte] at h
              obtain ⟨⟨i1, x2⟩, hi1, h⟩ := bind_eq_ok.mp h
              simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              have B := has_tree_spec hplat hS ha _ _ x1 t u iteDepth_eq (hctx.mono G1.tr_fun) G1.ok
                (G1.tr htu) hi1
              refine (OBuilt.of_grows G1 (OBuilt.val B)).congr (fun hok => ?_)
              rw [← eb (B.grows.ok_back hok)]; simp
        | some p =>
          cases hF : Cedarz.fieldsOf? u with
          | none => rw [hF] at hrn; exact hrn.elim
          | some _ =>
            simp only at h
            obtain ⟨⟨i1, x1⟩, hi1, h⟩ := bind_eq_ok.mp h
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            exact OBuilt.val (has_t_spec hplat hS hctx hA htu ha hi1)
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
    rw [clone_u8_ok hv1] at h
    rw [symHasAttr_many _ _ (len_ne_one_lts hl h1)]
    exact generic_spec hplat hS hc hA (.hasAttr a an ha) hts h

omit hplat hS in
theorem MGrows.of_grows {x : vm.Mach I} {t' : term.Terms I} (h : Grows inst view m x.wk x.t t') :
    MGrows inst view m x { x with t := t' } :=
  ⟨⟨[], by simp⟩, h.ok, h.ext, h.full, id⟩

/-- The two error conditions of a read on an entity: `entity_of` the entity, then the read,
    then its `has` test. -/
theorem split_read_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {k : alloc.vec.Vec Std.U8} {u : EntityUID} (hk : KeyR k u) {t : Std.U32}
    (ht : MTR m x t.val (Cedarz.PStore.uidT u)) {e2 : prog.CedarError}
    {t1 t2 t3 t4 t5 : term.Terms I} {v ex nex has nhas : Std.U32} {uv uh : Term}
    (B1 : Built inst view m x.wk x.t t1 v uv)
    (hex : input.exists_t inst m x.wk t1 c.store k t = ok (ex, t2))
    (hnex : reduce.mk_not inst m x.wk t2 ex = ok (nex, t3))
    (hB4 : ArenaOK inst view m x.wk t3 →
      (∀ i u, MTR m x i u → TR (memOf m x.wk) t3.nodes.val i u) → Built inst view m x.wk t3 t4 has uh)
    (hnhas : reduce.mk_not inst m x.wk t4 has = ok (nhas, t5))
    {conds conds1 : alloc.vec.Vec (Std.U32 × prog.CedarError)}
    (hc1 : alloc.vec.Vec.push (alloc.vec.Vec.new _) (nex, prog.CedarError.EntityDoesNotExist) = ok conds)
    (hc2 : alloc.vec.Vec.push conds (nhas, e2) = ok conds1) :
    OBuilt inst view m x { x with t := t5 } (.Split v conds1)
      (.split uv [(Cedarz.mkNot (C.store.existsT u), .entityDoesNotExist),
        (Cedarz.mkNot uh, toCedarError e2)]) := by
  have hc := hctx.mem
  have hR1 := hctx.store.mono (fun _ _ h => B1.grows.tr h)
  have B2 := exists_t_spec hplat hS B1.grows.ok hR1 hk (B1.grows.tr ht) hex
  obtain ⟨w2, hw2, ew2⟩ := B2.dec
  have B3 := mk_not_spec hplat hS B2.grows.ok hw2 hnex
  have hT3 : ∀ i u, MTR m x i u → TR (memOf m x.wk) t3.nodes.val i u :=
    fun _ _ h => B3.grows.tr (B2.grows.tr (B1.grows.tr h))
  have B4 := hB4 B3.grows.ok hT3
  obtain ⟨w4, hw4, ew4⟩ := B4.dec
  have B5 := mk_not_spec hplat hS B4.grows.ok hw4 hnhas
  obtain ⟨w1, hw1, ew1⟩ := B1.dec
  obtain ⟨w3, hw3, ew3⟩ := B3.dec
  obtain ⟨w5, hw5, ew5⟩ := B5.dec
  have G := (((B1.grows.trans B2.grows).trans B3.grows).trans B4.grows).trans B5.grows
  refine ⟨MGrows.of_grows G, .split w1 [(w3, .entityDoesNotExist), (w5, toCedarError e2)],
    ⟨B5.grows.tr (B4.grows.tr (B3.grows.tr (B2.grows.tr hw1))), ?_⟩, fun hok => ?_⟩
  · rw [push_ok hc2, push_ok hc1]
    exact .cons ⟨B5.grows.tr (B4.grows.tr hw3), rfl⟩ (.cons ⟨hw5, rfl⟩ .nil)
  · have f5 : t5.full = false := hok.1
    have f4 := B5.grows.not_full f5
    have f3 := B4.grows.not_full f4
    have f2 := B3.grows.not_full f3
    have f1 := B2.grows.not_full f2
    rw [ew1 f1, ew3 f3, ew2 f2, ew5 f5, ew4 f4]

theorem sym_get_attr_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {a : alloc.vec.Vec Std.U8} {an : String} (ha : BytesR a an)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_get_attr inst c x a ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symGetAttr C.store an lts) := by
  have hc := hctx.mem
  have hl := hts.length_eq
  unfold vm.sym_get_attr at h
  by_cases h1 : alloc.vec.Vec.len ts = 1#usize
  · obtain ⟨t, u, ht, rfl⟩ := lts_one hl h1
    rw [ht] at hts
    have htu : MTR m x t.val u := by rcases hts with _ | ⟨h, -⟩; exact h
    simp only [h1, ↓reduceIte, index0 ht, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    rw [hc] at ho
    have he := entity_of_spec hplat htu ho
    cases o with
    | some k =>
      simp only at he h
      obtain ⟨uid, rfl, hku⟩ := he
      obtain ⟨⟨v, t1⟩, hv, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨ex, t2⟩, hex, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨nex, t3⟩, hnex, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨has, t4⟩, hhas, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨⟨nhas, t5⟩, hnhas, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      obtain ⟨conds, hc1, h⟩ := bind_eq_ok.mp h
      obtain ⟨conds1, hc2, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [hc] at hv hex hnex hhas hnhas
      have B1 := attr_t_spec hplat hS hA hctx.store hku htu ha hv
      simp only [Cedarz.symGetAttr, Cedarz.entityOf?]
      exact split_read_spec hplat hS hctx hA hku htu B1 hex hnex
        (fun hA3 hT => has_attr_t_spec hplat hS hA3 (hctx.store.mono hT) hku (hT _ _ htu) ha hhas)
        hnhas hc1 hc2
    | none =>
      simp only at he h
      obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
      have hal := as_lit_spec htu ho1
      cases o1 with
      | some cell =>
        simp only at hal h
        obtain ⟨v, rfl, hcv, hcan⟩ := hal
        rw [symGetAttr_lit _ _ he]
        obtain ⟨cs, hcs, h⟩ := bind_eq_ok.mp h
        obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
        rw [clone_u8_ok hv1] at h
        exact fold_op_spec hplat hS hc hA (.getAttr a an ha) trivial
          (by rw [vec1_ok hcs]; exact .cons hcv .nil) (by simpa using hcan) (by simp) h
      | none =>
        simp only at hal h
        rw [symGetAttr_nonlit _ _ hal he]
        obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
        have hrn := rec_node_spec htu hal ho2
        cases o2 with
        | none =>
          cases hF : Cedarz.fieldsOf? u with
          | some _ => rw [hF] at hrn; exact hrn.elim
          | none =>
            simp only at h ⊢
            obtain ⟨⟨b, x1⟩, hb, h⟩ := bind_eq_ok.mp h
            simp only [uncurry_apply_pair] at h
            obtain ⟨G1, eb⟩ := rec_tree_spec hplat hS hc _ _ x t u iteDepth_eq hA htu hb
            have hctx1 := hctx.mono G1.tr_fun
            cases b
            · simp only [Bool.false_eq_true, ↓reduceIte] at h
              obtain ⟨⟨o3, x3⟩, ho3, h3⟩ := bind_eq_ok.mp h
              simp only [uncurry_apply_pair] at h3
              have hu := uidh_get_spec hplat hS hctx1 G1.ok (G1.tr htu) ha ho3
              cases o3 with
              | none =>
                simp only at hu h3
                obtain ⟨e3, hn⟩ := hu
                subst e3
                obtain ⟨v1, hv1, h3⟩ := bind_eq_ok.mp h3
                rw [clone_u8_ok hv1] at h3
                have B := generic_spec hplat hS hc G1.ok (.getAttr a an ha)
                  (by rw [ht]; exact .cons (G1.tr htu) .nil) h3
                refine (OBuilt.of_grows G1 B).congr (fun hok => ?_)
                rw [← eb (B.grows.ok_back hok)]; simp [hn]
              | some rr =>
                simp only at hu h3
                obtain ⟨v, errs, hG, B⟩ := hu
                simp only [ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
                refine (OBuilt.of_grows G1 B).congr (fun hok => ?_)
                rw [← eb (B.grows.ok_back hok)]; simp [hG]
            · simp only [↓reduceIte] at h
              obtain ⟨⟨hh, x2⟩, hhh, h⟩ := bind_eq_ok.mp h
              simp only [uncurry_apply_pair] at h
              have B := has_tree_spec hplat hS ha _ _ x1 t u iteDepth_eq hctx1 G1.ok (G1.tr htu) hhh
              obtain ⟨w, hw, ew⟩ := B.dec
              rw [as_bool_eq hw, bind_ok] at h
              have hctx2 := hctx1.mono B.grows.tr_fun
              have htu2 := B.grows.tr (G1.tr htu)
              cases hwb : w.asBool? with
              | none =>
                simp only [hwb] at h
                obtain ⟨⟨v, x3⟩, hv, h⟩ := bind_eq_ok.mp h
                simp only [uncurry_apply_pair] at h
                obtain ⟨⟨nh, t1⟩, hnh, h⟩ := bind_eq_ok.mp h
                simp only [uncurry_apply_pair] at h
                obtain ⟨conds, hconds, h⟩ := bind_eq_ok.mp h
                simp only [ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have B2 := attr_tree_spec hplat hS ha _ _ x2 t u iteDepth_eq hctx2 B.grows.ok htu2 hv
                obtain ⟨wv, hwv, ewv⟩ := B2.dec
                rw [hc] at hnh
                have B3 := MBuilt.of_built (x := x3)
                  (mk_not_spec hplat hS B2.grows.ok (B2.grows.tr hw) hnh)
                obtain ⟨wn, hwn, ewn⟩ := B3.dec
                refine ⟨G1.trans (B.grows.trans (B2.grows.trans B3.grows)),
                  .split wv [(wn, .attrDoesNotExist)], ⟨B3.grows.tr hwv, ?_⟩, fun hok => ?_⟩
                · rw [push_ok hconds]
                  exact .cons ⟨hwn, rfl⟩ .nil
                · have ok3 := B3.grows.ok_back hok
                  have ok2 := B2.grows.ok_back ok3
                  have ok1 := B.grows.ok_back ok2
                  rw [← eb ok1]
                  simp only [↓reduceIte, getTreeR, ← ew ok2, hwb, ewn hok, ewv ok3]
              | some bb =>
                cases bb
                · simp only [hwb, Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  refine (OBuilt.of_grows (G1.trans B.grows) (OBuilt.of_res (r := .Err .AttrDoesNotExist) (R := .err .attrDoesNotExist) B.grows.ok rfl)).congr
                    (fun hok => ?_)
                  rw [← eb (B.grows.ok_back hok)]
                  simp only [↓reduceIte, getTreeR, ← ew hok, hwb]
                · simp only [hwb, ↓reduceIte] at h
                  obtain ⟨⟨v, x3⟩, hv, h⟩ := bind_eq_ok.mp h
                  simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
                  obtain ⟨rfl, rfl⟩ := h
                  have B2 := attr_tree_spec hplat hS ha _ _ x2 t u iteDepth_eq hctx2 B.grows.ok htu2 hv
                  refine (OBuilt.of_grows (G1.trans B.grows) (OBuilt.val B2)).congr (fun hok => ?_)
                  have ok2 := B2.grows.ok_back hok
                  rw [← eb (B.grows.ok_back ok2)]
                  simp only [↓reduceIte, getTreeR, ← ew ok2, hwb]
        | some p =>
          obtain ⟨fs, isOpen⟩ := p
          cases hF : Cedarz.fieldsOf? u with
          | none => rw [hF] at hrn; exact hrn.elim
          | some q =>
            obtain ⟨lfs, isOpen'⟩ := q
            rw [hF] at hrn
            obtain ⟨hfs, rfl⟩ := hrn
            simp only at h ⊢
            obtain ⟨o3, ho3, h⟩ := bind_eq_ok.mp h
            have hff := find_field_ok ha hfs ho3
            cases o3 with
            | some w =>
              simp only [FieldFound] at hff
              obtain ⟨tw, htw, hwt⟩ := hff
              simp only [ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              cases hfd : lfs.find? (·.1 == an) with
              | none => rw [hfd] at htw; cases htw
              | some p =>
                rw [hfd] at htw
                simp only [Option.map_some, Option.some.injEq] at htw
                subst htw
                exact OBuilt.of_res hA hwt
            | none =>
              simp only [FieldFound] at hff
              rw [hff]
              cases isOpen
              · simp only [Bool.false_eq_true, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
                obtain ⟨rfl, rfl⟩ := h
                exact OBuilt.of_res hA rfl
              · simp only [↓reduceIte] at h ⊢
                obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
                rw [clone_u8_ok hv1] at h
                obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
                obtain ⟨⟨w2, x1⟩, hw2, h⟩ := bind_eq_ok.mp h
                simp only [uncurry_apply_pair] at h
                obtain ⟨⟨f, x2⟩, hf, h⟩ := bind_eq_ok.mp h
                simp only [uncurry_apply_pair] at h
                obtain ⟨conds, hconds, h⟩ := bind_eq_ok.mp h
                simp only [ok.injEq, Prod.mk.injEq] at h
                obtain ⟨rfl, rfl⟩ := h
                have hv2' : IdsR (MTR m x) v2.val [u] := by
                  rw [one_ok hv2]; exact .cons htu .nil
                have B1 := app_spec hplat hS hc hA (.getAttr a an ha) hv2' hw2
                obtain ⟨w1, hw1, ew1⟩ := B1.dec
                have B2 := mk_spec hplat hS hc B1.grows.ok
                  (.fails _ _ v2 [u] _ (.getAttr a an ha) (hv2'.monoT B1.grows.tr_fun)) hf
                obtain ⟨w3, hw3, ew3⟩ := B2.dec
                refine ⟨B1.grows.trans B2.grows, .split w1 [(w3, .attrDoesNotExist)],
                  ⟨B2.grows.tr hw1, ?_⟩,
                  fun hok => by rw [ew1 (B2.grows.ok_back hok), ew3 hok]; rfl⟩
                rw [push_ok hconds]
                exact .cons ⟨hw3, rfl⟩ .nil
  · simp only [h1, ↓reduceIte] at h
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok.mp h
    rw [clone_u8_ok hv1] at h
    rw [symGetAttr_many _ _ (len_ne_one_lts hl h1)]
    exact generic_spec hplat hS hc hA (.getAttr a an ha) hts h

omit hplat hS in
theorem lts_two {α : Type} {ts : alloc.vec.Vec Std.U32} {lts : List α}
    (hl : ts.val.length = lts.length) (h : alloc.vec.Vec.len ts = 2#usize) :
    ∃ t1 t2 u1 u2, ts.val = [t1, t2] ∧ lts = [u1, u2] := by
  rw [len_eq_two] at h
  obtain ⟨t1, t2, ht⟩ := List.length_eq_two.mp h
  obtain ⟨u1, u2, hu⟩ := List.length_eq_two.mp (show lts.length = 2 by rw [← hl, h])
  exact ⟨t1, t2, u1, u2, ht, hu⟩

omit hplat hS in
theorem len_ne_two_lts {α : Type} {ts : alloc.vec.Vec Std.U32} {lts : List α}
    (hl : ts.val.length = lts.length) (h : ¬ alloc.vec.Vec.len ts = 2#usize) :
    ∀ a b, lts ≠ [a, b] := by
  intro a b e; subst e; apply h; rw [len_eq_two]; simpa using hl

omit hS in
theorem tag_args_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts) {r}
    (h : vm.tag_args c x ts = ok r) :
    match (generalizing := false) r with
    | some (k, s) => ∃ t kt uid sn, ts.val = [t, kt] ∧
        lts = [.lit (.prim (.entityUID uid)), .lit (.prim (.string sn))] ∧ KeyR k uid ∧ BytesR s sn
    | none => ∀ a b, lts = [a, b] → Cedarz.entityOf? a = none ∨ Cedarz.strOf? b = none := by
  have hl := hts.length_eq
  unfold vm.tag_args at h
  by_cases h2 : alloc.vec.Vec.len ts = 2#usize
  · obtain ⟨t1, t2, u1, u2, ht, rfl⟩ := lts_two hl h2
    rw [ht] at hts
    obtain ⟨hu1, hu2⟩ : MTR m x t1.val u1 ∧ MTR m x t2.val u2 := by
      rcases hts with _ | ⟨h1, _ | ⟨h2, -⟩⟩; exact ⟨h1, h2⟩
    simp only [h2, ↓reduceIte, index0 ht, index1 ht, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
    rw [hc] at ho ho1
    have he := entity_of_spec hplat hu1 ho
    have hs := str_of_spec hu2 ho1
    cases o with
    | none =>
      simp only [ok.injEq] at h; subst h
      intro a b e; simp only [List.cons.injEq, and_true] at e
      obtain ⟨rfl, rfl⟩ := e; exact .inl he
    | some k =>
      cases o1 with
      | none =>
        simp only [ok.injEq] at h; subst h
        intro a b e; simp only [List.cons.injEq, and_true] at e
        obtain ⟨rfl, rfl⟩ := e; exact .inr hs
      | some s =>
        simp only [ok.injEq] at h; subst h
        obtain ⟨uid, rfl, hk⟩ := he
        obtain ⟨sn, rfl, hsn⟩ := hs
        exact ⟨t1, t2, uid, sn, ht, rfl, hk, hsn⟩
  · simp only [h2, ↓reduceIte, ok.injEq] at h; subst h
    intro a b e; exact absurd e (len_ne_two_lts hl h2 a b)

omit hplat hS in
theorem symHasTag_none (st : Cedarz.PStore) {lts : List Term}
    (hn : ∀ a b, lts = [a, b] → Cedarz.entityOf? a = none ∨ Cedarz.strOf? b = none) :
    Cedarz.symHasTag st lts = match lts with
      | [a, _] =>
        match Cedarz.uidhTag? st a with
        | some h => .val h
        | none => Cedarz.generic .hastag lts
      | _ => Cedarz.generic .hastag lts := by
  unfold Cedarz.symHasTag; split
  · rename_i a b
    rcases hn a b rfl with e | e <;> split <;> first | rfl | simp_all
  · rename_i h
    revert h
    rcases lts with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    all_goals intro h
    all_goals first | rfl | exact absurd rfl (h a b)

omit hplat hS in
theorem symGetTag_none (st : Cedarz.PStore) {lts : List Term}
    (hn : ∀ a b, lts = [a, b] → Cedarz.entityOf? a = none ∨ Cedarz.strOf? b = none) :
    Cedarz.symGetTag st lts = Cedarz.generic .gettag lts := by
  unfold Cedarz.symGetTag; split
  · rename_i a b
    rcases hn a b rfl with e | e <;> simp [e]
  · rfl

theorem sym_has_tag_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_has_tag inst c x ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symHasTag C.store lts) := by
  have hc := hctx.mem
  unfold vm.sym_has_tag at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hta := tag_args_spec hplat hc hts ho
  cases o with
  | none =>
    simp only at hta h
    rw [symHasTag_none _ hta]
    obtain ⟨o3, ho3, h3⟩ := bind_eq_ok.mp h
    by_cases h2 : alloc.vec.Vec.len ts = 2#usize
    · obtain ⟨t1, t2, u1, u2, ht, rfl⟩ := lts_two hts.length_eq h2
      have hts' := hts
      rw [ht] at hts'
      have hu1 : MTR m x t1.val u1 := by rcases hts' with _ | ⟨h1, -⟩; exact h1
      simp only [h2, ↓reduceIte, index0 ht, bind_ok] at ho3
      have hu := uidh_tag_spec hplat hctx hu1 ho3
      simp only
      cases o3 with
      | none =>
        simp only at hu h3
        rw [hu]; exact generic_spec hplat hS hc hA .hasTag hts h3
      | some rr =>
        simp only at hu h3
        obtain ⟨rfl, hu⟩ := hu
        rw [hu]
        simp only [ok.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl⟩ := h3
        exact OBuilt.val (MBuilt.refl hA hA.false')
    · simp only [h2, ↓reduceIte, ok.injEq] at ho3; subst ho3
      simp only at h3
      have hne := len_ne_two_lts hts.length_eq h2
      revert hne hts
      rcases lts with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
      all_goals intro hts hne
      all_goals first
        | exact absurd rfl (hne a b)
        | exact generic_spec hplat hS hc hA .hasTag hts h3
  | some p =>
    obtain ⟨k, s⟩ := p
    simp only at hta h
    obtain ⟨t, kt, uid, sn, ht, rfl, hk, hs⟩ := hta
    rw [ht] at hts
    obtain ⟨hu1, hu2⟩ : MTR m x t.val _ ∧ MTR m x kt.val _ := by
      rcases hts with _ | ⟨h1, _ | ⟨h2, -⟩⟩; exact ⟨h1, h2⟩
    simp only [index0 ht, index1 ht, bind_ok] at h
    obtain ⟨⟨i2, t2⟩, hi2, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hc] at hi2
    simp only [Cedarz.symHasTag, Cedarz.entityOf?, Cedarz.strOf?]
    exact OBuilt.val (MBuilt.of_built (has_tag_t_spec hplat hS hA hctx.store hk hu1 hs hu2 hi2))

theorem sym_get_tag_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_get_tag inst c x ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symGetTag C.store lts) := by
  have hc := hctx.mem
  unfold vm.sym_get_tag at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hta := tag_args_spec hplat hc hts ho
  cases o with
  | none =>
    simp only at hta h
    rw [symGetTag_none _ hta]
    exact generic_spec hplat hS hc hA .getTag hts h
  | some p =>
    obtain ⟨k, s⟩ := p
    simp only at hta h
    obtain ⟨t, kt, uid, sn, ht, rfl, hk, hs⟩ := hta
    rw [ht] at hts
    obtain ⟨hu1, hu2⟩ : MTR m x t.val _ ∧ MTR m x kt.val _ := by
      rcases hts with _ | ⟨h1, _ | ⟨h2, -⟩⟩; exact ⟨h1, h2⟩
    simp only [index0 ht, index1 ht, bind_ok] at h
    obtain ⟨⟨v, t1⟩, hv, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨ex, t2⟩, hex, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨nex, t3⟩, hnex, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨has, t4⟩, hhas, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨⟨nhas, t5⟩, hnhas, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨conds, hc1, h⟩ := bind_eq_ok.mp h
    obtain ⟨conds1, hc2, h⟩ := bind_eq_ok.mp h
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    rw [hc] at hv hex hnex hhas hnhas
    have B1 := tag_t_spec hplat hS hA hctx.store hk hu1 hs hu2 hv
    simp only [Cedarz.symGetTag, Cedarz.entityOf?, Cedarz.strOf?]
    exact split_read_spec hplat hS hctx hA hk hu1 B1 hex hnex
      (fun hA3 hT => has_tag_t_spec hplat hS hA3 (hctx.store.mono hT) hk (hT _ _ hu1) hs
        (hT _ _ hu2) hhas)
      hnhas hc1 hc2

end Syms2

/-! ### `in`, `istype`, `==` and the dispatch -/

def tyDiff : Term → Term → Option Bool
  | .uidh _ ty, .lit (.prim (.entityUID u)) => some (ty != u.ty)
  | .lit (.prim (.entityUID u)), .uidh _ ty => some (ty != u.ty)
  | .uidh _ t1, .uidh _ t2 => some (t1 != t2)
  | _, _ => none

theorem symEq_ne {a b : Term} (h : a ≠ b) :
    Cedarz.symEq [a, b] = match Cedarz.eqBoolLit? a b with
      | some u => .val u
      | none =>
        match tyDiff a b with
        | none => Cedarz.pureOp .eqcell [a, b]
        | some d => if d then .val (Term.bool false) else Cedarz.generic .eqcell [a, b] := by
  have hb : (a == b) = false := term_beq_false.mpr h
  simp only [Cedarz.symEq, hb, Bool.false_eq_true, ↓reduceIte]
  cases Cedarz.eqBoolLit? a b
  · simp only
    unfold tyDiff
    split <;> simp_all
  · rfl

theorem symIn_uid (st : Cedarz.PStore) (u w : EntityUID) :
    Cedarz.symIn st [.lit (.prim (.entityUID u)), .lit (.prim (.entityUID w))] =
      .val (st.inT u w) := by
  simp [Cedarz.symIn, Cedarz.entityOf?]

theorem symIn_set (st : Cedarz.PStore) (u : EntityUID) (vs : List Value) :
    Cedarz.symIn st [.lit (.prim (.entityUID u)), .lit (.set (.mk vs))] =
      match Cedarz.inSetK st u vs with
      | some (some b) => .val (Term.bool b)
      | some none => Cedarz.generic .inuids [.lit (.prim (.entityUID u)), .lit (.set (.mk vs))]
      | none => .fault := by
  simp [Cedarz.symIn, Cedarz.entityOf?, Set.toList]; rfl

theorem symIn_other (st : Cedarz.PStore) (u : EntityUID) {v : Value}
    (h1 : valTag v ≠ TAG_UID) (h2 : valTag v ≠ TAG_SET) :
    Cedarz.symIn st [.lit (.prim (.entityUID u)), .lit v] =
      Cedarz.generic .inuids [.lit (.prim (.entityUID u)), .lit v] := by
  rcases v with ⟨_ | _ | _ | _⟩ | _ | _ | _ <;> simp_all [Cedarz.symIn, Cedarz.entityOf?, valTag]

theorem symIsType_one (s : String) (u : Term) (hu : ∀ n T, u ≠ .uidh n T) :
    Cedarz.symIsType s [u] = Cedarz.pureOp (.istype s) [u] := by
  cases u <;> simp_all [Cedarz.symIsType]

theorem symIsType_many (s : String) {lts : List Term} (hne : ∀ t, lts ≠ [t]) :
    Cedarz.symIsType s lts = Cedarz.pureOp (.istype s) lts := by
  unfold Cedarz.symIsType; split
  · rename_i n ty; exact absurd rfl (hne _)
  · rfl

theorem symEq_many {lts : List Term} (hne : ∀ a b, lts ≠ [a, b]) :
    Cedarz.symEq lts = Cedarz.pureOp .eqcell lts := by
  unfold Cedarz.symEq; split
  · rename_i a b; exact absurd rfl (hne a b)
  · rfl

theorem tag_uid_iff {M : CedarxProofs.Mem} {v : Value} {c : prog.Cell} (h : CellO M v c) :
    c.tag = mem.TAG_UID ↔ valTag v = TAG_UID :=
  CedarxProofs.tag_uid_iff h.tag

/-- The memory form of a UID held in a cell. -/
theorem uid_cell_mcorr {M : CedarxProofs.Mem} {w : EntityUID} {c : prog.Cell}
    (h : CellO M (.prim (.entityUID w)) c) {a : Std.U32}
    (ha : lift (UScalar.cast .U32 c.pay) = ok a) : MCorr M (.prim (.entityUID w)) (toU32 a) := by
  obtain ⟨hp1, hv1⟩ := h.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
  have hae : a = UScalar.cast .U32 c.pay := (ok_inj' ha).symm
  rw [hae, toU32_addr hp1]
  exact hv1

section Syms3
variable {m : term.Mem} (hplat : System.Platform.numBits = 64) (hS : IndexSpec inst view)

theorem uid_lit_ty_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I} {t : Std.U32} {u : Term}
    (hx : MTR m x t.val u) {r} (h : vm.uid_lit_ty c x t = ok r) :
    match (generalizing := false) r with
    | some ty => ∃ w, u = .lit (.prim (.entityUID w)) ∧ BytesR ty (encName w.ty)
    | none => ∀ w, u ≠ .lit (.prim (.entityUID w)) := by
  subst hc
  unfold vm.uid_lit_ty at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  have hal := as_lit_spec hx ho
  cases o with
  | none =>
    simp only [ok.injEq] at h hal; subst h
    intro w e; exact hal _ e
  | some cell =>
    simp only at hal h
    obtain ⟨v, rfl, hcv, -⟩ := hal
    by_cases ht : cell.tag = mem.TAG_UID
    · simp only [ht, ↓reduceIte] at h
      obtain ⟨w, rfl⟩ := valTag_uid ((tag_uid_iff hcv).mp ht)
      obtain ⟨hp1, -⟩ := hcv.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
      obtain ⟨a, ha, -⟩ := lift_cast_u32 hp1
      rw [ha, bind_ok] at h
      have hm := uid_cell_mcorr hcv ha
      obtain ⟨s, hs, h⟩ := bind_eq_ok.mp h
      obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨q, n⟩, hq, h⟩ := bind_eq_ok.mp h
      obtain ⟨vb, hvb, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq] at h; subst h
      have hs' := spec_ok_imp (seg_spec _ _ _ _ a) hs
      have ho' := spec_ok_imp (off_spec a) ho
      subst hs'
      simp only [MCorr, MUidAt, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32,
        size_ofVecs, bytesAt_toBytes, ← ho'] at hm
      obtain ⟨_, hsz, htl, hel, hbytes⟩ := hm
      have hob : o.val < 2^30 := by rw [ho']; exact Nat.mod_lt _ (by decide)
      have hQ := spec_ok_imp (uid_ty_spec _ o hob) hq
      simp only at hQ
      obtain ⟨hq', hn⟩ := hQ
      have hn' : n.val = (utf8 (encName w.ty)).length := by
        rw [hn (by simp only [alloc.vec.Vec.length] at hsz ⊢; omega), htl]
      have hty := uid_ty_bytes _ o.val _ _ _ (by omega) hbytes
      have hcb := copy_bytes_ok (by
        rw [hq', hn']; simp only [alloc.vec.Vec.length] at hsz; omega) hvb
      refine ⟨w, rfl, ?_⟩
      simp only [BytesR]; rw [hcb, hq', hn']; exact hty
    · simp only [ht, ↓reduceIte, ok.injEq] at h; subst h
      intro w e
      simp only [Term.lit.injEq] at e; subst e
      exact ht ((tag_uid_iff hcv).mpr rfl)

omit hplat in
theorem tyDiff_bytes {ty q : alloc.vec.Vec Std.U8} {T T' : EntityType}
    (h1 : BytesR ty (encName T)) (h2 : BytesR q (encName T')) {b : Bool}
    (hb : term.vbytes_eq ty q = ok b) :
    decide (¬ b = true) = (T != T') ∧ decide (¬ b = true) = (T' != T) := by
  have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb
  have hiff : b = true ↔ T = T' := hbv.trans ((BytesR.eq_iff h1 h2).trans encName_eq_iff)
  by_cases e : T = T'
  · subst e; simp [hiff.mpr rfl]
  · have : b = false := by cases b <;> simp_all
    subst this
    simp [e, Ne.symm e]

omit hplat in
theorem types_differ_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I} {a b : Std.U32}
    {ua ub : Term} (ha : MTR m x a.val ua) (hb : MTR m x b.val ub) {r}
    (h : vm.types_differ c x a b = ok r) : r = tyDiff ua ub := by
  unfold vm.types_differ at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
  obtain ⟨o1, ho1, h⟩ := bind_eq_ok.mp h
  have h1 := uidh_ty_spec ha ho
  have h2 := uidh_ty_spec hb ho1
  cases o with
  | none =>
    cases o1 with
    | none =>
      simp only [ok.injEq] at h h1 h2; subst h
      unfold tyDiff; split <;> simp_all
    | some q =>
      simp only at h h1 h2
      obtain ⟨n, T, rfl, hq⟩ := h2
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
      have h3 := uid_lit_ty_spec hc ha ho2
      cases o2 with
      | none =>
        simp only [ok.injEq] at h h3; subst h
        unfold tyDiff; split <;> simp_all
      | some p =>
        simp only at h h3
        obtain ⟨w, rfl, hp⟩ := h3
        obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
        simp only [ok.injEq] at h; subst h
        simp only [tyDiff, (tyDiff_bytes hp hq hb1).2]
  | some p =>
    simp only at h h1
    obtain ⟨n, T, rfl, hp⟩ := h1
    cases o1 with
    | none =>
      simp only at h h2
      obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
      have h3 := uid_lit_ty_spec hc hb ho2
      cases o2 with
      | none =>
        simp only [ok.injEq] at h h3; subst h
        unfold tyDiff; split <;> simp_all
      | some q =>
        simp only at h h3
        obtain ⟨w, rfl, hq⟩ := h3
        obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
        simp only [ok.injEq] at h; subst h
        simp only [tyDiff, (tyDiff_bytes hp hq hb1).1]
    | some q =>
      simp only at h h2
      obtain ⟨n2, T2, rfl, hq⟩ := h2
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq] at h; subst h
      simp only [tyDiff, (tyDiff_bytes hp hq hb1).1]

include hplat hS

theorem sym_is_type_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {ty : alloc.vec.Vec Std.U8} {s : String} (hty : BytesR ty s)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_is_type inst c x ty ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symIsType s lts) := by
  have hl := hts.length_eq
  have hno : ∀ k, Cedarz.Op.istype s = .ext (.isInRange k) → lts.length = k := by
    intro k e; cases e
  unfold vm.sym_is_type at h
  by_cases h1 : alloc.vec.Vec.len ts = 1#usize
  · obtain ⟨t, u, ht, rfl⟩ := lts_one hl h1
    have hts' := hts
    rw [ht] at hts'
    have htu : MTR m x t.val u := by rcases hts' with _ | ⟨h, -⟩; exact h
    simp only [h1, ↓reduceIte, index0 ht, bind_ok] at h
    obtain ⟨⟨x1, k1⟩, hk1, h⟩ := bind_eq_ok.mp h
    obtain ⟨k2, hk2, hk1⟩ := bind_eq_ok.mp hk1
    simp only [ok.injEq, Prod.mk.injEq] at hk1
    obtain ⟨rfl, rfl⟩ := hk1
    simp only [uncurry_apply_pair] at h
    have hk := uidh_ty_spec htu hk2
    cases k2 with
    | none =>
      simp only at hk h
      obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
      rw [clone_u8_ok hv] at h
      rw [symIsType_one _ _ hk]
      exact pure_op_spec hplat hS hc hA (.isType ty s hty) (by simp [Folds]) hts hno h
    | some q =>
      simp only at hk h
      obtain ⟨n, T, rfl, hq⟩ := hk
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      rw [tbool_ok, bind_ok, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb
      have hiff : b = true ↔ encName T = s := hbv.trans (BytesR.eq_iff hq hty)
      have e : b = (encName T == s) := by
        cases b <;> cases e2 : (encName T == s) <;> simp_all
      simp only [Cedarz.symIsType]
      rw [← e]
      exact OBuilt.of_res hA (hA.bool b)
  · simp only [h1, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
    rw [clone_u8_ok hv] at h
    rw [symIsType_many _ (len_ne_one_lts hl h1)]
    exact pure_op_spec hplat hS hc hA (.isType ty s hty) (by simp [Folds]) hts hno h

omit hplat hS in
theorem symNot_many {lts : List Term} (hne : ∀ t, lts ≠ [t]) :
    Cedarz.symNot lts = Cedarz.pureOp .notbol lts := by
  unfold Cedarz.symNot; split
  · rename_i t; exact absurd rfl (hne t)
  · rfl

theorem sym_not_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_not inst c x ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symNot lts) := by
  have hl := hts.length_eq
  have hno : ∀ k, Cedarz.Op.notbol = .ext (.isInRange k) → lts.length = k := by
    intro k e; cases e
  unfold vm.sym_not at h
  by_cases h1 : alloc.vec.Vec.len ts = 1#usize
  · obtain ⟨t, u, ht, rfl⟩ := lts_one hl h1
    have hts' := hts
    rw [ht] at hts'
    have htu : MTR m x t.val u := by rcases hts' with _ | ⟨h, -⟩; exact h
    simp only [h1, ↓reduceIte, index0 ht, bind_ok] at h
    obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
    have hn := neg_of_spec hA htu ho
    unfold Cedarz.symNot
    cases o <;> cases hv : u.negOf? <;> rw [hv] at hn <;> simp only [OptR] at hn <;>
      simp only [hv]
    · simp only at h ⊢
      exact pure_op_spec hplat hS hc hA .not (by simp [Folds]) hts hno h
    · rename_i y v
      simp only at h ⊢
      rw [is_bool_eq hn, bind_ok] at h
      cases hb : v.isBool <;> simp only [hb, Bool.false_eq_true, ↓reduceIte] at h ⊢
      · exact pure_op_spec hplat hS hc hA .not (by simp [Folds]) hts hno h
      · simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact OBuilt.of_res hA (by simp only [OpResR]; exact hn)
  · simp only [h1, ↓reduceIte] at h
    rw [symNot_many (len_ne_one_lts hl h1)]
    exact pure_op_spec hplat hS hc hA .not (by simp [Folds]) hts hno h

theorem sym_eq_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_eq inst c x ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symEq lts) := by
  have hl := hts.length_eq
  have hno : ∀ k, Cedarz.Op.eqcell = .ext (.isInRange k) → lts.length = k := by
    intro k e; cases e
  unfold vm.sym_eq at h
  by_cases h2 : alloc.vec.Vec.len ts = 2#usize
  · obtain ⟨t1, t2, u1, u2, ht, rfl⟩ := lts_two hl h2
    have hts' := hts
    rw [ht] at hts'
    obtain ⟨hu1, hu2⟩ : MTR m x t1.val u1 ∧ MTR m x t2.val u2 := by
      rcases hts' with _ | ⟨h1, _ | ⟨h2, -⟩⟩; exact ⟨h1, h2⟩
    simp only [h2, ↓reduceIte, index0 ht, index1 ht, bind_ok] at h
    have hid := hA.arena.canon.id_iff hu1 hu2
    by_cases he : t1 = t2
    · simp only [he, ↓reduceIte, ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have e := hid.mp he; subst e
      simp only [Cedarz.symEq, (term_beq_iff).mpr rfl, ↓reduceIte]
      exact OBuilt.of_res hA (by simp only [OpResR]; simpa [term.TRUE] using hA.tt)
    · simp only [he, ↓reduceIte] at h
      have hne : u1 ≠ u2 := fun e => he (hid.mpr e)
      rw [symEq_ne hne]
      obtain ⟨q, hq, h⟩ := bind_eq_ok.mp h
      have hq' := eq_bool_lit_spec hA hu1 hu2 hq
      cases q <;> cases hql : Cedarz.eqBoolLit? u1 u2 <;> rw [hql] at hq' <;> simp only [OptR] at hq'
      swap
      · simp only [ok.injEq, Prod.mk.injEq] at h ⊢
        obtain ⟨rfl, rfl⟩ := h
        exact OBuilt.of_res hA (by simp only [OpResR]; exact hq')
      simp only at h ⊢
      obtain ⟨o, ho, h⟩ := bind_eq_ok.mp h
      rw [types_differ_spec hc hu1 hu2 ho] at h
      cases hT : tyDiff u1 u2 with
      | none =>
        rw [hT] at h
        exact pure_op_spec hplat hS hc hA .eq (by simp [Folds]) hts hno h
      | some d =>
        rw [hT] at h
        cases d
        · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
          exact generic_spec hplat hS hc hA .eq hts h
        · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h ⊢
          obtain ⟨rfl, rfl⟩ := h
          exact OBuilt.of_res hA (by simp only [OpResR]; simpa [term.FALSE] using hA.ff)
  · simp only [h2, ↓reduceIte] at h
    rw [symEq_many (len_ne_two_lts hl h2)]
    exact pure_op_spec hplat hS hc hA .eq (by simp [Folds]) hts hno h

theorem eq_t_spec {c : vm.Ctx I} (hc : c.m = m) {x : vm.Mach I}
    (hA : ArenaOK inst view m x.wk x.t) {a b : Std.U32} {ua ub : Term} (ha : MTR m x a.val ua)
    (hb : MTR m x b.val ub) {r : Std.U32} {x' : vm.Mach I}
    (h : vm.eq_t inst c x a b = ok (r, x')) : MBuilt inst view m x x' r (Cedarz.eqT ua ub) := by
  unfold vm.eq_t at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  have hvv : IdsR (MTR m x) v.val [ua, ub] := by
    rw [two_ok hv]; exact .cons ha (.cons hb .nil)
  obtain ⟨⟨o, x1⟩, ho, h⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at h
  have B := sym_eq_spec hplat hS hc hA hvv ho
  obtain ⟨R', hR', eR⟩ := B.dec
  unfold Cedarz.eqT
  cases o
  case Val t =>
    simp only [ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    cases R' <;> simp only [OpResR] at hR'
    rename_i u'
    refine ⟨B.grows, u', hR', fun hok => ?_⟩
    rw [← eR hok]
  all_goals
    have B2 := app_spec hplat hS hc B.grows.ok .eq (hvv.monoT B.grows.tr_fun) h
    refine ⟨B.grows.trans B2.grows, ?_⟩
    obtain ⟨w, hw, ew⟩ := B2.dec
    refine ⟨w, hw, fun hok => ?_⟩
    have e1 := eR (B2.grows.ok_back hok)
    cases R' <;> simp only [OpResR] at hR'
    (rw [← e1, ew hok])

theorem uidh_in_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {t w : Std.U32} {u : Term} {v : EntityUID} (ht : MTR m x t.val u)
    (hw : MTR m x w.val (.lit (.prim (.entityUID v))))
    {cw : prog.Cell} (hcv : CellO (memOf m x.wk) (.prim (.entityUID v)) cw)
    {o : Option Std.U32} {x' : vm.Mach I} (h : vm.uidh_in inst c x t w cw = ok (o, x')) :
    match o with
    | none => x' = x ∧ Cedarz.uidhIn? C.store u v = none
    | some r => ∃ R, Cedarz.uidhIn? C.store u v = some R ∧ MBuilt inst view m x x' r R := by
  have hc := hctx.mem
  unfold vm.uidh_in at h
  obtain ⟨oty, hoty, h⟩ := bind_eq_ok.mp h
  have hu := uidh_ty_spec ht hoty
  cases oty with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_⟩
    unfold Cedarz.uidhIn?
    cases u <;> first | rfl | exact absurd rfl (hu _ _)
  | some ty =>
    simp only at hu h
    obtain ⟨n, T, rfl, hb⟩ := hu
    obtain ⟨kv, hkv, h⟩ := bind_eq_ok.mp h
    have hkw := uid_cell_key_spec hplat hcv (hc ▸ hkv)
    obtain ⟨o2, ho2, h⟩ := bind_eq_ok.mp h
    have e := ty_by_anc hplat hctx.store.schema hb hkw ho2
    simp only [Cedarz.uidhIn?]
    rw [← e]
    cases o2 with
    | none =>
      simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, by simp⟩
    | some b =>
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨o3, ho3, h⟩ := bind_eq_ok.mp h
        have hlt := uid_lit_ty_spec hc hw ho3
        cases o3 with
        | none => simp only at hlt; exact absurd rfl (hlt v)
        | some vty =>
          simp only at hlt h
          obtain ⟨w', hw', hvb⟩ := hlt
          simp only [Term.lit.injEq, Value.prim.injEq, Prim.entityUID.injEq] at hw'
          subst hw'
          obtain ⟨b1, hb1, h⟩ := bind_eq_ok.mp h
          have hbv := spec_ok_imp (vbytes_eq_spec _ _) hb1
          have hiff : b1 = true ↔ T = v.ty := by
            rw [hbv]; constructor
            · intro e; subst e; exact Cedarx.Packed.encName_inj (BytesR.det hb hvb)
            · intro e; subst e; exact vec_eq_of_val (map_toU8_inj (hb.trans hvb.symm))
          split at h
          · rename_i hbt
            have hT := hiff.mp hbt
            obtain ⟨v2, hv2, h⟩ := bind_eq_ok.mp h
            obtain ⟨⟨i, x1⟩, hi, h⟩ := bind_eq_ok.mp h
            simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
            obtain ⟨rfl, rfl⟩ := h
            have hvv : IdsR (MTR m x) v2.val [Term.uidh n T, .lit (.prim (.entityUID v))] := by
              rw [two_ok hv2]; exact .cons ht (.cons hw .nil)
            refine ⟨_, ?_, app_spec hplat hS hc hA .eq hvv hi⟩
            simp [hT]
          · rename_i hbf
            simp only [ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
            have hT : (T == v.ty) = false := by
              simp only [beq_eq_false_iff_ne, ne_eq]; exact fun e => hbf (hiff.mpr e)
            refine ⟨_, ?_, MBuilt.refl hA hA.false'⟩
            simp [hT]
      · simp only [↓reduceIte, ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨rfl, by simp⟩

omit hplat hS in
theorem symIn_tail (st : Cedarz.PStore) {a b : Term}
    (h : Cedarz.entityOf? a = none ∨ ∀ v, b ≠ .lit v) :
    Cedarz.symIn st [a, b] = match (generalizing := false) b with
      | .lit (.prim (.entityUID v)) =>
        match Cedarz.uidhIn? st a v with
        | some r => .val r
        | none => Cedarz.generic .inuids [a, b]
      | _ => Cedarz.generic .inuids [a, b] := by
  rcases h with h | h
  · unfold Cedarz.symIn
    simp only [h]
    split <;> (split) <;> simp_all
  · cases b <;> simp_all [Cedarz.symIn]

/-- The part of `sym_in` that runs when the first operand is not an entity literal or the
    second is not a literal. -/
theorem sym_in_tail_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {ts : alloc.vec.Vec Std.U32} {t1 t2 : Std.U32} {u1 u2 : Term}
    (hts : IdsR (MTR m x) ts.val [u1, u2]) (hu1 : MTR m x t1.val u1) (hu2 : MTR m x t2.val u2)
    {r : vm.OpRes} {x' : vm.Mach I}
    (h : (do
      let (x2, r) ← (do
          let o ← term.as_lit x.t t2
          match o with
          | none => ok (x, none)
          | some cw =>
            if cw.tag = mem.TAG_UID then do
              let (r1, x3) ← vm.uidh_in inst c x t1 t2 cw
              ok (x3, r1)
            else ok (x, none))
      match r with
      | none => vm.generic inst c x2 term.SOp.In ts
      | some v => ok (vm.OpRes.Val v, x2)) = ok (r, x')) :
    OBuilt inst view m x x' r (match (generalizing := false) u2 with
      | .lit (.prim (.entityUID v)) =>
        match Cedarz.uidhIn? C.store u1 v with
        | some r => .val r
        | none => Cedarz.generic .inuids [u1, u2]
      | _ => Cedarz.generic .inuids [u1, u2]) := by
  have hc := hctx.mem
  obtain ⟨⟨x2, r2⟩, hr2, hk⟩ := bind_eq_ok.mp h
  simp only [uncurry_apply_pair] at hk
  obtain ⟨o, ho, hr2⟩ := bind_eq_ok.mp hr2
  have hal := as_lit_spec hu2 ho
  cases o with
  | none =>
    simp only [ok.injEq, Prod.mk.injEq] at hr2; obtain ⟨rfl, rfl⟩ := hr2
    simp only at hal hk
    have e : (match (generalizing := false) u2 with
        | .lit (.prim (.entityUID v)) =>
          match Cedarz.uidhIn? C.store u1 v with
          | some r => Cedarz.OpRes.val r
          | none => Cedarz.generic .inuids [u1, u2]
        | _ => Cedarz.generic .inuids [u1, u2]) = Cedarz.generic .inuids [u1, u2] := by
      cases u2 <;> simp_all
    rw [e]; exact generic_spec hplat hS hc hA .mem hts hk
  | some cw =>
    simp only at hal hr2
    obtain ⟨v, rfl, hcv, -⟩ := hal
    by_cases hU : cw.tag = mem.TAG_UID
    · simp only [hU, ↓reduceIte] at hr2
      obtain ⟨w, rfl⟩ := valTag_uid ((tag_uid_iff hcv).mp hU)
      obtain ⟨⟨r1, x3⟩, hr1, hr2⟩ := bind_eq_ok.mp hr2
      simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at hr2
      obtain ⟨rfl, rfl⟩ := hr2
      have hu := uidh_in_spec hplat hS hctx hA hu1 hu2 hcv hr1
      simp only
      cases r1 with
      | none =>
        simp only at hu hk
        obtain ⟨e3, hn⟩ := hu
        subst e3
        rw [hn]; exact generic_spec hplat hS hc hA .mem hts hk
      | some vv =>
        simp only at hu hk
        obtain ⟨R, hR, B⟩ := hu
        simp only [ok.injEq, Prod.mk.injEq] at hk; obtain ⟨rfl, rfl⟩ := hk
        rw [hR]; exact OBuilt.val B
    · simp only [hU, ↓reduceIte, ok.injEq, Prod.mk.injEq] at hr2; obtain ⟨rfl, rfl⟩ := hr2
      simp only at hk
      have hvU : ∀ w, v ≠ .prim (.entityUID w) := by
        intro w e; subst e; exact hU ((tag_uid_iff hcv).mpr rfl)
      rcases v with ⟨p⟩ | vs | rv | ev
      · cases p with
        | entityUID w => exact absurd rfl (hvU w)
        | _ => exact generic_spec hplat hS hc hA .mem hts hk
      all_goals exact generic_spec hplat hS hc hA .mem hts hk

theorem sym_in_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_in inst c x ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symIn C.store lts) := by
  have hc := hctx.mem
  have hl := hts.length_eq
  unfold vm.sym_in at h
  by_cases h2 : alloc.vec.Vec.len ts = 2#usize
  · obtain ⟨t1, t2, u1, u2, ht, rfl⟩ := lts_two hl h2
    have hts' := hts
    rw [ht] at hts'
    obtain ⟨hu1, hu2⟩ : MTR m x t1.val u1 ∧ MTR m x t2.val u2 := by
      rcases hts' with _ | ⟨h1, _ | ⟨h2, -⟩⟩; exact ⟨h1, h2⟩
    simp only [h2, ↓reduceIte, index0 ht, index1 ht, bind_ok] at h
    obtain ⟨⟨x1, args⟩, hargs, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    obtain ⟨o, ho, hargs⟩ := bind_eq_ok.mp hargs
    obtain ⟨o1, ho1, hargs⟩ := bind_eq_ok.mp hargs
    obtain ⟨o2, ho2, hargs⟩ := bind_eq_ok.mp hargs
    simp only [ok.injEq, Prod.mk.injEq] at hargs
    obtain ⟨rfl, rfl⟩ := hargs
    rw [hc] at ho
    have he := entity_of_spec hplat hu1 ho
    have hal := as_lit_spec hu2 ho1
    cases o with
    | none =>
      simp only [ok.injEq] at ho2 he; subst ho2
      simp only at h
      rw [symIn_tail _ (.inl he)]
      exact sym_in_tail_spec hplat hS hctx hA hts hu1 hu2 h
    | some k =>
      cases o1 with
      | none =>
        simp only [ok.injEq] at ho2 hal; subst ho2
        simp only at h
        rw [symIn_tail _ (.inr hal)]
        exact sym_in_tail_spec hplat hS hctx hA hts hu1 hu2 h
      | some cw =>
        simp only [ok.injEq] at ho2 hal he; subst ho2
        simp only [uncurry_apply_pair] at h
        obtain ⟨uid, rfl, hk⟩ := he
        obtain ⟨v, rfl, hcv, hcan⟩ := hal
        by_cases hU : cw.tag = mem.TAG_UID
        · simp only [hU, ↓reduceIte] at h
          obtain ⟨w, rfl⟩ := valTag_uid ((tag_uid_iff hcv).mp hU)
          obtain ⟨kv, hkv, h⟩ := bind_eq_ok.mp h
          have hkw := uid_cell_key_spec hplat hcv (hc ▸ hkv)
          obtain ⟨⟨i4, t4⟩, hi4, h⟩ := bind_eq_ok.mp h
          simp only [uncurry_apply_pair, ok.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          rw [hc] at hi4
          rw [symIn_uid]
          exact OBuilt.val (MBuilt.of_built
            (in_t_spec hplat hS hA hctx.store hk hu1 hkw hu2 hi4))
        · simp only [hU, ↓reduceIte] at h
          have hvU : valTag v ≠ TAG_UID := fun e => hU ((tag_uid_iff hcv).mpr e)
          by_cases hSe : cw.tag = mem.TAG_SET
          · simp only [hSe, ↓reduceIte] at h
            obtain ⟨vs, rfl⟩ := valTag_set ((tag_set_iff hcv).mp hSe)
            obtain ⟨hp1, -⟩ := hcv.ref (by simp only [valTag]; decide) (by simp only [valTag]; decide)
            obtain ⟨a, ha, -⟩ := lift_cast_u32 hp1
            rw [ha, bind_ok] at h
            obtain ⟨q, hq, h⟩ := bind_eq_ok.mp h
            have hq' := in_set_k_spec hplat hS hc hctx.store hk hcan hcv ha hq
            subst hq'
            rw [symIn_set]
            rcases hK : Cedarz.inSetK C.store uid vs with _ | _ | b
            · rw [hK] at h
              simp only [ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact OBuilt.of_res hA trivial
            · rw [hK] at h
              exact generic_spec hplat hS hc hA .mem hts h
            · rw [hK] at h
              simp only [tbool_ok, bind_ok, ok.injEq, Prod.mk.injEq] at h
              obtain ⟨rfl, rfl⟩ := h
              exact OBuilt.of_res hA (hA.bool b)
          · simp only [hSe, ↓reduceIte] at h
            have hvS : valTag v ≠ TAG_SET := fun e => hSe ((tag_set_iff hcv).mpr e)
            rw [symIn_other _ _ hvU hvS]
            exact generic_spec hplat hS hc hA .mem hts h
  · simp only [h2, ↓reduceIte, bind_ok, uncurry_apply_pair] at h
    have hne := len_ne_two_lts hl h2
    have : Cedarz.symIn C.store lts = Cedarz.generic .inuids lts := by
      unfold Cedarz.symIn; split
      · rename_i a b; exact absurd rfl (hne a b)
      · rfl
    rw [this]
    exact generic_spec hplat hS hc hA .mem hts h

theorem sym_op_spec {c : vm.Ctx I} {C : Cedarz.Ctx} {x : vm.Mach I}
    (hctx : CtxR view m c C (memOf m x.wk) x.t.nodes.val) (hA : ArenaOK inst view m x.wk x.t)
    {o : term.SOp} {lo : Cedarz.Op} (ho : OpR o lo)
    {ts : alloc.vec.Vec Std.U32} {lts : List Term} (hts : IdsR (MTR m x) ts.val lts)
    (hn : ∀ k, lo = .ext (.isInRange k) → lts.length = k)
    {r : vm.OpRes} {x' : vm.Mach I} (h : vm.sym_op inst c x o ts = ok (r, x')) :
    OBuilt inst view m x x' r (Cedarz.symOp C.store lo lts) := by
  have ho' := ho
  cases ho <;> simp only [vm.sym_op] at h <;> simp only [Cedarz.symOp]
  all_goals first
    | exact sym_exists_spec hplat hS hctx hA hts h
    | exact sym_has_attr_spec hplat hS hctx hA ‹_› hts h
    | exact sym_get_attr_spec hplat hS hctx hA ‹_› hts h
    | exact sym_has_tag_spec hplat hS hctx hA hts h
    | exact sym_get_tag_spec hplat hS hctx hA hts h
    | exact sym_in_spec hplat hS hctx hA hts h
    | exact sym_is_type_spec hplat hS hctx.mem hA ‹_› hts h
    | exact sym_eq_spec hplat hS hctx.mem hA hts h
    | exact sym_not_spec hplat hS hctx.mem hA hts h
    | exact pure_op_spec hplat hS hctx.mem hA ho' (by simp [Folds]) hts hn h

end Syms3

end CedarzProofs
