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

import KernelProofs.Arena
import KernelProofs.Lookup
import CedarxSpec.Exec.Load

/-!
# The loader

Refinement of `kernel/src/load.rs` against `CedarxSpec/Exec/Load.lean`: `seed_lit`,
`seed_lits_list`, `seed_lits` against `seedLitsList` and `seedLits`; `keep_first` against
`keepFirst []`; `lit_ref`, `act_tbl`, `to_p_instr` against `toPInstr`; `to_packed_prog` against
`toPackedProg`. A ref is related by its bits (`RRef`), an arena by its bytes (`RArena`).

The Rust `keep_first` keeps the kept keys in the order they were kept, Lean conses them; the
invariant relates the Rust list to the reverse of Lean's, which has the same members.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data

namespace KernelProofs

open Cedarx Cedarx.Packed

/-! ### Seeding the literals -/

/-- What `seedLitsList` appends for one literal. -/
def seedOne (a : Arena) : Cedarx.Lit → Arena × Ref
  | .str s => a.pushStr s
  | .uid u => a.pushUid (encName u.ty) u.eid
  | .ip n => a.pushIpNet n

theorem seedLitsList_cons (a : Arena) (refs : Array Ref) (l : Cedarx.Lit) (ls : List Cedarx.Lit) :
    seedLitsList a refs (l :: ls) = seedLitsList (seedOne a l).1 (refs.push (seedOne a l).2) ls := by
  cases l <;> simp only [seedLitsList, seedOne]

theorem seed_lit_rel {a : cedarc_kernel.bytecode.Arena} {a' : Arena} (ha : RArena a a')
    {l : cedarc_kernel.bytecode.Lit} {l' : Cedarx.Lit} (hl : RLit l l') {r}
    (h : cedarc_kernel.load.seed_lit a l = ok r) :
    RArena r.1 (seedOne a' l').1 ∧ RRef r.2 (seedOne a' l').2 := by
  unfold cedarc_kernel.load.seed_lit at h
  cases l <;> cases l' <;> simp only [RLit] at hl
  · exact push_str_rel ha hl h
  · simp only [deref_bind] at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    exact push_uid_rel ha (enc_name_rel hl.1 hv) hl.2 h1
  · exact push_ip_net_rel ha hl h

theorem seed_lits_list_loop_rel {ls : alloc.vec.Vec cedarc_kernel.bytecode.Lit}
    {ls' : List Cedarx.Lit} (hl : List.Forall₂ RLit ls.val ls') :
    ∀ n a refs (i : Usize) r (a' : Arena) (refs' : Array Ref), ls.val.length - i.val = n →
      RArena a a' → List.Forall₂ RRef refs.val refs'.toList →
      cedarc_kernel.load.seed_lits_list_loop ls a refs i = ok r →
      RArena r.1 (seedLitsList a' refs' (ls'.drop i.val)).1 ∧
      List.Forall₂ RRef r.2.val (seedLitsList a' refs' (ls'.drop i.val)).2.toList := by
  have hlen := hl.length_eq
  intro n
  induction n with
  | zero =>
    intro a refs i r a' refs' hn ha hr h
    rw [cedarc_kernel.load.seed_lits_list_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨ha, hr⟩
  | succ n ih =>
    intro a refs i r a' refs' hn ha hr h
    rw [cedarc_kernel.load.seed_lits_list_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      obtain ⟨⟨a1, rf⟩, hs, h2⟩ := bind_eq_ok h1
      obtain ⟨refs1, hr1, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      have hil : i.val < ls'.length := by omega
      have ec := hl.get hi hil
      simp only [List.get_eq_getElem] at ec
      obtain ⟨e1, e2⟩ := seed_lit_rel ha ec hs
      rw [List.drop_eq_getElem_cons hil, seedLitsList_cons]
      have := ih a1 refs1 i1 r _ _ (by have := add1_eq_ok hi1; omega) e1 (by
        rw [push_eq_ok hr1, Array.toList_push]
        exact List.rel_append hr (List.Forall₂.cons e2 List.Forall₂.nil)) h4
      rwa [add1_eq_ok hi1] at this
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `seed_lits` is `seedLits`. -/
theorem seed_lits_rel {ls : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {ls' : Array Cedarx.Lit}
    (hl : List.Forall₂ RLit ls.val ls'.toList) {r} (h : cedarc_kernel.load.seed_lits ls = ok r) :
    RArena r.1 (seedLits ls').1 ∧ List.Forall₂ RRef r.2.val (seedLits ls').2.toList := by
  unfold cedarc_kernel.load.seed_lits cedarc_kernel.load.seed_lits_list at h
  have := seed_lits_list_loop_rel hl _ _ _ 0#usize r {} #[] rfl
    (by simp [RArena, RBytes, alloc.vec.Vec.new, ByteArray.emptyWithCapacity]; rfl)
    List.Forall₂.nil h
  unfold seedLits; exact this

/-! ### Records -/

theorem keep_first_loop_rel {ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {ks' : List String}
    (hk : List.Forall₂ RStr ks.val ks') :
    ∀ n seen out (i : Usize) r (S : List String), ks.val.length - i.val = n →
      List.Forall₂ RStr seen.val S.reverse →
      cedarc_kernel.load.keep_first_loop ks seen out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ (ROpt RStr) ys (keepFirst S (ks'.drop i.val)) := by
  have hlen := hk.length_eq
  intro n
  induction n with
  | zero =>
    intro seen out i r S hn hs h
    rw [cedarc_kernel.load.keep_first_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], by simp, by simp [keepFirst]⟩
  | succ n ih =>
    intro seen out i r S hn hs h
    rw [cedarc_kernel.load.keep_first_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨⟨seen1, out1⟩, hso, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      have hil : i.val < ks'.length := by omega
      have ec := hk.get hi hil
      simp only [List.get_eq_getElem] at ec
      have eb := eids_contain_rel hs ec hb
      have ec' : S.reverse.elem ks'[i.val] = S.contains ks'[i.val] := by
        simp
      rw [List.drop_eq_getElem_cons hil]
      split at hso
      · rename_i hbt
        obtain ⟨out2, ho2, h5⟩ := bind_eq_ok hso
        simp only [Result.ok.injEq, Prod.mk.injEq] at h5
        obtain ⟨e1, e2⟩ := h5
        rw [← e1, ← e2] at h4
        obtain ⟨ys, hys, hq⟩ := ih seen out2 i1 r S (by have := add1_eq_ok hi1; omega) hs h4
        have hc : S.contains ks'[i.val] = true := by rw [← ec', ← eb, hbt]
        refine ⟨none :: ys, by rw [hys, push_eq_ok ho2]; simp, ?_⟩
        simp only [keepFirst, hc, ↓reduceIte]
        rw [add1_eq_ok hi1] at hq
        exact List.Forall₂.cons trivial hq
      · rename_i hbt
        obtain ⟨v1, hv1, h5⟩ := bind_eq_ok hso
        obtain ⟨out2, ho2, h6⟩ := bind_eq_ok h5
        obtain ⟨v2, hv2, h7⟩ := bind_eq_ok h6
        obtain ⟨seen2, hs2, h8⟩ := bind_eq_ok h7
        simp only [Result.ok.injEq, Prod.mk.injEq] at h8
        obtain ⟨e1, e2⟩ := h8
        rw [← e1, ← e2] at h4
        rw [clone_bytes_ok _ _ hv1] at ho2
        rw [clone_bytes_ok _ _ hv2] at hs2
        have hs' : List.Forall₂ RStr seen2.val (ks'[i.val] :: S).reverse := by
          rw [push_eq_ok hs2, List.reverse_cons]
          exact List.rel_append hs (List.Forall₂.cons ec List.Forall₂.nil)
        obtain ⟨ys, hys, hq⟩ :=
          ih seen2 out2 i1 r (ks'[i.val] :: S) (by have := add1_eq_ok hi1; omega) hs' h4
        have hc : S.contains ks'[i.val] = false := by
          rw [← ec', ← eb]; simpa using hbt
        refine ⟨some ks.val[i.val] :: ys, by rw [hys, push_eq_ok ho2]; simp, ?_⟩
        simp only [keepFirst, hc, Bool.false_eq_true, ↓reduceIte]
        rw [add1_eq_ok hi1] at hq
        exact List.Forall₂.cons ec hq
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `keep_first` is `keepFirst []`. -/
theorem keep_first_rel {ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {ks' : List String}
    (hk : List.Forall₂ RStr ks.val ks') {r} (h : cedarc_kernel.load.keep_first ks = ok r) :
    List.Forall₂ (ROpt RStr) r.val (keepFirst [] ks') := by
  unfold cedarc_kernel.load.keep_first at h
  obtain ⟨ys, hys, hq⟩ := keep_first_loop_rel hk _ _ _ 0#usize r [] rfl
    (by simp [alloc.vec.Vec.new]) h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]; simpa using hq

/-! ### Instructions -/

theorem lit_ref_rel {refs : alloc.vec.Vec Std.U32} {refs' : Array Ref}
    (hr : List.Forall₂ RRef refs.val refs'.toList) (l : Usize) {r}
    (h : cedarc_kernel.load.lit_ref refs l = ok r) : RRef r refs'[l.val]! := by
  unfold cedarc_kernel.load.lit_ref at h
  dsimp only at h
  have hlen := hr.length_eq
  simp only [Array.length_toList] at hlen
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨_, rfl⟩ := index_eq_ok h
    have hi' : l.val < refs'.size := by omega
    rw [getElem!_pos refs' l.val hi']
    have := hr.get hi (by simpa using hi')
    simpa using this
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h; subst h
    rw [getElem!_neg refs' l.val (by omega)]
    rfl

theorem act_tbl_rel {refs : alloc.vec.Vec Std.U32} {refs' : Array Ref}
    (hr : List.Forall₂ RRef refs.val refs'.toList) {tbl : alloc.vec.Vec (Usize × Usize)}
    {tbl' : List (Nat × Nat)} (ht : List.Forall₂ RNatPair tbl.val tbl') {r}
    (h : cedarc_kernel.load.act_tbl refs tbl = ok r) :
    List.Forall₂ RRefPair r.val (tbl'.map fun (l, t) => (refs'[l]!, t)) := by
  unfold cedarc_kernel.load.act_tbl at h
  have hlen := ht.length_eq
  have hf : (fun (x : Nat × Nat) => match x with | (l, t) => (refs'[l]!, t)) =
      fun p => (refs'[p.1]!, p.2) := by funext ⟨a, b⟩; rfl
  rw [hf]
  generalize hL : tbl'.map (fun p => (refs'[p.1]!, p.2)) = L
  have hLl : L.length = tbl'.length := by rw [← hL, List.length_map]
  obtain ⟨ys, hys, hq⟩ := map_loop tbl.val.length
    (fun j y => ∃ h : j < L.length, RRefPair y L[j])
    (fun o i => cedarc_kernel.load.act_tbl_loop refs tbl o i) (by
      intro out i r h
      rw [cedarc_kernel.load.act_tbl_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨l, t⟩, hp, h1⟩ := bind_eq_ok h
        obtain ⟨_, e⟩ := index_eq_ok hp
        obtain ⟨x, hx, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have he := ht.get hi (by omega)
        simp only [List.get_eq_getElem, ← e, RNatPair] at he
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simp only [List.getElem_map, RRefPair]
        refine ⟨?_, he.2⟩
        rw [← he.1]; exact lit_ref_rel hr l hx
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show tbl.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

theorem ext_p_instr_rel (refs' : Array Ref) (o : cedarc_kernel.bytecode.ExtOp) {r}
    (h : cedarc_kernel.load.ext_p_instr o = ok r) : RPInstr r (toPInstr refs' (.ext (absExtOp o))) := by
  unfold cedarc_kernel.load.ext_p_instr at h
  cases o <;> simp only [Result.ok.injEq] at h <;> subst h <;> simp [absExtOp, toPInstr, RPInstr]

theorem attr_hint_word_rel {h : cedarc_kernel.bytecode.AttrHint} {h' : Cedarx.AttrHint}
    (hh : RAttrHint h h') {r} (e : cedarc_kernel.load.attr_hint_word h = ok r) : r.val = h'.word := by
  unfold cedarc_kernel.load.attr_hint_word at e
  cases h <;> cases h' <;> simp only [RAttrHint] at hh
  · simp only [Result.ok.injEq] at e; subst e; rfl
  · rename_i i j
    simp only at e
    unfold AttrHint.word
    simp only
    split at e
    · rename_i hi
      simp only [Result.ok.injEq] at e; subst e
      rw [UScalar.lt_equiv] at hi; simp at hi
      subst hh; simp only [show i.val < 4294967295 by omega, ↓reduceIte]
    · rename_i hi
      simp only [Result.ok.injEq] at e; subst e
      rw [UScalar.lt_equiv] at hi; simp at hi
      subst hh; simp only [show ¬ i.val < 4294967295 by omega, ↓reduceIte]; rfl
  · simp only [Result.ok.injEq] at e; subst e; rfl

/-- `to_p_instr` is `toPInstr`. -/
theorem to_p_instr_rel {refs : alloc.vec.Vec Std.U32} {refs' : Array Ref}
    (hr : List.Forall₂ RRef refs.val refs'.toList) {i : cedarc_kernel.bytecode.Instr}
    {i' : Cedarx.Instr} (hi : RInstr i i') {r} (h : cedarc_kernel.load.to_p_instr refs i = ok r) :
    RPInstr r (toPInstr refs' i') := by
  unfold cedarc_kernel.load.to_p_instr at h
  cases i <;> cases i' <;> simp only [RInstr] at hi
  all_goals try (simp only [Result.ok.injEq] at h; subst h; simp_all [toPInstr, RPInstr])
  case PushNum.pushNum k n k' n' =>
    obtain ⟨t, ht, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    obtain ⟨rfl, h2⟩ := hi
    refine ⟨?_, h2⟩
    unfold cedarc_kernel.load.num_kind_tag at ht
    cases k <;> simp only [Result.ok.injEq] at ht <;> subst ht <;>
      simp [cedarc_kernel.arena.TAG_DEC, cedarc_kernel.arena.TAG_DT, cedarc_kernel.arena.TAG_DUR,
        toU8, absNumKind, NumKind.tag]
  case PushStr.pushStr l l' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact ⟨by simp [cedarc_kernel.arena.TAG_STR, toU8], hi ▸ lit_ref_rel hr l hx⟩
  case PushUid.pushUid l l' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact ⟨by simp [cedarc_kernel.arena.TAG_UID, toU8], hi ▸ lit_ref_rel hr l hx⟩
  case PushIp.pushIp l l' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact ⟨by simp [cedarc_kernel.arena.TAG_IP, toU8], hi ▸ lit_ref_rel hr l hx⟩
  case LoadVar.loadVar v v' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_var_ok _ _ hx]; exact hi
  case JmpAct.jmpAct v tbl d v' tbl' d' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_var_ok _ _ hx]
    exact ⟨hi.1, act_tbl_rel hr hi.2.1 hy, hi.2.2⟩
  case IsType.isType t t' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact enc_name_rel hi hx
  case Like.like p p' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_pattern_ok _ _ hx]; exact hi
  case GetAttr.getAttr a g a' g' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_bytes_ok _ _ hx]
    exact ⟨hi.1, attr_hint_word_rel hi.2 hy⟩
  case HasAttr.hasAttr a a' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_bytes_ok _ _ hx]; exact hi
  case HasAttrs.hasAttrs a rs a' rs' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [clone_bytes_ok _ _ hx, clone_path_ok _ _ hy]; exact hi
  case MkRecord.mkRecord ks ks' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    exact keep_first_rel hi hx
  case Ext.ext o o' =>
    subst hi; exact ext_p_instr_rel refs' o h
  case Raise.raise e e' =>
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [clone_error_ok _ _ hx]; exact hi

/-- `to_packed_prog` is `toPackedProg`. -/
theorem to_packed_prog_rel {c : cedarc_kernel.bytecode.CompiledProg} {c' : Cedarx.CompiledProg}
    (hc : RCompiledProg c c') {r} (h : cedarc_kernel.load.to_packed_prog c = ok r) :
    List.Forall₂ RPInstr r.1.val (toPackedProg c').1.toList ∧ RArena r.2 (toPackedProg c').2 := by
  unfold cedarc_kernel.load.to_packed_prog at h
  obtain ⟨⟨arena, refs⟩, hs, h1⟩ := bind_eq_ok h
  obtain ⟨prog, hp, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  obtain ⟨e1, e2⟩ := seed_lits_rel hc.2.1 hs
  unfold toPackedProg
  generalize seedLits c'.lits = q at e1 e2
  obtain ⟨arena', refs'⟩ := q
  simp only at e1 e2 ⊢
  refine ⟨?_, e1⟩
  have hlen := hc.1.length_eq
  generalize hL : (c'.instrs.map (toPInstr refs')).toList = L
  have hLl : L.length = c'.instrs.toList.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop c.instrs.val.length
    (fun j y => ∃ h : j < L.length, RPInstr y L[j])
    (fun o i => cedarc_kernel.load.to_packed_prog_loop c.instrs refs o i) (by
      intro out i r h
      rw [cedarc_kernel.load.to_packed_prog_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨p, hp, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have he := hc.1.get hi (by omega)
        simp only [List.get_eq_getElem] at he
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simp only [Array.toList_map, List.getElem_map]
        exact to_p_instr_rel e2 he hp
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize prog hp
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show c.instrs.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

end KernelProofs
