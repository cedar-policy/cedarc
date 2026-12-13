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

import KernelProofs.Load
import KernelProofs.Assemble
import CedarcSpec.Exec.Authorizer
import CedarcSpec.OptPassesBytecode

/-!
# The packing of an assembled program

Refinement of `kernel/src/prog.rs` against `CedarcSpec/Exec/Authorizer.lean:35-51`:
`entry_hint`, `ety_hint`, `resolve_hint`, `resolve_hints` against `resolveHint` and
`resolveHints`, `drop_nop_jumps` against `Steps.dropNopJumps` (`drop_nop_jumps_rel`), and
`compile_prog` against `compileProg`, which composes `assemble_rel` (`Assemble.lean`),
`drop_nop_jumps_rel`, `resolve_hints_rel` and `to_packed_prog_rel` (`Load.lean`).

`drop_nop_jumps` counts the kept positions into `pre` (`prefix_counts_rel`: `pre[t]` is
`Steps.cnt keep t`), then copies the kept instructions with their targets mapped by `new_pos`
(`new_pos_rel`: `Steps.cnt keep t` for every `t`, past the end too, which is `newPos` of
`Steps.prefixCounts` by `OptPasses.newPos_eq`).

`entry_hint` finds the attribute in the entry's attributes with `lookup::find_field`, the
first index whose name is `a`; `hintOfType` takes `findIdx?` of the same list. An enum entry has
no attributes (`EntitySchemaEntry.attrs` is `Map.empty`), so both give no hint.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarx Cedarx.Packed Cedarc

/-- `lookup::find_field` returns `findIdx?` of the attribute's name. -/
theorem find_field_idx_rel {fs : alloc.vec.Vec cedarc_kernel.types.Field}
    {kvs : List (Attr × QualifiedType)} (hf : RFields fs.val kvs) {a : alloc.vec.Vec Std.U8}
    {a' : Attr} (ha : RStr a a') {r} (h : cedarc_kernel.lookup.find_field fs a = ok r) :
    r.map (·.val) = kvs.findIdx? (·.1 == a') := by
  have hf := (RFields_iff _ _).mp hf
  exact find_idx_rel kvs (·.1 == a') (cedarc_kernel.lookup.find_field_loop fs a) (by
    intro i r h
    rw [cedarc_kernel.lookup.find_field_loop.eq_1] at h
    have hlen := hf.length_eq
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < kvs.length := by omega
      have ec := hf.get hi hil
      simp only [List.get_eq_getElem] at ec
      have e := bytes_eq_rel ec.1 ha hb
      refine Or.inl ⟨hil, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simp_all, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simp_all, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

theorem entry_hint_rel {e : cedarc_kernel.types.Entry} {e' : EntitySchemaEntry} (he : REntry e e')
    {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a') {r}
    (h : cedarc_kernel.prog.entry_hint e a = ok r) :
    RAttrHint r (Compiler.hintOfType a' (.record e'.attrs)) := by
  unfold cedarc_kernel.prog.entry_hint at h
  cases e <;> cases e' <;> simp only [REntry] at he
  · obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have e := find_field_idx_rel he.2.1 ha ho
    simp only [Compiler.hintOfType, EntitySchemaEntry.attrs]
    cases o with
    | none =>
      simp only [Result.ok.injEq] at h1; subst h1
      rw [Option.map_none] at e; rw [← e]; simp [RAttrHint]
    | some i =>
      simp only [Result.ok.injEq] at h1; subst h1
      rw [Option.map_some] at e; rw [← e]; simp [RAttrHint]
  · simp only [Result.ok.injEq] at h; subst h
    simp [Compiler.hintOfType, EntitySchemaEntry.attrs, Map.empty, Map.toList, RAttrHint]

theorem ety_hint_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {t : cedarc_kernel.types.Name} {t' : Name} (ht : RName t t')
    {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a') {r}
    (h : cedarc_kernel.prog.ety_hint ets t a = ok r) :
    RAttrHint r (match ets'.attrs? t' with
      | some rty => Compiler.hintOfType a' (.record rty)
      | none => .none) := by
  unfold cedarc_kernel.prog.ety_hint at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  rcases find_ets_rel he ht ho with ⟨rfl, hn⟩ | ⟨j, rfl, hj, hs⟩
  · simp only [Result.ok.injEq] at h1; subst h1
    simp [EntitySchema.attrs?, map_find?_eq, hn, RAttrHint]
  · obtain ⟨ee, hee, h2⟩ := bind_eq_ok h1
    obtain ⟨hj', rfl⟩ := index_eq_ok hee
    have ec := he.get hj' hj
    simp only [List.get_eq_getElem] at ec
    simp only [EntitySchema.attrs?, map_find?_eq, hs, Option.map_some]
    exact entry_hint_rel ec.2 ha h2

/-- `resolve_hint` is `resolveHint`. -/
theorem resolve_hint_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {i : cedarc_kernel.bytecode.Instr} {i' : Cedarx.Instr} (hi : RInstr i i')
    {r} (h : cedarc_kernel.prog.resolve_hint ets i = ok r) : RInstr r (resolveHint ets' i') := by
  unfold cedarc_kernel.prog.resolve_hint at h
  cases i <;> cases i' <;> simp only [RInstr] at hi
  all_goals try (rw [clone_instr_ok _ _ h]; simp only [resolveHint]; exact hi)
  case GetAttr.getAttr a g a' g' =>
    obtain ⟨h1, h2⟩ := hi
    cases g <;> cases g' <;> simp only [RAttrHint] at h2
    · rw [clone_instr_ok _ _ h]; exact ⟨h1, trivial⟩
    · rw [clone_instr_ok _ _ h]; exact ⟨h1, h2⟩
    · obtain ⟨v, hv, h3⟩ := bind_eq_ok h
      obtain ⟨g1, hg1, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      rw [clone_bytes_ok _ _ hv]
      exact ⟨h1, ety_hint_rel he h2 h1 hg1⟩

/-- `resolve_hints` is `resolveHints`. -/
theorem resolve_hints_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {c : cedarc_kernel.bytecode.CompiledProg} {c' : Cedarx.CompiledProg}
    (hc : RCompiledProg c c') {r} (h : cedarc_kernel.prog.resolve_hints ets c = ok r) :
    RCompiledProg r (resolveHints ets' c') := by
  unfold cedarc_kernel.prog.resolve_hints at h
  obtain ⟨out, ho, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq] at h1; subst h1
  refine ⟨?_, hc.2.1, hc.2.2⟩
  have hlen := hc.1.length_eq
  simp only [resolveHints]
  generalize hL : (c'.instrs.map (resolveHint ets')).toList = L
  have hLl : L.length = c'.instrs.toList.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop c.instrs.val.length
    (fun j y => ∃ h : j < L.length, RInstr y L[j])
    (fun o i => cedarc_kernel.prog.resolve_hints_loop ets c.instrs o i) (by
      intro out i r h
      rw [cedarc_kernel.prog.resolve_hints_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨p, hp, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hx := hc.1.get hi (by omega)
        simp only [List.get_eq_getElem] at hx
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        subst hL
        simp only [Array.toList_map, List.getElem_map]
        exact resolve_hint_rel he hx hp
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize out ho
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show c.instrs.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-! ### `drop_nop_jumps` -/

/-- The kept positions of `drop_nop_jumps`: those that are not `jmp (p + 1)`. -/
abbrev keepOf (instrs : Array Cedarx.Instr) : Nat → Bool := fun p => !Steps.nopAt instrs p

theorem nop_at_rel {instrs : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {instrs' : Array Cedarx.Instr}
    (hi : List.Forall₂ RInstr instrs.val instrs'.toList) {p : Usize} {b : Bool}
    (h : cedarc_kernel.prog.nop_at instrs p = ok b) : b = Steps.nopAt instrs' p.val := by
  unfold cedarc_kernel.prog.nop_at at h
  dsimp only at h
  have hlen := hi.length_eq
  simp only [Array.length_toList] at hlen
  split at h
  · rename_i hp; rw [usize_lt_len] at hp
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hx
    have hr := hi.get hp (by simp; omega)
    simp only [List.get_eq_getElem, Array.getElem_toList] at hr
    have hget : instrs'[p.val]? = some instrs'[p.val] := Array.getElem?_eq_getElem (by omega)
    unfold Steps.nopAt
    rw [hget]
    generalize instrs.val[p.val] = x at hr h1
    generalize instrs'[p.val] = y at hr
    cases x <;> cases y <;> simp only [RInstr] at hr <;>
      simp only [Result.ok.injEq] at h1 <;> try (subst h1; rfl)
    case Jmp.jmp t t' =>
      subst hr
      split at h1
      · rename_i hgt
        obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
        have := sub_ok hd
        simp only [Result.ok.injEq] at h2; subst h2
        have hgt' : p.val < t.val := by scalar_tac
        have h1v : (1#usize : Usize).val = 1 := rfl
        rw [Bool.eq_iff_iff, decide_eq_true_iff, beq_iff_eq, UScalar.eq_equiv, h1v, this]
        constructor <;> intro <;> omega
      · rename_i hgt
        simp only [Result.ok.injEq] at h1; subst h1
        have : ¬ p.val < t.val := by scalar_tac
        symm
        simp only [beq_eq_false_iff_ne, ne_eq]
        omega
  · rename_i hp; rw [usize_lt_len] at hp
    simp only [Result.ok.injEq] at h; subst h
    unfold Steps.nopAt
    rw [Array.getElem?_eq_none (by omega)]

theorem prefix_counts_loop_rel {instrs : alloc.vec.Vec cedarc_kernel.bytecode.Instr}
    {instrs' : Array Cedarx.Instr} (hi : List.Forall₂ RInstr instrs.val instrs'.toList) :
    ∀ (n : Nat) (pre : alloc.vec.Vec Usize) (c i : Usize) r, instrs.val.length - i.val = n →
      i.val ≤ instrs.val.length →
      pre.val.map (·.val) = (List.range (i.val + 1)).map (Steps.cnt (keepOf instrs')) →
      c.val = Steps.cnt (keepOf instrs') i.val →
      cedarc_kernel.prog.prefix_counts_loop instrs pre c i = ok r →
      r.val.map (·.val) = (List.range (instrs.val.length + 1)).map (Steps.cnt (keepOf instrs')) := by
  intro n
  induction n with
  | zero =>
    intro pre c i r hn hle hpre hc h
    rw [cedarc_kernel.prog.prefix_counts_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [usize_lt_len] at hlt; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [hpre, show i.val = instrs.val.length by omega]
  | succ m ih =>
    intro pre c i r hn hle hpre hc h
    rw [cedarc_kernel.prog.prefix_counts_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [usize_lt_len] at hlt
      obtain ⟨b, hb, h1⟩ := bind_eq_ok h
      have eb := nop_at_rel hi hb
      obtain ⟨c1, hc1, h2⟩ := bind_eq_ok h1
      obtain ⟨pre1, hpre1, h3⟩ := bind_eq_ok h2
      obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
      have hi2 := add1_eq_ok hi2
      have hc1v : c1.val = Steps.cnt (keepOf instrs') (i.val + 1) := by
        simp only [Steps.cnt, keepOf, ← eb, ← hc]
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at hc1
          have := add1_eq_ok hc1; simp; omega
        · simp only [↓reduceIte, Result.ok.injEq] at hc1; subst hc1; simp
      refine ih pre1 c1 i2 r (by omega) (by omega) ?_ (by rw [hi2]; exact hc1v) h4
      rw [push_eq_ok hpre1, List.map_append, hpre, hi2, List.range_succ (n := i.val + 1),
        List.map_append]
      simp [hc1v]
    · rename_i hlt; rw [usize_lt_len] at hlt; omega

theorem prefix_counts_rel {instrs : alloc.vec.Vec cedarc_kernel.bytecode.Instr}
    {instrs' : Array Cedarx.Instr} (hi : List.Forall₂ RInstr instrs.val instrs'.toList) {r}
    (h : cedarc_kernel.prog.prefix_counts instrs = ok r) :
    r.val.map (·.val) = (List.range (instrs.val.length + 1)).map (Steps.cnt (keepOf instrs')) := by
  unfold cedarc_kernel.prog.prefix_counts at h
  obtain ⟨pre, hpre, h1⟩ := bind_eq_ok h
  exact prefix_counts_loop_rel hi _ pre 0#usize 0#usize r rfl (by simp) (by
    rw [push_eq_ok hpre]; rfl) rfl h1

/-- `new_pos` on the prefix counts is `Steps.cnt keep`, past the end too. -/
theorem new_pos_rel {keep : Nat → Bool} {N : Nat} (hge : ∀ p, N ≤ p → keep p = true)
    {pre : alloc.vec.Vec Usize} (hpre : pre.val.map (·.val) = (List.range (N + 1)).map (Steps.cnt keep))
    {t r : Usize} (h : cedarc_kernel.prog.new_pos pre t = ok r) : r.val = Steps.cnt keep t.val := by
  have hlen : pre.val.length = N + 1 := by
    have := congrArg List.length hpre; simpa using this
  have hget : ∀ j (hj : j < pre.val.length), pre.val[j].val = Steps.cnt keep j := fun j hj => by
    have := congrArg (·[j]?) hpre
    simp only [List.getElem?_map, List.getElem?_range (show j < N + 1 by omega)] at this
    rw [List.getElem?_eq_getElem hj] at this
    simpa using this
  unfold cedarc_kernel.prog.new_pos at h
  dsimp only at h
  split at h
  · rename_i ht; rw [usize_lt_len] at ht
    obtain ⟨_, rfl⟩ := index_eq_ok h
    exact hget _ ht
  · rename_i ht; rw [usize_lt_len] at ht
    split at h
    · rename_i h0
      exfalso
      have h0' : (alloc.vec.Vec.len pre).val = 0 := by rw [h0]; rfl
      have h0'' : pre.val.length = 0 := by simpa [alloc.vec.Vec.len] using h0'
      omega
    · obtain ⟨i, hi, h1⟩ := bind_eq_ok h
      have hi : i.val = pre.val.length - 1 := by
        have := sub_ok hi
        simp only [alloc.vec.Vec.len, UScalar.ofNatCore_val_eq] at this
        rw [this]; rfl
      obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      obtain ⟨hlt, rfl⟩ := index_eq_ok hi1
      obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
      have hi2 := sub_ok hi2
      obtain ⟨o, ho, h4⟩ := bind_eq_ok h3
      have hc := Usize.checked_add_bv_spec pre.val[i.val] i2
      have hN : pre.val[i.val].val = Steps.cnt keep N := by
        rw [hget _ hlt]; congr 1; omega
      have hle := IR.cnt_le keep N
      have hcg := OptPasses.cnt_ge hge t.val (by omega)
      simp only [lift, Result.ok.injEq] at ho
      subst ho
      cases hco : Usize.checked_add pre.val[i.val] i2 with
      | none =>
        rw [hco] at hc
        have : t.val ≤ Usize.max := by scalar_tac
        omega
      | some v =>
        rw [hco] at hc h4
        simp only [Result.ok.injEq] at h4; subst h4
        rw [hc.2.1, hN, hi2, hcg]
        omega

theorem remap_tbl_rel {keep : Nat → Bool} {N : Nat} (hge : ∀ p, N ≤ p → keep p = true)
    {pre : alloc.vec.Vec Usize} (hpre : pre.val.map (·.val) = (List.range (N + 1)).map (Steps.cnt keep))
    {tbl : alloc.vec.Vec (Usize × Usize)} {tbl' : List (Nat × Nat)}
    (ht : List.Forall₂ RNatPair tbl.val tbl') {r}
    (h : cedarc_kernel.prog.remap_tbl pre tbl = ok r) :
    List.Forall₂ RNatPair r.val (tbl'.map fun x => (x.1, Steps.cnt keep x.2)) := by
  have hlen := ht.length_eq
  exact imap_loop tbl.val.length (tbl'.map fun x => (x.1, Steps.cnt keep x.2)) (by simp [hlen])
    RNatPair (fun o i => cedarc_kernel.prog.remap_tbl_loop pre tbl o i) (by
      intro out i r h
      rw [cedarc_kernel.prog.remap_tbl_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨p, hp, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hx := ht.get hi (by omega)
        simp only [List.get_eq_getElem] at hx
        refine Or.inl ⟨hi, _, out1, i1, ⟨by simp; omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        simp only [List.getElem_map]
        refine ⟨hx.1, ?_⟩
        rw [new_pos_rel hge hpre hp]
        simp only [List.get_eq_getElem] at *
        rw [hx.2]
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) r h

theorem remap_instr_rel {keep : Nat → Bool} {N : Nat} (hge : ∀ p, N ≤ p → keep p = true)
    {pre : alloc.vec.Vec Usize} (hpre : pre.val.map (·.val) = (List.range (N + 1)).map (Steps.cnt keep))
    {i : cedarc_kernel.bytecode.Instr} {i' : Cedarx.Instr} (hi : RInstr i i') {r}
    (h : cedarc_kernel.prog.remap_instr pre i = ok r) :
    RInstr r (Steps.remapInstr (Steps.cnt keep) i') := by
  unfold cedarc_kernel.prog.remap_instr at h
  cases i <;> cases i' <;> simp only [RInstr] at hi
  all_goals try (rw [clone_instr_ok _ _ h]; simp only [Steps.remapInstr]; exact hi)
  case Jmp.jmp t t' | JmpIfFalse.jmpIfFalse t t' | JmpIfTrue.jmpIfTrue t t' | TryBeg.tryBeg t t' =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [Steps.remapInstr, RInstr]
    rw [new_pos_rel hge hpre hv, hi]
  case JmpAct.jmpAct v tbl d v' tbl' d' =>
    obtain ⟨h1, h2, h3⟩ := hi
    obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h
    obtain ⟨v2, hv2, h5⟩ := bind_eq_ok h4
    obtain ⟨i1, hi1, h6⟩ := bind_eq_ok h5
    simp only [Result.ok.injEq] at h6; subst h6
    rw [clone_var_ok _ _ hv1]
    exact ⟨h1, remap_tbl_rel hge hpre h2 hv2, by rw [new_pos_rel hge hpre hi1, h3]⟩

theorem forall₂_map_of {α β γ : Type} {Q : α → β → Prop} {R : β → γ → Prop} {g : α → γ}
    (hQ : ∀ j y, Q j y → R y (g j)) : ∀ {l : List α} {ys : List β}, List.Forall₂ Q l ys →
      List.Forall₂ R ys (l.map g)
  | _, _, .nil => .nil
  | _, _, .cons h t => .cons (hQ _ _ h) (forall₂_map_of hQ t)

theorem filterMap_ite_eq {α β : Type} (K : α → Bool) (g : α → β) : ∀ l : List α,
    l.filterMap (fun p => if K p = true then some (g p) else none) = (l.filter K).map g
  | [] => rfl
  | x :: l => by
    by_cases hk : K x = true <;> simp [List.filter_cons, hk, filterMap_ite_eq K g l]

/-- `drop_nop_jumps` is `Steps.dropNopJumps`. -/
theorem drop_nop_jumps_rel {c : cedarc_kernel.bytecode.CompiledProg} {c' : Cedarx.CompiledProg}
    (hc : RCompiledProg c c') {r} (h : cedarc_kernel.prog.drop_nop_jumps c = ok r) :
    RCompiledProg r (Steps.dropNopJumps c') := by
  unfold cedarc_kernel.prog.drop_nop_jumps at h
  obtain ⟨pre, hpre, h1⟩ := bind_eq_ok h
  obtain ⟨out, ho, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  refine ⟨?_, hc.2.1, hc.2.2⟩
  have hlen := hc.1.length_eq
  simp only [Array.length_toList] at hlen
  have hpre' := prefix_counts_rel hc.1 hpre
  rw [hlen] at hpre'
  have hge : ∀ p, c'.instrs.size ≤ p → keepOf c'.instrs p = true := fun p hp => by
    simp [keepOf, Steps.nopAt, Array.getElem?_eq_none hp]
  obtain ⟨ys, hys, hq⟩ := filter_loop c.instrs.val.length (keepOf c'.instrs)
    (fun j y => ∃ h : j < c'.instrs.size,
      RInstr y (Steps.remapInstr (Steps.cnt (keepOf c'.instrs)) c'.instrs[j]))
    (fun o i => cedarc_kernel.prog.drop_nop_jumps_loop c.instrs pre o i) (by
      intro out i r h
      rw [cedarc_kernel.prog.drop_nop_jumps_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        refine Or.inl ⟨hi, ?_⟩
        obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        have eb := nop_at_rel hc.1 hb
        obtain ⟨out1, ho1, h2⟩ := bind_eq_ok h1
        obtain ⟨i2, hi2, h3⟩ := bind_eq_ok h2
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte] at ho1
          obtain ⟨x, hx, h4⟩ := bind_eq_ok ho1
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨y, hy, h5⟩ := bind_eq_ok h4
          have hr := hc.1.get hi (by simp; omega)
          simp only [List.get_eq_getElem, Array.getElem_toList] at hr
          refine Or.inl ⟨by simp [keepOf, ← eb], y, out1, i2,
            ⟨by omega, remap_instr_rel hge hpre' hr hy⟩, push_eq_ok h5, add1_eq_ok hi2, h3⟩
        · simp only [↓reduceIte, Result.ok.injEq] at ho1; subst ho1
          exact Or.inr ⟨by simp [keepOf, ← eb], i2, add1_eq_ok hi2, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize out ho
  simp only [alloc.vec.Vec.new, alloc.vec.Vec.from_val, List.nil_append,
    show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hys hq
  rw [hys]
  simp only [Steps.dropNopJumps, Steps.deleteAt, OptPasses.newPos_eq _ _ hge, List.toList_toArray,
    Steps.keptList]
  rw [← List.range_eq_range', hlen] at hq
  have : (List.range c'.instrs.size).filterMap (fun p => if keepOf c'.instrs p = true then
      some (Steps.remapInstr (Steps.cnt (keepOf c'.instrs)) (c'.instrs.getD p default)) else none) =
      ((List.range c'.instrs.size).filter (keepOf c'.instrs)).map
        (fun p => Steps.remapInstr (Steps.cnt (keepOf c'.instrs)) (c'.instrs.getD p default)) := by
    exact filterMap_ite_eq _ _ _
  rw [this]
  exact forall₂_map_of (fun j y ⟨hj, hy⟩ => by simpa [Array.getD, hj] using hy) hq

/-- `compile_prog` is `compileProg` (`Authorizer.lean:48`). -/
theorem compile_prog_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {c : cedarc_kernel.ir.Code} {c' : IR.Code} (hc : RCode c c') (nres : Usize)
    {r} (h : cedarc_kernel.prog.compile_prog ets nres c = ok (.Ok r)) :
    ∃ q, compileProg ets' nres.val c' = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.prog.compile_prog at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h1
  | Ok cp =>
    simp only at h1
    obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
    obtain ⟨q, hq, hrel⟩ := assemble_rel hc nres hr1
    unfold cedarc_kernel.steps.prog_code cedarc_kernel.steps.drop_nop_jumps_step at hr2
    obtain ⟨cpd, hcpd, hr2⟩ := bind_eq_ok hr2
    simp only [Result.ok.injEq] at hr2; subst hr2
    simp only at h2
    obtain ⟨cp1, hcp1, h3⟩ := bind_eq_ok h2
    obtain ⟨⟨prog, arena⟩, hp, h4⟩ := bind_eq_ok h3
    have := okOk_inj h4; subst this
    obtain ⟨e1, e2⟩ := to_packed_prog_rel (resolve_hints_rel he (drop_nop_jumps_rel hrel hcpd) hcp1) hp
    refine ⟨{ prog := (toPackedProg (resolveHints ets' (Steps.progCode q))).1,
              arena := (toPackedProg (resolveHints ets' (Steps.progCode q))).2, nres := nres.val },
      ?_, e1, e2, rfl⟩
    rw [compileProg, assembleProg, hq]
    rfl

end KernelProofs
