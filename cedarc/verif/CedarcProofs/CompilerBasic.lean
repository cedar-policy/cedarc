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

import CedarcProofs.Bytecode
import CedarcProofs.Types
import CedarcSpec.Exec.Compiler

/-!
# The helpers of the expression compiler

Refinement of the helpers of `kernel/src/compiler.rs` against `CedarcSpec/Exec/Compiler.lean`
(lines 46-347) and `Merged.MTypedExpr.untyped` (`MergedTyping.lean:568`): literal interning, opcodes,
constructor folding, attribute hints, the booleans the typing decides, `MTypedExpr.untyped`, the shared
context and `fill`. The literal context `Ctx` is related element by element (`RCtx`), an `SCtx`
entry by its expression and its depth (`RShared`), and a `Slot` by its instruction (`RSlot`).
-/

open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs

open Cedarc

/-! ### Relations -/

def RCtx (c : cedarc_kernel.compiler.Ctx) (c' : Compiler.Ctx) : Prop :=
  List.Forall₂ RLit c.lits.val c'.lits.toList

def RShared (s : cedarc_kernel.compiler.Shared) (p : Expr × Nat) : Prop :=
  RExpr s.e p.1 ∧ s.depth.val = p.2

def RSCtx (ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared) (ctx' : Compiler.SCtx) : Prop :=
  List.Forall₂ RShared ctx.val ctx'

def RSlot : cedarc_kernel.compiler.Slot → Compiler.Slot → Prop
  | .Ins i, .ins i' => RInstr i i'
  | .Jf, .jf => True
  | .Jt, .jt => True
  | _, _ => False

/-- A compiler result `(c, code)`: the context and the instructions. -/
def RCode2 (p : cedarc_kernel.compiler.Ctx × alloc.vec.Vec cedarc_kernel.bytecode.Instr)
    (q : Compiler.Ctx × List Cedarx.Instr) : Prop :=
  RCtx p.1 q.1 ∧ List.Forall₂ RInstr p.2.val q.2

/-! ### Search loops -/

/-- A loop that returns the first index `j < L.length` where `p L[j]` holds computes
    `L.findIdx? p`. -/
theorem find_idx_rel {α : Type} (L : List α) (p : α → Bool) (Lp : Usize → Aeneas.Std.Result (Option Usize))
    (step : ∀ i r, Lp i = ok r →
      (∃ hi : i.val < L.length, ((p L[i.val] = true ∧ r = some i) ∨
        (p L[i.val] = false ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ Lp i1 = ok r))) ∨
      (L.length ≤ i.val ∧ r = none))
    {r} (h : Lp 0#usize = ok r) : r.map (·.val) = L.findIdx? p := by
  have := find_loop L.length (fun j => ∃ h : j < L.length, p L[j] = true) Lp (by
    intro i r h
    rcases step i r h with ⟨hi, ⟨hp, hr⟩ | ⟨hp, i1, hi1, h1⟩⟩ | hd
    · exact Or.inl ⟨hi, Or.inl ⟨⟨hi, hp⟩, hr⟩⟩
    · exact Or.inl ⟨hi, Or.inr ⟨fun ⟨_, e⟩ => by simp_all, i1, hi1, h1⟩⟩
    · exact Or.inr hd) 0#usize r h
  obtain ⟨h1, h2⟩ := this
  cases r with
  | none =>
    symm; rw [Option.map_none, List.findIdx?_eq_none_iff]
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    have := h1 rfl j (Nat.zero_le _) hj
    cases e : p L[j] <;> simp_all
  | some k =>
    obtain ⟨_, hk, ⟨hk', hp⟩, hpre⟩ := h2 k rfl
    symm; rw [Option.map_some, List.findIdx?_eq_some_iff_getElem]
    refine ⟨hk', hp, fun j hj => ?_⟩
    have := hpre j (Nat.zero_le _) hj
    cases e : p L[j] <;> simp_all

/-! ### Literals -/

theorem find_lit_rel {lits : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {L : List Cedarx.Lit}
    (hl : List.Forall₂ RLit lits.val L) {l : cedarc_kernel.bytecode.Lit} {l' : Cedarx.Lit}
    (hx : RLit l l') {r} (h : cedarc_kernel.compiler.find_lit lits l = ok r) :
    r.map (·.val) = L.findIdx? (· == l') :=
  find_idx_rel L (· == l') (cedarc_kernel.compiler.find_lit_loop lits l) (by
    intro i r h
    rw [cedarc_kernel.compiler.find_lit_loop.eq_1] at h
    have hlen := hl.length_eq
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < L.length := by omega
      have ec := hl.get hi hil
      simp only [List.get_eq_getElem] at ec
      have e := lit_eq_rel ec hx hb
      refine Or.inl ⟨hil, ?_⟩
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        exact Or.inl ⟨by simp_all, rfl⟩
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simp_all, i1, add1_eq_ok hi1, h3⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

theorem intern_lit_rel {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {l : cedarc_kernel.bytecode.Lit} {l' : Cedarx.Lit} (hl : RLit l l') {r}
    (h : cedarc_kernel.compiler.intern_lit c l = ok r) :
    RCtx r.1 (Compiler.internLit c' l').1 ∧ r.2.val = (Compiler.internLit c' l').2 := by
  unfold cedarc_kernel.compiler.intern_lit at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have e := find_lit_rel hc hl ho
  unfold Compiler.internLit
  cases o with
  | none =>
    obtain ⟨w, hw, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    rw [Option.map_none] at e
    rw [← e]
    refine ⟨?_, ?_⟩
    · show List.Forall₂ RLit w.val (c'.lits.push l').toList
      rw [push_eq_ok hw, Array.toList_push]
      exact List.rel_append hc (List.Forall₂.cons hl List.Forall₂.nil)
    · simp [hc.length_eq]
  | some i =>
    simp only [Result.ok.injEq] at h1; subst h1
    rw [Option.map_some] at e
    rw [← e]
    exact ⟨hc, rfl⟩

/-! ### Opcodes -/

theorem one_ok {i : cedarc_kernel.bytecode.Instr} {v} (h : cedarc_kernel.compiler.one i = ok v) :
    v.val = [i] := by
  unfold cedarc_kernel.compiler.one at h
  rw [push_eq_ok h]; rfl

theorem one_instr_rel {i : cedarc_kernel.bytecode.Instr} {i' : Cedarx.Instr} (hi : RInstr i i') {v}
    (h : cedarc_kernel.compiler.one i = ok v) : List.Forall₂ RInstr v.val [i'] := by
  rw [one_ok h]; exact List.Forall₂.cons hi List.Forall₂.nil

theorem ext_op_of_rel (f : cedarc_kernel.types.ExtFun) (n : Usize) {r}
    (h : cedarc_kernel.compiler.ext_op_of f n = ok r) :
    ROpt (fun v l => List.Forall₂ RInstr v.val l) r (Compiler.extOpOf (absExtFun f) n.val) := by
  unfold cedarc_kernel.compiler.ext_op_of at h
  cases f <;> simp only [Result.ok.injEq] at h <;>
    first
    | (subst h; simp [ROpt, absExtFun, Compiler.extOpOf])
    | (obtain ⟨v, hv, h1⟩ := bind_eq_ok h
       simp only [Result.ok.injEq] at h1; subst h1
       simp only [ROpt, absExtFun, Compiler.extOpOf]
       exact one_instr_rel (by simp [RInstr, absExtOp]) hv)

theorem unary_instr_rel {op : cedarc_kernel.types.UnaryOp} {op' : UnaryOp} (ho : RUnaryOp op op')
    {i} (h : cedarc_kernel.compiler.unary_instr op = ok i) : RInstr i (Compiler.unaryInstr op') := by
  unfold cedarc_kernel.compiler.unary_instr at h
  cases op <;> cases op' <;> simp only [RUnaryOp] at ho
  all_goals first
    | (simp only [Result.ok.injEq] at h; subst h; simp [RInstr, Compiler.unaryInstr])
    | (obtain ⟨v, hv, h1⟩ := bind_eq_ok h
       simp only [Result.ok.injEq] at h1; subst h1
       simp only [RInstr, Compiler.unaryInstr]
       first
       | (rw [clone_pattern_ok _ _ hv]; exact ho)
       | (rw [clone_name_ok _ _ hv]; exact ho))

theorem binary_instr_rel (op : cedarc_kernel.types.BinaryOp) {i}
    (h : cedarc_kernel.compiler.binary_instr op = ok i) :
    RInstr i (Compiler.binaryInstr (absBinOp op)) := by
  unfold cedarc_kernel.compiler.binary_instr at h
  cases op <;> simp only [Result.ok.injEq] at h <;> subst h <;>
    simp [RInstr, Compiler.binaryInstr, absBinOp]

/-! ### Constructor folding -/

theorem fold_parsed_rel {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {d : Option Std.I64} {d' : Option Ext.Decimal} (hd : ROpt RI64 d d') {r}
    (h : cedarc_kernel.compiler.fold_parsed c d = ok (.Ok r)) :
    ∃ q, Compiler.foldParsed c' d' = .ok q ∧ RCode2 r q := by
  unfold cedarc_kernel.compiler.fold_parsed at h
  cases d <;> cases d' <;> simp only [ROpt] at hd <;> simp only [Result.ok.injEq] at h
  · cases h
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact ⟨_, rfl, hc, one_instr_rel (by simp [RInstr, absNumKind, hd]) hv⟩

theorem fold_parsed_dt_rel {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {d : Option Std.I64} {d' : Option Ext.Datetime} (hd : ROpt RI64 d (d'.map (·.val))) {r}
    (h : cedarc_kernel.compiler.fold_parsed_dt c d = ok (.Ok r)) :
    ∃ q, Compiler.foldParsedDt c' d' = .ok q ∧ RCode2 r q := by
  unfold cedarc_kernel.compiler.fold_parsed_dt at h
  cases d <;> cases d' <;> simp only [ROpt, Option.map] at hd <;> simp only [Result.ok.injEq] at h
  · cases h
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact ⟨_, rfl, hc, one_instr_rel (by simp [RInstr, absNumKind, hd]) hv⟩

theorem fold_parsed_dur_rel {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {d : Option Std.I64} {d' : Option Ext.Datetime.Duration} (hd : ROpt RI64 d (d'.map (·.val))) {r}
    (h : cedarc_kernel.compiler.fold_parsed_dur c d = ok (.Ok r)) :
    ∃ q, Compiler.foldParsedDur c' d' = .ok q ∧ RCode2 r q := by
  unfold cedarc_kernel.compiler.fold_parsed_dur at h
  cases d <;> cases d' <;> simp only [ROpt, Option.map] at hd <;> simp only [Result.ok.injEq] at h
  · cases h
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
    exact ⟨_, rfl, hc, one_instr_rel (by simp [RInstr, absNumKind, hd]) hv⟩

theorem fold_parsed_ip_rel {c : cedarc_kernel.compiler.Ctx} {c' : Compiler.Ctx} (hc : RCtx c c')
    {d : Option cedar_common_kernel.ext.ipaddr.IpNet} {d' : Option IPAddr} (hd : ROpt RIp d d') {r}
    (h : cedarc_kernel.compiler.fold_parsed_ip c d = ok (.Ok r)) :
    ∃ q, Compiler.foldParsedIp c' d' = .ok q ∧ RCode2 r q := by
  unfold cedarc_kernel.compiler.fold_parsed_ip at h
  cases d <;> cases d' <;> simp only [ROpt] at hd <;> simp only [Result.ok.injEq] at h
  · cases h
  · rename_i ip ip'
    obtain ⟨p, hp, h1⟩ := bind_eq_ok h
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
    obtain ⟨e1, e2⟩ := intern_lit_rel hc (l' := .ip ip') (by exact hd) hp
    exact ⟨_, rfl, e1, one_instr_rel (by simp only [RInstr]; exact e2) hv⟩

/-! ### Attribute hints -/

/-- A loop that returns `false` at the first index `j < L.length` where `p L[j]` fails and
    `true` at the end computes `L.all p`. -/
theorem all_idx_rel {α : Type} (L : List α) (p : α → Bool) (Lp : Usize → Aeneas.Std.Result Bool)
    (step : ∀ i r, Lp i = ok r →
      (∃ hi : i.val < L.length, ((p L[i.val] = false ∧ r = false) ∨
        (p L[i.val] = true ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ Lp i1 = ok r))) ∨
      (L.length ≤ i.val ∧ r = true))
    {r} (h : Lp 0#usize = ok r) : r = L.all p := by
  have := all_loop L.length (fun j => ∃ h : j < L.length, p L[j] = true) Lp (by
    intro i r h
    rcases step i r h with ⟨hi, ⟨hp, hr⟩ | ⟨hp, i1, hi1, h1⟩⟩ | hd
    · exact Or.inl ⟨hi, Or.inl ⟨fun ⟨_, e⟩ => by simp_all, hr⟩⟩
    · exact Or.inl ⟨hi, Or.inr ⟨⟨hi, hp⟩, i1, hi1, h1⟩⟩
    · exact Or.inr hd) 0#usize r h
  rw [Bool.eq_iff_iff, this, List.all_eq_true]
  constructor
  · intro hall x hx
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨_, e⟩ := hall j (Nat.zero_le _) hj
    exact e
  · intro hall j _ hj
    exact ⟨hj, hall _ (List.getElem_mem hj)⟩

theorem find_field_c_rel {fs : alloc.vec.Vec cedarc_kernel.types.Field} {kvs : List (Attr × QualifiedType)}
    (hf : RFields fs.val kvs) {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {r} (h : cedarc_kernel.compiler.find_field fs a = ok r) :
    r.map (·.val) = kvs.findIdx? (·.1 == a') := by
  have hf := (RFields_iff _ _).mp hf
  exact find_idx_rel kvs (·.1 == a') (cedarc_kernel.compiler.find_field_loop fs a) (by
    intro i r h
    rw [cedarc_kernel.compiler.find_field_loop.eq_1] at h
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

theorem hint_of_type_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {ty : cedarc_kernel.types.CedarType} {ty' : CedarType} (ht : RTy ty ty') {r}
    (h : cedarc_kernel.compiler.hint_of_type a ty = ok r) :
    RAttrHint r (Compiler.hintOfType a' ty') := by
  unfold cedarc_kernel.compiler.hint_of_type at h
  cases ty <;> cases ty' <;> simp only [RTy] at ht
  all_goals try (simp only [Result.ok.injEq] at h; subst h; simp [RAttrHint, Compiler.hintOfType])
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    simp only [Compiler.hintOfType, RAttrHint]
    rw [clone_name_ok _ _ hv]; exact ht
  · rename_i fs m
    simp only [deref_bind] at h
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    have e := find_field_c_rel ht ha ho
    simp only [Compiler.hintOfType]
    cases o with
    | none =>
      simp only [Result.ok.injEq] at h1; subst h1
      rw [Option.map_none] at e; rw [← e]; simp [RAttrHint]
    | some i =>
      simp only [Result.ok.injEq] at h1; subst h1
      rw [Option.map_some] at e; rw [← e]; simp [RAttrHint]

theorem anns_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {xs}
    (h : cedarc_kernel.compiler.anns m = ok xs) : RAnns xs m'.anns := by
  unfold cedarc_kernel.compiler.anns at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [Result.ok.injEq] at h <;>
    subst h <;> simp only [Merged.MTypedExpr.anns] <;> tauto

theorem attr_hint_loop_rel {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a')
    {xs : alloc.vec.Vec cedarc_kernel.types.Ann} {L : List Merged.Ann} (hx : RAnns xs L) :
    ∀ (n : Nat) (i : Usize) r, xs.val.length - i.val = n →
      cedarc_kernel.compiler.attr_hint_loop a xs i = ok r →
      RAttrHint r (match (L.drop i.val).findSome? Merged.annTy with
        | some ty => Compiler.hintOfType a' ty
        | none => .none) := by
  have hlen := List.Forall₂.length_eq hx
  intro n
  induction n with
  | zero =>
    intro i r hm h
    rw [cedarc_kernel.compiler.attr_hint_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; simp [RAttrHint]
  | succ n ih =>
    intro i r hm h
    rw [cedarc_kernel.compiler.attr_hint_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < L.length := by omega
      have ec := hx.get hi hil
      simp only [List.get_eq_getElem] at ec
      rw [List.drop_eq_getElem_cons hil, List.findSome?_cons]
      split at h1
      · rename_i heq; rw [heq] at ec
        cases hB : L[i.val] with
        | none =>
          obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
          have := ih i1 r (by have := add1_eq_ok hi1; omega) h2
          rw [add1_eq_ok hi1] at this; simpa [Merged.annTy] using this
        | some e => rw [hB] at ec; simp [RAnn] at ec
      · rename_i heq; rw [heq] at ec
        rcases hB : L[i.val] with _ | (_ | _) <;> rw [hB] at ec <;> simp only [RAnn] at ec
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        have := ih i1 r (by have := add1_eq_ok hi1; omega) h2
        rw [add1_eq_ok hi1] at this; simpa [Merged.annTy] using this
      · rename_i s heq; rw [heq] at ec
        rcases hB : L[i.val] with _ | (_ | s') <;> rw [hB] at ec <;> simp only [RAnn] at ec
        simp only [Merged.annTy]
        simp only [deref_bind] at h1
        exact hint_of_type_rel ha ec.1 h1
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem attr_hint_rel {e : cedarc_kernel.types.MTypedExpr} {e' : Merged.MTypedExpr} (he : RMExpr e e')
    {a : alloc.vec.Vec Std.U8} {a' : Attr} (ha : RStr a a') {r}
    (h : cedarc_kernel.compiler.attr_hint e a = ok r) : RAttrHint r (Compiler.attrHint e' a') := by
  unfold cedarc_kernel.compiler.attr_hint at h
  obtain ⟨xs, hxs, h1⟩ := bind_eq_ok h
  have := attr_hint_loop_rel ha (anns_rel he hxs) _ 0#usize r rfl h1
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  unfold Compiler.attrHint
  split <;> rename_i heq <;> rw [heq] at this <;> exact this

/-! ### Booleans decided by the typing -/

theorem dead_everywhere_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {r} (h : cedarc_kernel.compiler.dead_everywhere m = ok r) : r = m'.deadEverywhere := by
  unfold cedarc_kernel.compiler.dead_everywhere at h
  obtain ⟨xs, hxs, h1⟩ := bind_eq_ok h
  have hx := anns_rel hm hxs
  have hlen := List.Forall₂.length_eq hx
  exact all_idx_rel m'.anns Option.isNone (cedarc_kernel.compiler.dead_everywhere_loop xs) (by
    intro i r h
    rw [cedarc_kernel.compiler.dead_everywhere_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < m'.anns.length := by omega
      have ec := hx.get hi hil
      simp only [List.get_eq_getElem] at ec
      refine Or.inl ⟨hil, ?_⟩
      split at h1
      · rename_i heq; rw [heq] at ec
        rcases hB : m'.anns[i.val] with _ | _ <;> rw [hB] at ec <;> simp only [RAnn] at ec
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inr ⟨rfl, i1, add1_eq_ok hi1, h2⟩
      · rename_i heq; rw [heq] at ec
        rcases hB : m'.anns[i.val] with _ | _ <;> rw [hB] at ec <;> simp only [RAnn] at ec
        simp only [Result.ok.injEq] at h1; exact Or.inl ⟨rfl, h1.symm⟩
      · rename_i heq; rw [heq] at ec
        rcases hB : m'.anns[i.val] with _ | _ <;> rw [hB] at ec <;> simp only [RAnn] at ec
        simp only [Result.ok.injEq] at h1; exact Or.inl ⟨rfl, h1.symm⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h1

theorem ann_is_rel (b : Bool) {a : cedarc_kernel.types.Ann} {a' : Merged.Ann} (ha : RAnn a a') {r}
    (h : cedarc_kernel.compiler.ann_is b a = ok r) : r = Compiler.annIs b a' := by
  unfold cedarc_kernel.compiler.ann_is at h
  cases a with
  | Dead =>
    cases a' with
    | none => simp only [Result.ok.injEq] at h; subst h; rfl
    | some e => simp [RAnn] at ha
  | Error =>
    rcases a' with _ | (_ | _) <;> simp only [RAnn] at ha
    simp only [Result.ok.injEq] at h; subst h; rfl
  | Typed s =>
    rcases a' with _ | (_ | s') <;> simp only [RAnn] at ha
    obtain ⟨hty, hsafe, -⟩ := ha
    rcases s with ⟨ty, safe, _, _⟩
    rcases s' with ⟨ty', safe', _, _⟩
    simp only [deref_bind] at h
    simp only at hty hsafe h; subst hsafe
    simp only [Compiler.annIs]
    cases safe
    · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h; subst h; simp
    · simp only [↓reduceIte] at h
      cases ty <;> cases ty' <;> simp only [RTy] at hty <;> simp only [Result.ok.injEq] at h <;>
        try (subst h; simp)
      rename_i bt bt'
      subst hty
      cases bt <;> simp only [Result.ok.injEq] at h <;> subst h <;> cases b <;> simp [absBT]

theorem all_ann_is_rel (b : Bool) {xs : alloc.vec.Vec cedarc_kernel.types.Ann} {L : List Merged.Ann}
    (hx : RAnns xs L) {r} (h : cedarc_kernel.compiler.all_ann_is b xs = ok r) :
    r = L.all (Compiler.annIs b) := by
  have hlen := List.Forall₂.length_eq hx
  exact all_idx_rel L (Compiler.annIs b) (cedarc_kernel.compiler.all_ann_is_loop b xs) (by
    intro i r h
    rw [cedarc_kernel.compiler.all_ann_is_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      have hil : i.val < L.length := by omega
      have ec := hx.get hi hil
      simp only [List.get_eq_getElem] at ec
      have e := ann_is_rel b ec hb1
      refine Or.inl ⟨hil, ?_⟩
      split at h2
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        exact Or.inr ⟨by simp_all, i1, add1_eq_ok hi1, h3⟩
      · simp only [Result.ok.injEq] at h2
        exact Or.inl ⟨by simp_all, h2.symm⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) h

theorem fold_b_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.fold_b m = ok r) : r = Compiler.foldB m' := by
  unfold cedarc_kernel.compiler.fold_b at h
  obtain ⟨xs, hxs, h1⟩ := bind_eq_ok h
  have hx := anns_rel hm hxs
  obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
  rw [all_ann_is_rel true hx hb] at h2
  unfold Compiler.foldB
  split at h2
  · rename_i e; simp only [Result.ok.injEq] at h2; subst h2; simp [e]
  · rename_i e
    obtain ⟨b1, hb1, h3⟩ := bind_eq_ok h2
    rw [all_ann_is_rel false hx hb1] at h3
    simp only [Bool.not_eq_true] at e
    split at h3
    · rename_i e'; simp only [Result.ok.injEq] at h3; subst h3; simp [e, e']
    · rename_i e'; simp only [Result.ok.injEq] at h3; subst h3
      simp only [Bool.not_eq_true] at e'; simp [e, e']

theorem fold_b_is_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') (b : Bool)
    {r} (h : cedarc_kernel.compiler.fold_b_is m b = ok r) : r = (Compiler.foldB m' == some b) := by
  unfold cedarc_kernel.compiler.fold_b_is at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  rw [← fold_b_rel hm ho]
  cases o with
  | none => simp only [Result.ok.injEq] at h1; subst h1; rfl
  | some x => simp only [Result.ok.injEq] at h1; subst h1; cases x <;> cases b <;> rfl

theorem is_true_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.is_true m = ok r) : r = Compiler.isTrue m' := by
  unfold cedarc_kernel.compiler.is_true at h
  have hf := fun r h => fold_b_is_rel hm true (r := r) h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;>
    try (simp only [Compiler.isTrue]; exact hf _ h)
  rename_i p a p' a'
  obtain ⟨hp, -⟩ := hm
  cases p <;> cases p' <;> simp only [RPrim] at hp <;> try (simp only [Compiler.isTrue]; exact hf _ h)
  rename_i b b'; subst hp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte] at h; simp only [Compiler.isTrue]; exact hf _ h
  · simp only [↓reduceIte, Result.ok.injEq] at h; subst h; rfl

theorem is_false_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.is_false m = ok r) : r = Compiler.isFalse m' := by
  unfold cedarc_kernel.compiler.is_false at h
  have hf := fun r h => fold_b_is_rel hm false (r := r) h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;>
    try (simp only [Compiler.isFalse]; exact hf _ h)
  rename_i p a p' a'
  obtain ⟨hp, -⟩ := hm
  cases p <;> cases p' <;> simp only [RPrim] at hp <;> try (simp only [Compiler.isFalse]; exact hf _ h)
  rename_i b b'; subst hp
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at h; subst h; rfl
  · simp only [↓reduceIte] at h; simp only [Compiler.isFalse]; exact hf _ h

theorem worth_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.worth m = ok r) : r = Compiler.worth m' := by
  unfold cedarc_kernel.compiler.worth at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp only [Result.ok.injEq] at h <;>
    subst h <;> rfl

/-! ### Jumping code -/

/-- The instruction of a slot with target `l`. -/
def slotI (l : Nat) : Compiler.Slot → Cedarx.Instr
  | .ins i => i
  | .jf => .jmpIfFalse l
  | .jt => .jmpIfTrue l

theorem fill_eq_map (l : Nat) : ∀ xs, Compiler.fill l xs = xs.map (slotI l)
  | [] => rfl
  | .ins _ :: xs | .jf :: xs | .jt :: xs => by simp [Compiler.fill, slotI, fill_eq_map l xs]

theorem fill_rel {l : Usize} {xs : alloc.vec.Vec cedarc_kernel.compiler.Slot} {L : List Compiler.Slot}
    (hx : List.Forall₂ RSlot xs.val L) {v} (h : cedarc_kernel.compiler.fill l xs = ok v) :
    List.Forall₂ RInstr v.val (Compiler.fill l.val L) := by
  have hlen := hx.length_eq
  have := map_loop xs.val.length (fun j y => ∃ hj : j < L.length, RInstr y (slotI l.val L[j]))
    (cedarc_kernel.compiler.fill_loop l xs) (by
      intro out i r h
      rw [cedarc_kernel.compiler.fill_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨s, hs, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hs
        obtain ⟨out1, ho, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        have hil : i.val < L.length := by omega
        have ec := hx.get hi hil
        simp only [List.get_eq_getElem] at ec
        refine Or.inl ⟨hi, ?_⟩
        split at ho
        · rename_i x heq; rw [heq] at ec
          rcases hB : L[i.val] with x' | _ | _ <;> rw [hB] at ec <;> simp only [RSlot] at ec
          obtain ⟨x2, hx', ho'⟩ := bind_eq_ok ho
          rw [clone_instr_ok _ _ hx'] at ho'
          exact ⟨_, out1, i1, ⟨hil, by rw [hB]; exact ec⟩, push_eq_ok ho', add1_eq_ok hi1, h3⟩
        · rename_i heq; rw [heq] at ec
          rcases hB : L[i.val] with x' | _ | _ <;> rw [hB] at ec <;> simp only [RSlot] at ec
          exact ⟨_, out1, i1, ⟨hil, by rw [hB]; simp [RInstr, slotI]⟩, push_eq_ok ho, add1_eq_ok hi1, h3⟩
        · rename_i heq; rw [heq] at ec
          rcases hB : L[i.val] with x' | _ | _ <;> rw [hB] at ec <;> simp only [RSlot] at ec
          exact ⟨_, out1, i1, ⟨hil, by rw [hB]; simp [RInstr, slotI]⟩, push_eq_ok ho, add1_eq_ok hi1, h3⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize v h
  obtain ⟨ys, hv, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hv
  rw [hv, fill_eq_map, List.forall₂_map_right_iff]
  rw [hlen] at hf
  rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at hf
  exact map_loop_forall₂ (Q := fun j y => ∃ hj : j < L.length, RInstr y (slotI l.val L[j]))
    (R := fun y s => RInstr y (slotI l.val s)) hf (fun j hj y hq => hq.2)

/-! ### The expression of a merged typing -/

/-- A loop `out.push (g a[i])` for `i` from `0`, where `g a[j]` is related to `F l[j]`, computes
    a vector related to `l.map F`. -/
theorem map_vec_rel {α β γ δ : Type} (a : alloc.vec.Vec α) (l : List γ) (hl : a.val.length = l.length)
    (g : α → Aeneas.Std.Result β) (R : β → δ → Prop) (F : γ → δ)
    (hg : ∀ j (h : j < a.val.length) (h' : j < l.length) y, g a.val[j] = ok y → R y (F l[j]))
    (L : alloc.vec.Vec β → Usize → Aeneas.Std.Result (alloc.vec.Vec β))
    (hL : ∀ out i, L out i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← g x
        let out1 ← alloc.vec.Vec.push out y
        let i1 ← i + 1#usize
        L out1 i1) else ok out) :
    ∀ r, L (alloc.vec.Vec.new β) 0#usize = ok r → List.Forall₂ R r.val (l.map F) := by
  intro r h
  have := map_loop a.val.length (fun j y => ∃ h : j < l.length, R y (F l[j])) L (by
    intro out i r h
    rw [hL] at h
    split at h
    · obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      obtain ⟨hlt, rfl⟩ := index_eq_ok hx
      exact Or.inl ⟨hlt, y, out1, i1, ⟨by omega, hg _ hlt (by omega) y hy⟩,
        push_eq_ok ho, add1_eq_ok hi1, h4⟩
    · rename_i hi; rw [usize_lt_len] at hi
      simp only [Result.ok.injEq] at h
      exact Or.inr ⟨by omega, h.symm⟩) _ _ r h
  obtain ⟨ys, hr, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hr
  rw [hr, List.forall₂_map_right_iff]
  rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero, hl] at hf
  exact map_loop_forall₂ (Q := fun j y => ∃ h : j < l.length, R y (F l[j]))
    (R := fun y s => R y (F s)) hf (fun j hj y hq => hq.2)

theorem RMExprs_iff : ∀ (l : List cedarc_kernel.types.MTypedExpr) (l' : List Merged.MTypedExpr),
    RMExprs l l' ↔ List.Forall₂ RMExpr l l'
  | [], [] => by simp [RMExprs]
  | [], _ :: _ => by simp [RMExprs]
  | _ :: _, [] => by simp [RMExprs]
  | x :: xs, x' :: xs' => by simp only [RMExprs, List.forall₂_cons, RMExprs_iff xs xs']

def RAttrMExpr (p : alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr) (p' : Attr × Merged.MTypedExpr) : Prop :=
  RStr p.1 p'.1 ∧ RMExpr p.2 p'.2

theorem RAttrMExprs_iff : ∀ (l : List (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr))
    (l' : List (Attr × Merged.MTypedExpr)), RAttrMExprs l l' ↔ List.Forall₂ RAttrMExpr l l'
  | [], [] => by simp [RAttrMExprs]
  | [], _ :: _ => by simp [RAttrMExprs]
  | _ :: _, [] => by simp [RAttrMExprs]
  | (a, x) :: xs, (a', x') :: xs' => by
    simp only [RAttrMExprs, List.forall₂_cons, RAttrMExpr, RAttrMExprs_iff xs xs', and_assoc]

theorem untypedList_eq : ∀ (l : List Merged.MTypedExpr), Merged.MTypedExpr.untypedList l = l.map Merged.MTypedExpr.untyped
  | [] => rfl
  | x :: xs => by simp [Merged.MTypedExpr.untypedList, untypedList_eq xs]

theorem untypedRec_eq : ∀ (l : List (Attr × Merged.MTypedExpr)),
    Merged.MTypedExpr.untypedRec l = l.map (fun p => (p.1, Merged.MTypedExpr.untyped p.2))
  | [] => rfl
  | (a, x) :: xs => by simp [Merged.MTypedExpr.untypedRec, untypedRec_eq xs]

section
open Aeneas.Data.ListN

/-! A size of a Rust `MTypedExpr`, for the recursion through `Vec MTypedExpr` and
`Vec (Vec U8 × MTypedExpr)`. -/

mutual
def msz : cedarc_kernel.types.MTypedExpr → Nat
  | .Lit _ _ | .Var _ _ => 0
  | .Ite a b c _ => msz a + msz b + msz c + 1
  | .And a b _ | .Or a b _ | .BinaryApp _ a b _ => msz a + msz b + 1
  | .UnaryApp _ a _ | .GetAttr a _ _ | .HasAttr a _ _ | .ExtHasAttr a _ _ _ => msz a + 1
  | .Set xs _ | .Call _ xs _ => mvsz xs + 1
  | .Record axs _ => mavsz axs + 1
def mvsz : alloc.vec.Vec cedarc_kernel.types.MTypedExpr → Nat
  | ⟨s⟩ => mssz s
def mssz : Slice cedarc_kernel.types.MTypedExpr → Nat
  | ⟨_, l, _⟩ => mlsz l
def mlsz : {n : Nat} → ListN cedarc_kernel.types.MTypedExpr n → Nat
  | _, .nil => 0
  | _, .cons x l => msz x + mlsz l + 1
def mavsz : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr) → Nat
  | ⟨s⟩ => massz s
def massz : Slice (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr) → Nat
  | ⟨_, l, _⟩ => malsz l
def malsz : {n : Nat} → ListN (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr) n → Nat
  | _, .nil => 0
  | _, .cons (_, x) l => msz x + malsz l + 1
end

theorem mlsz_get : ∀ {n} (l : ListN cedarc_kernel.types.MTypedExpr n) (j : Nat) (h : j < l.toList.length),
    msz l.toList[j] < mlsz l
  | _, .nil, _, h => by simp [ListN.toList] at h
  | _, .cons x l, 0, _ => by simp [ListN.toList, mlsz]
  | _, .cons x l, j + 1, h => by
    have := mlsz_get l j (by simpa [ListN.toList] using h)
    simp [ListN.toList, mlsz]; omega

theorem malsz_get : ∀ {n} (l : ListN (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr) n) (j : Nat)
    (h : j < l.toList.length), msz l.toList[j].2 < malsz l
  | _, .nil, _, h => by simp [ListN.toList] at h
  | _, .cons (_, x) l, 0, _ => by simp [ListN.toList, malsz]
  | _, .cons p l, j + 1, h => by
    have := malsz_get l j (by simpa [ListN.toList] using h)
    obtain ⟨_, _⟩ := p
    simp [ListN.toList, malsz]; omega

theorem mvsz_get (xs : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (j : Nat) (h : j < xs.val.length) :
    msz xs.val[j] < mvsz xs := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact mlsz_get l j h

theorem mavsz_get (xs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr)) (j : Nat)
    (h : j < xs.val.length) : msz xs.val[j].2 < mavsz xs := by
  obtain ⟨⟨n, l, b⟩⟩ := xs
  exact malsz_get l j h

end

open cedarc_kernel.compiler in
theorem untyped_rel_n : ∀ (n : Nat) (m : cedarc_kernel.types.MTypedExpr), msz m < n →
    ∀ {m' : Merged.MTypedExpr}, RMExpr m m' → ∀ {r}, untyped m = ok r → RExpr r (Merged.MTypedExpr.untyped m')
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, m, hn, m', hm, r, h => by
    rw [untyped.eq_def] at h
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (xs' : List Merged.MTypedExpr),
        mvsz xs < n + 1 → RMExprs xs.val xs' → ∀ {v}, untyped_list xs = ok v →
        RExprs v.val (Merged.MTypedExpr.untypedList xs') := by
      intro xs xs' hs hx v hv
      rw [RMExprs_iff] at hx
      rw [RExprs_iff, untypedList_eq]
      rw [untyped_list.eq_1] at hv
      exact map_vec_rel xs xs' hx.length_eq untyped RExpr Merged.MTypedExpr.untyped
        (fun j hj hj' y hy => untyped_rel_n n _ (by have := mvsz_get xs j hj; omega)
          (by have := hx.get hj hj'; simpa using this) hy)
        (untyped_list_loop xs) (fun out i => by rw [untyped_list_loop.eq_1]) v hv
    cases m with
    | Lit p a =>
      cases m' <;> simp only [RMExpr] at hm
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [Merged.MTypedExpr.untyped, RExpr]; rw [clone_prim_ok _ _ hv]; exact hm.1
    | Var v a =>
      cases m' <;> simp only [RMExpr] at hm
      obtain ⟨w, hw, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      simp only [Merged.MTypedExpr.untyped, RExpr]; rw [clone_var_ok _ _ hw]; exact hm.1
    | Ite x y z a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      obtain ⟨e2, he2, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      exact ⟨untyped_rel_n n x (by omega) hm.1 he, untyped_rel_n n y (by omega) hm.2.1 he1,
        untyped_rel_n n z (by omega) hm.2.2.1 he2⟩
    | And x y a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      exact ⟨untyped_rel_n n x (by omega) hm.1 he, untyped_rel_n n y (by omega) hm.2.1 he1⟩
    | Or x y a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨e1, he1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      exact ⟨untyped_rel_n n x (by omega) hm.1 he, untyped_rel_n n y (by omega) hm.2.1 he1⟩
    | UnaryApp o x a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_unary_op_ok _ _ ho]
      exact ⟨hm.1, untyped_rel_n n x (by omega) hm.2.1 he⟩
    | BinaryApp o x y a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
      obtain ⟨e, he, h2⟩ := bind_eq_ok h1
      obtain ⟨e1, he1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_binary_op_ok _ _ ho]
      exact ⟨hm.1, untyped_rel_n n x (by omega) hm.2.1 he, untyped_rel_n n y (by omega) hm.2.2.1 he1⟩
    | GetAttr x s a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_bytes_ok _ _ hv]
      exact ⟨untyped_rel_n n x (by omega) hm.1 he, hm.2.1⟩
    | HasAttr x s a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_bytes_ok _ _ hv]
      exact ⟨untyped_rel_n n x (by omega) hm.1 he, hm.2.1⟩
    | ExtHasAttr x s l a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      try simp only [deref_bind, rc_new_bind, rc_clone_bind] at h
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq] at h3; subst h3
      rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv1]
      exact ⟨untyped_rel_n n x (by omega) hm.1 he, hm.2.1, hm.2.2.1⟩
    | Set xs a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      exact hlist xs _ (by omega) hm.1 hv
    | Call f xs a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      obtain ⟨f1, hf, h1⟩ := bind_eq_ok h
      obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_ext_fun_ok _ _ hf]
      exact ⟨hm.1, hlist xs _ (by omega) hm.2.1 hv⟩
    | Record axs a =>
      cases m' <;> simp only [RMExpr] at hm
      simp only [msz] at hn
      rename_i axs' a'
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      have hx := (RAttrMExprs_iff _ _).mp hm.1
      simp only [Merged.MTypedExpr.untyped, RExpr]
      rw [RAttrExprs_iff, untypedRec_eq]
      rw [untyped_rec.eq_1] at hv
      exact map_vec_rel axs axs' hx.length_eq
        (fun p => do
          let v1 ← cedarc_kernel.clone.clone_bytes p.1
          let e1 ← untyped p.2
          ok (v1, e1)) RAttrExpr (fun p => (p.1, Merged.MTypedExpr.untyped p.2))
        (fun j hj hj' y hy => by
          obtain ⟨w, hw, h1⟩ := bind_eq_ok hy
          obtain ⟨e, he, h2⟩ := bind_eq_ok h1
          simp only [Result.ok.injEq] at h2; subst h2
          have hs := mavsz_get axs j hj
          have ec := hx.get hj hj'
          simp only [List.get_eq_getElem] at ec
          rw [clone_bytes_ok _ _ hw]
          exact ⟨ec.1, untyped_rel_n n _ (by omega) ec.2 he⟩)
        (untyped_rec_loop axs)
        (fun out i => by
          rw [untyped_rec_loop.eq_1]
          split
          · congr 1; funext p; obtain ⟨_, _⟩ := p; simp
          · rfl) v hv

theorem untyped_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.untyped m = ok r) : RExpr r (Merged.MTypedExpr.untyped m') :=
  untyped_rel_n (msz m + 1) m (by omega) hm h

/-! ### Shared values -/

/-! ### Equality of `MTypedExpr`s -/

/-- The constructor of an `MTypedExpr`, as `ectorR` (`Eq.lean`) of an `Expr`. -/
def mctorR : cedarc_kernel.types.MTypedExpr → Nat
  | .Lit .. => 0 | .Var .. => 1 | .Ite .. => 2 | .And .. => 3 | .Or .. => 4 | .UnaryApp .. => 5
  | .BinaryApp .. => 6 | .GetAttr .. => 7 | .HasAttr .. => 8 | .ExtHasAttr .. => 9 | .Set .. => 10
  | .Record .. => 11 | .Call .. => 12

theorem RMExpr_ctor {a : cedarc_kernel.types.MTypedExpr} {a' : Merged.MTypedExpr} (h : RMExpr a a') :
    mctorR a = ectorL (Merged.MTypedExpr.untyped a') := by
  cases a <;> cases a' <;> simp only [RMExpr] at h <;> simp [mctorR, ectorL, Merged.MTypedExpr.untyped]

theorem mexpr_ne_of_ctor {a b : cedarc_kernel.types.MTypedExpr} {a' b' : Merged.MTypedExpr} (ha : RMExpr a a')
    (hb : RMExpr b b') (hne : mctorR a ≠ mctorR b) :
    false = decide (Merged.MTypedExpr.untyped a' = Merged.MTypedExpr.untyped b') := by
  rw [RMExpr_ctor ha, RMExpr_ctor hb] at hne
  exact (decide_eq_false (fun e => hne (by rw [e]))).symm

open cedarc_kernel.compiler in
theorem mexpr_eq_rel_n : ∀ (n : Nat) (a : cedarc_kernel.types.MTypedExpr), msz a < n →
    ∀ (b : cedarc_kernel.types.MTypedExpr) (a' b' : Merged.MTypedExpr), RMExpr a a' → RMExpr b b' →
    ∀ r, mexpr_eq a b = ok r → r = decide (Merged.MTypedExpr.untyped a' = Merged.MTypedExpr.untyped b')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, a, hn, b, a', b', ha, hb, r, h => by
    have hlist : ∀ (xs ys : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (xs' ys' : List Merged.MTypedExpr),
        mvsz xs < n + 1 → RMExprs xs.val xs' → RMExprs ys.val ys' → ∀ {c}, mexprs_eq xs ys = ok c →
        c = decide (Merged.MTypedExpr.untypedList xs' = Merged.MTypedExpr.untypedList ys') := by
      intro xs ys xs' ys' hs hx hy c hc
      rw [RMExprs_iff] at hx hy
      rw [untypedList_eq, untypedList_eq]
      rw [mexprs_eq.eq_1] at hc
      refine vec_eq_rel (R := fun x e => ∃ x', RMExpr x x' ∧ Merged.MTypedExpr.untyped x' = e)
        (List.forall₂_map_right_iff.mpr (hx.imp fun _ _ h => ⟨_, h, rfl⟩))
        (List.forall₂_map_right_iff.mpr (hy.imp fun _ _ h => ⟨_, h, rfl⟩))
        mexpr_eq (fun j hj hj' c hc => ?_) (mexprs_eq_loop xs ys)
        (fun i => by rw [mexprs_eq_loop.eq_1]) hc
      have hj1 : j < xs'.length := hx.length_eq ▸ hj
      have hj2 : j < ys'.length := hy.length_eq ▸ hj'
      have ea := hx.get hj hj1
      have eb := hy.get hj' hj2
      simp only [List.get_eq_getElem] at ea eb
      have := mvsz_get xs j hj
      rw [mexpr_eq_rel_n n _ (by omega) _ _ _ ea eb c hc, List.getElem?_map, List.getElem?_map,
        List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
      simp
    rw [mexpr_eq.eq_def] at h
    cases a <;> cases b <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; exact mexpr_ne_of_ctor ha hb (by simp [mctorR])))
    all_goals (cases a' <;> simp only [RMExpr] at ha)
    all_goals (cases b' <;> simp only [RMExpr] at hb)
    all_goals simp only [msz] at hn
    all_goals simp only [Merged.MTypedExpr.untyped]
    · rw [prim_eq_rel ha.1 hb.1 h]; simp
    · rw [var_eq_ok _ _ h, ha.1, hb.1]; simp
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.1 hb.2.1 c2 hc2
        split at h2
        · have e3 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.2.1 hb.2.2.1 r h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.1 hb.2.1 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.1 hb.2.1 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := unary_op_eq_rel ha.1 hb.1 hc1
      split at h1
      · have e2 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.1 hb.2.1 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := binary_op_eq_ok _ _ hc1
      rw [ha.1, hb.1] at e1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.1 hb.2.1 c2 hc2
        split at h2
        · have e3 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.2.1 hb.2.2.1 r h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := bytes_eq_rel ha.2.1 hb.2.1 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := bytes_eq_rel ha.2.1 hb.2.1 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := bytes_eq_rel ha.2.1 hb.2.1 hc2
        split at h2
        · have e3 := path_eq_rel ha.2.2.1 hb.2.2.1 h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rw [hlist _ _ _ _ (by omega) ha.1 hb.1 h]; simp
    · rename_i xs _ ys _ xs' _ ys' _
      have hx := (RAttrMExprs_iff _ _).mp ha.1
      have hy := (RAttrMExprs_iff _ _).mp hb.1
      rw [attr_mexprs_eq.eq_1] at h
      have := vec_eq_rel (R := fun p q => ∃ p', RAttrMExpr p p' ∧ (p'.1, Merged.MTypedExpr.untyped p'.2) = q)
        (List.forall₂_map_right_iff.mpr (hx.imp fun _ _ h => ⟨_, h, rfl⟩))
        (List.forall₂_map_right_iff.mpr (hy.imp fun _ _ h => ⟨_, h, rfl⟩))
        attr_mexpr_eq (fun j hj hj' c hc => by
          have hj1 : j < xs'.length := hx.length_eq ▸ hj
          have hj2 : j < ys'.length := hy.length_eq ▸ hj'
          have ea := hx.get hj hj1
          have eb := hy.get hj' hj2
          simp only [List.get_eq_getElem] at ea eb
          have := mavsz_get xs j hj
          rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hj1,
            List.getElem?_eq_getElem hj2]
          revert ea eb hc this
          generalize xs.val[j] = p; generalize ys.val[j] = q
          generalize xs'[j] = p'; generalize ys'[j] = q'
          obtain ⟨v, e⟩ := p; obtain ⟨w, f⟩ := q; obtain ⟨v', e'⟩ := p'; obtain ⟨w', f'⟩ := q'
          intro hc ea eb hsz
          rw [attr_mexpr_eq.eq_1] at hc
          obtain ⟨c1, hc1, h1⟩ := bind_eq_ok hc
          have e1 := bytes_eq_rel ea.1 eb.1 hc1
          split at h1
          · have e2 := mexpr_eq_rel_n n _ (by simp only at hsz ⊢; omega) _ _ _ ea.2 eb.2 c h1
            subst e1 e2; simp_all
          · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all)
        (attr_mexprs_eq_loop xs ys) (fun i => by rw [attr_mexprs_eq_loop.eq_1]) h
      rw [this]; simp [untypedRec_eq]
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := ext_fun_eq_ok _ _ hc1
      rw [ha.1, hb.1] at e1
      split at h1
      · have e2 := hlist _ _ _ _ (by omega) ha.2.1 hb.2.1 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all

theorem mexpr_eq_rel {a b : cedarc_kernel.types.MTypedExpr} {a' b' : Merged.MTypedExpr} (ha : RMExpr a a')
    (hb : RMExpr b b') {r : Bool} (h : cedarc_kernel.compiler.mexpr_eq a b = ok r) :
    r = decide (Merged.MTypedExpr.untyped a' = Merged.MTypedExpr.untyped b') :=
  mexpr_eq_rel_n (msz a + 1) a (by omega) b a' b' ha hb r h

/-- `vec_eq_rel` for two vectors of different element types. -/
theorem vec_eq_rel_het {α α' β : Type} [DecidableEq β] {R : α → β → Prop} {R' : α' → β → Prop}
    {a : alloc.vec.Vec α} {b : alloc.vec.Vec α'} {l m : List β}
    (ha : List.Forall₂ R a.val l) (hb : List.Forall₂ R' b.val m)
    (t : α → α' → Aeneas.Std.Result Bool)
    (ht : ∀ j (hj : j < a.val.length) (hj' : j < b.val.length) c, t a.val[j] b.val[j] = ok c →
      (c = true ↔ l[j]? = m[j]?))
    (L : Usize → Aeneas.Std.Result Bool)
    (hL : ∀ i, L i = if i < alloc.vec.Vec.len a then (do
        let x ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) a i
        let y ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α') b i
        let c ← t x y
        if c then (do let i1 ← i + 1#usize; L i1) else ok false) else ok true)
    {r : Bool}
    (h : (if (alloc.vec.Vec.len a != alloc.vec.Vec.len b) = true then ok false else L 0#usize) = ok r) :
    r = decide (l = m) := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [false_eq_decide_iff]; intro e; subst e; exact hne (by omega)
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => l[j]? = m[j]?) L (by
      intro i r h
      rw [hL] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨c, hc, h3⟩ := bind_eq_ok h2
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨hlt', rfl⟩ := index_eq_ok hy
        have e := ht _ hi hlt' c hc
        refine Or.inl ⟨hi, ?_⟩
        split at h3
        · rename_i hc'
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          exact Or.inr ⟨e.mp hc', i1, add1_eq_ok hi1, h4⟩
        · rename_i hc'
          simp only [Result.ok.injEq] at h3; subst h3
          exact Or.inl ⟨fun h => hc' (e.mpr h), rfl⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    have : r = true ↔ l = m := by
      rw [this, list_eq_iff l m]; simp [← hla, ← hlb, hl]
    rw [Bool.eq_iff_iff, decide_eq_true_iff]; exact this

theorem expr_ne_of_mctor {a : cedarc_kernel.types.Expr} {b : cedarc_kernel.types.MTypedExpr} {a' : Expr}
    {b' : Merged.MTypedExpr} (ha : RExpr a a') (hb : RMExpr b b') (hne : ectorR a ≠ mctorR b) :
    false = decide (a' = Merged.MTypedExpr.untyped b') := by
  rw [RExpr_ector ha, RMExpr_ctor hb] at hne
  exact (decide_eq_false (fun e => hne (by rw [e]))).symm

open cedarc_kernel.compiler in
theorem expr_mexpr_eq_rel_n : ∀ (n : Nat) (b : cedarc_kernel.types.MTypedExpr), msz b < n →
    ∀ (a : cedarc_kernel.types.Expr) (a' : Expr) (b' : Merged.MTypedExpr), RExpr a a' → RMExpr b b' →
    ∀ r, expr_mexpr_eq a b = ok r → r = decide (a' = Merged.MTypedExpr.untyped b')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, b, hn, a, a', b', ha, hb, r, h => by
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (ys : alloc.vec.Vec cedarc_kernel.types.MTypedExpr)
        (xs' : List Expr) (ys' : List Merged.MTypedExpr),
        mvsz ys < n + 1 → RExprs xs.val xs' → RMExprs ys.val ys' → ∀ {c}, exprs_mexprs_eq xs ys = ok c →
        c = decide (xs' = Merged.MTypedExpr.untypedList ys') := by
      intro xs ys xs' ys' hs hx hy c hc
      rw [RExprs_iff] at hx
      rw [RMExprs_iff] at hy
      rw [untypedList_eq]
      rw [exprs_mexprs_eq.eq_1] at hc
      refine vec_eq_rel_het (R := RExpr) (R' := fun x e => ∃ x', RMExpr x x' ∧ Merged.MTypedExpr.untyped x' = e)
        hx (List.forall₂_map_right_iff.mpr (hy.imp fun _ _ h => ⟨_, h, rfl⟩))
        expr_mexpr_eq (fun j hj hj' c hc => ?_) (exprs_mexprs_eq_loop xs ys)
        (fun i => by rw [exprs_mexprs_eq_loop.eq_1]) hc
      have hj1 : j < xs'.length := hx.length_eq ▸ hj
      have hj2 : j < ys'.length := hy.length_eq ▸ hj'
      have ea := hx.get hj hj1
      have eb := hy.get hj' hj2
      simp only [List.get_eq_getElem] at ea eb
      have := mvsz_get ys j hj'
      rw [expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ea eb c hc, List.getElem?_map,
        List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
      simp
    rw [expr_mexpr_eq.eq_def] at h
    cases a <;> cases b <;> dsimp only at h <;>
      (try (simp only [Result.ok.injEq] at h; subst h; exact expr_ne_of_mctor ha hb (by simp [ectorR, mctorR])))
    all_goals (cases a' <;> simp only [RExpr] at ha)
    all_goals (cases b' <;> simp only [RMExpr] at hb)
    all_goals simp only [msz] at hn
    all_goals simp only [Merged.MTypedExpr.untyped]
    all_goals (try simp only [deref_bind] at h)
    · rw [prim_eq_rel ha hb.1 h]; simp
    · rw [var_eq_ok _ _ h, ha, hb.1]; simp
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.1 hb.2.1 c2 hc2
        split at h2
        · have e3 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.2 hb.2.2.1 r h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2 hb.2.1 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2 hb.2.1 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := unary_op_eq_rel ha.1 hb.1 hc1
      split at h1
      · have e2 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2 hb.2.1 r h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := binary_op_eq_ok _ _ hc1
      rw [ha.1, hb.1] at e1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.1 hb.2.1 c2 hc2
        split at h2
        · have e3 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.2.2 hb.2.2.1 r h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := bytes_eq_rel ha.2 hb.2.1 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · have e2 := bytes_eq_rel ha.2 hb.2.1 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := expr_mexpr_eq_rel_n n _ (by omega) _ _ _ ha.1 hb.1 c1 hc1
      split at h1
      · obtain ⟨c2, hc2, h2⟩ := bind_eq_ok h1
        have e2 := bytes_eq_rel ha.2.1 hb.2.1 hc2
        split at h2
        · have e3 := path_eq_rel ha.2.2 hb.2.2.1 h2
          subst e1 e2 e3; simp_all
        · simp only [Result.ok.injEq] at h2; subst h2 e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
    · rw [hlist _ _ _ _ (by omega) ha hb.1 h]; simp
    · rename_i xs ys _ xs' ys' _
      have hx := (RAttrExprs_iff _ _).mp ha
      have hy := (RAttrMExprs_iff _ _).mp hb.1
      rw [attr_exprs_mexprs_eq.eq_1] at h
      have := vec_eq_rel_het (R := RAttrExpr)
        (R' := fun p q => ∃ p', RAttrMExpr p p' ∧ (p'.1, Merged.MTypedExpr.untyped p'.2) = q)
        hx (List.forall₂_map_right_iff.mpr (hy.imp fun _ _ h => ⟨_, h, rfl⟩))
        attr_expr_mexpr_eq (fun j hj hj' c hc => by
          have hj1 : j < xs'.length := hx.length_eq ▸ hj
          have hj2 : j < ys'.length := hy.length_eq ▸ hj'
          have ea := hx.get hj hj1
          have eb := hy.get hj' hj2
          simp only [List.get_eq_getElem] at ea eb
          have := mavsz_get ys j hj'
          rw [List.getElem?_map, List.getElem?_eq_getElem hj1, List.getElem?_eq_getElem hj2]
          revert ea eb hc this
          generalize xs.val[j] = p; generalize ys.val[j] = q
          generalize xs'[j] = p'; generalize ys'[j] = q'
          obtain ⟨v, e⟩ := p; obtain ⟨w, f⟩ := q; obtain ⟨v', e'⟩ := p'; obtain ⟨w', f'⟩ := q'
          intro hc ea eb hsz
          rw [attr_expr_mexpr_eq.eq_1] at hc
          obtain ⟨c1, hc1, h1⟩ := bind_eq_ok hc
          have e1 := bytes_eq_rel ea.1 eb.1 hc1
          split at h1
          · have e2 := expr_mexpr_eq_rel_n n _ (by simp only at hsz ⊢; omega) _ _ _ ea.2 eb.2 c h1
            subst e1 e2; simp_all
          · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all)
        (attr_exprs_mexprs_eq_loop xs ys) (fun i => by rw [attr_exprs_mexprs_eq_loop.eq_1]) h
      rw [this]; simp [untypedRec_eq]
    · obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
      have e1 := ext_fun_eq_ok _ _ hc1
      rw [ha.1, hb.1] at e1
      split at h1
      · have e2 := hlist _ _ _ _ (by omega) ha.2 hb.2.1 h1
        subst e1 e2; simp_all
      · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all

theorem expr_mexpr_eq_rel {a : cedarc_kernel.types.Expr} {b : cedarc_kernel.types.MTypedExpr} {a' : Expr}
    {b' : Merged.MTypedExpr} (ha : RExpr a a') (hb : RMExpr b b') {r : Bool}
    (h : cedarc_kernel.compiler.expr_mexpr_eq a b = ok r) :
    r = decide (a' = Merged.MTypedExpr.untyped b') :=
  expr_mexpr_eq_rel_n (msz b + 1) b (by omega) a a' b' ha hb r h

theorem add_nat_ok {a b : Usize} {r} (h : cedarc_kernel.compiler.add_nat a b = ok r) :
    (∃ n : Usize, r = .Ok n ∧ n.val = a.val + b.val) ∨ r = .Err .Overflow := by
  unfold cedarc_kernel.compiler.add_nat at h
  have := Usize.checked_add_bv_spec a b
  cases hc : Usize.checked_add a b <;> simp [hc, lift] at h this
  · right; exact h.symm
  · left; exact ⟨_, h.symm, this.2.1⟩

theorem shift_loop_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') :
    ∀ (n : Nat) (out : alloc.vec.Vec cedarc_kernel.compiler.Shared) (i : Usize) r,
      ctx.val.length - i.val = n → i.val ≤ ctx.val.length →
      List.Forall₂ RShared out.val (Compiler.shift (ctx'.take i.val)) →
      cedarc_kernel.compiler.shift_loop ctx out i = ok (.Ok r) →
      RSCtx r (Compiler.shift ctx') := by
  have hlen := List.Forall₂.length_eq hc
  intro n
  induction n with
  | zero =>
    intro out i r hm hle ho h
    rw [cedarc_kernel.compiler.shift_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.take_of_length_le (by omega)] at ho; exact ho
  | succ n ih =>
    intro out i r hm hle ho h
    rw [cedarc_kernel.compiler.shift_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨p, hp, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hp
      obtain ⟨d, hd, h2⟩ := bind_eq_ok h1
      have hil : i.val < ctx'.length := by omega
      have ec := hc.get hi hil
      simp only [List.get_eq_getElem] at ec
      rcases add_nat_ok hd with ⟨k, rfl, hk⟩ | rfl
      · simp only [rc_clone_bind] at h2
        obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        have hi1' := add1_eq_ok hi1
        refine ih out1 i1 r (by omega) (by omega) ?_ h5
        rw [push_eq_ok ho1, hi1', List.take_succ_eq_append_getElem hil]
        simp only [Compiler.shift, List.map_append, List.map_cons, List.map_nil] at ho ⊢
        refine List.rel_append ho (List.Forall₂.cons ?_ List.Forall₂.nil)
        exact ⟨ec.1, by simp [hk, ec.2]⟩
      · simp at h2
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem shift_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {r} (h : cedarc_kernel.compiler.shift ctx = ok (.Ok r)) :
    RSCtx r (Compiler.shift ctx') :=
  shift_loop_rel hc _ _ 0#usize r rfl (Nat.zero_le _) (by simp [Compiler.shift]) h

theorem lookup_s_m_loop_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') :
    ∀ (n : Nat) (i : Usize) r, ctx.val.length - i.val = n →
      cedarc_kernel.compiler.lookup_s_m_loop ctx m i = ok r →
      r.map (·.val) = ((ctx'.drop i.val).find? (·.1 == Merged.MTypedExpr.untyped m')).map (·.2) := by
  have hlen := List.Forall₂.length_eq hc
  intro n
  induction n with
  | zero =>
    intro i r hm' h
    rw [cedarc_kernel.compiler.lookup_s_m_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ n ih =>
    intro i r hm' h
    rw [cedarc_kernel.compiler.lookup_s_m_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨s, hs, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hs
      simp only [deref_bind] at h1
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      have hil : i.val < ctx'.length := by omega
      have ec := hc.get hi hil
      simp only [List.get_eq_getElem] at ec
      have e := expr_mexpr_eq_rel ec.1 hm hb
      rw [List.drop_eq_getElem_cons hil, List.find?_cons]
      split at h2
      · simp only [Result.ok.injEq] at h2; subst h2
        have : (ctx'[i.val].1 == Merged.MTypedExpr.untyped m') = true := by simp_all
        rw [this]; simp [ec.2]
      · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        have : (ctx'[i.val].1 == Merged.MTypedExpr.untyped m') = false := by simp_all
        rw [this]
        have := ih i1 r (by have := add1_eq_ok hi1; omega) h3
        rw [add1_eq_ok hi1] at this; exact this
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem lookup_s_m_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.lookup_s_m ctx m = ok r) :
    r.map (·.val) = Compiler.lookupS ctx' (Merged.MTypedExpr.untyped m') := by
  have := lookup_s_m_loop_rel hc hm _ 0#usize r rfl h
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at this
  exact this

theorem lookup_m_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.lookup_m ctx m = ok r) :
    r.map (·.val) = Compiler.lookupM ctx' m' := by
  rw [Compiler.lookupM_eq]
  unfold cedarc_kernel.compiler.lookup_m at h
  have hlen := List.Forall₂.length_eq hc
  simp only at h
  split at h
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    have : ctx'.length = 0 := by
      have := congrArg UScalar.val h0; simp [alloc.vec.Vec.len] at this; rw [← hlen, this]; rfl
    rw [List.length_eq_zero_iff] at this; subst this; rfl
  · exact lookup_s_m_rel hc hm h

/-! ### Occurrences -/

theorem occ_self_rel {e x : cedarc_kernel.types.Expr} {e' x' : Expr} (he : RExpr e e') (hx : RExpr x x')
    {r} (h : cedarc_kernel.compiler.occ_self e x = ok r) : r.val = if x' == e' then 1 else 0 := by
  unfold cedarc_kernel.compiler.occ_self at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have := expr_eq_rel _ _ _ _ hx he b hb
  split at h1 <;> simp only [Result.ok.injEq] at h1 <;> subst h1 <;> simp_all

open cedarc_kernel.compiler in
theorem occ_e_rel_n {e : cedarc_kernel.types.Expr} {e' : Expr} (he : RExpr e e') :
    ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n → ∀ {x' : Expr}, RExpr x x' →
      ∀ {r}, occ_e e x = ok (.Ok r) → r.val = Compiler.occE e' x'
  | 0, _, h, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, r, h => by
    have h1 : ∀ (k : Usize) (a : cedarc_kernel.types.Expr) (a' : Expr), esz a < n → RExpr a a' →
        ∀ {r}, occ_e1 e k a = ok (.Ok r) → r.val = k.val + Compiler.occE e' a' := by
      intro k a a' hs ha r h
      rw [occ_e1.eq_def] at h
      obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h
      cases r0 with
      | Ok k' =>
        rcases add_nat_ok h2 with ⟨m, hm, hmv⟩ | hm
        · simp only [core.result.Result.Ok.injEq] at hm; subst hm
          rw [hmv, occ_e_rel_n he n a hs ha hr0]
        · cases hm
      | Err _ => simp at h2
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (xs' : List Expr),
        evsz xs < n → RExprs xs.val xs' → ∀ {r}, occ_e_list e xs = ok (.Ok r) →
        r.val = Compiler.occEList e' xs' := by
      intro xs xs' hs hxs r h
      rw [RExprs_iff] at hxs
      have hlen := hxs.length_eq
      have key : ∀ (m : Nat) (acc i : Usize) {r}, xs.val.length - i.val = m →
          occ_e_list_loop e xs acc i = ok (.Ok r) →
          r.val = acc.val + Compiler.occEList e' (xs'.drop i.val) := by
        intro m
        induction m with
        | zero =>
          intro acc i r hm h
          rw [occ_e_list_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi; omega
          · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
            rw [List.drop_eq_nil_of_le (by omega)]; simp [Compiler.occEList]
        | succ m ih =>
          intro acc i r hm h
          rw [occ_e_list_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨y, hy, h2⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
            have hil : i.val < xs'.length := by omega
            cases r1 with
            | Ok k =>
              obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
              have ec := hxs.get hi hil
              simp only [List.get_eq_getElem] at ec
              have e1 := h1 acc _ _ (by have := evsz_get xs i.val hi; omega) ec hr1
              have e2 := ih k i1 (by have := add1_eq_ok hi1; omega) h4
              rw [add1_eq_ok hi1] at e2
              rw [e2, e1, List.drop_eq_getElem_cons hil]
              simp only [Compiler.occEList]; omega
            | Err _ => simp at h3
          · rename_i hi; rw [usize_lt_len] at hi; omega
      rw [occ_e_list.eq_1] at h
      simpa using key _ 0#usize 0#usize rfl h
    have hrec : ∀ (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Expr))
        (axs' : List (Attr × Expr)), avsz axs < n → RAttrExprs axs.val axs' → ∀ {r},
        occ_e_rec e axs = ok (.Ok r) → r.val = Compiler.occERec e' axs' := by
      intro xs xs' hs hxs r h
      rw [RAttrExprs_iff] at hxs
      have hlen := hxs.length_eq
      have key : ∀ (m : Nat) (acc i : Usize) {r}, xs.val.length - i.val = m →
          occ_e_rec_loop e xs acc i = ok (.Ok r) →
          r.val = acc.val + Compiler.occERec e' (xs'.drop i.val) := by
        intro m
        induction m with
        | zero =>
          intro acc i r hm h
          rw [occ_e_rec_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi; omega
          · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
            rw [List.drop_eq_nil_of_le (by omega)]; simp [Compiler.occERec]
        | succ m ih =>
          intro acc i r hm h
          rw [occ_e_rec_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨y, hy, h2⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
            have hil : i.val < xs'.length := by omega
            cases r1 with
            | Ok k =>
              obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
              have ec := hxs.get hi hil
              simp only [List.get_eq_getElem] at ec
              have e1 := h1 acc _ _ (by have := avsz_get xs i.val hi; omega) ec.2 hr1
              have e2 := ih k i1 (by have := add1_eq_ok hi1; omega) h4
              rw [add1_eq_ok hi1] at e2
              rw [e2, e1, List.drop_eq_getElem_cons hil]
              simp only [Compiler.occERec]; omega
            | Err _ => simp at h3
          · rename_i hi; rw [usize_lt_len] at hi; omega
      rw [occ_e_rec.eq_1] at h
      simpa using key _ 0#usize 0#usize rfl h
    have h2 : ∀ (k : Usize) (a b : cedarc_kernel.types.Expr) (a' b' : Expr), esz a < n → esz b < n →
        RExpr a a' → RExpr b b' → ∀ {r}, occ_e2 e k a b = ok (.Ok r) →
        r.val = k.val + Compiler.occE e' a' + Compiler.occE e' b' := by
      intro k a b a' b' hsa hsb ha hb r h
      rw [occ_e2.eq_def] at h
      obtain ⟨r0, hr0, h3⟩ := bind_eq_ok h
      cases r0 with
      | Ok k' => rw [h1 _ b b' hsb hb h3, h1 k a a' hsa ha hr0]
      | Err _ => simp at h3
    rw [occ_e.eq_def] at h
    obtain ⟨n0, hn0, h3⟩ := bind_eq_ok h
    have e0 := occ_self_rel he hx hn0
    cases x <;> cases x' <;> simp only [RExpr] at hx <;> simp only [esz] at hn <;>
      simp only [Compiler.occE]
    all_goals (try simp only [deref_bind] at h3)
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3; exact e0
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3; exact e0
    · obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
      cases r1 with
      | Ok k =>
        rw [h1 _ _ _ (by omega) hx.2.2 h4, h2 _ _ _ _ _ (by omega) (by omega) hx.1 hx.2.1 hr1, e0]
      | Err _ => simp at h4
    · rw [h2 _ _ _ _ _ (by omega) (by omega) hx.1 hx.2 h3, e0]
    · rw [h2 _ _ _ _ _ (by omega) (by omega) hx.1 hx.2 h3, e0]
    · rw [h1 _ _ _ (by omega) hx.2 h3, e0]
    · rw [h2 _ _ _ _ _ (by omega) (by omega) hx.2.1 hx.2.2 h3, e0]
    · rw [h1 _ _ _ (by omega) hx.1 h3, e0]
    · rw [h1 _ _ _ (by omega) hx.1 h3, e0]
    · rw [h1 _ _ _ (by omega) hx.1 h3, e0]
    all_goals
      obtain ⟨r1, hr1, h4⟩ := bind_eq_ok h3
      cases r1 with
      | Ok k =>
        rcases add_nat_ok h4 with ⟨m, hm, hmv⟩ | hm
        · simp only [core.result.Result.Ok.injEq] at hm; subst hm
          first
          | rw [hmv, e0, hlist _ _ (by omega) hx hr1]
          | rw [hmv, e0, hlist _ _ (by omega) hx.2 hr1]
          | rw [hmv, e0, hrec _ _ (by omega) hx hr1]
        · cases hm
      | Err _ => simp at h4

theorem occ_e_rel {e x : cedarc_kernel.types.Expr} {e' x' : Expr} (he : RExpr e e') (hx : RExpr x x')
    {r} (h : cedarc_kernel.compiler.occ_e e x = ok (.Ok r)) : r.val = Compiler.occE e' x' :=
  occ_e_rel_n he (esz x + 1) x (by omega) hx h

theorem sat_inc_ok {k : Usize} (hk : k.val ≤ 2) {r} (h : cedarc_kernel.compiler.sat_inc k = ok r) :
    r.val = min 2 (k.val + 1) := by
  unfold cedarc_kernel.compiler.sat_inc at h
  split at h
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    have : k.val = 0 := by have := congrArg UScalar.val h0; simpa using this
    simp [this]
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    have : k.val ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa using e))
    simp; omega

theorem occ_ar1 {k n0 r I a : Nat} (e0 : n0 = min 2 (k + I)) (a1 : r = min 2 (n0 + a)) :
    r = min 2 (k + (I + a)) := by omega

theorem occ_ar2 {k n0 r1 r I a b : Nat} (e0 : n0 = min 2 (k + I)) (a1 : r1 = min 2 (n0 + a))
    (a2 : r = min 2 (r1 + b)) : r = min 2 (k + (I + a + b)) := by omega

theorem occ_ar3 {k n0 r1 r2 r I a b c : Nat} (e0 : n0 = min 2 (k + I)) (a1 : r1 = min 2 (n0 + a))
    (a2 : r2 = min 2 (r1 + b)) (a3 : r = min 2 (r2 + c)) : r = min 2 (k + (I + a + b + c)) := by omega

open cedarc_kernel.compiler in
theorem occ_c_rel_n {s : cedarc_kernel.types.MTypedExpr} {s' : Merged.MTypedExpr} (hs : RMExpr s s') :
    ∀ (n : Nat) (x : cedarc_kernel.types.MTypedExpr), msz x < n → ∀ {x' : Merged.MTypedExpr}, RMExpr x x' →
      ∀ (k : Usize), k.val ≤ 2 → ∀ {r}, occ_c s k x = ok r →
        r.val = min 2 (k.val + Compiler.occE (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untyped x'))
  | 0, _, h, _, _, _, _, _, _ => by omega
  | n + 1, x, hn, x', hx, k, hk, r, h => by
    have h1 : ∀ (a : cedarc_kernel.types.MTypedExpr) (a' : Merged.MTypedExpr), msz a < n →
        RMExpr a a' → ∀ (k : Usize), k.val ≤ 2 → ∀ {r}, occ_c s k a = ok r →
        r.val = min 2 (k.val + Compiler.occE (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untyped a')) :=
      fun a a' hsz ha k hk r h => occ_c_rel_n hs n a hsz ha k hk h
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.MTypedExpr) (xs' : List Merged.MTypedExpr),
        mvsz xs < n → RMExprs xs.val xs' → ∀ (k : Usize), k.val ≤ 2 → ∀ {r}, occ_c_list s k xs = ok r →
        r.val = min 2 (k.val + Compiler.occEList (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untypedList xs')) := by
      intro xs xs' hsz hxs k hk r h
      rw [RMExprs_iff] at hxs
      have hlen := hxs.length_eq
      have key : ∀ (m : Nat) (acc i : Usize) {r}, xs.val.length - i.val = m → acc.val ≤ 2 →
          occ_c_list_loop s xs acc i = ok r →
          r.val = min 2 (acc.val + Compiler.occEList (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untypedList (xs'.drop i.val))) := by
        intro m
        induction m with
        | zero =>
          intro acc i r hm hacc h
          rw [occ_c_list_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi; omega
          · simp only [Result.ok.injEq] at h; subst h
            rw [List.drop_eq_nil_of_le (by omega)]; simp [Merged.MTypedExpr.untypedList, Compiler.occEList]; omega
        | succ m ih =>
          intro acc i r hm hacc h
          rw [occ_c_list_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨y, hy, h2⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨k1, hk1, h3⟩ := bind_eq_ok h2
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            have hil : i.val < xs'.length := by omega
            have ec := hxs.get hi hil
            simp only [List.get_eq_getElem] at ec
            have e1 := h1 _ _ (by have := mvsz_get xs i.val hi; omega) ec acc hacc hk1
            have e2 := ih k1 i1 (by have := add1_eq_ok hi1; omega) (by omega) h4
            rw [add1_eq_ok hi1] at e2
            rw [e2, e1, List.drop_eq_getElem_cons hil]
            simp only [Merged.MTypedExpr.untypedList, Compiler.occEList]; omega
          · rename_i hi; rw [usize_lt_len] at hi; omega
      rw [occ_c_list.eq_1] at h
      simpa using key _ k 0#usize rfl hk h
    have hrec : ∀ (axs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.MTypedExpr))
        (axs' : List (Attr × Merged.MTypedExpr)), mavsz axs < n → RAttrMExprs axs.val axs' →
        ∀ (k : Usize), k.val ≤ 2 → ∀ {r}, occ_c_rec s k axs = ok r →
        r.val = min 2 (k.val + Compiler.occERec (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untypedRec axs')) := by
      intro xs xs' hsz hxs k hk r h
      rw [RAttrMExprs_iff] at hxs
      have hlen := hxs.length_eq
      have key : ∀ (m : Nat) (acc i : Usize) {r}, xs.val.length - i.val = m → acc.val ≤ 2 →
          occ_c_rec_loop s xs acc i = ok r →
          r.val = min 2 (acc.val + Compiler.occERec (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untypedRec (xs'.drop i.val))) := by
        intro m
        induction m with
        | zero =>
          intro acc i r hm hacc h
          rw [occ_c_rec_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi; omega
          · simp only [Result.ok.injEq] at h; subst h
            rw [List.drop_eq_nil_of_le (by omega)]; simp [Merged.MTypedExpr.untypedRec, Compiler.occERec]; omega
        | succ m ih =>
          intro acc i r hm hacc h
          rw [occ_c_rec_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨y, hy, h2⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hy
            obtain ⟨k1, hk1, h3⟩ := bind_eq_ok h2
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            have hil : i.val < xs'.length := by omega
            have ec := hxs.get hi hil
            simp only [List.get_eq_getElem] at ec
            have e1 := h1 _ _ (by have := mavsz_get xs i.val hi; omega) ec.2 acc hacc hk1
            have e2 := ih k1 i1 (by have := add1_eq_ok hi1; omega) (by omega) h4
            rw [add1_eq_ok hi1] at e2
            rw [e2, e1, List.drop_eq_getElem_cons hil]
            simp only [Merged.MTypedExpr.untypedRec, Compiler.occERec]; omega
          · rename_i hi; rw [usize_lt_len] at hi; omega
      rw [occ_c_rec.eq_1] at h
      simpa using key _ k 0#usize rfl hk h
    rw [occ_c.eq_def] at h
    split at h
    · rename_i hge
      have := (UScalar.le_equiv _ _).mp hge
      simp only [Result.ok.injEq] at h; subst h
      simp at this ⊢; omega
    · rename_i hge
      have hk2 : k.val < 2 := by
        by_contra hc; exact hge ((UScalar.le_equiv _ _).mpr (by simp; omega))
      obtain ⟨b0, hb0, h3⟩ := bind_eq_ok h
      have eb := mexpr_eq_rel hx hs hb0
      obtain ⟨n0, hn0, h4⟩ := bind_eq_ok h3
      have e0 : n0.val = min 2 (k.val + if Merged.MTypedExpr.untyped x' == Merged.MTypedExpr.untyped s' then 1 else 0) := by
        split at hn0
        · rename_i hb
          have := sat_inc_ok hk hn0
          subst eb
          simp_all
        · rename_i hb
          simp only [Result.ok.injEq] at hn0; subst hn0
          subst eb
          simp_all
      have hn2 : n0.val ≤ 2 := by omega
      cases x <;> cases x' <;> simp only [RMExpr] at hx <;> simp only [msz] at hn <;>
        simp only [Merged.MTypedExpr.untyped] at e0 <;> simp only [Merged.MTypedExpr.untyped, Compiler.occE] <;>
        dsimp only at h4
      · simp only [Result.ok.injEq] at h4; subst h4; exact e0
      · simp only [Result.ok.injEq] at h4; subst h4; exact e0
      · obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
        obtain ⟨r2, hr2, h6⟩ := bind_eq_ok h5
        have a1 := h1 _ _ (by omega) hx.1 n0 hn2 hr1
        have a2 := h1 _ _ (by omega) hx.2.1 r1 (by omega) hr2
        have a3 := h1 _ _ (by omega) hx.2.2.1 r2 (by omega) h6
        exact occ_ar3 e0 a1 a2 a3
      · obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
        have a1 := h1 _ _ (by omega) hx.1 n0 hn2 hr1
        have a2 := h1 _ _ (by omega) hx.2.1 r1 (by omega) h5
        exact occ_ar2 e0 a1 a2
      · obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
        have a1 := h1 _ _ (by omega) hx.1 n0 hn2 hr1
        have a2 := h1 _ _ (by omega) hx.2.1 r1 (by omega) h5
        exact occ_ar2 e0 a1 a2
      · have a1 := h1 _ _ (by omega) hx.2.1 n0 hn2 h4
        exact occ_ar1 e0 a1
      · obtain ⟨r1, hr1, h5⟩ := bind_eq_ok h4
        have a1 := h1 _ _ (by omega) hx.2.1 n0 hn2 hr1
        have a2 := h1 _ _ (by omega) hx.2.2.1 r1 (by omega) h5
        exact occ_ar2 e0 a1 a2
      · have a1 := h1 _ _ (by omega) hx.1 n0 hn2 h4
        exact occ_ar1 e0 a1
      · have a1 := h1 _ _ (by omega) hx.1 n0 hn2 h4
        exact occ_ar1 e0 a1
      · have a1 := h1 _ _ (by omega) hx.1 n0 hn2 h4
        exact occ_ar1 e0 a1
      · have a1 := hlist _ _ (by omega) hx.1 n0 hn2 h4
        exact occ_ar1 e0 a1
      · have a1 := hrec _ _ (by omega) hx.1 n0 hn2 h4
        exact occ_ar1 e0 a1
      · have a1 := hlist _ _ (by omega) hx.2.1 n0 hn2 h4
        exact occ_ar1 e0 a1

theorem occ_ge2_rel {s x : cedarc_kernel.types.MTypedExpr} {s' x' : Merged.MTypedExpr} (hs : RMExpr s s')
    (hx : RMExpr x x') {r} (h : cedarc_kernel.compiler.occ_ge2 s x = ok r) :
    r = decide (2 ≤ Compiler.occE (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untyped x')) := by
  unfold cedarc_kernel.compiler.occ_ge2 at h
  obtain ⟨i, hi, h1⟩ := bind_eq_ok h
  have := occ_c_rel_n hs (msz x + 1) x (by omega) hx 0#usize (by simp) hi
  simp only [Result.ok.injEq] at h1; subst h1
  simp only [show (0#usize : Usize).val = 0 from rfl, Nat.zero_add] at this
  by_cases hc : 2 ≤ Compiler.occE (Merged.MTypedExpr.untyped s') (Merged.MTypedExpr.untyped x')
  · simp only [hc, decide_true, decide_eq_true_eq]
    exact (UScalar.le_equiv _ _).mpr (by simp; omega)
  · simp only [hc, decide_false, decide_eq_false_iff_not]
    intro hle
    have := (UScalar.le_equiv _ _).mp hle
    simp at this; omega

/-! ### The leftmost path -/

theorem left_child_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {o}
    (h : cedarc_kernel.compiler.left_child m = ok o) :
    (o = none ∧ Compiler.leftPath m' = []) ∨
    (∃ a a', o = some a ∧ RMExpr a a' ∧ Compiler.leftPath m' = a' :: Compiler.leftPath a') := by
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;>
    simp only [cedarc_kernel.compiler.left_child] at h
  all_goals try (simp only [Result.ok.injEq] at h; subst h
                 first
                 | (left; exact ⟨rfl, by simp [Compiler.leftPath]⟩)
                 | (right; exact ⟨_, _, rfl, hm.1, by simp [Compiler.leftPath]⟩)
                 | (right; exact ⟨_, _, rfl, hm.2.1, by simp [Compiler.leftPath]⟩))
  · -- Set
    rename_i xs a xs' a'
    have hx := (RMExprs_iff _ _).mp hm.1
    split at h
    · rename_i hi
      obtain ⟨y, hy, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      have hi' : 0 < xs.val.length := by
        have := (usize_lt_len 0#usize xs).mp hi; rw [show (0#usize : Usize).val = 0 from rfl] at this
        exact this
      obtain ⟨_, rfl⟩ := index_eq_ok hy
      cases xs' with
      | nil => have := hx.length_eq; simp only [List.length_nil] at this; omega
      | cons x' xs' =>
        right
        refine ⟨_, x', rfl, ?_, by simp [Compiler.leftPath]⟩
        have := hx.get hi' (by simp); simpa using this
    · rename_i hi
      simp only [Result.ok.injEq] at h; subst h
      have : xs.val.length = 0 := by
        by_contra hc
        exact hi ((UScalar.lt_equiv 0#usize (alloc.vec.Vec.len xs)).mpr (by simp [alloc.vec.Vec.len]; omega))
      cases xs' with
      | nil => left; exact ⟨rfl, by simp [Compiler.leftPath]⟩
      | cons => have := hx.length_eq; simp at this; omega
  · -- Record
    rename_i xs a xs' a'
    have hx := (RAttrMExprs_iff _ _).mp hm.1
    split at h
    · rename_i hi
      obtain ⟨y, hy, h1⟩ := bind_eq_ok h
      have hi' : 0 < xs.val.length := by
        have := (usize_lt_len 0#usize xs).mp hi; rw [show (0#usize : Usize).val = 0 from rfl] at this
        exact this
      obtain ⟨_, hyeq⟩ := index_eq_ok hy
      cases xs' with
      | nil => have := hx.length_eq; simp only [List.length_nil] at this; omega
      | cons x' xs' =>
        right
        obtain ⟨k, v⟩ := x'
        have ec := hx.get hi' (by simp)
        simp only [List.get_eq_getElem] at ec
        obtain ⟨s, y⟩ := y
        have hyeq' : (s, y) = xs.val[0] := hyeq
        rw [← hyeq'] at ec
        simp at h1; subst h1
        exact ⟨_, v, rfl, ec.2, by simp [Compiler.leftPath]⟩
    · rename_i hi
      simp only [Result.ok.injEq] at h; subst h
      have : xs.val.length = 0 := by
        by_contra hc
        exact hi ((UScalar.lt_equiv 0#usize (alloc.vec.Vec.len xs)).mpr (by simp [alloc.vec.Vec.len]; omega))
      cases xs' with
      | nil => left; exact ⟨rfl, by simp [Compiler.leftPath]⟩
      | cons => have := hx.length_eq; simp at this; omega
  · -- Call
    rename_i f xs a f' xs' a'
    have hx := (RMExprs_iff _ _).mp hm.2.1
    split at h
    · rename_i hi
      obtain ⟨y, hy, h1⟩ := bind_eq_ok h
      simp only [Result.ok.injEq] at h1; subst h1
      have hi' : 0 < xs.val.length := by
        have := (usize_lt_len 0#usize xs).mp hi; rw [show (0#usize : Usize).val = 0 from rfl] at this
        exact this
      obtain ⟨_, rfl⟩ := index_eq_ok hy
      cases xs' with
      | nil => have := hx.length_eq; simp only [List.length_nil] at this; omega
      | cons x' xs' =>
        right
        refine ⟨_, x', rfl, ?_, by simp [Compiler.leftPath]⟩
        have := hx.get hi' (by simp); simpa using this
    · rename_i hi
      simp only [Result.ok.injEq] at h; subst h
      have : xs.val.length = 0 := by
        by_contra hc
        exact hi ((UScalar.lt_equiv 0#usize (alloc.vec.Vec.len xs)).mpr (by simp [alloc.vec.Vec.len]; omega))
      cases xs' with
      | nil => left; exact ⟨rfl, by simp [Compiler.leftPath]⟩
      | cons => have := hx.length_eq; simp at this; omega

theorem left_path_len_rel : ∀ (n : Nat) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr},
    (Compiler.leftPath m').length = n → RMExpr m m' → ∀ {r},
    cedarc_kernel.compiler.left_path_len m = ok (.Ok r) → r.val = n := by
  intro n
  induction n with
  | zero =>
    intro m m' hn hm r h
    rw [cedarc_kernel.compiler.left_path_len.eq_def] at h
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    rcases left_child_rel hm ho with ⟨rfl, _⟩ | ⟨a, a', rfl, _, hp⟩
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1; rfl
    · rw [hp] at hn; simp at hn
  | succ n ih =>
    intro m m' hn hm r h
    rw [cedarc_kernel.compiler.left_path_len.eq_def] at h
    obtain ⟨o, ho, h1⟩ := bind_eq_ok h
    rcases left_child_rel hm ho with ⟨rfl, hp⟩ | ⟨a, a', rfl, ha, hp⟩
    · rw [hp] at hn; simp at hn
    · obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
      rw [hp] at hn; simp only [List.length_cons, Nat.add_right_cancel_iff] at hn
      cases r1 with
      | Ok k =>
        rcases add_nat_ok h2 with ⟨q, hq, hqv⟩ | hq
        · simp only [core.result.Result.Ok.injEq] at hq; subst hq
          rw [hqv, ih hn ha hr1]; rfl
        · cases hq
      | Err _ => simp at h2

theorem left_at_rel : ∀ (k : Nat) {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} {i : Usize},
    i.val = k → RMExpr m m' → ∀ {o}, cedarc_kernel.compiler.left_at m i = ok o →
    ROpt RMExpr o (Compiler.leftPath m')[k]? := by
  intro k
  induction k with
  | zero =>
    intro m m' i hi hm o h
    rw [cedarc_kernel.compiler.left_at.eq_def] at h
    obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
    rcases left_child_rel hm ho with ⟨rfl, hp⟩ | ⟨a, a', rfl, ha, hp⟩
    · simp only [Result.ok.injEq] at h1; subst h1; rw [hp]; simp [ROpt]
    · have : i = 0#usize := UScalar.eq_of_val_eq (by simp [hi])
      simp only [this, ↓reduceIte, Result.ok.injEq] at h1; subst h1
      rw [hp]; simpa [ROpt] using ha
  | succ k ih =>
    intro m m' i hi hm o h
    rw [cedarc_kernel.compiler.left_at.eq_def] at h
    obtain ⟨o1, ho, h1⟩ := bind_eq_ok h
    rcases left_child_rel hm ho with ⟨rfl, hp⟩ | ⟨a, a', rfl, ha, hp⟩
    · simp only [Result.ok.injEq] at h1; subst h1; rw [hp]; simp [ROpt]
    · have : i ≠ 0#usize := fun e => by rw [e] at hi; simp at hi
      simp only [this, ↓reduceIte] at h1
      obtain ⟨j, hj, h2⟩ := bind_eq_ok h1
      have := UScalar.sub_equiv (x := i) (y := 1#usize); rw [hj] at this
      rw [hp, List.getElem?_cons_succ]
      exact ih (by have := this.2.1; simp at this; omega) ha h2

/-! ### Candidates for sharing -/

/-- The test of the `filter` of `cands` (`Compiler.lean:312`). -/
def candL (em : Expr) (s : Merged.MTypedExpr) : Bool :=
  Compiler.worth s && !s.deadEverywhere && (Compiler.foldB s).isNone &&
    decide (2 ≤ Compiler.occE (Merged.MTypedExpr.untyped s) em)

/-- The test of the `takeWhile` of `cands`. -/
def unsharedL (ctx : Compiler.SCtx) (s : Merged.MTypedExpr) : Bool :=
  (Compiler.lookupS ctx (Merged.MTypedExpr.untyped s)).isNone

theorem cand_rel {s : cedarc_kernel.types.MTypedExpr} {s' : Merged.MTypedExpr} (hs : RMExpr s s')
    {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.cand s m = ok (.Ok r)) : r = candL (Merged.MTypedExpr.untyped m') s' := by
  unfold cedarc_kernel.compiler.cand at h
  unfold candL
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [← worth_rel hs hb]
  split at h1
  · rename_i hb'
    obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
    rw [← dead_everywhere_rel hs hb1]
    split at h2
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2; simp_all
    · obtain ⟨o, ho, h3⟩ := bind_eq_ok h2
      rw [← fold_b_rel hs ho]
      cases o with
      | none =>
        simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h3
        obtain ⟨k, hk, h5⟩ := bind_eq_ok h3
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
        have := occ_ge2_rel hs hm hk
        simp_all
      | some _ =>
        simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
          Result.ok.injEq, core.result.Result.Ok.injEq] at h3
        subst h3; simp_all
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1; simp_all

/-- The length of the `takeWhile` of a list is the first index where the test fails, or the
    length. -/
theorem takeWhile_length_of {α : Type} (p : α → Bool) :
    ∀ (L : List α) (i : Nat), (∀ j, j < i → ∀ (hl : j < L.length), p L[j] = true) →
      (L.length ≤ i ∨ ∃ h : i < L.length, p L[i] = false) → i ≤ L.length →
      (L.takeWhile p).length = i
  | [], i, _, _, hi => by simp at hi; simp [hi]
  | x :: L, 0, _, h2, _ => by
    rcases h2 with h2 | ⟨_, h2⟩
    · simp at h2
    · have h2 : p x = false := h2
      rw [List.takeWhile_cons_of_neg (by simp [h2])]; rfl
  | x :: L, i + 1, h1, h2, hi => by
    have hx : p x = true := h1 0 (by omega) (by simp)
    rw [List.takeWhile_cons_of_pos hx, List.length_cons]
    rw [takeWhile_length_of p L i (fun j hj hl => h1 (j + 1) (by omega) (by simp; omega))
      (by rcases h2 with h2 | ⟨h, h2⟩
          · left; simp at h2; omega
          · right; exact ⟨by simp at h; omega, by simpa using h2⟩) (by simp at hi; omega)]

theorem unshared_len_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    {n : Usize} (hn : n.val = (Compiler.leftPath m').length) {r}
    (h : cedarc_kernel.compiler.unshared_len ctx m n = ok r) :
    r.val = ((Compiler.leftPath m').takeWhile (unsharedL ctx')).length := by
  have key : ∀ (q : Nat) (i : Usize), n.val - i.val = q → i.val ≤ n.val →
      (∀ j (hj : j < i.val) (hl : j < (Compiler.leftPath m').length),
        unsharedL ctx' (Compiler.leftPath m')[j] = true) →
      cedarc_kernel.compiler.unshared_len_loop ctx m n i = ok r →
      r.val = ((Compiler.leftPath m').takeWhile (unsharedL ctx')).length := by
    intro q
    induction q with
    | zero =>
      intro i hq hle hpre h
      rw [cedarc_kernel.compiler.unshared_len_loop.eq_1] at h
      split at h
      · rename_i hi; have := (UScalar.lt_equiv i n).mp hi; omega
      · simp only [Result.ok.injEq] at h; subst h
        exact (takeWhile_length_of _ _ _ (fun j hj hl => hpre j (by omega) hl) (Or.inl (by omega))
          (by omega)).symm
    | succ q ih =>
      intro i hq hle hpre h
      rw [cedarc_kernel.compiler.unshared_len_loop.eq_1] at h
      split at h
      · rename_i hi; have hi' := (UScalar.lt_equiv i n).mp hi
        obtain ⟨o, ho, h1⟩ := bind_eq_ok h
        have ho' := left_at_rel i.val rfl hm ho
        have hil : i.val < (Compiler.leftPath m').length := by omega
        rw [List.getElem?_eq_getElem hil] at ho'
        cases o with
        | none => simp [ROpt] at ho'
        | some s =>
          simp only [ROpt] at ho'
          obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h1
          have el := lookup_s_m_rel hc ho' ho1
          cases o1 with
          | none =>
            obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
            have hi1' := add1_eq_ok hi1
            refine ih i1 (by omega) (by omega) (fun j hj hl => ?_) h4
            rcases Nat.lt_or_ge j i.val with hj' | hj'
            · exact hpre j hj' hl
            · have : j = i.val := by omega
              subst this; simp only [unsharedL]; rw [← el]; rfl
          | some _ =>
            simp only [Result.ok.injEq] at h3; subst h3
            exact (takeWhile_length_of _ _ _ hpre
              (Or.inr ⟨hil, by simp only [unsharedL]; rw [← el]; rfl⟩) (by omega)).symm
      · rename_i hi; have : ¬ i.val < n.val := fun h' => hi ((UScalar.lt_equiv i n).mpr h')
        simp only [Result.ok.injEq] at h; subst h
        have : i.val = n.val := by omega
        rw [hn]
        exact (takeWhile_length_of _ _ _ (fun j hj hl => hpre j (by omega) hl) (Or.inl (by omega))
          (by omega)).symm
  unfold cedarc_kernel.compiler.unshared_len at h
  simp only at h
  split at h
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    have hlen := List.Forall₂.length_eq hc
    have : ctx'.length = 0 := by
      have := congrArg UScalar.val h0; simp [alloc.vec.Vec.len] at this; rw [← hlen, this]; rfl
    rw [List.length_eq_zero_iff] at this; subst this
    exact (takeWhile_length_of _ _ _ (fun _ _ _ => rfl) (Or.inl (by omega)) (by omega)).symm
  · exact key _ 0#usize rfl (Nat.zero_le _) (fun j hj => by simp at hj) h

theorem rev_idx_rel {xs : alloc.vec.Vec Usize} {r} (h : cedarc_kernel.compiler.rev_idx xs = ok r) :
    r.val = xs.val.reverse := by
  unfold cedarc_kernel.compiler.rev_idx at h
  have key : ∀ (j : Nat) (out : alloc.vec.Vec Usize) (jj : Usize), jj.val = j → j ≤ xs.val.length →
      cedarc_kernel.compiler.rev_idx_loop xs out jj = ok r →
      r.val = out.val ++ (xs.val.take j).reverse := by
    intro j
    induction j with
    | zero =>
      intro out jj hj _ h
      rw [cedarc_kernel.compiler.rev_idx_loop.eq_1] at h
      split at h
      · rename_i hp; have := (UScalar.lt_equiv 0#usize jj).mp hp; simp at this; omega
      · simp only [Result.ok.injEq] at h; subst h; simp
    | succ j ih =>
      intro out jj hj hle h
      rw [cedarc_kernel.compiler.rev_idx_loop.eq_1] at h
      split at h
      · obtain ⟨j1, hj1, h1⟩ := bind_eq_ok h
        obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        have := UScalar.sub_equiv (x := jj) (y := 1#usize); rw [hj1] at this
        have hj1' : j1.val = j := by have := this.2.1; simp at this; omega
        obtain ⟨hlt, rfl⟩ := index_eq_ok hy
        subst hj1'
        rw [ih out1 j1 rfl (by omega) h3, push_eq_ok ho, List.take_succ_eq_append_getElem hlt]
        simp only [List.reverse_append, List.append_assoc, List.reverse_cons, List.reverse_nil,
          List.nil_append, List.cons_append]
      · rename_i hp
        have : ¬ (0 < jj.val) := fun h' => hp ((UScalar.lt_equiv 0#usize jj).mpr (by simpa using h'))
        omega
  have := key _ _ _ rfl (Nat.le_refl _) h
  simpa [alloc.vec.Vec.len] using this

/-- `Forall₂` of indices into `U` against the elements of a filtered list. -/
theorem idx_filter_rel {α : Type} (Q : α → Bool) (U : List α) :
    ∀ (T : List α) (o : Nat), (∀ j (hj : j < T.length), U[o + j]? = some T[j]) →
      List.Forall₂ (fun j x => U[j]? = some x)
        ((List.range' o T.length).filter (fun j => (U[j]?).any Q)) (T.filter Q)
  | [], _, _ => by simp
  | x :: T, o, h => by
    have h0 : U[o]? = some x := by have := h 0 (by simp); rw [Nat.add_zero] at this; exact this
    have ih := idx_filter_rel Q U T (o + 1) (fun j hj => by
      have := h (j + 1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 j] using this)
    simp only [List.length_cons, List.range'_succ, List.filter_cons, h0, Option.any_some]
    split
    · exact List.Forall₂.cons h0 ih
    · exact ih

theorem cands_attach (L : List Merged.MTypedExpr) (P Q : Merged.MTypedExpr → Bool) :
    ((L.attach.takeWhile fun s => P s.1).filter fun s => Q s.1).map (·.1) = (L.takeWhile P).filter Q := by
  rw [show (fun s : { s // s ∈ L } => Q s.1) = Q ∘ Subtype.val from rfl,
    show (fun s : { s // s ∈ L } => P s.1) = P ∘ Subtype.val from rfl,
    show (fun x : { s // s ∈ L } => x.1) = Subtype.val from rfl,
    ← List.filter_map, ← List.takeWhile_map, List.attach_map_subtype_val]

theorem cands_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.cands ctx m = ok (.Ok r)) :
    List.Forall₂ (fun (k : Usize) (s : { s // s ∈ Compiler.leftPath m' }) =>
      (Compiler.leftPath m')[k.val]? = some s.1) r.val (Compiler.cands ctx' m') := by
  unfold cedarc_kernel.compiler.cands at h
  obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h
  cases r1 with
  | Err _ => simp at h2
  | Ok n =>
  have hn := left_path_len_rel _ rfl hm hr1
  obtain ⟨k, hk, h3⟩ := bind_eq_ok h2
  have hk' := unshared_len_rel hc hm hn hk
  set L := Compiler.leftPath m'
  set T := L.takeWhile (unsharedL ctx')
  have hTD : T ++ L.dropWhile (unsharedL ctx') = L := List.takeWhile_append_dropWhile
  have hTL : ∀ j (hj : j < T.length), L[j]? = some T[j] := by
    intro j hj
    rw [← List.getElem?_eq_getElem hj, ← List.getElem?_append_left (l₂ := L.dropWhile (unsharedL ctx')) hj,
      hTD]
  have hTlen : T.length ≤ L.length := by
    have := congrArg List.length hTD; simp only [List.length_append] at this; omega
  let F : Nat → Bool := fun j => (L[j]?).any (candL (Merged.MTypedExpr.untyped m'))
  have key : ∀ (q : Nat) (kept : alloc.vec.Vec Usize) (i : Usize) {r},
      k.val - i.val = q → i.val ≤ k.val → kept.val.map (·.val) = (List.range' 0 i.val).filter F →
      cedarc_kernel.compiler.cands_loop m k kept i = ok (.Ok r) →
      r.val.map (·.val) = ((List.range' 0 k.val).filter F).reverse := by
    intro q
    induction q with
    | zero =>
      intro kept i r hq hle hkept h
      rw [cedarc_kernel.compiler.cands_loop.eq_1] at h
      split at h
      · rename_i hi; have := (UScalar.lt_equiv i k).mp hi; omega
      · obtain ⟨v, hv, h4⟩ := bind_eq_ok h
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
        rw [rev_idx_rel hv, List.map_reverse, hkept, show i.val = k.val by omega]
    | succ q ih =>
      intro kept i r hq hle hkept h
      rw [cedarc_kernel.compiler.cands_loop.eq_1] at h
      split at h
      · rename_i hi; have hi' := (UScalar.lt_equiv i k).mp hi
        have hrs : List.range' 0 (i.val + 1) = List.range' 0 i.val ++ [i.val] := by
          rw [List.range'_concat]; simp
        obtain ⟨o, ho, h4⟩ := bind_eq_ok h
        have ho' := left_at_rel i.val rfl hm ho
        cases o with
        | none =>
          obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
          have hi1' := add1_eq_ok hi1
          refine ih kept i1 (by omega) (by omega) ?_ h5
          rw [hi1', hrs, List.filter_append, hkept]
          have : F i.val = false := by
            simp only [F]
            rcases e : L[i.val]? with _ | s'
            · rfl
            · rw [e] at ho'; simp [ROpt] at ho'
          simp [this]
        | some s =>
          have hil : i.val < L.length := by
            by_contra hc'; rw [List.getElem?_eq_none (by omega)] at ho'; simp [ROpt] at ho'
          rw [List.getElem?_eq_getElem hil] at ho'
          simp only [ROpt] at ho'
          obtain ⟨c, hcd, h5⟩ := bind_eq_ok h4
          cases c with
          | Err _ => simp at h5
          | Ok b =>
            have eb := cand_rel ho' hm hcd
            obtain ⟨kept1, hk1, h6⟩ := bind_eq_ok h5
            obtain ⟨i1, hi1, h7⟩ := bind_eq_ok h6
            have hi1' := add1_eq_ok hi1
            refine ih kept1 i1 (by omega) (by omega) ?_ h7
            have hF : F i.val = b := by simp only [F, List.getElem?_eq_getElem hil, Option.any_some, eb]
            rw [hi1', hrs, List.filter_append]
            split at hk1
            · rename_i hb
              rw [push_eq_ok hk1, List.map_append, hkept]; simp [hF, hb]
            · rename_i hb
              simp only [Result.ok.injEq] at hk1; subst hk1
              rw [hkept]; simp [hF, hb]
      · rename_i hi
        have : ¬ (i.val < k.val) := fun h' => hi ((UScalar.lt_equiv i k).mpr h')
        omega
  have hr := key _ _ 0#usize rfl (Nat.zero_le _) (by simp [alloc.vec.Vec.new]) h3
  have hidx := idx_filter_rel (candL (Merged.MTypedExpr.untyped m')) L T 0 (fun j hj => by simpa using hTL j hj)
  rw [← hk'] at hidx
  have hc2 : List.Forall₂ (fun j x => L[j]? = some x) (r.val.map (·.val))
      ((T.filter (candL (Merged.MTypedExpr.untyped m'))).reverse) := by
    rw [hr]; exact List.rel_reverse hidx
  rw [List.forall₂_map_left_iff] at hc2
  unfold Compiler.cands
  rw [← cands_attach L (unsharedL ctx') (candL (Merged.MTypedExpr.untyped m'))] at hc2
  rw [← List.map_reverse, List.forall₂_map_right_iff] at hc2
  exact hc2

/-! ### Splitting a connective -/

/-- The `match` of `splits` (`Compiler.lean:361`). -/
def splitsShape : Merged.MTypedExpr → Bool
  | .and a b _ => !Compiler.isTrue a && !Compiler.isTrue b
  | .or a b _ => !Compiler.isFalse a && !Compiler.isFalse b
  | _ => false

theorem splits_eq (ctx : Compiler.SCtx) (m : Merged.MTypedExpr) :
    Compiler.splits ctx m = (!m.deadEverywhere && (Compiler.foldB m).isNone &&
      (Compiler.lookupM ctx m).isNone && (Compiler.cands ctx m).isEmpty && splitsShape m) := by
  unfold Compiler.splits splitsShape
  cases m <;> rfl

theorem splits_shape_rel {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.splits_shape m = ok r) : r = splitsShape m' := by
  unfold cedarc_kernel.compiler.splits_shape at h
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;>
    try (simp only [Result.ok.injEq] at h; subst h; rfl)
  all_goals
    obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
    first
    | rw [is_true_rel hm.1 hb1] at h1
    | rw [is_false_rel hm.1 hb1] at h1
    simp only [splitsShape]
    split at h1
    · simp only [Result.ok.injEq] at h1; subst h1; simp_all
    · obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
      first
      | rw [is_true_rel hm.2.1 hb2] at h2
      | rw [is_false_rel hm.2.1 hb2] at h2
      simp only [Result.ok.injEq] at h2; subst h2; simp_all

theorem splits_rel {ctx : alloc.vec.Vec cedarc_kernel.compiler.Shared} {ctx' : Compiler.SCtx}
    (hc : RSCtx ctx ctx') {m : cedarc_kernel.types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m') {r}
    (h : cedarc_kernel.compiler.splits ctx m = ok (.Ok r)) : r = Compiler.splits ctx' m' := by
  unfold cedarc_kernel.compiler.splits at h
  rw [splits_eq]
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  rw [← dead_everywhere_rel hm hb]
  split at h1
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1; simp_all
  · obtain ⟨o, ho, h2⟩ := bind_eq_ok h1
    rw [← fold_b_rel hm ho]
    cases o with
    | some _ =>
      simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, ↓reduceIte,
        Result.ok.injEq, core.result.Result.Ok.injEq] at h2
      subst h2; simp_all
    | none =>
    simp only [core.option.Option.is_none, Option.isNone_none, ↓reduceIte] at h2
    obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
    have el := lookup_m_rel hc hm ho1
    rw [← el]
    cases o1 with
    | some _ =>
      simp only [Option.isNone_some, Bool.false_eq_true, ↓reduceIte, Result.ok.injEq,
        core.result.Result.Ok.injEq] at h3
      subst h3; simp
    | none =>
    simp only [Option.isNone_none, ↓reduceIte] at h3
    obtain ⟨rc, hrc, h4⟩ := bind_eq_ok h3
    cases rc with
    | Err _ => simp at h4
    | Ok cs =>
    have ec := cands_rel hc hm hrc
    simp only at h4
    split at h4
    · rename_i h0
      obtain ⟨b3, hb3, h5⟩ := bind_eq_ok h4
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
      have : cs.val.length = 0 := by
        have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
      have hce : (Compiler.cands ctx' m').isEmpty = true := by
        rw [List.isEmpty_iff, ← List.length_eq_zero_iff, ← ec.length_eq, this]
      rw [hce, ← splits_shape_rel hm hb3]
      simp_all
    · rename_i h0
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h4; subst h4
      have : cs.val.length ≠ 0 := fun e => h0 (UScalar.eq_of_val_eq (by simpa [alloc.vec.Vec.len] using e))
      have hce : (Compiler.cands ctx' m').isEmpty = false := by
        rw [← Bool.not_eq_true, List.isEmpty_iff, ← List.length_eq_zero_iff, ← ec.length_eq]
        exact this
      rw [hce]; simp_all

end CedarcProofs
