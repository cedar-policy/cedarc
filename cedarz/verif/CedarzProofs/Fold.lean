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

import CedarzProofs.Steps

/-!
# Folding an operator on literals

`fold.fold` computes an operator on literal cells, with no entity (`NoEntities`), and is the
Lean `fold`: `evalOp Map.empty` on the values the cells hold (`FoldR`). A Cedar `typeError` is
a fault in both; the working arena running out is `Oom`, after which the run fails.

`fold_spec` is stated for the operators `symOp` folds (`Folds`): not `in`, `hasTag`, `getTag`
or `exists`, which `symIn`, `symHasTag`, `symGetTag` and `symExists` never fold. The operators
reuse the specs of the cedarx kernel (`../../cedarx/verif/KernelProofs`).
-/

open Aeneas Aeneas.Std Result
open cedarz_kernel cedarx_kernel
open Cedar.Spec Cedar.Data
open Cedarz (Term)
open Cedarx Cedarx.Packed
open KernelProofs
open Cedarx.Simulate (erase_prim apply₂_int_err apply₁_not_err)

namespace CedarzProofs

/-- The result of a fold and the Lean result of the operator. -/
def FoldR (M : KernelProofs.Mem) : Cedar.Spec.Result Value → fold.Folded → Prop
  | .ok v, .Val c => CellO M v c ∧ Canonical v
  | .error .typeError, .Fault => True
  | .error e, .Err e' => e ≠ .typeError ∧ toCedarError e' = e
  | _, .Oom => True
  | _, _ => False

/-- The operators `symOp` folds. -/
def Folds : Cedarz.Op → Prop
  | .inuids | .hastag | .gettag | .exists_ => False
  | _ => True

section
variable {M : KernelProofs.Mem}

theorem of_cell_resO {R : Cedar.Spec.Result Value} {r : core.result.Result prog.Cell exec.Stop}
    (h : ResO M R r) {f : fold.Folded} (hf : fold.of_cell r = ok f) :
    FoldR M (R.map InstrSem.erase) f := by
  unfold fold.of_cell at hf
  rcases r with c | (e' | vf)
  · simp only [ok.injEq] at hf; subst hf
    obtain ⟨v, rfl, h1, h2⟩ := resO_ok h
    exact ⟨h1, h2⟩
  · rcases R with e | v
    · simp only [ResO] at h
      cases e <;> cases e' <;> simp [fold.of_stop] at hf <;> (try subst hf) <;>
        simp_all [FoldR, toCedarError, Except.map]
    · simp [ResO] at h
  · rcases R with e | v
    · cases e <;> cases vf <;> simp [fold.of_stop] at hf <;> (try subst hf) <;>
        simp_all [ResO, FoldR, Except.map]
    · simp [ResO] at h

theorem bool_cell_fold {R : Cedar.Spec.Result Value} {r : core.result.Result Bool exec.Stop}
    (h : BoolR R r) {r1 f} (hb : exec.bool_res r = ok r1) (hf : fold.of_cell r1 = ok f) :
    FoldR M (R.map InstrSem.erase) f :=
  of_cell_resO (spec_ok_imp (bool_res_corr M h) hb) hf

end

/-! ### Lengths and operands -/

theorem len_eq_one {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.len v = 1#usize ↔ v.val.length = 1 := by
  rw [UScalar.eq_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]

theorem len_eq_two {α : Type} (v : alloc.vec.Vec α) :
    alloc.vec.Vec.len v = 2#usize ↔ v.val.length = 2 := by
  rw [UScalar.eq_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]

theorem index0 {α : Type} {v : alloc.vec.Vec α} {a : α} {l : List α} (h : v.val = a :: l) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 0#usize = ok a := by
  rw [index_ok v 0#usize (by simp [h])]; simp [h]

theorem index1 {α : Type} {v : alloc.vec.Vec α} {a b : α} {l : List α} (h : v.val = a :: b :: l) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v 1#usize = ok b := by
  rw [index_ok v 1#usize (by simp [h])]; simp [h]

/-- The shapes of an operand list. -/
theorem list_shapes {α : Type} (l : List α) :
    l = [] ∨ (∃ a, l = [a]) ∨ (∃ a b, l = [a, b]) ∨ (∃ a b c r, l = a :: b :: c :: r) := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, r⟩⟩⟩
  · exact .inl rfl
  · exact .inr (.inl ⟨a, rfl⟩)
  · exact .inr (.inr (.inl ⟨a, b, rfl⟩))
  · exact .inr (.inr (.inr ⟨a, b, c, r, rfl⟩))

/-! ### The number operators

The operators on integers, decimals, datetimes and durations read their operands as the
kernel's instructions do (`fetch2`, `fetch1`) and compute what they compute (`int2Res`,
`int1Res`), so the kernel's specs of those apply (`int2Res_corr`, `int1Res_corr`). -/

section Ints
variable {M : KernelProofs.Mem}

theorem of_stop_fault : fold.of_stop (.Vm .Fault) = ok .Fault := rfl

/-- The operands of a two-operand number operator `P`, from a list of two cells. -/
def take2 (P : prog.Op) (cs : alloc.vec.Vec prog.Cell) :
    Std.Result (core.result.Result (Std.I64 × Std.I64) exec.Stop) :=
  if alloc.vec.Vec.len cs = 2#usize then do
    let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) cs 0#usize
    let c1 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) cs 1#usize
    fetch2 P c c1
  else ok (.Err (.Vm .Fault))

/-- The operand of a one-operand number operator `P`, from a list of one cell. -/
def take1 (P : prog.Op) (cs : alloc.vec.Vec prog.Cell) :
    Std.Result (core.result.Result Std.I64 exec.Stop) :=
  if alloc.vec.Vec.len cs = 1#usize then do
    let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) cs 0#usize
    fetch1 P c
  else ok (.Err (.Vm .Fault))

theorem two_nums_0 (cs : alloc.vec.Vec prog.Cell) (t1 t2 : Std.U8) (P : prog.Op)
    (hP : ∀ c c1, fetch2 P c c1 = exec.nums c c1 t1 t2) :
    fold.two_nums cs 0#u8 t1 t2 = take2 P cs := by
  unfold fold.two_nums take2; simp only [↓reduceIte, hP]

theorem two_nums_1 (cs : alloc.vec.Vec prog.Cell) (t1 t2 : Std.U8) (P : prog.Op)
    (hP : ∀ c c1, fetch2 P c c1 = exec.ints c c1) :
    fold.two_nums cs 1#u8 t1 t2 = take2 P cs := by
  unfold fold.two_nums take2; simp only [hP]; rfl

theorem two_nums_2 (cs : alloc.vec.Vec prog.Cell) (t1 t2 : Std.U8) (P : prog.Op)
    (hP : ∀ c c1, fetch2 P c c1 = exec.cmps c c1) :
    fold.two_nums cs 2#u8 t1 t2 = take2 P cs := by
  unfold fold.two_nums take2; simp only [hP]; rfl

theorem one_num_eq (cs : alloc.vec.Vec prog.Cell) (t : Std.U8) (P : prog.Op)
    (hP : ∀ c, fetch1 P c = exec.num1 c t) : fold.one_num cs t = take1 P cs := by
  unfold fold.one_num take1; simp only [hP]

theorem one_int_eq (cs : alloc.vec.Vec prog.Cell) : fold.one_int cs = take1 .Neg cs := by
  unfold fold.one_int take1; rfl

/-- A two-operand number operator: `F` computes `int2Res P` on the operands `fetch2 P` reads,
    and the Lean operator is `int2Sem P` on numbers of the tags `P` takes and a type error on
    other operands. -/
theorem fold_int2 (P : prog.Op) (hP : Int2Op P) (F : alloc.vec.Vec prog.Cell → Std.Result fold.Folded)
    (hF : ∀ cs, F cs = do
      let r ← take2 P cs
      match r with
      | .Ok (i, j) => do let r1 ← int2Res P i j; fold.of_cell r1
      | .Err e => fold.of_stop e)
    {lo : Cedarz.Op}
    (hlo2 : ∀ t1 t2 a b, Tags2 P t1 t2 → Cedarz.evalOp Map.empty lo [numVal t1 a, numVal t2 b] =
      (int2Sem Map.empty P t1 t2 a b).map InstrSem.erase)
    (hloerr : ∀ v1 v2, (¬ ∃ t1 t2 a b, Tags2 P t1 t2 ∧ v1 = numVal t1 a ∧ v2 = numVal t2 b) →
      Cedarz.evalOp Map.empty lo [v1, v2] = .error .typeError)
    (hlon : ∀ vs : List Value, vs.length ≠ 2 → Cedarz.evalOp Map.empty lo vs = .error .typeError)
    {cs : alloc.vec.Vec prog.Cell} {vs : List Value} (hcs : List.Forall₂ (CellO M) vs cs.val)
    {f : fold.Folded} (h : F cs = ok f) : FoldR M (Cedarz.evalOp Map.empty lo vs) f := by
  rw [hF] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
  have hl := hcs.length_eq
  unfold take2 at hr
  by_cases h2 : vs.length = 2
  · obtain ⟨v1, v2, rfl⟩ := List.length_eq_two.mp h2
    obtain ⟨c1, c2, hcv⟩ : ∃ c1 c2, cs.val = [c1, c2] :=
      List.length_eq_two.mp (by rw [← hl]; rfl)
    rw [hcv] at hcs
    obtain ⟨h1, h2'⟩ : CellO M v1 c1 ∧ CellO M v2 c2 := by
      rcases hcs with _ | ⟨h1, hcs⟩; rcases hcs with _ | ⟨h2, -⟩; exact ⟨h1, h2⟩
    simp only [(len_eq_two cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, index1 hcv,
      bind_ok] at hr
    rcases spec_ok_imp (fetch2_spec h1.cellR h2'.cellR P hP.cases) hr with
      ⟨t1, t2, ht, rfl, rfl, rfl⟩ | ⟨rfl, hn⟩
    · simp only at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      have hR := spec_ok_imp (int2Res_corr M Map.empty P t1 t2 ht _ _) hr1
      rw [hlo2 t1 t2 _ _ ht]
      exact of_cell_resO (hR.toO (int2Sem_scalar _ P t1 t2 ht _ _)) h
    · simp only [of_stop_fault, ok.injEq] at h; subst h
      rw [hloerr v1 v2 hn]; trivial
  · have : ¬ alloc.vec.Vec.len cs = 2#usize := by rw [len_eq_two]; omega
    simp only [this, ↓reduceIte, ok.injEq] at hr; subst hr
    simp only [of_stop_fault, ok.injEq] at h; subst h
    rw [hlon vs h2]; trivial

/-- A one-operand number operator. -/
theorem fold_int1 (P : prog.Op) (hP : Int1Op P) (F : alloc.vec.Vec prog.Cell → Std.Result fold.Folded)
    (hF : ∀ cs, F cs = do
      let r ← take1 P cs
      match r with
      | .Ok v => do let r1 ← int1Res P v; fold.of_cell r1
      | .Err e => fold.of_stop e)
    {lo : Cedarz.Op}
    (hlo1 : ∀ a, Cedarz.evalOp Map.empty lo [numVal (tag1 P) a] =
      (int1Sem P a).map InstrSem.erase)
    (hloerr : ∀ v, (¬ ∃ a, v = numVal (tag1 P) a) →
      Cedarz.evalOp Map.empty lo [v] = .error .typeError)
    (hlon : ∀ vs : List Value, vs.length ≠ 1 → Cedarz.evalOp Map.empty lo vs = .error .typeError)
    {cs : alloc.vec.Vec prog.Cell} {vs : List Value} (hcs : List.Forall₂ (CellO M) vs cs.val)
    {f : fold.Folded} (h : F cs = ok f) : FoldR M (Cedarz.evalOp Map.empty lo vs) f := by
  rw [hF] at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
  have hl := hcs.length_eq
  unfold take1 at hr
  by_cases h1 : vs.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    obtain ⟨c, hcv⟩ : ∃ c, cs.val = [c] := List.length_eq_one_iff.mp (by rw [← hl]; rfl)
    rw [hcv] at hcs
    have hc : CellO M v c := by rcases hcs with _ | ⟨hc, -⟩; exact hc
    simp only [(len_eq_one cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, bind_ok] at hr
    rcases spec_ok_imp (fetch1_spec hc.cellR P hP) hr with ⟨rfl, rfl⟩ | ⟨rfl, hn⟩
    · simp only at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      have hR := spec_ok_imp (int1Res_corr M P _) hr1
      rw [hlo1]
      exact of_cell_resO (hR.toO (int1Sem_scalar P _)) h
    · simp only [of_stop_fault, ok.injEq] at h; subst h
      rw [hloerr v hn]; trivial
  · have : ¬ alloc.vec.Vec.len cs = 1#usize := by rw [len_eq_one]; omega
    simp only [this, ↓reduceIte, ok.injEq] at hr; subst hr
    simp only [of_stop_fault, ok.injEq] at h; subst h
    rw [hlon vs h1]; trivial

end Ints

/-! ### No entities -/

theorem noEnt_storeR (M : KernelProofs.Mem) :
    KernelProofs.StoreR M fold.NoEntities.Insts.Cedarx_kernelExecEntities () (Map.empty : Entities) := by
  intro a u s o n _ _
  exact ⟨none, rfl, by simp [EntOpt, Map.find?, Map.empty, Map.toList]⟩

/-! ### Attributes of a value that is not a record or an entity -/

theorem attr_record_other {E : Type} (EI : exec.Entities E) (st rq li wk : alloc.vec.Vec Std.U8)
    (ents : E) {M : KernelProofs.Mem} {v : Value} {c : prog.Cell} (hc : CellO M v c)
    (h1 : valTag v ≠ TAG_REC) (h2 : valTag v ≠ TAG_UID) (a : Std.U32) :
    exec.attr_record EI st rq li wk ents c.tag a =
      ok (.Err (.Cedar .TypeError)) := by
  unfold exec.attr_record
  have t1 : ¬ c.tag = mem.TAG_REC := fun e => h1 ((tag_rec_iff hc.tag).mp e)
  have t2 : ¬ c.tag = mem.TAG_UID := fun e => h2 ((tag_uid_iff hc.tag).mp e)
  simp only [t1, t2, ↓reduceIte]

/-! ### Operators that read a value by its address -/

theorem bind_ext' {α β : Type} {x : Std.Result α} {k k' : α → Std.Result β} (h : ∀ a, k a = k' a) :
    Std.bind x k = Std.bind x k' := by rw [funext h]

/-- A one-operand operator that reads a value of tag `t` by address and computes `K s o` on
    its segment `s` and offset `o`. -/
theorem fold_val1 {m : term.Mem} {wk : alloc.vec.Vec Std.U8} (t : Std.U8)
    (htb : toU8 t ≠ 0) (hti : isNum (toU8 t) = false)
    (K : alloc.vec.Vec Std.U8 → Std.Usize → Std.Result (core.result.Result prog.Cell exec.Stop))
    (F : alloc.vec.Vec prog.Cell → Std.Result fold.Folded)
    (hF : ∀ cs, F cs = if alloc.vec.Vec.len cs != 1#usize then ok fold.Folded.Fault else do
      let c ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice prog.Cell) cs 0#usize
      let r ← exec.val_of m.st m.rq m.li wk c t
      match r with
      | .Ok (s, o) => do let r1 ← K s o; fold.of_cell r1
      | .Err e => fold.of_stop e)
    {lo : Cedarz.Op}
    (hsem : ∀ v (x : Std.U32) (o : Std.Usize), valTag v = toU8 t →
      MCorr (memOf m wk) v (toU32 x) → o.val = x.val % 2^30 →
      ∃ R, Cedarz.evalOp Map.empty lo [v] = R.map InstrSem.erase ∧
        K (segOf m.st m.rq m.li wk x) o ⦃ r => ResO (memOf m wk) R r ⦄)
    (herr : ∀ v, valTag v ≠ toU8 t → Cedarz.evalOp Map.empty lo [v] = .error .typeError)
    (hlon : ∀ vs : List Value, vs.length ≠ 1 → Cedarz.evalOp Map.empty lo vs = .error .typeError)
    {cs : alloc.vec.Vec prog.Cell} {vs : List Value}
    (hcs : List.Forall₂ (CellO (memOf m wk)) vs cs.val)
    {f : fold.Folded} (h : F cs = ok f) : FoldR (memOf m wk) (Cedarz.evalOp Map.empty lo vs) f := by
  rw [hF] at h
  have hl := hcs.length_eq
  by_cases h1 : vs.length = 1
  · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
    obtain ⟨c, hcv⟩ : ∃ c, cs.val = [c] := List.length_eq_one_iff.mp (by rw [← hl]; rfl)
    rw [hcv] at hcs
    have hc : CellO (memOf m wk) v c := by rcases hcs with _ | ⟨hc, -⟩; exact hc
    have hne : (alloc.vec.Vec.len cs != 1#usize) = false := by
      simp [(len_eq_one cs).mpr (by simp [hcv])]
    simp only [hne, Bool.false_eq_true, ↓reduceIte, index0 hcv, bind_ok] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    obtain ⟨hok, herr'⟩ := spec_ok_imp (val_of_spec m.st m.rq m.li wk c t) hr
    by_cases ht : c.tag = t
    · obtain ⟨o, ho, rfl⟩ := hok ht
      have htag : toU8 c.tag = toU8 t := by rw [ht]
      have hvt : valTag v = toU8 t := by
        apply UInt8.toNat_inj.mp; rw [← hc.cellR.tag_val, ← toU8_toNat, htag]
      obtain ⟨_, hm⟩ := hc.cellR.addr (by rw [hvt]; exact htb) (by rw [hvt]; exact hti)
      obtain ⟨R, habs, hK⟩ := hsem v _ o hvt hm ho
      simp only at h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      rw [habs]
      exact of_cell_resO (spec_ok_imp hK hr1) h
    · rw [herr' ht] at h
      simp only [of_stop_fault, ok.injEq] at h; subst h
      have hvt : valTag v ≠ toU8 t := by
        intro e; apply ht; apply toU8_inj
        apply UInt8.toNat_inj.mp; rw [← e, toU8_toNat, hc.cellR.tag_val]
      rw [herr v hvt]; trivial
  · have hne : (alloc.vec.Vec.len cs != 1#usize) = true := by
      simp only [bne_iff_ne, ne_eq]; rw [len_eq_one]; omega
    simp only [hne, ↓reduceIte, ok.injEq] at h; subst h
    rw [hlon vs h1]; trivial

/-- `op_ip_range` on at least two cells is Cedar's `isInRange`, with `typeError` exactly when
    a value is not an IP (`BoolR`). -/
theorem op_ip_range_bool (st rq li wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
    (base sp : Std.Usize)
    {vs : List Value} (hsp : sp.val ≤ stack.length) (hb : base.val ≤ sp.val)
    (h2 : base.val + 2 ≤ sp.val)
    (hc : CellsO (Mem.ofVecs st rq li wk) vs stack base.val sp.val) :
    exec.op_ip_range st rq li wk stack base sp ⦃ r => BoolR (call .isInRange vs) r ⦄ := by
  have hvl := hc.length_eq
  simp only [List.length_take, List.length_drop] at hvl
  have hsp' : sp.val ≤ stack.val.length := hsp
  replace hvl : vs.length = sp.val - base.val := by omega
  unfold exec.op_ip_range
  split
  · rename_i hle; exfalso; rw [UScalar.le_equiv] at hle; omega
  rename_i hlt
  replace hlt : base.val < sp.val := by scalar_tac
  have hcell : ∀ k (hk : k < vs.length), ∃ c, stack.val[base.val + k]? = some c ∧
      CellO (Mem.ofVecs st rq li wk) vs[k] c := by
    intro k hk
    obtain ⟨hj, hs, h⟩ := hc.get hsp (base.val + k) (by omega) (by omega)
    refine ⟨_, List.getElem?_eq_getElem hs, ?_⟩
    simpa using h
  simp only [exec.all_ip]
  refine WP.spec_bind (all_ip_loop_spec stack sp hsp base hb) ?_
  intro b hb'
  cases b
  case false =>
    simp only [Bool.false_eq_true, ↓reduceIte, exec.fault, WP.spec_ok]
    have hn : ¬ ∀ x ∈ vs, ∃ ip, x = ipVal ip := by
      intro hall
      apply (show ¬ (false = true) by simp)
      apply hb'.mpr
      intro j hj hjs c hcj
      obtain ⟨c', hc', hco⟩ := hcell (j - base.val) (by omega)
      rw [show base.val + (j - base.val) = j by omega, hcj] at hc'
      cases hc'
      obtain ⟨ip, hip⟩ := hall (vs[j - base.val]'(by omega)) (List.getElem_mem _)
      rw [hip] at hco
      exact toU8_inj (hco.tag.trans toU8_TAG_IP.symm)
    rw [call_isInRange_nonip hn]
    trivial
  case true =>
    simp only [↓reduceIte]
    have hall : ∀ x ∈ vs, ∃ ip, x = ipVal ip := by
      intro x hx
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
      obtain ⟨c, hc', hco⟩ := hcell k hk
      have htag := hb'.mp rfl (base.val + k) (by omega) (by omega) c hc'
      have hv : valTag vs[k] = TAG_IP := by rw [← hco.tag, htag, toU8_TAG_IP]
      obtain ⟨ip, hy⟩ := valTag_ip hv
      exact ⟨ip, hy⟩
    obtain ⟨ips, rfl⟩ := ips_of vs hall
    simp only [List.length_map] at hvl
    rcases ips with _ | ⟨t, rest⟩
    · simp at hvl; omega
    simp only [List.length_cons] at hvl
    obtain ⟨c0, hc0, hcv0⟩ := hcell 0 (by simp)
    simp only [Nat.add_zero] at hc0
    step as ⟨c, hcc⟩
    have hc' : stack.val[base.val]? = some c := by rw [hcc]; exact List.getElem?_eq_getElem _
    rw [hc0] at hc'; cases hc'
    refine ip_fields_cell st rq li wk c0 t (by simpa using hcv0) _ ?_
    intro f hf
    step as ⟨i1, hi1⟩
    simp only [exec.any_in_range]
    refine WP.spec_bind (any_in_range_loop_spec st rq li wk stack sp f t hf rest (base.val + 1)
      (by omega) hsp ?_ i1 (by omega) (by omega)) ?_
    · intro k hk
      obtain ⟨c, h1, h2⟩ := hcell (k + 1) (by simp; omega)
      exact ⟨c, by rw [← h1]; congr 1; omega, by simpa using h2⟩
    intro b1 hb1
    rw [hi1, Nat.sub_self, List.drop_zero] at hb1
    subst hb1
    simp only [WP.spec_ok]
    rcases rest with _ | ⟨r, rs⟩
    · simp at hvl; omega
    · rw [call_isInRange_ips]; rfl

set_option hygiene false in
/-- The `hloerr` obligation of a two-operand operator: in each case where Cedar's operation
    succeeds, give the tags of the operands. -/
local macro "num_err2" : tactic => `(tactic| (
  intro v1 v2 hn
  simp only [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn]
  first | unfold apply₂ | unfold call
  split
  all_goals try (rename_i hl; simp only [List.cons.injEq, and_true] at hl; obtain ⟨rfl, rfl⟩ := hl)
  all_goals first
    | rfl
    | contradiction
    | (exfalso; apply hn; first
        | exact ⟨TAG_INT, TAG_INT, _, _, ⟨rfl, .inl rfl⟩, (numVal_int _).symm, (numVal_int _).symm⟩
        | exact ⟨TAG_DT, TAG_DT, _, _, ⟨rfl, .inr (.inl rfl)⟩, (numVal_dt _).symm, (numVal_dt _).symm⟩
        | exact ⟨TAG_DUR, TAG_DUR, _, _, ⟨rfl, .inr (.inr rfl)⟩, (numVal_dur _).symm,
            (numVal_dur _).symm⟩
        | exact ⟨TAG_INT, TAG_INT, _, _, ⟨rfl, rfl⟩, (numVal_int _).symm, (numVal_int _).symm⟩
        | exact ⟨TAG_DEC, TAG_DEC, _, _, ⟨rfl, rfl⟩, (numVal_dec _).symm, (numVal_dec _).symm⟩
        | exact ⟨TAG_DT, TAG_DUR, _, _, ⟨rfl, rfl⟩, (numVal_dt _).symm, (numVal_dur _).symm⟩
        | exact ⟨TAG_DT, TAG_DT, _, _, ⟨rfl, rfl⟩, (numVal_dt _).symm, (numVal_dt _).symm⟩)))

set_option hygiene false in
/-- The `hloerr` obligation of a one-operand operator. -/
local macro "num_err1" : tactic => `(tactic| (
  intro v hn
  simp only [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn]
  first | unfold apply₁ | unfold call
  split
  all_goals try (rename_i hl; simp only [List.cons.injEq, and_true] at hl; subst hl)
  all_goals first
    | rfl
    | contradiction
    | (exfalso; apply hn; first
        | exact ⟨_, (numVal_int _).symm⟩
        | exact ⟨_, (numVal_dt _).symm⟩
        | exact ⟨_, (numVal_dur _).symm⟩)))

set_option hygiene false in
/-- The `hlon` obligation: an operator on the wrong number of operands. -/
local macro "num_len" : tactic => `(tactic| (
  intro vs hv
  rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
    simp_all [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn, call, Except.map]))

set_option hygiene false in
/-- A case of `fold_spec` for a two-operand number operator. -/
local macro "num_case2 " P:term:max F:term:max : tactic => `(tactic| (
  simp only [fold.fold] at h
  refine fold_int2 $P trivial $F ?_ ?_ ?_ ?_ hcs h
  rotate_left
  · intro t1 t2 a b _; rfl
  · num_err2
  · num_len))

set_option hygiene false in
/-- A case of `fold_spec` for a one-operand number operator. -/
local macro "num_case1 " P:term:max F:term:max : tactic => `(tactic| (
  simp only [fold.fold] at h
  refine fold_int1 $P trivial $F ?_ ?_ ?_ ?_ hcs h
  rotate_left
  · intro a; rfl
  · num_err1
  · num_len))

/-! ### The fold -/

section Main
variable {m : term.Mem} {wk : alloc.vec.Vec Std.U8}

theorem fold_spec (hplat : System.Platform.numBits = 64) {o : term.SOp} {lo : Cedarz.Op}
    (ho : OpR o lo) (hfo : Folds lo) {cs : alloc.vec.Vec prog.Cell} {vs : List Value}
    (hcs : List.Forall₂ (CellO (memOf m wk)) vs cs.val) (hcan : ∀ v ∈ vs, Canonical v)
    (hn : ∀ k, lo = .ext (.isInRange k) → vs.length = k)
    {f : fold.Folded} (h : fold.fold m wk o cs = ok f) :
    FoldR (memOf m wk) (Cedarz.evalOp Map.empty lo vs) f := by
  cases ho
  case lt =>
    num_case2 .Lt (fun cs => fold.cmp_nums cs 2#u8 0#u8)
    intro cs; unfold fold.cmp_nums; dsimp only
    rw [two_nums_2 cs _ _ .Lt (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case le =>
    num_case2 .Le (fun cs => fold.cmp_nums cs 2#u8 1#u8)
    intro cs; unfold fold.cmp_nums; dsimp only
    rw [two_nums_2 cs _ _ .Le (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case add =>
    num_case2 .Add (fun cs => fold.arith cs 0#u8)
    intro cs; unfold fold.arith; dsimp only
    rw [two_nums_1 cs _ _ .Add (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case sub =>
    num_case2 .Sub (fun cs => fold.arith cs 1#u8)
    intro cs; unfold fold.arith; dsimp only
    rw [two_nums_1 cs _ _ .Sub (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case mul =>
    num_case2 .Mul (fun cs => fold.arith cs 2#u8)
    intro cs; unfold fold.arith; dsimp only
    rw [two_nums_1 cs _ _ .Mul (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case decLt =>
    num_case2 .DecLt (fun cs => fold.cmp_nums cs 0#u8 0#u8)
    intro cs; unfold fold.cmp_nums; dsimp only
    rw [two_nums_0 cs _ _ .DecLt (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case decLe =>
    num_case2 .DecLe (fun cs => fold.cmp_nums cs 0#u8 1#u8)
    intro cs; unfold fold.cmp_nums; dsimp only
    rw [two_nums_0 cs _ _ .DecLe (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case decGt =>
    num_case2 .DecGt (fun cs => fold.cmp_nums cs 0#u8 2#u8)
    intro cs; unfold fold.cmp_nums; dsimp only
    rw [two_nums_0 cs _ _ .DecGt (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case decGe =>
    num_case2 .DecGe (fun cs => fold.cmp_nums cs 0#u8 3#u8)
    intro cs; unfold fold.cmp_nums; dsimp only
    rw [two_nums_0 cs _ _ .DecGe (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case dtOffset =>
    num_case2 .DtOffset (fun cs => fold.dt_arith cs false)
    intro cs; unfold fold.dt_arith; dsimp only
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [two_nums_0 cs _ _ .DtOffset (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case dtSince =>
    num_case2 .DtSince (fun cs => fold.dt_arith cs true)
    intro cs; unfold fold.dt_arith; dsimp only
    simp only [↓reduceIte]
    rw [two_nums_0 cs _ _ .DtSince (fun _ _ => rfl)]; congr 1; funext r
    rcases r with ⟨i, j⟩ | e <;> simp [int2Res, fold.of_cell]
  case neg =>
    num_case1 .Neg (fun cs => do
      let r ← fold.one_int cs
      match r with
      | .Ok v => do let r1 ← exec.neg_or v; fold.of_cell r1
      | .Err e => fold.of_stop e)
    intro cs; rw [one_int_eq]; rfl
  case durMs =>
    num_case1 .DurMs (fun cs => do
      let r ← fold.one_num cs mem.TAG_DUR
      match r with
      | .Ok v => do let c ← exec.cint v; ok (fold.Folded.Val c)
      | .Err e => fold.of_stop e)
    intro cs; rw [one_num_eq cs _ .DurMs (fun _ => rfl)]
    congr 1; funext r; rcases r with v | e <;> simp [int1Res, fold.of_cell]
  case durSecs =>
    num_case1 .DurSecs (fun cs => fold.dur cs 1000#i64)
    intro cs; unfold fold.dur; dsimp only
    rw [one_num_eq cs _ .DurSecs (fun _ => rfl)]; congr 1; funext r
    rcases r with v | e <;> simp [int1Res, fold.of_cell]
  case durMins =>
    num_case1 .DurMins (fun cs => fold.dur cs 60000#i64)
    intro cs; unfold fold.dur; dsimp only
    rw [one_num_eq cs _ .DurMins (fun _ => rfl)]; congr 1; funext r
    rcases r with v | e <;> simp [int1Res, fold.of_cell]
  case durHours =>
    num_case1 .DurHours (fun cs => fold.dur cs 3600000#i64)
    intro cs; unfold fold.dur; dsimp only
    rw [one_num_eq cs _ .DurHours (fun _ => rfl)]; congr 1; funext r
    rcases r with v | e <;> simp [int1Res, fold.of_cell]
  case durDays =>
    num_case1 .DurDays (fun cs => fold.dur cs ext.MS_PER_DAY)
    intro cs; unfold fold.dur; dsimp only
    rw [one_num_eq cs _ .DurDays (fun _ => rfl)]; congr 1; funext r
    rcases r with v | e <;> simp [int1Res, fold.of_cell]
  case dtTime =>
    num_case1 .DtTime (fun cs => do
      let r ← fold.one_num cs mem.TAG_DT
      match r with
      | .Ok v => do
        let i ← ext.time_of_day v; let c ← exec.cnum mem.TAG_DUR i; ok (fold.Folded.Val c)
      | .Err e => fold.of_stop e)
    intro cs; rw [one_num_eq cs _ .DtTime (fun _ => rfl)]
    congr 1; funext r; rcases r with v | e <;> simp [int1Res, fold.of_cell]
  case dtDate =>
    num_case1 .DtDate (fun cs => do
      let r ← fold.one_num cs mem.TAG_DT
      match r with
      | .Ok v => do let r1 ← exec.date_or v; fold.of_cell r1
      | .Err e => fold.of_stop e)
    intro cs; rw [one_num_eq cs _ .DtDate (fun _ => rfl)]; rfl
  case not =>
    simp only [fold.fold] at h
    have hl := hcs.length_eq
    by_cases h1 : vs.length = 1
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
      obtain ⟨c, hcv⟩ : ∃ c, cs.val = [c] := List.length_eq_one_iff.mp (by rw [← hl]; rfl)
      rw [hcv] at hcs
      have hc : CellO (memOf m wk) v c := by rcases hcs with _ | ⟨hc, -⟩; exact hc
      simp only [(len_eq_one cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, bind_ok] at h
      by_cases htag : c.tag = mem.TAG_BOOL
      · obtain ⟨b, rfl⟩ := (tag_bool_iff hc.cellR).mp htag
        simp only [htag, ↓reduceIte] at h
        obtain ⟨c1, hc1, h⟩ := bind_eq_ok.mp h
        simp only [ok.injEq] at h; subst h
        have := spec_ok_imp (not_cell _ c b hc.cellR) hc1
        simp only [Cedarz.evalOp, apply₁, ResR, Except.map, erase_prim] at this ⊢
        exact ⟨cellO_of_scalar (.inl ⟨_, rfl⟩) this, canonical_prim _⟩
      · simp only [htag, ↓reduceIte, ok.injEq] at h; subst h
        have hnb : ∀ b, v ≠ .prim (.bool b) := fun b hv => htag ((tag_bool_iff hc.cellR).mpr ⟨b, hv⟩)
        simp only [Cedarz.evalOp]; rw [apply₁_not_err hnb]; trivial
    · simp only [show ¬ alloc.vec.Vec.len cs = 1#usize by rw [len_eq_one]; omega, ↓reduceIte,
        ok.injEq] at h
      subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp] <;> trivial
  case eq =>
    simp only [fold.fold] at h
    have hl := hcs.length_eq
    by_cases h2 : vs.length = 2
    · obtain ⟨v1, v2, rfl⟩ := List.length_eq_two.mp h2
      obtain ⟨c1, c2, hcv⟩ : ∃ c1 c2, cs.val = [c1, c2] :=
        List.length_eq_two.mp (by rw [← hl]; rfl)
      rw [hcv] at hcs
      obtain ⟨h1, h2'⟩ : CellO (memOf m wk) v1 c1 ∧ CellO (memOf m wk) v2 c2 := by
        rcases hcs with _ | ⟨h1, hcs⟩; rcases hcs with _ | ⟨h2, -⟩; exact ⟨h1, h2⟩
      simp only [(len_eq_two cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, index1 hcv,
        bind_ok] at h
      obtain ⟨b, hb, h⟩ := bind_eq_ok.mp h
      have hbv := spec_ok_imp (cell_eq_corr m.st m.rq m.li wk hplat (hcan v1 (by simp))
        (hcan v2 (by simp)) h1 h2') hb
      obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
      simp only [ok.injEq] at h; subst h
      have := spec_ok_imp (cbool_ocorr (memOf m wk) b (v1 == v2) (by
        rw [Bool.eq_iff_iff, hbv]; simp)) hc
      simp only [Cedarz.evalOp, apply₂, Except.map, erase_prim]
      exact ⟨this, canonical_prim _⟩
    · simp only [show ¬ alloc.vec.Vec.len cs = 2#usize by rw [len_eq_two]; omega, ↓reduceIte,
        ok.injEq] at h
      subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp] <;> trivial
  case contains =>
    simp only [fold.fold] at h
    have hl := hcs.length_eq
    by_cases h2 : vs.length = 2
    · obtain ⟨v1, v2, rfl⟩ := List.length_eq_two.mp h2
      obtain ⟨c1, c2, hcv⟩ : ∃ c1 c2, cs.val = [c1, c2] :=
        List.length_eq_two.mp (by rw [← hl]; rfl)
      rw [hcv] at hcs
      obtain ⟨h1, h2'⟩ : CellO (memOf m wk) v1 c1 ∧ CellO (memOf m wk) v2 c2 := by
        rcases hcs with _ | ⟨h1, hcs⟩; rcases hcs with _ | ⟨h2, -⟩; exact ⟨h1, h2⟩
      simp only [(len_eq_two cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, index1 hcv,
        bind_ok] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      have hR := spec_ok_imp (op_contains_corr m.st m.rq m.li wk hplat Map.empty (hcan v1 (by simp)) (hcan v2 (by simp)) h1 h2') hr
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      have := bool_cell_fold (M := memOf m wk) hR hr1 h
      simpa [Cedarz.evalOp] using this
    · simp only [show ¬ alloc.vec.Vec.len cs = 2#usize by rw [len_eq_two]; omega, ↓reduceIte,
        ok.injEq] at h
      subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp] <;> trivial
  case containsAll =>
    simp only [fold.fold] at h
    have hl := hcs.length_eq
    by_cases h2 : vs.length = 2
    · obtain ⟨v1, v2, rfl⟩ := List.length_eq_two.mp h2
      obtain ⟨c1, c2, hcv⟩ : ∃ c1 c2, cs.val = [c1, c2] :=
        List.length_eq_two.mp (by rw [← hl]; rfl)
      rw [hcv] at hcs
      obtain ⟨h1, h2'⟩ : CellO (memOf m wk) v1 c1 ∧ CellO (memOf m wk) v2 c2 := by
        rcases hcs with _ | ⟨h1, hcs⟩; rcases hcs with _ | ⟨h2, -⟩; exact ⟨h1, h2⟩
      simp only [(len_eq_two cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, index1 hcv,
        bind_ok] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      have hR := spec_ok_imp (op_contains_set_corr m.st m.rq m.li wk hplat true Map.empty (hcan v1 (by simp)) (hcan v2 (by simp)) h1 h2') hr
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      have := bool_cell_fold (M := memOf m wk) hR hr1 h
      simpa [Cedarz.evalOp] using this
    · simp only [show ¬ alloc.vec.Vec.len cs = 2#usize by rw [len_eq_two]; omega, ↓reduceIte,
        ok.injEq] at h
      subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp] <;> trivial
  case containsAny =>
    simp only [fold.fold] at h
    have hl := hcs.length_eq
    by_cases h2 : vs.length = 2
    · obtain ⟨v1, v2, rfl⟩ := List.length_eq_two.mp h2
      obtain ⟨c1, c2, hcv⟩ : ∃ c1 c2, cs.val = [c1, c2] :=
        List.length_eq_two.mp (by rw [← hl]; rfl)
      rw [hcv] at hcs
      obtain ⟨h1, h2'⟩ : CellO (memOf m wk) v1 c1 ∧ CellO (memOf m wk) v2 c2 := by
        rcases hcs with _ | ⟨h1, hcs⟩; rcases hcs with _ | ⟨h2, -⟩; exact ⟨h1, h2⟩
      simp only [(len_eq_two cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, index1 hcv,
        bind_ok] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      have hR := spec_ok_imp (op_contains_set_corr m.st m.rq m.li wk hplat false Map.empty (hcan v1 (by simp)) (hcan v2 (by simp)) h1 h2') hr
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      have := bool_cell_fold (M := memOf m wk) hR hr1 h
      simpa [Cedarz.evalOp] using this
    · simp only [show ¬ alloc.vec.Vec.len cs = 2#usize by rw [len_eq_two]; omega, ↓reduceIte,
        ok.injEq] at h
      subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp] <;> trivial
  case mem => exact hfo.elim
  case hasTag => exact hfo.elim
  case getTag => exact hfo.elim
  case exists_ => exact hfo.elim
  case getAttr bs a hb =>
    simp only [fold.fold] at h
    have hl := hcs.length_eq
    by_cases h1 : vs.length = 1
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
      obtain ⟨c, hcv⟩ : ∃ c, cs.val = [c] := List.length_eq_one_iff.mp (by rw [← hl]; rfl)
      rw [hcv] at hcs
      have hc : CellO (memOf m wk) v c := by rcases hcs with _ | ⟨hc, -⟩; exact hc
      have hcv' := hcan v (by simp)
      simp only [(len_eq_one cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, bind_ok] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      by_cases hv : valTag v = TAG_REC ∨ valTag v = TAG_UID
      · have hR := spec_ok_imp (op_get_attr_store m.st m.rq m.li wk hplat _ () Map.empty
          (noEnt_storeR _) c v bs _ a hcv' hc hb) hr
        have hne : getAttr v a Map.empty ≠ .error .typeError := by
          rcases hv with hv | hv
          · obtain ⟨kvs, rfl⟩ := valTag_rec hv
            cases hf : (Map.mk kvs).find? a <;> simp [getAttr, attrsOf, Map.findOrErr, hf]
          · obtain ⟨u, rfl⟩ := valTag_uid hv
            simp [getAttr, attrsOf, Entities.attrs, Map.findOrErr, Map.find?, Map.empty,
              Map.toList]
        have := of_cell_resO (hR.resO hne) h
        simpa [Cedarz.evalOp] using this
      · push_neg at hv
        have e : exec.op_get_attr fold.NoEntities.Insts.Cedarx_kernelExecEntities m.st m.rq m.li
            wk () c bs core.num.U32.MAX = ok (.Err (.Cedar .TypeError)) := by
          unfold exec.op_get_attr
          simp only [exec.addr_of, bind_ok,
            attr_record_other _ m.st m.rq m.li wk () hc hv.1 hv.2, branch_err,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          simp [core.convert.FromSame]
        rw [e] at hr; obtain rfl := ok_inj' hr
        simp only [fold.of_cell, fold.of_stop, ok.injEq] at h; subst h
        simp only [Cedarz.evalOp, getAttr, attrsOf_other hv.1 hv.2]; trivial
    · simp only [show ¬ alloc.vec.Vec.len cs = 1#usize by rw [len_eq_one]; omega, ↓reduceIte,
        ok.injEq] at h
      subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp] <;> trivial
  case hasAttr bs a hb =>
    simp only [fold.fold] at h
    have hl := hcs.length_eq
    by_cases h1 : vs.length = 1
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.mp h1
      obtain ⟨c, hcv⟩ : ∃ c, cs.val = [c] := List.length_eq_one_iff.mp (by rw [← hl]; rfl)
      rw [hcv] at hcs
      have hc : CellO (memOf m wk) v c := by rcases hcs with _ | ⟨hc, -⟩; exact hc
      have hcv' := hcan v (by simp)
      simp only [(len_eq_one cs).mpr (by simp [hcv]), ↓reduceIte, index0 hcv, bind_ok] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      by_cases hv : valTag v = TAG_REC ∨ valTag v = TAG_UID
      · have hR := spec_ok_imp (op_has_attr_store m.st m.rq m.li wk hplat _ () Map.empty
          (noEnt_storeR _) c v bs a hcv' hc hb) hr
        have hne : hasAttr v a Map.empty ≠ .error .typeError := by
          rcases hv with hv | hv
          · obtain ⟨kvs, rfl⟩ := valTag_rec hv; simp [hasAttr, attrsOf]
          · obtain ⟨u, rfl⟩ := valTag_uid hv; simp [hasAttr, attrsOf]
        have := bool_cell_fold (M := memOf m wk) (hR.boolR hne) hr1 h
        simpa [Cedarz.evalOp] using this
      · push_neg at hv
        have e : exec.op_has_attr fold.NoEntities.Insts.Cedarx_kernelExecEntities m.st m.rq m.li
            wk () c bs = ok (.Err (.Cedar .TypeError)) := by
          unfold exec.op_has_attr
          simp only [exec.addr_of, bind_ok,
            attr_record_other _ m.st m.rq m.li wk () hc hv.1 hv.2, branch_err,
            core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual]
          simp [core.convert.FromSame]
        rw [e] at hr; obtain rfl := ok_inj' hr
        simp only [exec.bool_res, ok.injEq] at hr1; subst hr1
        simp only [fold.of_cell, fold.of_stop, ok.injEq] at h; subst h
        simp only [Cedarz.evalOp, hasAttr, attrsOf_other hv.1 hv.2]; trivial
    · simp only [show ¬ alloc.vec.Vec.len cs = 1#usize by rw [len_eq_one]; omega, ↓reduceIte,
        ok.injEq] at h
      subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp] <;> trivial
  case isEmpty =>
    simp only [fold.fold] at h
    refine fold_val1 mem.TAG_SET (by rw [toU8_TAG_SET]; decide) (by rw [toU8_TAG_SET]; decide)
      (fun s o => do
        let i1 ← mem.count s o
        let c1 ← exec.cbool (i1 = 0#u32)
        ok (core.result.Result.Ok c1))
      (fun cs => fold.is_empty m wk cs) (fun cs => by
        unfold fold.is_empty; dsimp only
        by_cases hc : (alloc.vec.Vec.len cs != 1#usize) = true <;> simp only [hc, ↓reduceIte]
        refine bind_ext' fun c => bind_ext' fun r => ?_
        rcases r with ⟨s, o⟩ | e
        · simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
        · rfl) ?_ ?_ ?_ hcs h
    · intro v x o hvt hm ho
      have hts : valTag v = TAG_SET := by rw [hvt, toU8_TAG_SET]
      obtain ⟨vs, rfl⟩ := valTag_set hts
      refine ⟨apply₁ .isEmpty (.set (Set.mk vs)), rfl, ?_⟩
      have e : apply₁ .isEmpty (.set (Set.mk vs)) = .ok (.prim (.bool (Set.mk vs).isEmpty)) := by
        simp [apply₁]
      rw [e]
      simp only [MCorr, Mem.count, seg_ofVecs, off_toU32, size_ofVecs] at hm
      obtain ⟨_, hsz, hcnt, _⟩ := hm
      have hob : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
      step as ⟨n, hn⟩
      have hn' : n.val = vs.length := by
        rw [← hcnt, ← toU32_toNat, hn (by rw [ho]; omega), ho]
      refine cbool_res _ _ _ ?_
      cases vs with
      | nil =>
        have : n = 0#u32 := (UScalar.eq_equiv _ _).mpr (by rw [hn']; rfl)
        simp [this, Cedar.Data.Set.isEmpty, Cedar.Data.Set.empty]
      | cons a l =>
        have : ¬ n = 0#u32 := fun e => by
          have := (UScalar.eq_equiv _ _).mp e; rw [hn'] at this; simp at this
        simp [this, Cedar.Data.Set.isEmpty, Cedar.Data.Set.empty]
    · intro v hvt
      rw [toU8_TAG_SET] at hvt
      have : apply₁ .isEmpty v = .error .typeError := by
        unfold apply₁; split <;> simp_all [valTag]
      simp only [Cedarz.evalOp, this]; rfl
    · intro vs hv
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp, InstrSem.extCall, Except.map]
  case like pat p hp =>
    simp only [fold.fold] at h
    refine fold_val1 mem.TAG_STR (by rw [toU8_TAG_STR]; decide) (by rw [toU8_TAG_STR]; decide)
      (fun s o => do
        let (q, n) ← mem.str_view s o
        let b ← ext.wildcard s q n pat
        let c1 ← exec.cbool b
        ok (core.result.Result.Ok c1))
      (fun cs => fold.like m wk cs pat) (fun cs => by
        unfold fold.like; dsimp only
        by_cases hc : (alloc.vec.Vec.len cs != 1#usize) = true <;> simp only [hc, ↓reduceIte]
        refine bind_ext' fun c => bind_ext' fun r => ?_
        rcases r with ⟨s, o⟩ | e
        · simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
          refine bind_ext' fun p => ?_
          rcases p with ⟨q, n⟩
          simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
        · rfl) ?_ ?_ ?_ hcs h
    · intro v x o hvt hm ho
      obtain ⟨t, rfl⟩ := valTag_str (by rw [hvt, toU8_TAG_STR])
      refine ⟨apply₁ (.like p) (.prim (.string t)), rfl, ?_⟩
      simp only [MCorr, MStrAt, Mem.strLen, seg_ofVecs, off_toU32, size_ofVecs, ← ho] at hm
      obtain ⟨_, hsz, hbytes⟩ := hm
      have hob : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
      refine WP.spec_bind (str_view_spec _ o hob) ?_
      rintro ⟨q, n⟩ ⟨hq, hn⟩
      have hn' := hn (by omega)
      simp only [Std.uncurry_apply_pair]
      refine WP.spec_bind (Like.wildcard_apply₁ _ q n pat t p hp (by rw [hq, hn']; omega)
        (by rw [hq, hn']; exact hbytes)) ?_
      intro b hb
      rw [hb]
      exact cbool_res _ _ _ rfl
    · intro v hvt
      rw [toU8_TAG_STR] at hvt
      simp only [Cedarz.evalOp, apply₁_like_err hvt]; rfl
    · intro vs hv
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp, InstrSem.extCall, Except.map]
  case isType bs str hb =>
    simp only [fold.fold] at h
    refine fold_val1 mem.TAG_UID (by rw [toU8_TAG_UID]; decide) (by rw [toU8_TAG_UID]; decide)
      (fun s o => do
        let (q, n) ← mem.uid_ty s o
        let b ← if n = alloc.vec.Vec.len bs then mem.bytes_eq s q bs 0#usize n else ok false
        let c1 ← exec.cbool b
        ok (core.result.Result.Ok c1))
      (fun cs => fold.is_type m wk cs bs) (fun cs => by
        unfold fold.is_type; dsimp only
        by_cases hc : (alloc.vec.Vec.len cs != 1#usize) = true <;> simp only [hc, ↓reduceIte]
        refine bind_ext' fun c => bind_ext' fun r => ?_
        rcases r with ⟨s, o⟩ | e
        · simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
          refine bind_ext' fun p => ?_
          rcases p with ⟨q, n⟩
          simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
        · rfl) ?_ ?_ ?_ hcs h
    · intro v x o hvt hm ho
      obtain ⟨u, rfl⟩ := valTag_uid (by rw [hvt, toU8_TAG_UID])
      refine ⟨.ok (.prim (.bool (encName u.ty == str))), by
        simp [Cedarz.evalOp, Except.map, erase_prim], ?_⟩
      simp only [MCorr, MUidAt, Mem.uidKeyLen, Mem.uidTl, Mem.uidEl, seg_ofVecs, off_toU32,
        size_ofVecs, bytesAt_toBytes, ← ho] at hm
      obtain ⟨_, hsz, htl, hel, hbytes⟩ := hm
      have hob : o.val < 2^30 := by rw [ho]; exact Nat.mod_lt _ (by decide)
      refine WP.spec_bind (uid_ty_spec _ o hob) ?_
      rintro ⟨q, n⟩ ⟨hq, hn⟩
      have hn' : n.val = (utf8 (encName u.ty)).length := by rw [hn (by omega), htl]
      simp only [Std.uncurry_apply_pair]
      have hty := uid_ty_bytes _ o.val _ _ _ (by omega) hbytes
      have hiff : encName u.ty = str ↔ (utf8 (encName u.ty)).length = bs.length ∧
          ((segOf m.st m.rq m.li wk x).val.drop (o.val + 5)).take
            (utf8 (encName u.ty)).length = bs.val := by
        constructor
        · intro e
          have hl := congrArg List.length hb
          rw [List.length_map] at hl
          refine ⟨by rw [e]; exact hl.symm, map_toU8_inj ?_⟩
          rw [hty, hb, e]
        · rintro ⟨_, he⟩
          have := congrArg (List.map toU8) he
          rw [hty, hb] at this
          exact utf8_inj this
      have hbs : (if n = alloc.vec.Vec.len bs then mem.bytes_eq (segOf m.st m.rq m.li wk x) q bs 0#usize n
          else ok false) ⦃ b =>
          b = (encName u.ty == str) ⦄ := by
        by_cases hlen : n = alloc.vec.Vec.len bs
        · have hlv : n.val = bs.length := by rw [hlen]; simp
          simp only [hlen, ↓reduceIte]
          refine WP.spec_mono (bytes_eq_spec _ q bs 0#usize (alloc.vec.Vec.len bs)) ?_
          intro b hb'
          have hlen' : (alloc.vec.Vec.len bs).val = bs.length := by simp
          have h0 : (0#usize).val = 0 := by simp
          simp only [hlen', h0, hq, Nat.zero_add, List.drop_zero, List.take_length, le_refl,
            true_and] at hb'
          rw [Bool.eq_iff_iff, hb', beq_iff_eq, hiff, ← hn', hlv]
          constructor
          · rintro ⟨_, he⟩; exact ⟨rfl, he⟩
          · rintro ⟨_, he⟩; exact ⟨by omega, he⟩
        · simp only [hlen, ↓reduceIte, WP.spec_ok]
          symm
          rw [Bool.eq_false_iff, ne_eq, beq_iff_eq, hiff]
          rintro ⟨hl, _⟩
          apply hlen; apply (UScalar.eq_equiv _ _).mpr; rw [hn', hl]; simp
      refine WP.spec_bind hbs ?_
      intro b hb'
      exact cbool_res _ _ _ hb'
    · intro v hvt
      rw [toU8_TAG_UID] at hvt
      rcases v with ⟨_ | _ | _ | u⟩ | _ | _ | _ <;> simp_all [valTag, Cedarz.evalOp]
    · intro vs hv
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp, InstrSem.extCall, Except.map]
  case ipV4 =>
    simp only [fold.fold] at h
    refine fold_val1 mem.TAG_IP (by rw [toU8_TAG_IP]; decide) (by rw [toU8_TAG_IP]; decide)
      (fun s o => do
        let t ← mem.ip_fields s o
        let b ← (ok (¬ t.1) : Std.Result Bool)
        let c1 ← exec.cbool b
        ok (core.result.Result.Ok c1))
      (fun cs => fold.ip_test m wk cs 0#u8) (fun cs => by
        unfold fold.ip_test; dsimp only
        by_cases hc : (alloc.vec.Vec.len cs != 1#usize) = true <;> simp only [hc, ↓reduceIte]
        refine bind_ext' fun c => bind_ext' fun r => ?_
        rcases r with ⟨s, o⟩ | e
        · simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
          refine bind_ext' fun t => ?_
          rcases t with ⟨b1, p1, h1, l1⟩
          simp [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
        · rfl) ?_ ?_ ?_ hcs h
    · intro v x o hvt hm ho
      obtain ⟨ip, rfl⟩ := valTag_ip (by rw [hvt, toU8_TAG_IP])
      refine ⟨call .isIpv4 [.ext (.ipaddr ip)], rfl, ?_⟩
      have hc : call .isIpv4 [.ext (.ipaddr ip)] = .ok (.prim (.bool (ip.isV4))) := rfl
      rw [hc]
      exact ip_test m.st m.rq m.li wk x o ip hm ho _ _ (by
        intro t ht
        have := congrArg Prod.fst ht
        simp only [fieldsL] at this
        simp only [WP.spec_ok, this]
        cases ip <;> rfl)
    · intro v hvt
      rw [toU8_TAG_IP] at hvt
      simp only [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn]
      rw [call_ip_err hvt (by simp)]; rfl
    · intro vs hv
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn, call, Except.map]
  case ipV6 =>
    simp only [fold.fold] at h
    refine fold_val1 mem.TAG_IP (by rw [toU8_TAG_IP]; decide) (by rw [toU8_TAG_IP]; decide)
      (fun s o => do
        let t ← mem.ip_fields s o
        let b ← (ok t.1 : Std.Result Bool)
        let c1 ← exec.cbool b
        ok (core.result.Result.Ok c1))
      (fun cs => fold.ip_test m wk cs 1#u8) (fun cs => by
        unfold fold.ip_test; dsimp only
        by_cases hc : (alloc.vec.Vec.len cs != 1#usize) = true <;> simp only [hc, ↓reduceIte]
        refine bind_ext' fun c => bind_ext' fun r => ?_
        rcases r with ⟨s, o⟩ | e
        · simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
          refine bind_ext' fun t => ?_
          rcases t with ⟨b1, p1, h1, l1⟩
          simp [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
        · rfl) ?_ ?_ ?_ hcs h
    · intro v x o hvt hm ho
      obtain ⟨ip, rfl⟩ := valTag_ip (by rw [hvt, toU8_TAG_IP])
      refine ⟨call .isIpv6 [.ext (.ipaddr ip)], rfl, ?_⟩
      have hc : call .isIpv6 [.ext (.ipaddr ip)] = .ok (.prim (.bool (ip.isV6))) := rfl
      rw [hc]
      exact ip_test m.st m.rq m.li wk x o ip hm ho _ _ (by
        intro t ht
        have := congrArg Prod.fst ht
        simp only [fieldsL] at this
        simp only [WP.spec_ok, this]
        cases ip <;> rfl)
    · intro v hvt
      rw [toU8_TAG_IP] at hvt
      simp only [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn]
      rw [call_ip_err hvt (by simp)]; rfl
    · intro vs hv
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn, call, Except.map]
  case ipLoopback =>
    simp only [fold.fold] at h
    refine fold_val1 mem.TAG_IP (by rw [toU8_TAG_IP]; decide) (by rw [toU8_TAG_IP]; decide)
      (fun s o => do
        let t ← mem.ip_fields s o
        let b ← ext.ip_is_loopback t
        let c1 ← exec.cbool b
        ok (core.result.Result.Ok c1))
      (fun cs => fold.ip_test m wk cs 2#u8) (fun cs => by
        unfold fold.ip_test; dsimp only
        by_cases hc : (alloc.vec.Vec.len cs != 1#usize) = true <;> simp only [hc, ↓reduceIte]
        refine bind_ext' fun c => bind_ext' fun r => ?_
        rcases r with ⟨s, o⟩ | e
        · simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
          refine bind_ext' fun t => ?_
          rcases t with ⟨b1, p1, h1, l1⟩
          simp [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
        · rfl) ?_ ?_ ?_ hcs h
    · intro v x o hvt hm ho
      obtain ⟨ip, rfl⟩ := valTag_ip (by rw [hvt, toU8_TAG_IP])
      refine ⟨call .isLoopback [.ext (.ipaddr ip)], rfl, ?_⟩
      have hc : call .isLoopback [.ext (.ipaddr ip)] = .ok (.prim (.bool (ip.isLoopback))) := rfl
      rw [hc]
      exact ip_test m.st m.rq m.li wk x o ip hm ho _ _ (fun t ht => ip_is_loopback_corr t ip ht)
    · intro v hvt
      rw [toU8_TAG_IP] at hvt
      simp only [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn]
      rw [call_ip_err hvt (by simp)]; rfl
    · intro vs hv
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn, call, Except.map]
  case ipMulticast =>
    simp only [fold.fold] at h
    refine fold_val1 mem.TAG_IP (by rw [toU8_TAG_IP]; decide) (by rw [toU8_TAG_IP]; decide)
      (fun s o => do
        let t ← mem.ip_fields s o
        let b ← ext.ip_is_multicast t
        let c1 ← exec.cbool b
        ok (core.result.Result.Ok c1))
      (fun cs => fold.ip_test m wk cs 3#u8) (fun cs => by
        unfold fold.ip_test; dsimp only
        by_cases hc : (alloc.vec.Vec.len cs != 1#usize) = true <;> simp only [hc, ↓reduceIte]
        refine bind_ext' fun c => bind_ext' fun r => ?_
        rcases r with ⟨s, o⟩ | e
        · simp only [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
          refine bind_ext' fun t => ?_
          rcases t with ⟨b1, p1, h1, l1⟩
          simp [uncurry_apply_pair, Std.bind_assoc, bind_ok, fold.of_cell]
        · rfl) ?_ ?_ ?_ hcs h
    · intro v x o hvt hm ho
      obtain ⟨ip, rfl⟩ := valTag_ip (by rw [hvt, toU8_TAG_IP])
      refine ⟨call .isMulticast [.ext (.ipaddr ip)], rfl, ?_⟩
      have hc : call .isMulticast [.ext (.ipaddr ip)] = .ok (.prim (.bool (ip.isMulticast))) := rfl
      rw [hc]
      exact ip_test m.st m.rq m.li wk x o ip hm ho _ _ (fun t ht => ip_is_multicast_corr t ip ht)
    · intro v hvt
      rw [toU8_TAG_IP] at hvt
      simp only [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn]
      rw [call_ip_err hvt (by simp)]; rfl
    · intro vs hv
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩ <;>
        simp_all [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn, call, Except.map]
  case ipRange k =>
    simp only [fold.fold] at h
    have hvk := hn k.val rfl
    have hl := hcs.length_eq
    unfold fold.ip_range at h
    simp only [lift, bind_ok] at h
    have hk : (UScalar.cast .Usize k).val = k.val := cast_u32_usize k
    have hne : (alloc.vec.Vec.len cs != UScalar.cast .Usize k) = false := by
      simp only [bne_eq_false_iff_eq]
      apply UScalar.eq_of_val_eq; rw [alloc.vec.Vec.len_val, hk]; simp [alloc.vec.Vec.length]; omega
    simp only [hne, Bool.false_eq_true, ↓reduceIte] at h
    have hev : Cedarz.evalOp Map.empty (.ext (.isInRange k.val)) vs =
        (call .isInRange vs).map InstrSem.erase := by simp [Cedarz.evalOp, InstrSem.extCall, ExtOp.fn]
    rw [hev]
    by_cases h2 : vs.length < 2
    · have : alloc.vec.Vec.len cs < 2#usize := by
        rw [UScalar.lt_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte, ok.injEq] at h; subst h
      rcases list_shapes vs with rfl | ⟨a, rfl⟩ | ⟨a, b, rfl⟩ | ⟨a, b, c, r, rfl⟩
      · simp [call, Except.map]; trivial
      · rw [call_isInRange_one]; trivial
      · simp at h2
      · simp at h2
    · have : ¬ alloc.vec.Vec.len cs < 2#usize := by
        rw [UScalar.lt_equiv, alloc.vec.Vec.len_val]; simp [alloc.vec.Vec.length]; omega
      simp only [this, ↓reduceIte] at h
      obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
      obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
      have hB := spec_ok_imp (op_ip_range_bool m.st m.rq m.li wk cs 0#usize (alloc.vec.Vec.len cs)
        (by simp) (by simp) (by simp [alloc.vec.Vec.length]; omega)
        (by simp only [CellsO, alloc.vec.Vec.len_val]; simpa using hcs)) hr
      exact bool_cell_fold hB hr1 h

end Main

end CedarzProofs
