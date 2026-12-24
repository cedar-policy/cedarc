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

import CedarcProofs.SchemaIntern
import CedarcProofs.WellFormed

/-!
# Compilation of a schema to its tables

Refinement of `compile_type` … `compile_schema` of `kernel/src/schema_check.rs` against
`compileType` … `compileSchema` (`CedarcSpec/Exec/SchemaCheck.lean:108-233`).

Each theorem carries the node table: from `RTbl t t'` and `TblInv t'` before the call to
`RTbl` and `TblInv` of the tables after it, by `intern_rel` (`SchemaIntern.lean`). The
compilation of a type is proved by induction on the depth `d`: `compile_type` at `d + 1` calls
`compile_type` at `d` for a set and `compile_record` at `d`, which is `compileType` at `d + 1`
on a record and calls `compile_type` at `d` on each field. `compileSchema` starts from the empty
table, where `TblInv` holds by `tblInv_empty`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc.Schema

namespace CedarcProofs

/-! ### `eidsOf` -/

/-- The eids of the actions of `l` whose type is `ety` (the `filterMap` of `eidsOf`). -/
def actEids (ety : EntityType) (l : List (EntityUID × ActionSchemaEntry)) : List String :=
  l.filterMap fun (u, _) => if u.ty == ety then some u.eid else none

theorem action_eids_loop_rel {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry}
    {acts' : ActionSchema} (ha : RActs acts acts') {ety : cedarc_kernel.types.Name}
    {ety' : EntityType} (hn : RName ety ety') :
    ∀ (i : Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (acc : List String),
      List.Forall₂ RStr out.val acc → ∀ r,
      cedarc_kernel.schema_check.action_eids_loop acts ety out i = ok r →
      List.Forall₂ RStr r.val (acc ++ actEids ety' (acts'.toList.drop i.val)) := by
  intro i out acc hacc r h
  have hl := ha.length_eq
  induction hm : acts.val.length - i.val generalizing i out acc with
  | zero =>
    rw [cedarc_kernel.schema_check.action_eids_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      simpa [actEids] using hacc
  | succ m ih =>
    rw [cedarc_kernel.schema_check.action_eids_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      have hil : i.val < acts'.toList.length := by omega
      obtain ⟨c, hc, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hc
      obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
      obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
      obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
      have ec := ha.get hi hil
      simp only [List.get_eq_getElem] at ec
      have eb := name_eq_rel ec.1.1 hn hb
      have e1 := add1_eq_ok hi1
      rw [List.drop_eq_getElem_cons hil]
      have hacc1 : List.Forall₂ RStr out1.val
          (acc ++ if acts'.toList[i.val].1.ty = ety' then [acts'.toList[i.val].1.eid] else []) := by
        subst eb
        split at ho1
        · rename_i hb'
          simp only [deref_bind] at ho1
          obtain ⟨v, hv, hp⟩ := bind_eq_ok ho1
          rw [clone_bytes_ok _ _ hv] at hp
          simp only [decide_eq_true_eq] at hb'
          rw [push_eq_ok hp]; simp only [hb', ↓reduceIte]
          exact List.rel_append hacc (List.Forall₂.cons ec.1.2 List.Forall₂.nil)
        · rename_i hb'
          simp only [Result.ok.injEq] at ho1; subst ho1
          simp only [decide_eq_true_eq] at hb'
          simpa [hb'] using hacc
      have := ih i1 out1 _ hacc1 h4 (by omega)
      rw [e1] at this
      obtain ⟨⟨u, a⟩, _⟩ : ∃ p, p = acts'.toList[i.val] := ⟨_, rfl⟩
      revert this
      generalize acts'.toList[i.val] = p
      obtain ⟨u, a⟩ := p
      intro this
      by_cases hu : u.ty = ety' <;> simp_all [actEids]
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem eids_of_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : cedarc_kernel.types.Name} {ety' : EntityType} (hn : RName ety ety')
    {e : cedarc_kernel.schema_tables.Eids} (h : cedarc_kernel.schema_check.eids_of s ety = ok e) :
    REids e (eidsOf s' ety') := by
  unfold cedarc_kernel.schema_check.eids_of at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  have hacts := action_eids_loop_rel hs.2 hn
  unfold eidsOf
  rw [map_find?_eq]
  rcases find_ets_rel hs.1 hn ho with ⟨rfl, hf⟩ | ⟨k, rfl, hk, hf⟩
  · rw [hf]
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2
    have := hacts 0#usize _ [] List.Forall₂.nil v hv
    simpa [REids, actEids] using this
  · rw [hf]
    obtain ⟨ee, hee, h2⟩ := bind_eq_ok h1
    obtain ⟨hk', rfl⟩ := index_eq_ok hee
    have ec := hs.1.get hk' hk
    simp only [List.get_eq_getElem] at ec
    obtain ⟨_, er⟩ := ec
    revert er h2
    generalize s.ets.val[k.val].entry = re
    generalize s'.ets.toList[k.val] = p
    obtain ⟨pt, pe⟩ := p
    intro h2 er
    cases re <;> cases pe <;> simp only [REntry] at er
    · simp only [Result.ok.injEq] at h2; subst h2; simp [REids]
    · rename_i es eids
      obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
      rw [clone_path_ok _ _ hv] at h3
      obtain ⟨v1, hv1, h4⟩ := bind_eq_ok h3
      simp only [Result.ok.injEq] at h4; subst h4
      have := hacts 0#usize es eids.elts er v1 hv1
      simpa [REids, actEids, Set.toList] using this

/-! ### `keysSorted` -/

theorem keysSorted_cons2 {β} (x y : Attr × β) (rest : List (Attr × β)) :
    keysSorted (x :: y :: rest) = (decide (x.1 < y.1) && keysSorted (y :: rest)) := by
  obtain ⟨_, _⟩ := x; obtain ⟨_, _⟩ := y; rfl

theorem keys_sorted_rel {fs : alloc.vec.Vec cedarc_kernel.types.Field}
    {l : List (Attr × QualifiedType)} (hf : List.Forall₂ RFieldP fs.val l) {b : Bool}
    (h : cedarc_kernel.schema_check.keys_sorted fs = ok b) : b = keysSorted l := by
  have hl := hf.length_eq
  suffices H : ∀ i : Usize, i.val ≤ fs.val.length →
      cedarc_kernel.schema_check.keys_sorted_loop fs i = ok b → b = keysSorted (l.drop i.val) by
    simpa using H 0#usize (Nat.zero_le _) h
  intro i hi0 h
  induction hm : fs.val.length - i.val generalizing i with
  | zero =>
    rw [cedarc_kernel.schema_check.keys_sorted_loop.eq_1] at h
    obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
    have e2 := sub_ok hi2
    simp at e2
    split at h1
    · rename_i hgt; rw [gt_iff_lt, UScalar.lt_equiv] at hgt; simp at hgt; omega
    · simp only [Result.ok.injEq] at h1; subst h1
      rw [List.drop_eq_nil_of_le (by omega)]; rfl
  | succ m ih =>
    rw [cedarc_kernel.schema_check.keys_sorted_loop.eq_1] at h
    obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
    have e2 := sub_ok hi2
    simp at e2
    split at h1
    · rename_i hgt; rw [gt_iff_lt, UScalar.lt_equiv] at hgt; simp at hgt
      obtain ⟨f, hf0, h2⟩ := bind_eq_ok h1
      obtain ⟨i3, hi3, h3⟩ := bind_eq_ok h2
      obtain ⟨f1, hf1, h4⟩ := bind_eq_ok h3
      obtain ⟨c, hc, h5⟩ := bind_eq_ok h4
      have e3 := add1_eq_ok hi3
      obtain ⟨hlt0, rfl⟩ := index_eq_ok hf0
      obtain ⟨hlt1, rfl⟩ := index_eq_ok hf1
      have hl0 : i.val < l.length := by omega
      have hl1 : i.val + 1 < l.length := by omega
      have ea := hf.get hlt0 hl0
      have eb := hf.get hlt1 (by omega)
      simp only [List.get_eq_getElem] at ea eb
      have ec := bytes_lt_rel ea.1 eb.1 hc
      simp only [e3] at ec
      rw [List.drop_eq_getElem_cons hl0, List.drop_eq_getElem_cons hl1, keysSorted_cons2,
        ← List.drop_eq_getElem_cons hl1, ← ec]
      split at h5
      · rename_i hc'
        rw [ih i3 (by omega) h5 (by omega), e3, hc']; rfl
      · rename_i hc'
        simp only [Result.ok.injEq] at h5; subst h5
        simp [hc']
    · rename_i hgt; rw [gt_iff_lt, UScalar.lt_equiv] at hgt; simp at hgt
      simp only [Result.ok.injEq] at h1; subst h1
      have : l.drop i.val = [l[i.val]'(by omega)] := by
        rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega)]
      rw [this]; rfl

/-! ### `compileType` and `compileFields` -/

/-- A step that changes the table: the Rust result `r` and the Lean result `r'` hold related
    tables, `TblInv` holds of the Lean one, and the values are related by `R`. -/
def RStep {α β : Type} (R : α → β → Prop) (r : cedarc_kernel.schema_check.Tbl × α)
    (r' : Except String (Tbl × β)) : Prop :=
  ∃ t' x', r' = .ok (t', x') ∧ RTbl r.1 t' ∧ TblInv t' ∧ R r.2 x'

/-- `compile_type` at a depth whose value is `d` refines `compileType` at `d`. -/
def TypeRel (s : cedarc_kernel.types.Schema) (s' : Schema) (d : Nat) : Prop :=
  ∀ (dU : Usize), dU.val = d → ∀ (ns : cedarc_kernel.schema_check.Tbl) (ns' : Tbl)
    (t : cedarc_kernel.types.CedarType) (t' : CedarType) (r : cedarc_kernel.schema_check.Tbl × Usize),
    RTbl ns ns' → TblInv ns' → RTy t t' →
    cedarc_kernel.schema_check.compile_type s ns dU t = ok (.Ok r) →
    RStep RNat r (compileType s' ns' d t')

theorem intern_step {t : cedarc_kernel.schema_check.Tbl} {t' : Tbl} (ht : RTbl t t')
    (hi : TblInv t') {n : cedarc_kernel.schema_tables.Node} {n' : Node} (hn : RNode n n')
    {r : cedarc_kernel.schema_check.Tbl × Usize}
    (h : cedarc_kernel.schema_check.intern t n = ok r) : RStep RNat r (.ok (intern t' n')) := by
  obtain ⟨t2, j⟩ := r
  obtain ⟨t2', e, h1, h2⟩ := intern_rel ht hi hn h
  exact ⟨t2', _, by rw [e], h1, h2, rfl⟩

theorem intern_ok_step {t : cedarc_kernel.schema_check.Tbl} {t' : Tbl} (ht : RTbl t t')
    (hi : TblInv t') {n : cedarc_kernel.schema_tables.Node} {n' : Node} (hn : RNode n n')
    {r : cedarc_kernel.schema_check.Tbl × Usize}
    (h : (do let p ← cedarc_kernel.schema_check.intern t n; ok (core.result.Result.Ok p) :
      Aeneas.Std.Result (core.result.Result (cedarc_kernel.schema_check.Tbl × Usize)
        cedarc_kernel.err.SchemaErr)) = ok (.Ok r)) : RStep RNat r (.ok (intern t' n')) := by
  obtain ⟨p, hp, h1⟩ := bind_eq_ok h
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
  exact intern_step ht hi hn hp

theorem getType_eq (q : QualifiedType) : q.getType = qty q := by cases q <;> rfl

theorem isRequired_eq {r : Bool} {t : cedarc_kernel.types.CedarType} {q : QualifiedType}
    (h : RQual r t q) : q.isRequired = r := by
  cases r <;> cases q <;> simp_all [RQual, Qualified.isRequired]

theorem compile_fields_loop_rel {s : cedarc_kernel.types.Schema} {s' : Schema} {d : Nat}
    (hP : TypeRel s s' d) {dU : Usize} (hd : dU.val = d)
    {fs : alloc.vec.Vec cedarc_kernel.types.Field} {L : List (Attr × QualifiedType)}
    (hf : List.Forall₂ RFieldP fs.val L) :
    ∀ (k : Usize) (t : cedarc_kernel.schema_check.Tbl) (t' : Tbl)
      (out : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Bool × Usize)) (acc : List (Attr × Bool × Nat))
      (r : cedarc_kernel.schema_check.Tbl × alloc.vec.Vec (alloc.vec.Vec Std.U8 × Bool × Usize)),
      RTbl t t' → TblInv t' → List.Forall₂ RField out.val acc →
      cedarc_kernel.schema_check.compile_fields_loop s dU fs t out k = ok (.Ok r) →
      ∃ t2' fs', compileFields s' t' d (L.drop k.val) = .ok (t2', fs') ∧ RTbl r.1 t2' ∧
        TblInv t2' ∧ List.Forall₂ RField r.2.val (acc ++ fs') := by
  intro k t t' out acc r ht hi hacc h
  have hl := hf.length_eq
  induction hm : fs.val.length - k.val generalizing k t t' out acc with
  | zero =>
    rw [cedarc_kernel.schema_check.compile_fields_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨t', [], by simp [compileFields], ht, hi, by simpa using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_check.compile_fields_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      obtain ⟨f, hf0, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hf0
      obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
      have ef := hf.get hk hkl
      simp only [List.get_eq_getElem] at ef
      rw [List.drop_eq_getElem_cons hkl]
      revert ef
      generalize L[k.val] = p
      obtain ⟨a, q⟩ := p
      intro ef
      obtain ⟨ea, eq⟩ := ef
      have eq' := (RQual_iff.mp eq).1
      rcases rr with ⟨t1, i1⟩ | e
      · obtain ⟨t1', x', hc, ht1, hi1, hx⟩ := hP dU hd t t' _ _ _ ht hi eq' hrr
        rw [← getType_eq] at hc
        dsimp only at h2
        obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
        rw [clone_bytes_ok _ _ hv] at h3
        obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
        obtain ⟨k1, hk1, h5⟩ := bind_eq_ok h4
        have hacc1 : List.Forall₂ RField out1.val (acc ++ [(a, q.isRequired, x')]) := by
          rw [push_eq_ok ho1]
          refine List.rel_append hacc (List.Forall₂.cons ⟨ea, ?_, hx⟩ List.Forall₂.nil)
          exact (isRequired_eq eq).symm
        obtain ⟨t2', fs', hc2, ht2, hi2, hr⟩ := ih k1 t1 t1' out1 _ ht1 hi1 hacc1 h5
          (by have := add1_eq_ok hk1; omega)
        rw [add1_eq_ok hk1] at hc2
        refine ⟨t2', (a, q.isRequired, x') :: fs', ?_, ht2, hi2, by simpa using hr⟩
        simp only [compileFields, hc, Bind.bind, Except.bind, hc2]
      · simp at h2
    · rename_i hk; rw [usize_lt_len] at hk; omega

/-- `compile_record` at a depth whose value is `d` is the `.record` case of `compileType` at
    `d + 1`. -/
theorem compile_record_rel {s : cedarc_kernel.types.Schema} {s' : Schema} {d : Nat}
    (hP : TypeRel s s' d) {dU : Usize} (hd : dU.val = d)
    {fs : alloc.vec.Vec cedarc_kernel.types.Field} {m : RecordType} (hf : RFields fs.val m.toList)
    {ns : cedarc_kernel.schema_check.Tbl} {ns' : Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    {r : cedarc_kernel.schema_check.Tbl × Usize}
    (h : cedarc_kernel.schema_check.compile_record s ns dU fs = ok (.Ok r)) :
    RStep RNat r (compileType s' ns' (d + 1) (.record m)) := by
  rw [RFields_iff] at hf
  unfold cedarc_kernel.schema_check.compile_record at h
  obtain ⟨b, hb, h1⟩ := bind_eq_ok h
  have eb := keys_sorted_rel hf hb
  simp only [compileType]
  split at h1
  · rename_i hb'
    rw [← eb, hb']; simp only [↓reduceIte]
    obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
    rcases rr with ⟨t1, nfs⟩ | e
    · unfold cedarc_kernel.schema_check.compile_fields at hrr
      obtain ⟨t1', fs', hc, ht1, hi1, hr⟩ :=
        compile_fields_loop_rel hP hd hf 0#usize ns ns' _ [] _ ht hi (by simp) hrr
      have h0 : (0#usize).val = 0 := rfl
      simp only [h0, List.drop_zero] at hc
      dsimp only at h2
      obtain ⟨p, hp, h3⟩ := bind_eq_ok h2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      obtain ⟨t2', x', e2, ht2, hi2, hx⟩ :=
        intern_step ht1 hi1 (n' := .record fs') (by simpa [RNode] using hr) hp
      refine ⟨t2', x', ?_, ht2, hi2, hx⟩
      simp only [hc, Bind.bind, Except.bind]
      exact e2
    · simp at h2
  · simp at h1

/-- `compile_type` refines `compileType` at every depth. -/
theorem compile_type_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') :
    ∀ d, TypeRel s s' d := by
  intro d
  induction d with
  | zero =>
    intro dU hd ns ns' t t' r ht hi hT h
    unfold cedarc_kernel.schema_check.compile_type at h
    split at h
    · simp at h
    · rename_i h0; exact absurd (UScalar.eq_of_val_eq (by simpa using hd)) h0
  | succ d ih =>
    intro dU hd ns ns' t t' r ht hi hT h
    unfold cedarc_kernel.schema_check.compile_type at h
    split at h
    · rename_i h0; subst h0; simp at hd
    · have hd1 : ∀ i : Usize, (dU - 1#usize : Aeneas.Std.Result Usize) = ok i → i.val = d := by
        intro i hi1; have := sub_ok hi1; simp at this; omega
      cases t with
      | Bool b =>
        cases t' <;> simp only [RTy] at hT
        subst hT
        cases b <;> dsimp only at h <;> simp only [compileType, absBT] <;> exact intern_ok_step ht hi (by simp [RNode]) h
      | Int => cases t' <;> simp only [RTy] at hT; dsimp only at h; simp only [compileType]; exact intern_ok_step ht hi (by simp [RNode]) h
      | Str => cases t' <;> simp only [RTy] at hT; dsimp only at h; simp only [compileType]; exact intern_ok_step ht hi (by simp [RNode]) h
      | Entity n =>
        cases t' <;> simp only [RTy] at hT
        rename_i n'
        dsimp only at h
        obtain ⟨c, hc, h1⟩ := bind_eq_ok h
        rw [clone_name_ok _ _ hc] at h1
        obtain ⟨e, he, h2⟩ := bind_eq_ok h1
        simp only [compileType]
        exact intern_ok_step ht hi (n' := .entity n' (eidsOf s' n'))
          (by simp only [RNode]; exact ⟨hT, eids_of_rel hs hT he⟩) h2
      | Set t1 =>
        cases t' <;> simp only [RTy] at hT
        rename_i t1'
        dsimp only at h
        obtain ⟨i, hi1, h1⟩ := bind_eq_ok h
        obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
        rcases rr with ⟨ns1, j⟩ | e
        · obtain ⟨ns1', j', hc, ht1, hi2, hj⟩ := ih i (hd1 i hi1) ns ns' t1 t1' _ ht hi hT hrr
          dsimp only at h2
          obtain ⟨p, hp, h3⟩ := bind_eq_ok h2
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
          obtain ⟨t2', x', e2, ht2, hi3, hx⟩ :=
            intern_step ht1 hi2 (n' := .set j') (by simpa [RNode, RNat] using hj) hp
          refine ⟨t2', x', ?_, ht2, hi3, hx⟩
          simp only [compileType, hc, Bind.bind, Except.bind]
          exact e2
        · simp at h2
      | Record fs =>
        cases t' <;> simp only [RTy] at hT
        dsimp only at h
        obtain ⟨i, hi1, h1⟩ := bind_eq_ok h
        simp only [deref_bind] at h1
        exact compile_record_rel ih (hd1 i hi1) hT ht hi h1
      | Ext e =>
        cases t' <;> simp only [RTy] at hT
        subst hT
        cases e <;> dsimp only at h <;> simp only [compileType, absExt] <;> exact intern_ok_step ht hi (by simp [RNode]) h

/-! ### Entity nodes, tags, entries and actions -/

theorem entity_nodes_loop_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {tys : alloc.vec.Vec cedarc_kernel.types.Name} {L : List EntityType}
    (hL : List.Forall₂ RName tys.val L) :
    ∀ (k : Usize) (t : cedarc_kernel.schema_check.Tbl) (t' : Tbl) (out : alloc.vec.Vec Usize)
      (acc : List Nat) (r : cedarc_kernel.schema_check.Tbl × alloc.vec.Vec Usize),
      RTbl t t' → TblInv t' → List.Forall₂ RNat out.val acc →
      cedarc_kernel.schema_check.entity_nodes_loop s tys t out k = ok r →
      RTbl r.1 (entityNodes s' t' (L.drop k.val)).1 ∧ TblInv (entityNodes s' t' (L.drop k.val)).1 ∧
        List.Forall₂ RNat r.2.val (acc ++ (entityNodes s' t' (L.drop k.val)).2) := by
  intro k t t' out acc r ht hi hacc h
  have hl := hL.length_eq
  induction hm : tys.val.length - k.val generalizing k t t' out acc with
  | zero =>
    rw [cedarc_kernel.schema_check.entity_nodes_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨ht, hi, by simpa [entityNodes] using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_check.entity_nodes_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      obtain ⟨n, hn0, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hn0
      obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
      rw [clone_name_ok _ _ hc] at h2
      obtain ⟨e, he, h3⟩ := bind_eq_ok h2
      obtain ⟨p, hp, h4⟩ := bind_eq_ok h3
      obtain ⟨t1, j⟩ := p
      obtain ⟨out1, ho1, h5⟩ := bind_eq_ok h4
      obtain ⟨k1, hk1, h6⟩ := bind_eq_ok h5
      have en := hL.get hk hkl
      simp only [List.get_eq_getElem] at en
      obtain ⟨t1', ei, ht1, hi1⟩ := intern_rel ht hi
        (n' := .entity L[k.val] (eidsOf s' L[k.val]))
        (by simp only [RNode]; exact ⟨en, eids_of_rel hs en he⟩) hp
      have hacc1 : List.Forall₂ RNat out1.val (acc ++ [j.val]) := by
        rw [push_eq_ok ho1]
        exact List.rel_append hacc (List.Forall₂.cons rfl List.Forall₂.nil)
      have := ih k1 t1 t1' out1 _ ht1 hi1 hacc1 h6 (by have := add1_eq_ok hk1; omega)
      rw [add1_eq_ok hk1] at this
      rw [List.drop_eq_getElem_cons hkl]
      simp only [entityNodes, ei]
      simpa using this
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem entity_nodes_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {tys : alloc.vec.Vec cedarc_kernel.types.Name} {L : List EntityType}
    (hL : List.Forall₂ RName tys.val L) {t : cedarc_kernel.schema_check.Tbl} {t' : Tbl}
    (ht : RTbl t t') (hi : TblInv t') {r : cedarc_kernel.schema_check.Tbl × alloc.vec.Vec Usize}
    (h : cedarc_kernel.schema_check.entity_nodes s t tys = ok r) :
    RTbl r.1 (entityNodes s' t' L).1 ∧ TblInv (entityNodes s' t' L).1 ∧
      List.Forall₂ RNat r.2.val (entityNodes s' t' L).2 := by
  have := entity_nodes_loop_rel hs hL 0#usize t t' _ [] r ht hi (by simp) h
  simpa using this

theorem max_depth_sub {i : Usize}
    (h : (cedarc_kernel.schema_check.MAX_DEPTH - 1#usize : Aeneas.Std.Result Usize) = ok i) :
    i.val = 999 := by
  have := sub_ok h
  simp only [cedarc_kernel.schema_check.MAX_DEPTH] at this
  simpa using this

theorem compile_tags_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {t : Option cedarc_kernel.types.CedarType} {t' : Option CedarType} (hT : ROptTy t t')
    {ns : cedarc_kernel.schema_check.Tbl} {ns' : Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    {r : cedarc_kernel.schema_check.Tbl × Option Usize}
    (h : cedarc_kernel.schema_check.compile_tags s ns t = ok (.Ok r)) :
    RStep (ROpt RNat) r (compileTags s' ns' t') := by
  unfold cedarc_kernel.schema_check.compile_tags at h
  cases t <;> cases t' <;> simp only [ROptTy] at hT
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    exact ⟨ns', none, rfl, ht, hi, trivial⟩
  · rename_i ty ty'
    obtain ⟨rr, hrr, h1⟩ := bind_eq_ok h
    rcases rr with ⟨ns1, j⟩ | e
    · have hd : cedarc_kernel.schema_check.MAX_DEPTH.val = maxDepth := by
        simp [cedarc_kernel.schema_check.MAX_DEPTH, maxDepth]
      obtain ⟨ns1', j', hc, ht1, hi1, hj⟩ :=
        compile_type_rel hs maxDepth _ hd ns ns' ty ty' _ ht hi hT hrr
      simp at h1; subst h1
      refine ⟨ns1', some j', ?_, ht1, hi1, hj⟩
      simp only [compileTags, hc]; rfl
    · simp at h1

theorem compile_std_entry_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : cedarc_kernel.types.Name} {ety' : EntityType} (hn : RName ety ety')
    {e : cedarc_kernel.types.StdEntry} {e' : StandardSchemaEntry} (he : RStdEntry e e')
    {ns : cedarc_kernel.schema_check.Tbl} {ns' : Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    {r : cedarc_kernel.schema_check.Tbl × cedarc_kernel.schema_tables.EntityEntry}
    (h : cedarc_kernel.schema_check.compile_std_entry s ns ety e = ok (.Ok r)) :
    RStep REntityEntry r (compileEntry s' ns' ety' (.standard e')) := by
  unfold cedarc_kernel.schema_check.compile_std_entry at h
  obtain ⟨i, hi0, h1⟩ := bind_eq_ok h
  obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
  rcases rr with ⟨ns1, a⟩ | x
  · obtain ⟨ns1', a', hc1, ht1, hi1, ha⟩ :=
      compile_record_rel (compile_type_rel hs 999) (max_depth_sub hi0) he.2.1 ht hi hrr
    obtain ⟨p, hp, h3⟩ := bind_eq_ok h2
    obtain ⟨ns2, anc⟩ := p
    obtain ⟨ht2, hi2, hanc⟩ := entity_nodes_rel hs he.1 ht1 hi1 hp
    obtain ⟨rr2, hrr2, h4⟩ := bind_eq_ok h3
    rcases rr2 with ⟨ns3, tg⟩ | x
    · obtain ⟨ns3', tg', hc3, ht3, hi3, htg⟩ := compile_tags_rel hs he.2.2 ht2 hi2 hrr2
      obtain ⟨c, hc, h5⟩ := bind_eq_ok h4
      rw [clone_name_ok _ _ hc] at h5
      simp at h5; subst h5
      refine ⟨ns3', Cedarc.Schema.EntityEntry.mk ety' .any a'
        (entityNodes s' ns1' e'.ancestors.elts).2 tg', ?_,
        ht3, hi3, by simp only [REntityEntry]; exact ⟨hn, trivial, ha, hanc, htg⟩⟩
      simp only [Nat.reduceAdd] at hc1
      simp only [compileEntry, maxDepth, EntitySchemaEntry.attrs, EntitySchemaEntry.ancestors,
        EntitySchemaEntry.tags?, Set.toList, hc1, Bind.bind, Except.bind]
      rw [hc3]
    · simp at h4
  · simp at h2

theorem compile_enum_entry_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : cedarc_kernel.types.Name} {ety' : EntityType} (hn : RName ety ety')
    {es : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {es' : Cedar.Data.Set String}
    (he : List.Forall₂ RStr es.val es'.elts)
    {ns : cedarc_kernel.schema_check.Tbl} {ns' : Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    {r : cedarc_kernel.schema_check.Tbl × cedarc_kernel.schema_tables.EntityEntry}
    (h : cedarc_kernel.schema_check.compile_enum_entry s ns ety es = ok (.Ok r)) :
    RStep REntityEntry r (compileEntry s' ns' ety' (.enum es')) := by
  unfold cedarc_kernel.schema_check.compile_enum_entry at h
  obtain ⟨i, hi0, h1⟩ := bind_eq_ok h
  obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
  rcases rr with ⟨ns1, a⟩ | x
  · obtain ⟨ns1', a', hc1, ht1, hi1, ha⟩ :=
      compile_record_rel (m := Map.empty) (compile_type_rel hs 999) (max_depth_sub hi0)
        (by simp [alloc.vec.Vec.new, RFields, Map.empty, Map.toList]) ht hi hrr
    obtain ⟨p, hp, h3⟩ := bind_eq_ok h2
    obtain ⟨ns2, anc⟩ := p
    obtain ⟨ht2, hi2, hanc⟩ := entity_nodes_rel hs (L := []) (by simp [alloc.vec.Vec.new]) ht1 hi1 hp
    obtain ⟨c, hc, h4⟩ := bind_eq_ok h3
    rw [clone_name_ok _ _ hc] at h4
    obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
    rw [clone_path_ok _ _ hv] at h5
    simp at h5; subst h5
    simp only [entityNodes] at ht2 hi2 hanc
    refine ⟨ns1', Cedarc.Schema.EntityEntry.mk ety' (.oneOf es'.toList) a' [] none, ?_, ht2, hi2, by simp only [REntityEntry]; exact ⟨hn, he, ha, hanc, trivial⟩⟩
    simp only [Nat.reduceAdd] at hc1
    simp only [compileEntry, maxDepth, EntitySchemaEntry.attrs, EntitySchemaEntry.ancestors,
      EntitySchemaEntry.tags?, hc1, Bind.bind, Except.bind]
    rfl
  · simp at h2

theorem compile_entry_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : cedarc_kernel.types.Name} {ety' : EntityType} (hn : RName ety ety')
    {e : cedarc_kernel.types.Entry} {e' : EntitySchemaEntry} (he : REntry e e')
    {ns : cedarc_kernel.schema_check.Tbl} {ns' : Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    {r : cedarc_kernel.schema_check.Tbl × cedarc_kernel.schema_tables.EntityEntry}
    (h : cedarc_kernel.schema_check.compile_entry s ns ety e = ok (.Ok r)) :
    RStep REntityEntry r (compileEntry s' ns' ety' e') := by
  unfold cedarc_kernel.schema_check.compile_entry at h
  cases e <;> cases e' <;> simp only [REntry] at he
  · exact compile_std_entry_rel hs hn he ht hi h
  · exact compile_enum_entry_rel hs hn he ht hi h

theorem compile_action_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {uid : cedarc_kernel.types.Uid} {uid' : EntityUID} (hu : RUid uid uid')
    {a : cedarc_kernel.types.ActEntry} {a' : ActionSchemaEntry} (ha : RActEntry a a')
    {ns : cedarc_kernel.schema_check.Tbl} {ns' : Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    {r : cedarc_kernel.schema_check.Tbl × cedarc_kernel.schema_tables.ActionEntry}
    (h : cedarc_kernel.schema_check.compile_action s ns uid a = ok (.Ok r)) :
    RStep RActionEntry r (compileAction s' ns' uid' a') := by
  unfold cedarc_kernel.schema_check.compile_action at h
  obtain ⟨p1, hp1, h1⟩ := bind_eq_ok h
  obtain ⟨ns1, pr⟩ := p1
  obtain ⟨ht1, hi1, hpr⟩ := entity_nodes_rel hs ha.1 ht hi hp1
  obtain ⟨p2, hp2, h2⟩ := bind_eq_ok h1
  obtain ⟨ns2, rs⟩ := p2
  obtain ⟨ht2, hi2, hrs⟩ := entity_nodes_rel hs ha.2.1 ht1 hi1 hp2
  obtain ⟨i, hi0, h3⟩ := bind_eq_ok h2
  obtain ⟨rr, hrr, h4⟩ := bind_eq_ok h3
  rcases rr with ⟨ns3, c⟩ | x
  · obtain ⟨ns3', c', hc, ht3, hi3, hcx⟩ :=
      compile_record_rel (compile_type_rel hs 999) (max_depth_sub hi0) ha.2.2.2 ht2 hi2 hrr
    obtain ⟨b, hb, h5⟩ := bind_eq_ok h4
    have eb := uids_sorted_rel ha.2.2.1 hb
    split at h5
    · rename_i hb'
      obtain ⟨u, hu0, h6⟩ := bind_eq_ok h5
      rw [clone_uid_ok _ _ hu0] at h6
      obtain ⟨v, hv, h7⟩ := bind_eq_ok h6
      rw [clone_uids_ok _ _ hv] at h7
      simp at h7; subst h7
      refine ⟨ns3', Cedarc.Schema.ActionEntry.mk uid' a'.ancestors.elts
        (entityNodes s' ns' a'.appliesToPrincipal.elts).2
        (entityNodes s' (entityNodes s' ns' a'.appliesToPrincipal.elts).1
          a'.appliesToResource.elts).2 c', ?_, ht3, hi3,
        by simp only [RActionEntry]; exact ⟨hu, ha.2.2.1, hpr, hrs, hcx⟩⟩
      simp only [Nat.reduceAdd] at hc
      rw [eb] at hb'
      simp only [compileAction, maxDepth, Set.toList, hc, Bind.bind, Except.bind, hb',
        ↓reduceIte]
    · simp at h5
  · simp at h4

theorem compile_entries_loop_rel {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry}
    {L : List (EntityType × EntitySchemaEntry)}
    (hL : List.Forall₂ (fun (e : cedarc_kernel.types.EtsEntry) (p : EntityType × EntitySchemaEntry) =>
      RName e.ty p.1 ∧ REntry e.entry p.2) ets.val L) :
    ∀ (k : Usize) (t : cedarc_kernel.schema_check.Tbl) (t' : Tbl)
      (out : alloc.vec.Vec cedarc_kernel.schema_tables.EntityEntry) (acc : List EntityEntry)
      (r : cedarc_kernel.schema_check.Tbl × alloc.vec.Vec cedarc_kernel.schema_tables.EntityEntry),
      RTbl t t' → TblInv t' → List.Forall₂ REntityEntry out.val acc →
      cedarc_kernel.schema_check.compile_entries_loop s ets t out k = ok (.Ok r) →
      ∃ t2' xs', compileEntries s' t' (L.drop k.val) = .ok (t2', xs') ∧ RTbl r.1 t2' ∧
        TblInv t2' ∧ List.Forall₂ REntityEntry r.2.val (acc ++ xs') := by
  intro k t t' out acc r ht hi hacc h
  have hl := hL.length_eq
  induction hm : ets.val.length - k.val generalizing k t t' out acc with
  | zero =>
    rw [cedarc_kernel.schema_check.compile_entries_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨t', [], by simp [compileEntries], ht, hi, by simpa using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_check.compile_entries_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      obtain ⟨ee, hee, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hee
      obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
      have ec := hL.get hk hkl
      simp only [List.get_eq_getElem] at ec
      rw [List.drop_eq_getElem_cons hkl]
      revert ec
      generalize L[k.val] = p
      obtain ⟨ety', e'⟩ := p
      intro ec
      rcases rr with ⟨t1, x⟩ | e
      · obtain ⟨t1', x', hc, ht1, hi1, hx⟩ := compile_entry_rel hs ec.1 ec.2 ht hi hrr
        obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
        obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
        have hacc1 : List.Forall₂ REntityEntry out1.val (acc ++ [x']) := by
          rw [push_eq_ok ho1]
          exact List.rel_append hacc (List.Forall₂.cons hx List.Forall₂.nil)
        obtain ⟨t2', xs', hc2, ht2, hi2, hr⟩ := ih k1 t1 t1' out1 _ ht1 hi1 hacc1 h4
          (by have := add1_eq_ok hk1; omega)
        rw [add1_eq_ok hk1] at hc2
        refine ⟨t2', x' :: xs', ?_, ht2, hi2, by simpa using hr⟩
        simp only [compileEntries, hc, Bind.bind, Except.bind, hc2]
      · simp at h2
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem compile_actions_loop_rel {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') {acts : alloc.vec.Vec cedarc_kernel.types.ActsEntry}
    {L : List (EntityUID × ActionSchemaEntry)}
    (hL : List.Forall₂ (fun (e : cedarc_kernel.types.ActsEntry) (p : EntityUID × ActionSchemaEntry) =>
      RUid e.uid p.1 ∧ RActEntry e.entry p.2) acts.val L) :
    ∀ (k : Usize) (t : cedarc_kernel.schema_check.Tbl) (t' : Tbl)
      (out : alloc.vec.Vec cedarc_kernel.schema_tables.ActionEntry) (acc : List ActionEntry)
      (r : cedarc_kernel.schema_check.Tbl × alloc.vec.Vec cedarc_kernel.schema_tables.ActionEntry),
      RTbl t t' → TblInv t' → List.Forall₂ RActionEntry out.val acc →
      cedarc_kernel.schema_check.compile_actions_loop s acts t out k = ok (.Ok r) →
      ∃ t2' xs', compileActions s' t' (L.drop k.val) = .ok (t2', xs') ∧ RTbl r.1 t2' ∧
        TblInv t2' ∧ List.Forall₂ RActionEntry r.2.val (acc ++ xs') := by
  intro k t t' out acc r ht hi hacc h
  have hl := hL.length_eq
  induction hm : acts.val.length - k.val generalizing k t t' out acc with
  | zero =>
    rw [cedarc_kernel.schema_check.compile_actions_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨t', [], by simp [compileActions], ht, hi, by simpa using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_check.compile_actions_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      obtain ⟨ae, hae, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hae
      obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
      have ec := hL.get hk hkl
      simp only [List.get_eq_getElem] at ec
      rw [List.drop_eq_getElem_cons hkl]
      revert ec
      generalize L[k.val] = p
      obtain ⟨u', a'⟩ := p
      intro ec
      rcases rr with ⟨t1, x⟩ | e
      · obtain ⟨t1', x', hc, ht1, hi1, hx⟩ := compile_action_rel hs ec.1 ec.2 ht hi hrr
        obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
        obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
        have hacc1 : List.Forall₂ RActionEntry out1.val (acc ++ [x']) := by
          rw [push_eq_ok ho1]
          exact List.rel_append hacc (List.Forall₂.cons hx List.Forall₂.nil)
        obtain ⟨t2', xs', hc2, ht2, hi2, hr⟩ := ih k1 t1 t1' out1 _ ht1 hi1 hacc1 h4
          (by have := add1_eq_ok hk1; omega)
        rw [add1_eq_ok hk1] at hc2
        refine ⟨t2', x' :: xs', ?_, ht2, hi2, by simpa using hr⟩
        simp only [compileActions, hc, Bind.bind, Except.bind, hc2]
      · simp at h2
    · rename_i hk; rw [usize_lt_len] at hk; omega

/-! ### `compileTables` and `compileSchema` -/

theorem compile_tables_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {cs : cedarc_kernel.schema_tables.CompiledSchema}
    (h : cedarc_kernel.schema_check.compile_tables s = ok (.Ok cs)) :
    ∃ cs', compileTables s' = .ok cs' ∧ RCompiledSchema cs cs' := by
  unfold cedarc_kernel.schema_check.compile_tables at h
  obtain ⟨t0, ht0, h0⟩ := bind_eq_ok h
  simp only [cedarc_kernel.schema_check.empty_tbl, Result.ok.injEq] at ht0
  subst ht0
  obtain ⟨rr, hrr, h1⟩ := bind_eq_ok h0
  rcases rr with ⟨ns1, ets⟩ | e
  · unfold cedarc_kernel.schema_check.compile_entries at hrr
    obtain ⟨ns1', ets', hc1, ht1, hi1, he⟩ := compile_entries_loop_rel hs hs.1 0#usize _ {} _ []
      _ rtbl_empty tblInv_empty (by simp) hrr
    obtain ⟨rr2, hrr2, h2⟩ := bind_eq_ok h1
    rcases rr2 with ⟨ns2, acts⟩ | e
    · unfold cedarc_kernel.schema_check.compile_actions at hrr2
      obtain ⟨ns2', acts', hc2, ht2, hi2, ha⟩ := compile_actions_loop_rel hs hs.2 0#usize _ ns1'
        _ [] _ ht1 hi1 (by simp) hrr2
      simp at h2; subst h2
      have h0 : (0#usize).val = 0 := rfl
      simp only [h0, List.drop_zero] at hc1 hc2
      refine ⟨⟨ns2'.nodes, ets', acts'⟩, ?_, ht2.1, by simpa using he, by simpa using ha⟩
      simp only [compileTables, hc1, hc2, Bind.bind, Except.bind]
    · simp at h2
  · simp at h1

/-- `compile_schema` refines `compileSchema`: if the Rust returns tables, the Lean
    `compileSchema` returns related tables. -/
theorem compile_schema_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {cs : cedarc_kernel.schema_tables.CompiledSchema}
    (h : cedarc_kernel.schema_check.compile_schema s = ok (.Ok cs)) :
    ∃ cs', compileSchema s' = .ok cs' ∧ RCompiledSchema cs cs' := by
  unfold cedarc_kernel.schema_check.compile_schema at h
  obtain ⟨w, hw, h1⟩ := bind_eq_ok h
  have ew := schema_wf_rel hs hw
  rcases w with u | x
  · obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    have he := environments_rel hs hv
    by_cases h0 : alloc.vec.Vec.len v = 0#usize
    · rw [ite_eq_left h0] at h2; simp at h2
    rw [ite_eq_right h0] at h2
    have hne : s'.environments.isEmpty = false := by
      cases hl : s'.environments with
      | nil =>
        exact absurd (UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, he.length_eq, hl])) h0
      | cons _ _ => rfl
    obtain ⟨cs', hc, hr⟩ := compile_tables_rel hs h2
    refine ⟨cs', ?_, hr⟩
    unfold compileSchema
    revert ew
    cases s'.validateWellFormed with
    | error e => intro ew; simp [RWf] at ew
    | ok _ => intro _; simpa [Except.mapError, Bind.bind, Except.bind, hne] using hc
  · simp at h1

end CedarcProofs
