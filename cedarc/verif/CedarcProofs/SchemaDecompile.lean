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

import CedarcProofs.SchemaCompile
import CedarcProofs.SchemaDecode
import CedarcSpec.Exec.SchemaDecompile

/-!
# Typing from a compiled schema: the schema of the tables

Refinement of `decompile_schema` and its parts (`kernel/src/schema_decompile.rs`) against
`decompileSchema` and its parts (`CedarcSpec/Exec/SchemaDecompile.lean`). If a Rust function
returns `Ok r`, the Lean function returns an `Ok` related to `r`. `dec_type` is proved by
induction on the fuel `d`: at `d + 1` it calls `dec_type` at `d` for a set and `dec_fields` at
`d`, which calls `dec_type` at `d` on each field (`dec_fields_loop_rel`).

`rust_cedarc_decompile` is the relation of the schemas; `rust_cedarc_policy_set_encoded_c`
(`EndToEnd.lean`) composes it with `rust_cedarc_policy_set_encoded`. The assumption that the tables
come from `compileSchema` (`FromCompileSchema`, `CedarcSpec/Exec/Provenance.lean`) is not used here:
the Rust function refines the Lean one on any tables.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc.Schema

namespace CedarcProofs

/-- The nodes of the Rust tables are those of the Lean ones. -/
def NodesRel (ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node) (nsL : Array Node) : Prop :=
  List.Forall₂ RNode ns.val nsL.toList

theorem lt_of_not_ge_len {α} {i : Usize} {a : alloc.vec.Vec α}
    (h : ¬ (i >= alloc.vec.Vec.len a)) : i.val < a.val.length := by
  rw [← usize_lt_len]; exact Nat.lt_of_not_le (fun hh => h hh)

theorem nodes_get {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (h : NodesRel ns nsL) {i : Usize} (hi : i.val < ns.val.length) :
    ∃ n', nsL[i.val]? = some n' ∧ RNode ns.val[i.val] n' := by
  have hl := h.length_eq
  have e := h.get hi (by omega)
  simp only [List.get_eq_getElem] at e
  refine ⟨nsL.toList[i.val]'(by omega), ?_, e⟩
  rw [← Array.getElem?_toList]; exact List.getElem?_eq_getElem _

theorem entity_of_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {i : Usize} {t : cedarc_kernel.types.Name}
    (h : cedarc_kernel.schema_decompile.entity_of ns i = ok (.Ok t)) :
    ∃ t', entityOf nsL i.val = .ok t' ∧ RName t t' := by
  unfold cedarc_kernel.schema_decompile.entity_of at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hi
    have hi' := lt_of_not_ge_len hi
    obtain ⟨n, hn1, h1⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hn1
    obtain ⟨n', hn', hr⟩ := nodes_get hn hi'
    generalize ns.val[i.val] = x at *
    cases x <;> cases n' <;> simp only [RNode] at hr <;> simp only [entityOf, hn'] <;>
      first | (simp at h1; done) | skip
    rename_i t0 e0 t1 e1
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    rw [clone_name_ok _ _ hc] at h2
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
    exact ⟨t1, rfl, hr.1⟩

/-- `dec_type` at a fuel whose value is `d` refines `decType` at `d`. -/
def DecTypeRel (ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node) (nsL : Array Node) (d : Nat) : Prop :=
  ∀ (dU i : Usize), dU.val = d → ∀ t,
    cedarc_kernel.schema_decompile.dec_type ns dU i = ok (.Ok t) →
    ∃ t', decType nsL d i.val = .ok t' ∧ RTy t t'

theorem dec_fields_loop_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    {d : Nat} (hP : DecTypeRel ns nsL d) {dU i : Usize} (hd : dU.val = d)
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Bool × Usize)} {L : List (Attr × Bool × Nat)}
    (hf : List.Forall₂ RField fs.val L) :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.Field) (acc : List (Attr × QualifiedType))
      (r : alloc.vec.Vec cedarc_kernel.types.Field),
      List.Forall₂ RFieldP out.val acc →
      cedarc_kernel.schema_decompile.dec_fields_loop ns dU i fs out k = ok (.Ok r) →
      ∃ rs, decFields nsL d i.val (L.drop k.val) = .ok rs ∧ List.Forall₂ RFieldP r.val (acc ++ rs) := by
  intro k out acc r hacc h
  have hl := hf.length_eq
  induction hm : fs.val.length - k.val generalizing k out acc with
  | zero =>
    rw [cedarc_kernel.schema_decompile.dec_fields_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], by simp [decFields], by simpa using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.dec_fields_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      obtain ⟨f, hf0, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hf0
      have ef := hf.get hk hkl
      simp only [List.get_eq_getElem] at ef
      rw [List.drop_eq_getElem_cons hkl]
      generalize fs.val[k.val] = x at h1 ef
      generalize L[k.val] = p at ef
      obtain ⟨v, b, j⟩ := x
      obtain ⟨a, q, j'⟩ := p
      obtain ⟨ea, eq, ej⟩ := ef
      dsimp only at ea eq ej
      change (if j < i then _ else _) = _ at h1
      split at h1
      · rename_i hj
        rw [UScalar.lt_equiv] at hj
        obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
        rcases rr with t | e
        · obtain ⟨t', hc, ht⟩ := hP dU j hd t hrr
          obtain ⟨v1, hv, h3⟩ := bind_eq_ok h2
          rw [clone_bytes_ok _ _ hv] at h3
          obtain ⟨out1, ho1, h4⟩ := bind_eq_ok h3
          obtain ⟨k1, hk1, h5⟩ := bind_eq_ok h4
          have hacc1 : List.Forall₂ RFieldP out1.val
              (acc ++ [(a, if q then .required t' else .optional t')]) := by
            rw [push_eq_ok ho1]
            refine List.rel_append hacc (List.Forall₂.cons ⟨ea, ?_⟩ List.Forall₂.nil)
            rw [← eq]
            cases b <;> simpa [RQual] using ht
          obtain ⟨rs, hc2, hr⟩ := ih k1 out1 _ hacc1 h5 (by have := add1_eq_ok hk1; omega)
          rw [add1_eq_ok hk1] at hc2
          refine ⟨(a, if q then .required t' else .optional t') :: rs, ?_, by simpa using hr⟩
          simp only [decFields, ← ej, hj, ↓reduceIte, hc, Bind.bind, Except.bind, hc2]
        · simp at h2
      · simp at h1
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem dec_type_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) : ∀ d, DecTypeRel ns nsL d := by
  intro d
  induction d with
  | zero =>
    intro dU i hd t h
    rw [cedarc_kernel.schema_decompile.dec_type.eq_1] at h
    split at h
    · simp at h
    · rename_i h0; exact absurd (UScalar.eq_of_val_eq (by simpa using hd)) h0
  | succ d ih =>
    intro dU i hd t h
    rw [cedarc_kernel.schema_decompile.dec_type.eq_1] at h
    split at h
    · rename_i h0; subst h0; simp at hd
    · dsimp only at h
      split at h
      · simp at h
      · rename_i hi
        have hi' := lt_of_not_ge_len hi
        obtain ⟨n, hn1, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hn1
        obtain ⟨n', hn', hr⟩ := nodes_get hn hi'
        have hd1 : ∀ x : Usize, (dU - 1#usize : Aeneas.Std.Result Usize) = ok x → x.val = d := by
          intro x hx; have := sub_ok hx; simp at this; omega
        generalize ns.val[i.val] = x at h1 hr
        cases x <;> cases n' <;> simp only [RNode] at hr <;> simp only [decType, hn']
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
          exact ⟨_, rfl, by simp [RTy, absBT]⟩
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
          exact ⟨_, rfl, by simp [RTy, absBT]⟩
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
          exact ⟨_, rfl, by simp [RTy, absBT]⟩
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
          exact ⟨_, rfl, by simp [RTy]⟩
        · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
          exact ⟨_, rfl, by simp [RTy]⟩
        · rename_i t0 e0 t1 e1
          obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
          rw [clone_name_ok _ _ hc] at h2
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
          exact ⟨_, rfl, hr.1⟩
        · rename_i j j'
          dsimp only at h1
          split at h1
          · rename_i hj
            rw [UScalar.lt_equiv] at hj
            obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
            obtain ⟨rr, hrr, h3⟩ := bind_eq_ok h2
            rcases rr with t1 | e
            · obtain ⟨t1', hc, ht⟩ := ih i2 j (hd1 i2 hi2) t1 hrr
              simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
              have hjj : j' < i.val := by rw [← hr]; exact hj
              rw [hr] at hc
              exact ⟨.set t1', by simp only [hjj, ↓reduceIte, hc, Bind.bind, Except.bind], ht⟩
            · simp at h3
          · simp at h1
        · rename_i fs fs'
          dsimp only at h1
          obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
          obtain ⟨rr, hrr, h3⟩ := bind_eq_ok h2
          rcases rr with rs | e
          · unfold cedarc_kernel.schema_decompile.dec_fields at hrr
            obtain ⟨rs', hc, hrel⟩ := dec_fields_loop_rel (ih) (hd1 i2 hi2) hr 0#usize
              (alloc.vec.Vec.new cedarc_kernel.types.Field) [] rs (by simp [alloc.vec.Vec.new]) hrr
            have h0 : (0#usize).val = 0 := rfl
            simp only [h0, List.drop_zero] at hc
            simp only [rc_new_bind, Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
            refine ⟨.record (Map.mk rs'), by simp only [hc, Bind.bind, Except.bind], ?_⟩
            simp only [RTy, Map.toList]
            exact (RFields_iff _ _).mpr (by simpa using hrel)
          · simp at h3
        all_goals first
          | (simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1; subst h1
             exact ⟨_, rfl, by simp [RTy, absExt]⟩)

theorem dec_record_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {i : Usize} {fs : alloc.vec.Vec cedarc_kernel.types.Field}
    (h : cedarc_kernel.schema_decompile.dec_record ns i = ok (.Ok fs)) :
    ∃ rty, decRecord nsL i.val = .ok rty ∧ RFields fs.val rty.toList := by
  unfold cedarc_kernel.schema_decompile.dec_record at h
  dsimp only at h
  split at h
  · simp at h
  · obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
    obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
    rcases rr with ct | e
    · have e2 := add1_eq_ok hi2
      obtain ⟨t', hc, ht⟩ := dec_type_rel hn (i.val + 1) i2 i e2 ct hrr
      cases ct <;> cases t' <;> simp only [RTy] at ht <;> dsimp only at h2 <;>
        first | (simp at h2; done) | skip
      rename_i f0 m
      simp only [deref_bind] at h2
      obtain ⟨v1, hv1, h3⟩ := bind_eq_ok h2
      rw [clone_fields_ok _ _ hv1] at h3
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
      exact ⟨m, by simp [decRecord, decompileType, hc], ht⟩
    · simp at h2

theorem entities_of_loop_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {is : alloc.vec.Vec Usize} {L : List Nat}
    (hl : List.Forall₂ RNat is.val L) :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.Name) (acc : List EntityType)
      (r : alloc.vec.Vec cedarc_kernel.types.Name),
      List.Forall₂ RName out.val acc →
      cedarc_kernel.schema_decompile.entities_of_loop ns is out k = ok (.Ok r) →
      ∃ ts, entitiesOf nsL (L.drop k.val) = .ok ts ∧ List.Forall₂ RName r.val (acc ++ ts) := by
  intro k out acc r hacc h
  have hlen := hl.length_eq
  induction hm : is.val.length - k.val generalizing k out acc with
  | zero =>
    rw [cedarc_kernel.schema_decompile.entities_of_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], by simp [entitiesOf], by simpa using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.entities_of_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      obtain ⟨j, hj, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hj
      have ej := hl.get hk hkl
      simp only [List.get_eq_getElem] at ej
      rw [List.drop_eq_getElem_cons hkl]
      obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
      rcases rr with t | e
      · obtain ⟨t', hc, ht⟩ := entity_of_rel hn hrr
        obtain ⟨out1, ho1, h3⟩ := bind_eq_ok h2
        obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
        have hacc1 : List.Forall₂ RName out1.val (acc ++ [t']) := by
          rw [push_eq_ok ho1]
          exact List.rel_append hacc (List.Forall₂.cons ht List.Forall₂.nil)
        obtain ⟨ts, hc2, hr⟩ := ih k1 out1 _ hacc1 h4 (by have := add1_eq_ok hk1; omega)
        rw [add1_eq_ok hk1] at hc2
        refine ⟨t' :: ts, ?_, by simpa using hr⟩
        have ej' : (↑(↑is : List Usize)[k.val] : Nat) = L[k.val] := ej
        rw [ej'] at hc
        simp only [entitiesOf, hc, hc2, Bind.bind, Except.bind]
      · simp at h2
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem dec_tags_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {x : Option Usize} {x' : Option Nat} (hx : ROpt RNat x x')
    {t : Option cedarc_kernel.types.CedarType}
    (h : cedarc_kernel.schema_decompile.dec_tags ns x = ok (.Ok t)) :
    ∃ t', decTags nsL x' = .ok t' ∧ ROptTy t t' := by
  unfold cedarc_kernel.schema_decompile.dec_tags at h
  cases x <;> cases x' <;> simp only [ROpt] at hx
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    exact ⟨none, by simp [decTags], trivial⟩
  · rename_i i i'
    dsimp only at h
    split at h
    · simp at h
    · rename_i hi
      obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
      obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
      rcases rr with t1 | e
      · obtain ⟨t1', hc, ht⟩ := dec_type_rel hn (i.val + 1) i2 i (add1_eq_ok hi2) t1 hrr
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
        have hx' : i.val = i' := hx
        subst hx'
        exact ⟨some t1', by simp [decTags, decompileType, hc, Bind.bind, Except.bind], ht⟩
      · simp at h2

theorem entities_of_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {is : alloc.vec.Vec Usize} {L : List Nat}
    (hl : List.Forall₂ RNat is.val L) {r : alloc.vec.Vec cedarc_kernel.types.Name}
    (h : cedarc_kernel.schema_decompile.entities_of ns is = ok (.Ok r)) :
    ∃ ts, entitiesOf nsL L = .ok ts ∧ List.Forall₂ RName r.val ts := by
  unfold cedarc_kernel.schema_decompile.entities_of at h
  obtain ⟨ts, hc, hr⟩ := entities_of_loop_rel hn hl 0#usize (alloc.vec.Vec.new _) [] r
    (by simp [alloc.vec.Vec.new]) h
  have h0 : (0#usize).val = 0 := rfl
  simp only [h0, List.drop_zero] at hc
  exact ⟨ts, hc, by simpa using hr⟩

theorem dec_entry_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {x : cedarc_kernel.schema_tables.EntityEntry} {x' : EntityEntry}
    (hx : REntityEntry x x') {e : cedarc_kernel.types.EtsEntry}
    (h : cedarc_kernel.schema_decompile.dec_entry ns x = ok (.Ok e)) :
    ∃ p, decEntry nsL x' = .ok p ∧ RName e.ty p.1 ∧ REntry e.entry p.2 := by
  unfold cedarc_kernel.schema_decompile.dec_entry at h
  obtain ⟨ety, eids, attrs, anc, tags⟩ := x
  obtain ⟨ety', eids', attrs', anc', tags'⟩ := x'
  obtain ⟨h1, hE, ha, hanc, htg⟩ := hx
  simp only at h1 hE ha hanc htg h
  cases eids <;> cases eids' <;> simp only [REids] at hE
  · obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h
    rcases r1 with at0 | e1
    · obtain ⟨rty, hc1, hrt⟩ := dec_record_rel hn hr1
      obtain ⟨r2, hr2, h3⟩ := bind_eq_ok h2
      rcases r2 with an | e2
      · obtain ⟨ts, hc2, hrs⟩ := entities_of_rel hn hanc hr2
        obtain ⟨r3, hr3, h4⟩ := bind_eq_ok h3
        rcases r3 with tg | e3
        · obtain ⟨tg', hc3, hrg⟩ := dec_tags_rel hn htg hr3
          obtain ⟨n, hnn, h5⟩ := bind_eq_ok h4
          rw [clone_name_ok _ _ hnn] at h5
          simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
          have ha' : attrs.val = attrs' := ha
          subst ha'
          refine ⟨(ety', .standard { ancestors := Set.mk ts, attrs := rty, tags := tg' }), ?_, h1, ?_⟩
          · simp only [decEntry, hc1, hc2, hc3, Bind.bind, Except.bind]
          · exact ⟨hrs, hrt, hrg⟩
        · simp at h4
      · simp at h3
    · simp at h2
  · obtain ⟨n, hnn, h2⟩ := bind_eq_ok h
    rw [clone_name_ok _ _ hnn] at h2
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    rw [clone_path_ok _ _ hv] at h3
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h3; subst h3
    rename_i es es'
    exact ⟨(ety', .enum (Set.mk es')), by simp [decEntry], h1, hE⟩

theorem dec_action_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {x : cedarc_kernel.schema_tables.ActionEntry} {x' : ActionEntry}
    (hx : RActionEntry x x') {e : cedarc_kernel.types.ActsEntry}
    (h : cedarc_kernel.schema_decompile.dec_action ns x = ok (.Ok e)) :
    ∃ p, decAction nsL x' = .ok p ∧ RUid e.uid p.1 ∧ RActEntry e.entry p.2 := by
  unfold cedarc_kernel.schema_decompile.dec_action at h
  obtain ⟨hu, hanc, hp, hr, hc⟩ := hx
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  rcases r1 with ps | e1
  · obtain ⟨ts, hc1, hrs⟩ := entities_of_rel hn hp hr1
    obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
    rcases r2 with rs | e2
    · obtain ⟨ts2, hc2, hrs2⟩ := entities_of_rel hn hr hr2
      obtain ⟨r3, hr3, h3⟩ := bind_eq_ok h2
      rcases r3 with cx | e3
      · have hc' : x.context.val = x'.context := hc
        obtain ⟨rty, hc3, hrt⟩ := dec_record_rel hn (i := x.context) hr3
        obtain ⟨u, hu0, h4⟩ := bind_eq_ok h3
        rw [clone_uid_ok _ _ hu0] at h4
        obtain ⟨v, hv, h5⟩ := bind_eq_ok h4
        rw [clone_uids_ok _ _ hv] at h5
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h5; subst h5
        refine ⟨(x'.uid, ⟨Set.mk ts, Set.mk ts2, Set.mk x'.ancestors, rty⟩), ?_, hu, hrs, hrs2, hanc, hrt⟩
        simp only [decAction, ← hc', hc1, hc2, hc3, Bind.bind, Except.bind]
      · simp at h3
    · simp at h2
  · simp at h1

theorem dec_entries_loop_rel {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hcs : RCompiledSchema cs cs') :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.EtsEntry)
      (acc : List (EntityType × EntitySchemaEntry))
      (r : alloc.vec.Vec cedarc_kernel.types.EtsEntry),
      List.Forall₂ (fun (e : cedarc_kernel.types.EtsEntry) (p : EntityType × EntitySchemaEntry) =>
        RName e.ty p.1 ∧ REntry e.entry p.2) out.val acc →
      cedarc_kernel.schema_decompile.dec_entries_loop cs out k = ok (.Ok r) →
      ∃ es, (cs'.ets.drop k.val).mapM (decEntry cs'.nodes) = .ok es ∧
        List.Forall₂ (fun (e : cedarc_kernel.types.EtsEntry) (p : EntityType × EntitySchemaEntry) =>
          RName e.ty p.1 ∧ REntry e.entry p.2) r.val (acc ++ es) := by
  intro k out acc r hacc h
  obtain ⟨hnodes, hets, _⟩ := hcs
  have hlen := hets.length_eq
  induction hm : cs.ets.val.length - k.val generalizing k out acc with
  | zero =>
    rw [cedarc_kernel.schema_decompile.dec_entries_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], by simp [pure, Except.pure], by simpa using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.dec_entries_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < cs'.ets.length := by omega
      obtain ⟨ee, he, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok he
      have eE := hets.get hk hkl
      simp only [List.get_eq_getElem] at eE
      rw [List.drop_eq_getElem_cons hkl]
      obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
      rcases rr with e | e1
      · obtain ⟨p, hd, hp1, hp2⟩ := dec_entry_rel hnodes eE hrr
        obtain ⟨ets1, hp, h3⟩ := bind_eq_ok h2
        obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
        have hacc1 : List.Forall₂ (fun (e : cedarc_kernel.types.EtsEntry) (p : EntityType × EntitySchemaEntry) =>
            RName e.ty p.1 ∧ REntry e.entry p.2) ets1.val (acc ++ [p]) := by
          rw [push_eq_ok hp]
          exact List.rel_append hacc (List.Forall₂.cons ⟨hp1, hp2⟩ List.Forall₂.nil)
        obtain ⟨es, hc2, hr⟩ := ih k1 ets1 _ hacc1 h4 (by have := add1_eq_ok hk1; omega)
        rw [add1_eq_ok hk1] at hc2
        refine ⟨p :: es, ?_, by simpa using hr⟩
        simp only [List.mapM_cons, hd, hc2, Bind.bind, Except.bind, pure, Except.pure]
      · simp at h2
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem dec_actions_loop_rel {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hcs : RCompiledSchema cs cs') :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.ActsEntry)
      (acc : List (EntityUID × ActionSchemaEntry))
      (r : alloc.vec.Vec cedarc_kernel.types.ActsEntry),
      List.Forall₂ (fun (e : cedarc_kernel.types.ActsEntry) (p : EntityUID × ActionSchemaEntry) =>
        RUid e.uid p.1 ∧ RActEntry e.entry p.2) out.val acc →
      cedarc_kernel.schema_decompile.dec_actions_loop cs out k = ok (.Ok r) →
      ∃ es, (cs'.acts.drop k.val).mapM (decAction cs'.nodes) = .ok es ∧
        List.Forall₂ (fun (e : cedarc_kernel.types.ActsEntry) (p : EntityUID × ActionSchemaEntry) =>
          RUid e.uid p.1 ∧ RActEntry e.entry p.2) r.val (acc ++ es) := by
  intro k out acc r hacc h
  obtain ⟨hnodes, _, hacts⟩ := hcs
  have hlen := hacts.length_eq
  induction hm : cs.acts.val.length - k.val generalizing k out acc with
  | zero =>
    rw [cedarc_kernel.schema_decompile.dec_actions_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h; subst h
      rw [List.drop_eq_nil_of_le (by omega)]
      exact ⟨[], by simp [pure, Except.pure], by simpa using hacc⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.dec_actions_loop.eq_1] at h
    split at h
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < cs'.acts.length := by omega
      obtain ⟨ee, he, h1⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok he
      have eE := hacts.get hk hkl
      simp only [List.get_eq_getElem] at eE
      rw [List.drop_eq_getElem_cons hkl]
      obtain ⟨rr, hrr, h2⟩ := bind_eq_ok h1
      rcases rr with e | e1
      · obtain ⟨p, hd, hp1, hp2⟩ := dec_action_rel hnodes eE hrr
        obtain ⟨acts1, hp, h3⟩ := bind_eq_ok h2
        obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
        have hacc1 : List.Forall₂ (fun (e : cedarc_kernel.types.ActsEntry) (p : EntityUID × ActionSchemaEntry) =>
            RUid e.uid p.1 ∧ RActEntry e.entry p.2) acts1.val (acc ++ [p]) := by
          rw [push_eq_ok hp]
          exact List.rel_append hacc (List.Forall₂.cons ⟨hp1, hp2⟩ List.Forall₂.nil)
        obtain ⟨es, hc2, hr⟩ := ih k1 acts1 _ hacc1 h4 (by have := add1_eq_ok hk1; omega)
        rw [add1_eq_ok hk1] at hc2
        refine ⟨p :: es, ?_, by simpa using hr⟩
        simp only [List.mapM_cons, hd, hc2, Bind.bind, Except.bind, pure, Except.pure]
      · simp at h2
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem rust_cedarc_decompile {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hcs : RCompiledSchema cs cs') {s : cedarc_kernel.types.Schema}
    (h : cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s)) :
    ∃ s', decompileSchema cs' = .ok s' ∧ RSchema s s' := by
  unfold cedarc_kernel.schema_decompile.decompile_schema at h
  obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
  rcases r1 with ets | e1
  · unfold cedarc_kernel.schema_decompile.dec_entries at hr1
    obtain ⟨es, hc1, hr1'⟩ := dec_entries_loop_rel hcs 0#usize (alloc.vec.Vec.new _) [] ets
      (by simp [alloc.vec.Vec.new]) hr1
    obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
    rcases r2 with acts | e2
    · unfold cedarc_kernel.schema_decompile.dec_actions at hr2
      obtain ⟨as1, hc2, hr2'⟩ := dec_actions_loop_rel hcs 0#usize (alloc.vec.Vec.new _) [] acts
        (by simp [alloc.vec.Vec.new]) hr2
      simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h2; subst h2
      have h0 : (0#usize).val = 0 := rfl
      simp only [h0, List.drop_zero] at hc1 hc2
      refine ⟨{ ets := Map.mk es, acts := Map.mk as1 }, ?_, ?_, ?_⟩
      · simp only [decompileSchema, hc1, hc2, Bind.bind, Except.bind]
      · simp only [REts, Map.toList]; simpa using hr1'
      · simp only [RActs, Map.toList]; simpa using hr2'
    · simp at h2
  · simp at h1

end CedarcProofs
