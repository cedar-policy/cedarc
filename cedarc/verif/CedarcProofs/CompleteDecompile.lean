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
import CedarcProofs.SchemaDecompile
import CedarcProofs.Total.Clone
import CedarcProofs.Total.Schema

/-!
# Completeness of `decompile_schema`

`rust_cedarc_decompile_complete`: on Rust tables related to Lean tables on which
`decompileSchema` returns a schema, `decompile_schema` returns `Ok`, and the schemas are related
(`rust_cedarc_decompile`). There is no size hypothesis: every vector that the Rust functions build
has at most as many elements as a vector of the input, and every index that they add one to is
below the length of a vector.

The proofs follow those of `SchemaDecompile.lean` in the other direction: each case in which the
Rust function returns `Err` is one in which the Lean function returns an error, which the
hypothesis excludes. `dec_type` is proved by induction on the fuel.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc.Schema

namespace CedarcProofs

theorem len_le_of_ge {α} {i : Usize} {a : alloc.vec.Vec α} (h : i >= alloc.vec.Vec.len a) :
    a.val.length ≤ i.val := by
  have : (alloc.vec.Vec.len a).val ≤ i.val := h
  simpa [alloc.vec.Vec.len] using this

theorem entity_of_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {i : Usize} {t' : EntityType} (hL : entityOf nsL i.val = .ok t') :
    ∃ t, cedarc_kernel.schema_decompile.entity_of ns i = ok (.Ok t) := by
  unfold cedarc_kernel.schema_decompile.entity_of
  dsimp only
  split
  · rename_i hi
    have hi' : ns.val.length ≤ i.val := by exact len_le_of_ge hi
    have : nsL[i.val]? = none := by
      have hl := hn.length_eq
      simp only [Array.length_toList] at hl
      exact Array.getElem?_eq_none (by omega)
    simp [entityOf, this] at hL
  · rename_i hi
    have hi' := lt_of_not_ge_len hi
    rw [index_ok ns i hi', Std.bind_ok]
    obtain ⟨n', hn', hr⟩ := nodes_get hn hi'
    generalize ns.val[i.val] = x at *
    cases x <;> cases n' <;> simp only [RNode] at hr <;> simp [entityOf, hn'] at hL
    simp [clone_name_total]

/-- `dec_type` at a fuel whose value is `d` returns `Ok` where `decType` at `d` returns. -/
def DecTypeComplete (ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node) (nsL : Array Node)
    (d : Nat) : Prop :=
  ∀ (dU i : Usize), dU.val = d → ∀ t', decType nsL d i.val = .ok t' →
    ∃ t, cedarc_kernel.schema_decompile.dec_type ns dU i = ok (.Ok t)

theorem dec_fields_loop_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node}
    {nsL : Array Node} {d : Nat} (hP : DecTypeComplete ns nsL d) {dU i : Usize} (hd : dU.val = d)
    {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Bool × Usize)} {L : List (Attr × Bool × Nat)}
    (hf : List.Forall₂ RField fs.val L) :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.Field), out.val.length ≤ k.val →
      ∀ rs, decFields nsL d i.val (L.drop k.val) = .ok rs →
      ∃ r, cedarc_kernel.schema_decompile.dec_fields_loop ns dU i fs out k = ok (.Ok r) := by
  intro k out hout rs hL
  have hl := hf.length_eq
  induction hm : fs.val.length - k.val generalizing k out rs with
  | zero =>
    rw [cedarc_kernel.schema_decompile.dec_fields_loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len fs := by rw [usize_lt_len]; omega
    simp [this]
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.dec_fields_loop.eq_1]
    have hk : k < alloc.vec.Vec.len fs := by rw [usize_lt_len]; omega
    have hk' : k.val < fs.val.length := by omega
    have hkl : k.val < L.length := by omega
    simp only [hk, ↓reduceIte]
    rw [index_ok fs k hk', Std.bind_ok]
    have ef := hf.get hk' hkl
    simp only [List.get_eq_getElem] at ef
    rw [List.drop_eq_getElem_cons hkl] at hL
    have hrest : ∀ x : Usize, x.val = k.val + 1 → L.drop x.val = (L.drop k.val).tail := by
      intro x hx; rw [hx, List.tail_drop]
    generalize hx : fs.val[k.val] = x at ef ⊢
    generalize hp : L[k.val] = p at ef hL
    obtain ⟨v, b, j⟩ := x
    obtain ⟨a, q, j'⟩ := p
    obtain ⟨ea, eq, ej⟩ := ef
    dsimp only at ea eq ej
    unfold decFields at hL
    split at hL
    · rename_i hj
      have hj' : j < i := by rw [UScalar.lt_equiv, ej]; exact hj
      show ∃ r, (if j < i then _ else _) = _
      simp only [hj', ↓reduceIte]
      obtain ⟨t', ht', hL1⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
      obtain ⟨rs', hrs', -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL1
      rw [← ej] at ht'
      obtain ⟨t, ht⟩ := hP dU j hd t' ht'
      rw [ht, Std.bind_ok]
      simp only [clone_bytes_total, Std.bind_ok]
      obtain ⟨out1, ho1, eo1⟩ := push_ok out (cedarc_kernel.types.Field.mk v b t)
        (by have := fs.property; omega)
      obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by have := fs.property; omega)
      rw [ho1, Std.bind_ok, hk1, Std.bind_ok]
      refine ih k1 out1 (by rw [eo1]; simp; omega) rs' ?_ (by omega)
      have e1 : L.drop k1.val = L.drop (k.val + 1) := by rw [ek1]
      rw [e1, ← List.drop_drop, List.drop_eq_getElem_cons hkl, hp]
      simpa using hrs'
    · simp at hL

theorem dec_type_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) : ∀ d, DecTypeComplete ns nsL d := by
  intro d
  induction d with
  | zero =>
    intro dU i hd t' hL
    simp [decType] at hL
  | succ d ih =>
    intro dU i hd t' hL
    rw [cedarc_kernel.schema_decompile.dec_type.eq_1]
    have h0 : ¬ dU = 0#usize := by intro e; subst e; simp at hd
    simp only [h0, ↓reduceIte]
    split
    · rename_i hi
      have hi' : ns.val.length ≤ i.val := by exact len_le_of_ge hi
      have : nsL[i.val]? = none := by
        have hl := hn.length_eq
        simp only [Array.length_toList] at hl
        exact Array.getElem?_eq_none (by omega)
      simp [decType, this] at hL
    · rename_i hi
      have hi' := lt_of_not_ge_len hi
      rw [index_ok ns i hi', Std.bind_ok]
      obtain ⟨n', hn', hr⟩ := nodes_get hn hi'
      obtain ⟨d1, hd1, ed1⟩ : ∃ x, (dU - 1#usize : Aeneas.Std.Result Usize) = ok x ∧ x.val = d := by
        obtain ⟨x, hx, e⟩ := spec_ok_exists (UScalar.sub_spec (x := dU) (y := 1#usize)
          (by simp; omega))
        exact ⟨x, hx, by simp at e; omega⟩
      generalize ns.val[i.val] = x at hr
      cases x <;> cases n' <;> simp only [RNode] at hr <;> simp only [decType, hn'] at hL <;>
        dsimp only <;> try exact ⟨_, rfl⟩
      · simp [clone_name_total]
      · rename_i j j'
        split at hL
        · rename_i hj
          have hj' : j < i := by rw [UScalar.lt_equiv, hr]; exact hj
          simp only [hj', ↓reduceIte, hd1, Std.bind_ok]
          obtain ⟨t1', ht1', -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
          rw [← hr] at ht1'
          obtain ⟨t1, ht1⟩ := ih d1 j ed1 t1' ht1'
          simp [ht1]
        · simp at hL
      · rename_i fs fs'
        simp only [hd1, Std.bind_ok]
        obtain ⟨rs', hrs', -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
        obtain ⟨r, hr'⟩ := dec_fields_loop_complete ih ed1 hr 0#usize
          (alloc.vec.Vec.new cedarc_kernel.types.Field) (by simp) rs' (by simpa using hrs')
        unfold cedarc_kernel.schema_decompile.dec_fields
        simp [hr']

theorem dec_record_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {i : Usize} {rty : RecordType} (hL : decRecord nsL i.val = .ok rty) :
    ∃ fs, cedarc_kernel.schema_decompile.dec_record ns i = ok (.Ok fs) := by
  unfold cedarc_kernel.schema_decompile.dec_record
  dsimp only
  split
  · rename_i hi
    have hi' : ns.val.length ≤ i.val := by exact len_le_of_ge hi
    have : nsL[i.val]? = none := by
      have hl := hn.length_eq
      simp only [Array.length_toList] at hl
      exact Array.getElem?_eq_none (by omega)
    simp [decRecord, decompileType, decType, this] at hL
  · rename_i hi
    have hi' := lt_of_not_ge_len hi
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by have := ns.property; omega)
    rw [hi2, Std.bind_ok]
    unfold decRecord decompileType at hL
    split at hL
    · rename_i rty' hrty
      obtain ⟨ct, hct⟩ := dec_type_complete hn (i.val + 1) i2 i ei2 _ hrty
      obtain ⟨t', hc, ht⟩ := dec_type_rel hn (i.val + 1) i2 i ei2 ct hct
      rw [hrty] at hc
      simp only [Except.ok.injEq] at hc
      subst hc
      rw [hct, Std.bind_ok]
      cases ct <;> simp only [RTy] at ht
      simp [clone_fields_total]
    · simp at hL

theorem entities_of_loop_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node}
    {nsL : Array Node} (hn : NodesRel ns nsL) {is : alloc.vec.Vec Usize} {L : List Nat}
    (hl : List.Forall₂ RNat is.val L) :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.Name), out.val.length ≤ k.val →
      ∀ ts, entitiesOf nsL (L.drop k.val) = .ok ts →
      ∃ r, cedarc_kernel.schema_decompile.entities_of_loop ns is out k = ok (.Ok r) := by
  intro k out hout ts hL
  have hlen := hl.length_eq
  induction hm : is.val.length - k.val generalizing k out ts with
  | zero =>
    rw [cedarc_kernel.schema_decompile.entities_of_loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len is := by rw [usize_lt_len]; omega
    simp [this]
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.entities_of_loop.eq_1]
    have hk : k < alloc.vec.Vec.len is := by rw [usize_lt_len]; omega
    have hk' : k.val < is.val.length := by omega
    have hkl : k.val < L.length := by omega
    simp only [hk, ↓reduceIte]
    rw [index_ok is k hk', Std.bind_ok]
    have ej := hl.get hk' hkl
    simp only [List.get_eq_getElem] at ej
    rw [List.drop_eq_getElem_cons hkl] at hL
    simp only [entitiesOf] at hL
    obtain ⟨t', ht', hL1⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
    obtain ⟨ts', hts', -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL1
    have ej' : (↑(↑is : List Usize)[k.val] : Nat) = L[k.val] := ej
    rw [← ej'] at ht'
    obtain ⟨t, ht⟩ := entity_of_complete hn ht'
    simp only [ht, Std.bind_ok]
    obtain ⟨out1, ho1, eo1⟩ := push_ok out t (by have := is.property; omega)
    obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by have := is.property; omega)
    rw [ho1, Std.bind_ok, hk1, Std.bind_ok]
    refine ih k1 out1 (by rw [eo1]; simp; omega) ts' ?_ (by omega)
    rw [ek1, ← List.drop_drop]
    rw [List.drop_eq_getElem_cons hkl]
    simpa using hts'

theorem entities_of_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {is : alloc.vec.Vec Usize} {L : List Nat}
    (hl : List.Forall₂ RNat is.val L) {ts : List EntityType} (hL : entitiesOf nsL L = .ok ts) :
    ∃ r, cedarc_kernel.schema_decompile.entities_of ns is = ok (.Ok r) := by
  unfold cedarc_kernel.schema_decompile.entities_of
  exact entities_of_loop_complete hn hl 0#usize (alloc.vec.Vec.new _) (by simp) ts
    (by simpa using hL)

theorem dec_tags_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {x : Option Usize} {x' : Option Nat} (hx : ROpt RNat x x')
    {t' : Option CedarType} (hL : decTags nsL x' = .ok t') :
    ∃ t, cedarc_kernel.schema_decompile.dec_tags ns x = ok (.Ok t) := by
  unfold cedarc_kernel.schema_decompile.dec_tags
  cases x <;> cases x' <;> simp only [ROpt] at hx
  · exact ⟨none, rfl⟩
  · rename_i i i'
    have hx' : i.val = i' := hx
    subst hx'
    dsimp only
    simp only [decTags, decompileType] at hL
    obtain ⟨t1', ht1', -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
    split
    · rename_i hi
      have hi' : ns.val.length ≤ i.val := by exact len_le_of_ge hi
      have : nsL[i.val]? = none := by
        have hl := hn.length_eq
        simp only [Array.length_toList] at hl
        exact Array.getElem?_eq_none (by omega)
      simp [decType, this] at ht1'
    · rename_i hi
      have hi' := lt_of_not_ge_len hi
      obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by have := ns.property; omega)
      rw [hi2, Std.bind_ok]
      obtain ⟨t1, ht1⟩ := dec_type_complete hn (i.val + 1) i2 i ei2 _ ht1'
      simp [ht1]

theorem dec_entry_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {x : cedarc_kernel.schema_tables.EntityEntry} {x' : EntityEntry}
    (hx : REntityEntry x x') {p : EntityType × EntitySchemaEntry} (hL : decEntry nsL x' = .ok p) :
    ∃ e, cedarc_kernel.schema_decompile.dec_entry ns x = ok (.Ok e) := by
  unfold cedarc_kernel.schema_decompile.dec_entry
  obtain ⟨ety, eids, attrs, anc, tags⟩ := x
  obtain ⟨ety', eids', attrs', anc', tags'⟩ := x'
  obtain ⟨h1, hE, ha, hanc, htg⟩ := hx
  simp only at h1 hE ha hanc htg
  cases eids <;> cases eids' <;> simp only [REids] at hE
  · simp only [decEntry] at hL
    obtain ⟨rty, hrty, hL1⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
    obtain ⟨ts, hts, hL2⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL1
    obtain ⟨tg, htg', -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL2
    have ha' : attrs.val = attrs' := ha
    subst ha'
    obtain ⟨fs, hfs⟩ := dec_record_complete hn hrty
    obtain ⟨an, han⟩ := entities_of_complete hn hanc hts
    obtain ⟨tgs, htgs⟩ := dec_tags_complete hn htg htg'
    simp [hfs, han, htgs, clone_name_total]
  · simp [clone_name_total, clone_path_total]

theorem dec_action_complete {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nsL : Array Node}
    (hn : NodesRel ns nsL) {x : cedarc_kernel.schema_tables.ActionEntry} {x' : ActionEntry}
    (hx : RActionEntry x x') {p : EntityUID × ActionSchemaEntry} (hL : decAction nsL x' = .ok p) :
    ∃ e, cedarc_kernel.schema_decompile.dec_action ns x = ok (.Ok e) := by
  unfold cedarc_kernel.schema_decompile.dec_action
  obtain ⟨hu, hanc, hp, hr, hc⟩ := hx
  simp only [decAction] at hL
  obtain ⟨ps, hps, hL1⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
  obtain ⟨rs, hrs, hL2⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL1
  obtain ⟨cx, hcx, -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL2
  have hc' : x.context.val = x'.context := hc
  rw [← hc'] at hcx
  obtain ⟨a1, ha1⟩ := entities_of_complete hn hp hps
  obtain ⟨a2, ha2⟩ := entities_of_complete hn hr hrs
  obtain ⟨a3, ha3⟩ := dec_record_complete hn hcx
  simp [ha1, ha2, ha3, clone_uid_total, clone_uids_total]

theorem mapM_drop_ok {α β : Type} (f : α → Except String β) (l : List α) (k : Nat)
    {ys : List β} (h : (l.drop k).mapM f = .ok ys) (hk : k < l.length) :
    ∃ y ys', f l[k] = .ok y ∧ (l.drop (k + 1)).mapM f = .ok ys' := by
  rw [List.drop_eq_getElem_cons hk, List.mapM_cons] at h
  obtain ⟨y, hy, h1⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h
  obtain ⟨ys', hys', -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 h1
  exact ⟨y, ys', hy, hys'⟩

theorem dec_entries_loop_complete {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : CompiledSchema} (hcs : RCompiledSchema cs cs') :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.EtsEntry), out.val.length ≤ k.val →
      ∀ es, (cs'.ets.drop k.val).mapM (decEntry cs'.nodes) = .ok es →
      ∃ r, cedarc_kernel.schema_decompile.dec_entries_loop cs out k = ok (.Ok r) := by
  intro k out hout es hL
  obtain ⟨hnodes, hets, _⟩ := hcs
  have hlen := hets.length_eq
  induction hm : cs.ets.val.length - k.val generalizing k out es with
  | zero =>
    rw [cedarc_kernel.schema_decompile.dec_entries_loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cs.ets := by rw [usize_lt_len]; omega
    simp [this]
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.dec_entries_loop.eq_1]
    have hk : k < alloc.vec.Vec.len cs.ets := by rw [usize_lt_len]; omega
    have hk' : k.val < cs.ets.val.length := by omega
    have hkl : k.val < cs'.ets.length := by omega
    simp only [hk, ↓reduceIte]
    rw [index_ok cs.ets k hk', Std.bind_ok]
    have eE := hets.get hk' hkl
    simp only [List.get_eq_getElem] at eE
    obtain ⟨y, ys', hy, hys'⟩ := mapM_drop_ok _ _ _ hL hkl
    obtain ⟨e, he⟩ := dec_entry_complete hnodes eE hy
    simp only [he, Std.bind_ok]
    obtain ⟨out1, ho1, eo1⟩ := push_ok out e (by have := cs.ets.property; omega)
    obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by have := cs.ets.property; omega)
    rw [ho1, Std.bind_ok, hk1, Std.bind_ok]
    exact ih k1 out1 (by rw [eo1]; simp; omega) ys' (by rw [ek1]; exact hys') (by omega)

theorem dec_actions_loop_complete {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : CompiledSchema} (hcs : RCompiledSchema cs cs') :
    ∀ (k : Usize) (out : alloc.vec.Vec cedarc_kernel.types.ActsEntry), out.val.length ≤ k.val →
      ∀ es, (cs'.acts.drop k.val).mapM (decAction cs'.nodes) = .ok es →
      ∃ r, cedarc_kernel.schema_decompile.dec_actions_loop cs out k = ok (.Ok r) := by
  intro k out hout es hL
  obtain ⟨hnodes, _, hacts⟩ := hcs
  have hlen := hacts.length_eq
  induction hm : cs.acts.val.length - k.val generalizing k out es with
  | zero =>
    rw [cedarc_kernel.schema_decompile.dec_actions_loop.eq_1]
    have : ¬ k < alloc.vec.Vec.len cs.acts := by rw [usize_lt_len]; omega
    simp [this]
  | succ m ih =>
    rw [cedarc_kernel.schema_decompile.dec_actions_loop.eq_1]
    have hk : k < alloc.vec.Vec.len cs.acts := by rw [usize_lt_len]; omega
    have hk' : k.val < cs.acts.val.length := by omega
    have hkl : k.val < cs'.acts.length := by omega
    simp only [hk, ↓reduceIte]
    rw [index_ok cs.acts k hk', Std.bind_ok]
    have eE := hacts.get hk' hkl
    simp only [List.get_eq_getElem] at eE
    obtain ⟨y, ys', hy, hys'⟩ := mapM_drop_ok _ _ _ hL hkl
    obtain ⟨e, he⟩ := dec_action_complete hnodes eE hy
    simp only [he, Std.bind_ok]
    obtain ⟨out1, ho1, eo1⟩ := push_ok out e (by have := cs.acts.property; omega)
    obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by have := cs.acts.property; omega)
    rw [ho1, Std.bind_ok, hk1, Std.bind_ok]
    exact ih k1 out1 (by rw [eo1]; simp; omega) ys' (by rw [ek1]; exact hys') (by omega)

/-- **Completeness of the Rust `decompile_schema`.** For every Rust compiled schema `cs` related
    to the Lean `cs'`: if `decompileSchema cs'` returns the schema `s'`, then `decompile_schema cs`
    returns a schema `s` related to `s'`. There is no size hypothesis.

    The converse is `rust_cedarc_decompile` (`SchemaDecompile.lean`). -/
theorem rust_cedarc_decompile_complete {cs : cedarc_kernel.schema_tables.CompiledSchema}
    {cs' : CompiledSchema} (hcs : RCompiledSchema cs cs') {s' : Schema}
    (hL : decompileSchema cs' = .ok s') :
    ∃ s, cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) ∧ RSchema s s' := by
  suffices h : ∃ s, cedarc_kernel.schema_decompile.decompile_schema cs = ok (.Ok s) by
    obtain ⟨s, hs⟩ := h
    obtain ⟨s2, hs2, e⟩ := rust_cedarc_decompile hcs hs
    rw [hL, Except.ok.injEq] at hs2
    subst hs2
    exact ⟨s, hs, e⟩
  unfold decompileSchema at hL
  obtain ⟨ets, hets, hL1⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL
  obtain ⟨acts, hacts, -⟩ := Cedarc.Compiler.except_bind_ok_iff.1 hL1
  unfold cedarc_kernel.schema_decompile.decompile_schema cedarc_kernel.schema_decompile.dec_entries
    cedarc_kernel.schema_decompile.dec_actions
  obtain ⟨r1, hr1⟩ := dec_entries_loop_complete hcs 0#usize (alloc.vec.Vec.new _) (by simp) ets
    (by simpa using hets)
  obtain ⟨r2, hr2⟩ := dec_actions_loop_complete hcs 0#usize (alloc.vec.Vec.new _) (by simp) acts
    (by simpa using hacts)
  simp [hr1, hr2]

end CedarcProofs
