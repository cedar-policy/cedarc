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
import CedarcProofs.Total.Schema

/-!
# Totality of the writers of the compiled schema

The converse of the writer lemmas of `SchemaWrite.lean`: when a Lean writer returns bytes of at
most `Usize.max` bytes, the Rust writer on related operands returns `ok (.Ok _)`. `Grows lw`
says that the Lean writer `lw` only appends, so every intermediate buffer is no longer than the
result. `WTot` is the totality of the writer of a `Wr` instance, the counterpart of `WrRel`.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx.Packed
namespace CedarcProofs
open cedarc_kernel

/-! ### Writers -/

theorem size_eq_length (b : ByteArray) : b.size = b.data.toList.length := by
  rw [Array.length_toList]; rfl

theorem size_pushU8 (b : ByteArray) (v : UInt8) : (pushU8 b v).size = b.size + 1 := by
  rw [size_eq_length, size_eq_length, pushU8_toList]; simp

theorem size_pushU32 (b : ByteArray) (v : UInt32) : (pushU32 b v).size = b.size + 4 := by
  rw [size_eq_length, size_eq_length, pushU32_toList]; simp [le32]

theorem size_pushBytes (b c : ByteArray) : (pushBytes b c).size = b.size + c.size := by
  rw [size_eq_length, size_eq_length, size_eq_length c, pushBytes_toList]; simp

/-- A Lean writer only appends. -/
def Grows {β : Type} (lw : ByteArray → β → Except String ByteArray) : Prop :=
  ∀ b x y, lw b x = .ok y → b.size ≤ y.size

/-- The writer of the instance `inst` on `f` returns when `lw` returns bytes that fit. -/
def WTot {F T β : Type} (inst : schema_check.Wr F T) (f : F) (R : T → β → Prop)
    (lw : ByteArray → β → Except String ByteArray) : Prop :=
  ∀ (b : alloc.vec.Vec Std.U8) (b' : ByteArray) x x' y, RBytes b b' → R x x' → lw b' x' = .ok y →
    y.size ≤ Usize.max → ∃ r, inst.w f b x = ok (.Ok r)

theorem wu32_grows : Grows Cedarc.Schema.wu32 := by
  intro b n y h
  unfold Cedarc.Schema.wu32 at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; simp [size_pushU32]
  · simp at h

theorem wu32_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {n : Usize}
    {n' : Nat} (hn : n.val = n') {y : ByteArray} (h : Cedarc.Schema.wu32 b' n' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, schema_check.wu32 b n = ok (.Ok r) := by
  unfold Cedarc.Schema.wu32 at h
  split at h
  · rename_i hlt
    simp only [Except.ok.injEq] at h; subst h
    rw [size_pushU32, rbytes_size hb] at hy
    unfold schema_check.wu32
    have hle : n ≤ 4294967295#usize := by
      rw [UScalar.le_equiv]; simp; omega
    simp only [hle, ↓reduceIte, lift, Std.bind_ok]
    obtain ⟨v, hv, -⟩ := spec_ok_exists (push_u32_spec b (UScalar.cast .U32 n) hy)
    exact ⟨v, by rw [hv, Std.bind_ok]⟩
  · simp at h

theorem wstr_grows : Grows Cedarc.Schema.wstr := by
  intro b s y h
  unfold Cedarc.Schema.wstr at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v hv
    simp only [Except.ok.injEq] at h; subst h
    have := wu32_grows _ _ _ hv
    simp [size_pushBytes]; omega

theorem wstr_total {b s : alloc.vec.Vec Std.U8} {b' : ByteArray} {s' : String} (hb : RBytes b b')
    (hs : RStr s s') {y : ByteArray} (h : Cedarc.Schema.wstr b' s' = .ok y)
    (hy : y.size ≤ Usize.max) : ∃ r, schema_check.wstr b s = ok (.Ok r) := by
  unfold Cedarc.Schema.wstr at h
  simp only [Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v hv
    simp only [Except.ok.injEq] at h; subst h
    have hsz : (alloc.vec.Vec.len s).val = s'.toUTF8.size := by
      rw [size_of_rstr hs]; simp [alloc.vec.Vec.len]
    rw [size_pushBytes] at hy
    obtain ⟨r1, hr1⟩ := wu32_total hb hsz hv (by omega)
    have hw := wu32_rel hb hsz hr1
    rw [hv] at hw
    obtain ⟨_, he, hr⟩ := hw
    simp only [Except.ok.injEq] at he; subst he
    unfold schema_check.wstr
    rw [rbytes_size hr] at hy
    have : s.val.length = s'.toUTF8.size := by rw [← hsz]; simp [alloc.vec.Vec.len]
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (push_bytes_spec r1 s (by omega))
    exact ⟨v1, by simp [hr1, hv1]⟩

theorem witems_grows {β : Type} {lw : ByteArray → β → Except String ByteArray} (hg : Grows lw) :
    ∀ (l : List β) b y, Cedarc.Schema.witems lw b l = .ok y → b.size ≤ y.size
  | [], b, y, h => by simp only [Cedarc.Schema.witems, Except.ok.injEq] at h; rw [h]
  | x :: l, b, y, h => by
    simp only [Cedarc.Schema.witems, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      exact Nat.le_trans (hg _ _ _ hv) (witems_grows hg l v y h)

theorem wlist_grows {β : Type} {lw : ByteArray → β → Except String ByteArray} (hg : Grows lw)
    (l : List β) : Grows (fun b (_ : Unit) => Cedarc.Schema.wlist b l lw) := by
  intro b _ y h
  simp only [Cedarc.Schema.wlist, Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v hv
    exact Nat.le_trans (wu32_grows _ _ _ hv) (witems_grows hg l v y h)

theorem witems_total {F T β : Type} {inst : schema_check.Wr F T} {f : F} {R : T → β → Prop}
    {lw : ByteArray → β → Except String ByteArray} (hw : WTot inst f R lw) (hwr : WrRel inst f R lw)
    (hg : Grows lw) {xs : alloc.vec.Vec T} {ys : List β} (hR : List.Forall₂ R xs.val ys) :
    ∀ (i : Usize) (b : alloc.vec.Vec Std.U8) (b' : ByteArray) (y : ByteArray), RBytes b b' →
      Cedarc.Schema.witems lw b' (ys.drop i.val) = .ok y → y.size ≤ Usize.max →
      ∃ r, schema_check.witems_loop inst f xs b i = ok (.Ok r) := by
  intro i b b' y hb h hy
  have hl := hR.length_eq
  have hxl := vec_len_le xs
  induction hm : xs.val.length - i.val generalizing i b b' with
  | zero =>
    rw [schema_check.witems_loop.eq_1]
    split
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · exact ⟨_, rfl⟩
  | succ m ih =>
    rw [schema_check.witems_loop.eq_1]
    split
    · rename_i hi; rw [usize_lt_len] at hi
      have hil : i.val < ys.length := by omega
      rw [index_ok _ _ hi, Std.bind_ok]
      rw [List.drop_eq_getElem_cons hil] at h
      simp only [Cedarc.Schema.witems, Bind.bind, Except.bind] at h
      split at h
      · simp at h
      · rename_i v hv
        have hx := hR.get hi hil
        simp only [List.get_eq_getElem] at hx
        obtain ⟨r1, hr1⟩ := hw b b' _ _ v hb hx hv (Nat.le_trans (witems_grows hg _ _ _ h) hy)
        obtain ⟨v', hv', hrv⟩ := hwr _ _ _ _ _ hb hx hr1
        rw [hv] at hv'
        simp only [Except.ok.injEq] at hv'; subst hv'
        obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
        obtain ⟨r, hr⟩ := ih i1 r1 v hrv (by rw [ei1]; exact h) (by omega)
        exact ⟨r, by simp [hr1, hi1, hr]⟩
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem wlist_total {F T β : Type} {inst : schema_check.Wr F T} {f : F} {R : T → β → Prop}
    {lw : ByteArray → β → Except String ByteArray} (hw : WTot inst f R lw) (hwr : WrRel inst f R lw)
    (hg : Grows lw) {xs : alloc.vec.Vec T} {ys : List β} (hR : List.Forall₂ R xs.val ys)
    {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {y : ByteArray}
    (h : Cedarc.Schema.wlist b' ys lw = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.wlist inst b xs f = ok (.Ok r) := by
  simp only [Cedarc.Schema.wlist, Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v hv
    have hn : (alloc.vec.Vec.len xs).val = ys.length := by simp [alloc.vec.Vec.len, hR.length_eq]
    obtain ⟨r1, hr1⟩ := wu32_total hb hn hv (Nat.le_trans (witems_grows hg _ _ _ h) hy)
    obtain ⟨v', hv', hrv⟩ := wu32_rel hb hn hr1
    rw [hv] at hv'
    simp only [Except.ok.injEq] at hv'; subst hv'
    obtain ⟨r, hr⟩ := witems_total hw hwr hg hR 0#usize r1 v y hrv (by simpa using h) hy
    exact ⟨r, by simp [schema_check.wlist, hr1, schema_check.witems, hr]⟩

/-! ### Names -/

theorem esc_comp_loop_total (s : alloc.vec.Vec Std.U8) :
    ∀ (out : alloc.vec.Vec Std.U8) (i : Usize),
      out.val.length + (escB ((s.val.drop i.val).map toU8)).length ≤ Usize.max →
      arena.esc_comp_loop out s i ⦃ r => r.val.length = out.val.length + (escB ((s.val.drop i.val).map toU8)).length ⦄ := by
  intro out i hb
  have hsl := vec_len_le s
  induction hm : s.val.length - i.val generalizing out i with
  | zero =>
    rw [arena.esc_comp_loop.eq_1]
    split
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp [List.drop_eq_nil_of_le (by omega : s.val.length ≤ i.val), escB]
  | succ m ih =>
    rw [arena.esc_comp_loop.eq_1]
    split
    · rename_i hi; rw [usize_lt_len] at hi
      rw [index_ok _ _ hi, Std.bind_ok]
      rw [List.drop_eq_getElem_cons hi, List.map_cons, escB] at hb ⊢
      have hc : (toU8 s.val[i.val] = 58) ↔ s.val[i.val] = 58#u8 := by
        constructor
        · intro e; apply UScalar.eq_of_val_eq
          have := congrArg UInt8.toNat e
          simpa [toU8, UInt8.toNat] using this
        · intro e; rw [e]; rfl
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      by_cases e : s.val[i.val] = 58#u8
      · have e' := hc.mpr e
        simp only [e', ↓reduceIte, List.length_cons] at hb ⊢
        obtain ⟨o1, ho1, eo1⟩ := push_ok out 58#u8 (by omega)
        obtain ⟨o2, ho2, eo2⟩ := push_ok o1 58#u8 (by rw [eo1]; simp; omega)
        have := ih o2 i1 (by rw [eo2, eo1, ei1]; simp only [List.length_append, List.length_singleton]; omega) (by omega)
        simp only [e, ↓reduceIte, ho1, Std.bind_ok, ho2, hi1]
        refine WP.spec_mono this ?_
        intro r hr; rw [hr, eo2, eo1, ei1]; simp only [List.length_append, List.length_singleton]; omega
      · have e' : ¬ toU8 s.val[i.val] = 58 := fun h => e (hc.mp h)
        simp only [e', ↓reduceIte, List.length_cons] at hb ⊢
        obtain ⟨o2, ho2, eo2⟩ := push_ok out s.val[i.val] (by omega)
        have := ih o2 i1 (by rw [eo2, ei1]; simp only [List.length_append, List.length_singleton]; omega) (by omega)
        simp only [e, ↓reduceIte, Std.bind_ok, ho2, hi1]
        refine WP.spec_mono this ?_
        intro r hr; rw [hr, eo2, ei1]; simp only [List.length_append, List.length_singleton]; omega
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem enc_name_total {n : types.Name} {n' : Name} (hn : RName n n')
    (hb : (encName n').toUTF8.size ≤ Usize.max) : ∃ r, arena.enc_name n = ok r := by
  have hsize : (encName n').toUTF8.size =
      (n'.path.flatMap (fun c => escB c.toUTF8.data.toList ++ [58, 47])).length +
        (escB n'.id.toUTF8.data.toList).length := by
    rw [size_eq_length]
    unfold encName
    rw [utf8_encComps, encB]; simp
  rw [hsize] at hb
  have hlen := hn.2.length_eq
  have hpl := vec_len_le n.path
  have loop : ∀ (out : alloc.vec.Vec Std.U8) (i : Usize),
      out.val.length + ((n'.path.drop i.val).flatMap (fun c => escB c.toUTF8.data.toList ++ [58, 47])).length +
        (escB n'.id.toUTF8.data.toList).length ≤ Usize.max →
      ∃ v out2, arena.enc_name_loop n out i = ok (v, out2) ∧ v = n.id ∧
        out2.val.length + (escB n'.id.toUTF8.data.toList).length ≤ Usize.max := by
    intro out i hb
    induction hm : n.path.val.length - i.val generalizing out i with
    | zero =>
      rw [arena.enc_name_loop.eq_1]
      simp only [deref_bind]
      split
      · rename_i hi; rw [usize_lt_len] at hi; omega
      · rw [List.drop_eq_nil_of_le (by omega)] at hb
        exact ⟨_, _, rfl, rfl, by simpa using hb⟩
    | succ m ih =>
      rw [arena.enc_name_loop.eq_1]
      simp only [deref_bind]
      split
      · rename_i hi; rw [usize_lt_len] at hi
        have hil : i.val < n'.path.length := by omega
        rw [index_ok _ _ hi, Std.bind_ok]
        rw [List.drop_eq_getElem_cons hil, List.flatMap_cons] at hb
        have hc := hn.2.get hi hil
        simp only [List.get_eq_getElem, RStr] at hc
        simp only [List.length_append, List.length_cons, List.length_nil] at hb
        obtain ⟨o1, ho1, eo1⟩ := spec_ok_exists (esc_comp_loop_total n.path.val[i.val] out 0#usize
          (by simp only [show (0#usize).val = 0 from rfl, List.drop_zero, hc]; omega))
        simp only [show (0#usize).val = 0 from rfl, List.drop_zero, hc] at eo1
        obtain ⟨o2, ho2, eo2⟩ := push_ok o1 58#u8 (by omega)
        obtain ⟨o3, ho3, eo3⟩ := push_ok o2 47#u8 (by rw [eo2]; simp; omega)
        obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
        obtain ⟨v, out2, h2, e2, b2⟩ := ih o3 i1 (by rw [eo3, eo2, ei1]; simp only [List.length_append, List.length_singleton]; omega) (by omega)
        exact ⟨v, out2, by simp [arena.esc_comp, ho1, ho2, ho3, hi1, h2], e2, b2⟩
      · rename_i hi; rw [usize_lt_len] at hi; omega
  obtain ⟨v, out2, h1, rfl, b2⟩ := loop (alloc.vec.Vec.new _) 0#usize (by simpa using hb)
  have hid : (escB n'.id.toUTF8.data.toList) = escB ((n.id.val.drop (0#usize).val).map toU8) := by
    rw [show (0#usize).val = 0 from rfl, List.drop_zero, hn.1]
  obtain ⟨r, hr, -⟩ := spec_ok_exists (esc_comp_loop_total n.id out2 0#usize (by rw [← hid]; exact b2))
  exact ⟨r, by simp [arena.enc_name, h1, arena.esc_comp, hr]⟩

/-! ### Nodes, entries and actions -/

theorem bind_ok_ex {α β : Type} {x : Except String α} {f : α → Except String β} {y : β}
    (h : (x >>= f) = .ok y) : ∃ v, x = .ok v ∧ f v = .ok y := by
  cases x with
  | error e => simp [Bind.bind, Except.bind] at h
  | ok v => exact ⟨v, rfl, h⟩

theorem wu32_size {b : ByteArray} {n : Nat} {y : ByteArray} (h : Cedarc.Schema.wu32 b n = .ok y) :
    y.size = b.size + 4 := by
  unfold Cedarc.Schema.wu32 at h
  split at h
  · simp only [Except.ok.injEq] at h; subst h; exact size_pushU32 _ _
  · simp at h

theorem wstr_size {b : ByteArray} {s : String} {y : ByteArray} (h : Cedarc.Schema.wstr b s = .ok y) :
    y.size = b.size + 4 + s.toUTF8.size := by
  unfold Cedarc.Schema.wstr at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  simp only [Except.ok.injEq] at h; subst h
  rw [size_pushBytes, wu32_size hv]

theorem wstr_wtot : WTot schema_check.WStr.Insts.Cedarc_kernelSchema_checkWrVecU8 () RStr
    Cedarc.Schema.wstr :=
  fun _ _ _ _ _ hb hx h hy => wstr_total hb hx h hy

theorem wu32_wtot : WTot schema_check.WU32.Insts.Cedarc_kernelSchema_checkWrUsize () RNat
    Cedarc.Schema.wu32 :=
  fun _ _ _ _ _ hb hx h hy => wu32_total hb hx h hy

theorem weids_grows : Grows Cedarc.Schema.weids := by
  intro b e y h
  cases e with
  | any => simp only [Cedarc.Schema.weids, Except.ok.injEq] at h; subst h; simp [size_pushU8]
  | oneOf es =>
    simp only [Cedarc.Schema.weids] at h
    have := wlist_grows wstr_grows es _ () y h
    rw [size_pushU8] at this; omega

theorem weids_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {e : schema_tables.Eids} {e' : Cedarc.Schema.Eids} (he : REids e e') {y : ByteArray}
    (h : Cedarc.Schema.weids b' e' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.weids b e = ok (.Ok r) := by
  have hg := weids_grows _ _ _ h
  have hbl := rbytes_size hb
  unfold schema_check.weids
  cases e <;> cases e' <;> simp only [REids] at he
  · simp only [Cedarc.Schema.weids, Except.ok.injEq] at h; subst h; rw [size_pushU8] at hy
    obtain ⟨v, hv, -⟩ := spec_ok_exists (push_u8_spec b 0#u8 (by omega))
    exact ⟨v, by simp [hv]⟩
  · rename_i es es'
    simp only [Cedarc.Schema.weids] at h
    have hg1 := wlist_grows wstr_grows es' _ () y h
    rw [size_pushU8] at hg1
    obtain ⟨v, hv, -⟩ := spec_ok_exists (push_u8_spec b 1#u8 (by omega))
    have hrv := push_u8_lit hb hv 1 rfl
    obtain ⟨r, hr⟩ := wlist_total wstr_wtot wstr_wr wstr_grows he hrv h hy
    exact ⟨r, by simp [hv, hr]⟩

/-- A writer that returns, with the bytes of the Lean writer. -/
theorem wrel_of_total {r : alloc.vec.Vec Std.U8} {x : Except String ByteArray} {y : ByteArray}
    (h : WRel r x) (hx : x = .ok y) : RBytes r y := by
  obtain ⟨y', e, hr⟩ := h; rw [hx] at e; simp only [Except.ok.injEq] at e; subst e; exact hr

theorem wfield_grows : Grows Cedarc.Schema.wfield := by
  intro b f y h
  unfold Cedarc.Schema.wfield at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  rw [wu32_size h, size_pushU8, wstr_size hv]; omega

theorem wfield_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {f : alloc.vec.Vec Std.U8 × Bool × Usize} {f' : Attr × Bool × Nat} (hf : RField f f')
    {y : ByteArray} (h : Cedarc.Schema.wfield b' f' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.wfield b f = ok (.Ok r) := by
  obtain ⟨s, c, i⟩ := f
  obtain ⟨s', c', i'⟩ := f'
  obtain ⟨hs, hc, hi⟩ := hf
  simp only at hc hi hs; subst hc
  unfold Cedarc.Schema.wfield at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have e1 := wu32_size h
  rw [size_pushU8] at e1
  obtain ⟨r1, hr1⟩ := wstr_total hb hs hv (by omega)
  have hr1' := wrel_of_total (wstr_rel hb hs hr1) hv
  have hl := rbytes_size hr1'
  unfold schema_check.wfield
  cases c
  · obtain ⟨v1, hv1, -⟩ := spec_ok_exists (push_u8_spec r1 0#u8 (by omega))
    obtain ⟨r, hr⟩ := wu32_total (push_u8_lit hr1' hv1 0 rfl) hi h hy
    exact ⟨r, by simp [hr1, hv1, hr]⟩
  · obtain ⟨v1, hv1, -⟩ := spec_ok_exists (push_u8_spec r1 1#u8 (by omega))
    obtain ⟨r, hr⟩ := wu32_total (push_u8_lit hr1' hv1 1 rfl) hi h hy
    exact ⟨r, by simp [hr1, hv1, hr]⟩

theorem wfield_wtot : WTot schema_check.WField.Insts.Cedarc_kernelSchema_checkWrTupleVecU8BoolUsize ()
    RField Cedarc.Schema.wfield :=
  fun _ _ _ _ _ hb hx h hy => wfield_total hb hx h hy

theorem wnode_grows : Grows Cedarc.Schema.wnode := by
  intro b n y h
  cases n <;> simp only [Cedarc.Schema.wnode] at h
  case entity t e =>
    obtain ⟨v, hv, h⟩ := bind_ok_ex h
    have := weids_grows _ _ _ h
    rw [wstr_size hv, size_pushU8] at this; omega
  case set i => rw [wu32_size h, size_pushU8]; omega
  case record fs => have := wlist_grows wfield_grows fs _ () y h; rw [size_pushU8] at this; omega
  all_goals (simp only [Except.ok.injEq] at h; subst h; rw [size_pushU8]; omega)

theorem push_u8_ok_ex (b : alloc.vec.Vec Std.U8) (h : b.val.length < Usize.max) (v : Std.U8) :
    ∃ r, (do let x ← arena.push_u8 b v; ok (core.result.Result.Ok x) :
      Aeneas.Std.Result (core.result.Result (alloc.vec.Vec Std.U8) err.SchemaErr)) = ok (.Ok r) := by
  obtain ⟨u, hu, -⟩ := spec_ok_exists (push_u8_spec b v h)
  exact ⟨u, by simp [hu]⟩

theorem wnode_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {n : schema_tables.Node} {n' : Cedarc.Schema.Node} (hn : RNode n n') {y : ByteArray}
    (h : Cedarc.Schema.wnode b' n' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.wnode b n = ok (.Ok r) := by
  have hg := wnode_grows _ _ _ h
  have hbl := rbytes_size hb
  unfold schema_check.wnode
  cases n <;> cases n' <;> simp only [RNode] at hn <;> simp only [Cedarc.Schema.wnode] at h
  case Entity.entity t e t' e' =>
    obtain ⟨v, hv, h⟩ := bind_ok_ex h
    have e1 := wstr_size hv
    have e2 := weids_grows _ _ _ h
    rw [size_pushU8] at e1
    obtain ⟨u, hu, -⟩ := spec_ok_exists (push_u8_spec b 5#u8 (by omega))
    have hu' := push_u8_lit hb hu 5 rfl
    obtain ⟨c, hc⟩ := enc_name_total hn.1 (by omega)
    have hc' := enc_name_rel hn.1 hc
    obtain ⟨r1, hr1⟩ := wstr_total hu' hc' hv (by omega)
    have hr1' := wrel_of_total (wstr_rel hu' hc' hr1) hv
    obtain ⟨r, hr⟩ := weids_total hr1' hn.2 h hy
    exact ⟨r, by simp [hu, hc, hr1, hr]⟩
  case Set.set i i' =>
    rw [wu32_size h, size_pushU8] at hy
    obtain ⟨u, hu, -⟩ := spec_ok_exists (push_u8_spec b 6#u8 (by omega))
    obtain ⟨r, hr⟩ := wu32_total (push_u8_lit hb hu 6 rfl) hn h (by rw [wu32_size h, size_pushU8]; omega)
    exact ⟨r, by simp [hu, hr]⟩
  case Record.record fs fs' =>
    have := wlist_grows wfield_grows fs' _ () y h
    rw [size_pushU8] at this
    obtain ⟨u, hu, -⟩ := spec_ok_exists (push_u8_spec b 7#u8 (by omega))
    obtain ⟨r, hr⟩ := wlist_total wfield_wtot wfield_wr wfield_grows hn (push_u8_lit hb hu 7 rfl) h hy
    exact ⟨r, by simp [hu, hr]⟩
  all_goals
    simp only [Except.ok.injEq] at h; subst h; rw [size_pushU8] at hy
    exact push_u8_ok_ex b (by omega) _

theorem wnode_wtot : WTot schema_check.WNode.Insts.Cedarc_kernelSchema_checkWrNode () RNode
    Cedarc.Schema.wnode :=
  fun _ _ _ _ _ hb hx h hy => wnode_total hb hx h hy

theorem wentry_grows : Grows Cedarc.Schema.wentry := by
  intro b e y h
  unfold Cedarc.Schema.wentry at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  have e1 := wstr_size hv1
  have e2 := weids_grows _ _ _ hv2
  have e3 := wu32_size hv3
  have e4 := wlist_grows wu32_grows _ _ () _ hv4
  cases ht : e.tags <;> rw [ht] at h <;> simp only at h
  · simp only [Except.ok.injEq] at h; subst h; rw [size_pushU8]; omega
  · rw [wu32_size h, size_pushU8]; omega

theorem wentry_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {e : schema_tables.EntityEntry} {e' : Cedarc.Schema.EntityEntry} (he : REntityEntry e e')
    {y : ByteArray} (h : Cedarc.Schema.wentry b' e' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.wentry b e = ok (.Ok r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  have hg := wentry_grows _ _ _ h
  unfold Cedarc.Schema.wentry at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  have g2 := weids_grows _ _ _ hv2
  have g3 := wu32_size hv3
  have g4 := wlist_grows wu32_grows _ _ () _ hv4
  have g5 : v4.size ≤ y.size := by
    cases ht : e'.tags <;> rw [ht] at h <;> simp only at h
    · simp only [Except.ok.injEq] at h; subst h; rw [size_pushU8]; omega
    · rw [wu32_size h, size_pushU8]; omega
  have e1 := wstr_size hv1
  unfold schema_check.wentry
  obtain ⟨c, hc⟩ := enc_name_total h1 (by omega)
  have hc' := enc_name_rel h1 hc
  obtain ⟨r1, hr1⟩ := wstr_total hb hc' hv1 (by omega)
  have hr1' := wrel_of_total (wstr_rel hb hc' hr1) hv1
  obtain ⟨r2, hr2⟩ := weids_total hr1' h2 hv2 (by omega)
  have hr2' := wrel_of_total (weids_rel hr1' h2 hr2) hv2
  obtain ⟨r3, hr3⟩ := wu32_total hr2' h3 hv3 (by omega)
  have hr3' := wrel_of_total (wu32_rel hr2' h3 hr3) hv3
  obtain ⟨r4, hr4⟩ := wlist_total wu32_wtot wu32_wr wu32_grows h4 hr3' hv4 (by omega)
  have hr4' := wrel_of_total (wlist_rel wu32_wr h4 hr3' hr4) hv4
  have hl4 := rbytes_size hr4'
  have : ∃ r, schema_check.wtags r4 e.tags = ok (.Ok r) := by
    unfold schema_check.wtags
    cases ht : e.tags <;> cases ht' : e'.tags <;> rw [ht, ht'] at h5 <;> simp only [ROpt] at h5 <;>
      rw [ht'] at h <;> simp only at h
    · simp only [Except.ok.injEq] at h; subst h; rw [size_pushU8] at hy
      exact push_u8_ok_ex r4 (by omega) _
    · rename_i t t'
      have := wu32_size h; rw [size_pushU8] at this
      obtain ⟨u, hu, -⟩ := spec_ok_exists (push_u8_spec r4 1#u8 (by omega))
      obtain ⟨r, hr⟩ := wu32_total (push_u8_lit hr4' hu 1 rfl) h5 h hy
      exact ⟨r, by simp [hu, hr]⟩
  obtain ⟨r, hr⟩ := this
  exact ⟨r, by simp [hc, hr1, hr2, hr3, hr4, hr]⟩

theorem wentry_wtot : WTot schema_check.WEntry.Insts.Cedarc_kernelSchema_checkWrEntityEntry ()
    REntityEntry Cedarc.Schema.wentry :=
  fun _ _ _ _ _ hb hx h hy => wentry_total hb hx h hy

theorem wuid_grows : Grows Cedarc.Schema.wuid := by
  intro b u y h
  unfold Cedarc.Schema.wuid at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  rw [wstr_size h, wstr_size hv]; omega

theorem wuid_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {u : types.Uid} {u' : EntityUID} (hu : RUid u u') {y : ByteArray}
    (h : Cedarc.Schema.wuid b' u' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.wuid b u = ok (.Ok r) := by
  unfold Cedarc.Schema.wuid at h
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  have e1 := wstr_size hv
  have e2 := wstr_size h
  unfold schema_check.wuid
  obtain ⟨c, hc⟩ := enc_name_total hu.1 (by omega)
  have hc' := enc_name_rel hu.1 hc
  obtain ⟨r1, hr1⟩ := wstr_total hb hc' hv (by omega)
  have hr1' := wrel_of_total (wstr_rel hb hc' hr1) hv
  obtain ⟨r, hr⟩ := wstr_total hr1' hu.2 h hy
  exact ⟨r, by simp [hc, hr1, hr]⟩

theorem wuid_wtot : WTot schema_check.WUid.Insts.Cedarc_kernelSchema_checkWrUid () RUid
    Cedarc.Schema.wuid :=
  fun _ _ _ _ _ hb hx h hy => wuid_total hb hx h hy

theorem waction_grows : Grows Cedarc.Schema.waction := by
  intro b a y h
  unfold Cedarc.Schema.waction at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  have := wuid_grows _ _ _ hv1
  have := wlist_grows wuid_grows _ _ () _ hv2
  have := wlist_grows wu32_grows _ _ () _ hv3
  have := wlist_grows wu32_grows _ _ () _ hv4
  have := wu32_size h
  omega

theorem waction_total {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {a : schema_tables.ActionEntry} {a' : Cedarc.Schema.ActionEntry} (ha : RActionEntry a a')
    {y : ByteArray} (h : Cedarc.Schema.waction b' a' = .ok y) (hy : y.size ≤ Usize.max) :
    ∃ r, schema_check.waction b a = ok (.Ok r) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  unfold Cedarc.Schema.waction at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  have g2 := wlist_grows wuid_grows _ _ () _ hv2
  have g3 := wlist_grows wu32_grows _ _ () _ hv3
  have g4 := wlist_grows wu32_grows _ _ () _ hv4
  have g5 := wu32_size h
  unfold schema_check.waction
  obtain ⟨r1, hr1⟩ := wuid_total hb h1 hv1 (by omega)
  have hr1' := wrel_of_total (wuid_rel hb h1 hr1) hv1
  obtain ⟨r2, hr2⟩ := wlist_total wuid_wtot wuid_wr wuid_grows h2 hr1' hv2 (by omega)
  have hr2' := wrel_of_total (wlist_rel wuid_wr h2 hr1' hr2) hv2
  obtain ⟨r3, hr3⟩ := wlist_total wu32_wtot wu32_wr wu32_grows h3 hr2' hv3 (by omega)
  have hr3' := wrel_of_total (wlist_rel wu32_wr h3 hr2' hr3) hv3
  obtain ⟨r4, hr4⟩ := wlist_total wu32_wtot wu32_wr wu32_grows h4 hr3' hv4 (by omega)
  have hr4' := wrel_of_total (wlist_rel wu32_wr h4 hr3' hr4) hv4
  obtain ⟨r, hr⟩ := wu32_total hr4' h5 h hy
  exact ⟨r, by simp [hr1, hr2, hr3, hr4, hr]⟩

theorem waction_wtot : WTot schema_check.WAction.Insts.Cedarc_kernelSchema_checkWrActionEntry ()
    RActionEntry Cedarc.Schema.waction :=
  fun _ _ _ _ _ hb hx h hy => waction_total hb hx h hy

end CedarcProofs
