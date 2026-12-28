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

/-!
# The writers of the compiled schema

Refinement of `wu32` … `tables_of` of `kernel/src/schema_check.rs` against `wu32` … `tablesOf`
(`CedarcSpec/Exec/SchemaCheck.lean:243-360`), in the form of `Wire.lean`: when a Rust writer
returns `ok (.Ok r)` on a buffer holding the bytes of `b'` and on related operands, the Lean
writer returns `.ok y` and `r` holds the bytes of `y` (`WRel r`).

`witems` and `wlist` take the item writer as an instance of the trait `Wr`; `WrRel inst f R lw`
says that the instance's writer refines the Lean writer `lw` on items related by `R`, and
`witems_rel` and `wlist_rel` are proved once for any such writer. `witems` is `foldE`
(`witems_eq`), so the Rust loop is related to it by `loop_rel`.

`compile_schema_encoded_rel` and `tables_of_rel` take the schema id as a parameter.
`compile_schema_encoded_h_rel` composes them as `cedarc --schema` does (`Cli/Cedarc.lean`), for
any hash `H`: the glue hashes the bytes of `tables_of` and passes the hash as the id.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec
open Cedarx Cedarx.Packed
open Cedarc.Schema

namespace CedarcProofs

theorem wu32_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {n : Usize}
    {n' : Nat} (hn : n.val = n') (h : cedarc_kernel.schema_check.wu32 b n = ok (.Ok r)) :
    WRel r (wu32 b' n') := by
  subst hn
  unfold cedarc_kernel.schema_check.wu32 at h
  split at h
  · rename_i hn
    simp only [lift, Std.bind_ok] at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := okOk_inj h1; subst this
    have hn' : n.val < 4294967296 := by
      have := (UScalar.le_equiv n 4294967295#usize).mp hn; simp at this; omega
    unfold wu32
    simp only [hn', ↓reduceIte]
    exact wrel_ok (rbytes_push_u32 hb hv _ (cast32_toBitVec n n.val rfl))
  · simp at h

theorem wstr_rel {b s r : alloc.vec.Vec Std.U8} {b' : ByteArray} {s' : String} (hb : RBytes b b')
    (hs : RStr s s') (h : cedarc_kernel.schema_check.wstr b s = ok (.Ok r)) :
    WRel r (wstr b' s') := by
  unfold cedarc_kernel.schema_check.wstr at h
  dsimp only at h
  wok h b1 hb1
  obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h
  have := okOk_inj h2; subst this
  have hsz : (alloc.vec.Vec.len s).val = s'.toUTF8.size := by
    rw [size_of_rstr hs]; simp [alloc.vec.Vec.len]
  unfold wstr
  exact wrel_bind (wu32_rel hb hsz hb1) fun y hy => wrel_ok (rbytes_push_bytes hy hs hb2)

/-! ### Lists -/

theorem witems_eq {α : Type} (f : ByteArray → α → Except String ByteArray) :
    ∀ (b : ByteArray) (l : List α), witems f b l = foldE f b l
  | b, [] => rfl
  | b, x :: xs => by
    simp only [witems, foldE]
    cases f b x with
    | error e => rfl
    | ok y => exact witems_eq f y xs

/-- The writer of the instance `inst` on `f` refines `lw` on items related by `R`. -/
def WrRel {F T β : Type} (inst : cedarc_kernel.schema_check.Wr F T) (f : F) (R : T → β → Prop)
    (lw : ByteArray → β → Except String ByteArray) : Prop :=
  ∀ (b r : alloc.vec.Vec Std.U8) (b' : ByteArray) x x', RBytes b b' → R x x' →
    inst.w f b x = ok (.Ok r) → WRel r (lw b' x')

theorem witems_rel {F T β : Type} {inst : cedarc_kernel.schema_check.Wr F T} {f : F}
    {R : T → β → Prop} {lw : ByteArray → β → Except String ByteArray} (hw : WrRel inst f R lw)
    {xs : alloc.vec.Vec T} {ys : List β} (hR : List.Forall₂ R xs.val ys)
    {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    (h : cedarc_kernel.schema_check.witems inst f b xs = ok (.Ok r)) :
    WRel r (witems lw b' ys) := by
  rw [witems_eq]
  have := loop_rel hR lw (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.schema_check.witems_loop inst f xs b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.schema_check.witems_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, b1, i1, fun y b' hy hb => hw _ _ _ _ _ hb hy hb1, add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

theorem wlist_rel {F T β : Type} {inst : cedarc_kernel.schema_check.Wr F T} {f : F}
    {R : T → β → Prop} {lw : ByteArray → β → Except String ByteArray} (hw : WrRel inst f R lw)
    {xs : alloc.vec.Vec T} {ys : List β} (hR : List.Forall₂ R xs.val ys)
    {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    (h : cedarc_kernel.schema_check.wlist inst b xs f = ok (.Ok r)) :
    WRel r (wlist b' ys lw) := by
  unfold cedarc_kernel.schema_check.wlist at h
  dsimp only at h
  wok h b1 hb1
  unfold wlist
  exact wrel_bind (wu32_rel hb (by simp [alloc.vec.Vec.len, hR.length_eq]) hb1)
    fun y hy => witems_rel hw hR hy h

theorem wstr_wr : WrRel cedarc_kernel.schema_check.WStr.Insts.Cedarc_kernelSchema_checkWrVecU8 ()
    RStr wstr :=
  fun _ _ _ _ _ hb hx h => wstr_rel hb hx h

theorem wu32_wr : WrRel cedarc_kernel.schema_check.WU32.Insts.Cedarc_kernelSchema_checkWrUsize ()
    RNat wu32 :=
  fun _ _ _ _ _ hb hx h => wu32_rel hb hx h

/-! ### Nodes, entries and actions -/

theorem weids_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {e : cedarc_kernel.schema_tables.Eids} {e' : Eids} (he : REids e e')
    (h : cedarc_kernel.schema_check.weids b e = ok (.Ok r)) : WRel r (weids b' e') := by
  unfold cedarc_kernel.schema_check.weids at h
  cases e <;> cases e' <;> simp only [REids] at he <;> simp only [weids]
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := okOk_inj h1; subst this
    exact wrel_ok (push_u8_lit hb hv 0 rfl)
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    exact wlist_rel wstr_wr he (push_u8_lit hb hv 1 rfl) h1

theorem wfield_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {f : alloc.vec.Vec Std.U8 × Bool × Usize} {f' : Attr × Bool × Nat} (hf : RField f f')
    (h : cedarc_kernel.schema_check.wfield b f = ok (.Ok r)) : WRel r (wfield b' f') := by
  obtain ⟨s, c, i⟩ := f
  obtain ⟨s', c', i'⟩ := f'
  obtain ⟨hs, hc, hi⟩ := hf
  subst hc
  unfold cedarc_kernel.schema_check.wfield at h
  wok h b1 hb1
  unfold wfield
  refine wrel_bind (wstr_rel hb hs hb1) fun y hy => ?_
  cases c <;> simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok] at h ⊢
  · obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h
    exact wu32_rel (push_u8_lit hy hv1 0 rfl) hi h2
  · obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h
    exact wu32_rel (push_u8_lit hy hv1 1 rfl) hi h2

theorem wfield_wr :
    WrRel cedarc_kernel.schema_check.WField.Insts.Cedarc_kernelSchema_checkWrTupleVecU8BoolUsize ()
      RField wfield :=
  fun _ _ _ _ _ hb hx h => wfield_rel hb hx h

theorem wnode_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {n : cedarc_kernel.schema_tables.Node} {n' : Node} (hn : RNode n n')
    (h : cedarc_kernel.schema_check.wnode b n = ok (.Ok r)) : WRel r (wnode b' n') := by
  unfold cedarc_kernel.schema_check.wnode at h
  cases n <;> cases n' <;> simp only [RNode] at hn <;> simp only [wnode] <;>
    dsimp only at h
  case Entity.entity t e t' e' =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    wok h2 b1 hb1
    exact wrel_bind (wstr_rel (push_u8_lit hb hv 5 rfl) (enc_name_rel hn.1 hv1) hb1)
      fun y hy => weids_rel hy hn.2 h2
  case Set.set i i' =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    exact wu32_rel (push_u8_lit hb hv 6 rfl) hn h1
  case Record.record fs fs' =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    exact wlist_rel wfield_wr hn (push_u8_lit hb hv 7 rfl) h1
  all_goals
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := okOk_inj h1; subst this
    exact wrel_ok (push_u8_lit hb hv _ rfl)

theorem wnode_wr : WrRel cedarc_kernel.schema_check.WNode.Insts.Cedarc_kernelSchema_checkWrNode ()
    RNode wnode :=
  fun _ _ _ _ _ hb hx h => wnode_rel hb hx h

/-- The tags step of `wentry` (`SchemaCheck.lean:275-277`). -/
theorem wtags_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {t : Option Usize} {t' : Option Nat} (ht : ROpt RNat t t')
    (h : cedarc_kernel.schema_check.wtags b t = ok (.Ok r)) :
    WRel r (match (generalizing := false) t' with | some t => wu32 (pushU8 b' 1) t | none => .ok (pushU8 b' 0)) := by
  unfold cedarc_kernel.schema_check.wtags at h
  cases t <;> cases t' <;> simp only [ROpt] at ht
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := okOk_inj h1; subst this
    exact wrel_ok (push_u8_lit hb hv 0 rfl)
  · obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    exact wu32_rel (push_u8_lit hb hv 1 rfl) ht h1

theorem wentry_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {e : cedarc_kernel.schema_tables.EntityEntry} {e' : Cedarc.Schema.EntityEntry} (he : REntityEntry e e')
    (h : cedarc_kernel.schema_check.wentry b e = ok (.Ok r)) : WRel r (wentry b' e') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := he
  unfold cedarc_kernel.schema_check.wentry at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  wok h b4 hb4
  unfold wentry
  exact wrel_bind (wstr_rel hb (enc_name_rel h1 hv) hb1) fun y1 hy1 =>
    wrel_bind (weids_rel hy1 h2 hb2) fun y2 hy2 =>
    wrel_bind (wu32_rel hy2 h3 hb3) fun y3 hy3 =>
    wrel_bind (wlist_rel wu32_wr h4 hy3 hb4) fun y4 hy4 => wtags_rel hy4 h5 h

theorem wentry_wr :
    WrRel cedarc_kernel.schema_check.WEntry.Insts.Cedarc_kernelSchema_checkWrEntityEntry ()
      REntityEntry wentry :=
  fun _ _ _ _ _ hb hx h => wentry_rel hb hx h

theorem wuid_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    (h : cedarc_kernel.schema_check.wuid b u = ok (.Ok r)) : WRel r (wuid b' u') := by
  unfold cedarc_kernel.schema_check.wuid at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  wok h b1 hb1
  simp only [deref_bind] at h
  unfold wuid
  exact wrel_bind (wstr_rel hb (enc_name_rel hu.1 hv) hb1) fun y hy => wstr_rel hy hu.2 h

theorem wuid_wr : WrRel cedarc_kernel.schema_check.WUid.Insts.Cedarc_kernelSchema_checkWrUid ()
    RUid wuid :=
  fun _ _ _ _ _ hb hx h => wuid_rel hb hx h

theorem waction_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {a : cedarc_kernel.schema_tables.ActionEntry} {a' : ActionEntry} (ha : RActionEntry a a')
    (h : cedarc_kernel.schema_check.waction b a = ok (.Ok r)) : WRel r (waction b' a') := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := ha
  unfold cedarc_kernel.schema_check.waction at h
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  wok h b4 hb4
  unfold waction
  exact wrel_bind (wuid_rel hb h1 hb1) fun y1 hy1 =>
    wrel_bind (wlist_rel wuid_wr h2 hy1 hb2) fun y2 hy2 =>
    wrel_bind (wlist_rel wu32_wr h3 hy2 hb3) fun y3 hy3 =>
    wrel_bind (wlist_rel wu32_wr h4 hy3 hb4) fun y4 hy4 => wu32_rel hy4 h5 h

theorem waction_wr :
    WrRel cedarc_kernel.schema_check.WAction.Insts.Cedarc_kernelSchema_checkWrActionEntry ()
      RActionEntry waction :=
  fun _ _ _ _ _ hb hx h => waction_rel hb hx h

/-! ### The tables and the compiled schema -/

theorem encode_tables_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hc : RCompiledSchema cs cs')
    (h : cedarc_kernel.schema_check.encode_tables b cs = ok (.Ok r)) :
    WRel r (encodeTables b' cs') := by
  obtain ⟨h1, h2, h3⟩ := hc
  unfold cedarc_kernel.schema_check.encode_tables at h
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  unfold encodeTables
  exact wrel_bind (wlist_rel wnode_wr h1 hb hb1) fun y1 hy1 =>
    wrel_bind (wlist_rel wentry_wr h2 hy1 hb2) fun y2 hy2 =>
    wrel_bind (wlist_rel waction_wr h3 hy2 hb3) fun y3 hy3 =>
    wlist_rel wu32_wr (action_order_rel h3 hv) hy3 h

theorem schema_max_val : cedarc_kernel.schema_check.SCHEMA_MAX.val = schemaMax := by
  simp [cedarc_kernel.schema_check.SCHEMA_MAX, schemaMax]

/-- `check_schema_size` returns `Ok r` only on bytes `b` that `checkSchemaSize` accepts, and then
    `r` is `b`. -/
theorem check_schema_size_wrel {b r : alloc.vec.Vec Std.U8} {y : ByteArray} (hy : RBytes b y)
    (h : cedarc_kernel.schema_check.check_schema_size b = ok (.Ok r)) :
    WRel r (checkSchemaSize y) := by
  unfold cedarc_kernel.schema_check.check_schema_size at h
  dsimp only at h
  split at h
  · rename_i hle
    simp only [ok.injEq, core.result.Result.Ok.injEq] at h; subst h
    refine ⟨y, ?_, hy⟩
    have hle' : y.size ≤ schemaMax := by
      rw [rbytes_size hy, ← schema_max_val]; simpa [alloc.vec.Vec.len] using hle
    simp [checkSchemaSize, hle']
  · simp at h

/-- `check_schema_size` returns `Ok b` on bytes `b` of at most `schemaMax` bytes. -/
theorem check_schema_size_ok {b : alloc.vec.Vec Std.U8} (hb : b.val.length ≤ schemaMax) :
    cedarc_kernel.schema_check.check_schema_size b = ok (.Ok b) := by
  unfold cedarc_kernel.schema_check.check_schema_size
  have : alloc.vec.Vec.len b ≤ cedarc_kernel.schema_check.SCHEMA_MAX := by
    simp only [UScalar.le_equiv, alloc.vec.Vec.len, schema_max_val]
    simpa using hb
  simp [this]

theorem encode_schema_rel {id r : alloc.vec.Vec Std.U8} {id' : ByteArray} (hid : RBytes id id')
    {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hc : RCompiledSchema cs cs')
    (h : cedarc_kernel.schema_check.encode_schema id cs = ok (.Ok r)) :
    WRel r (encodeSchema id' cs') := by
  unfold cedarc_kernel.schema_check.encode_schema at h
  dsimp only at h
  split at h
  · rename_i hsz
    obtain ⟨m, hm, h⟩ := bind_eq_ok h
    wok h b1 hb1
    obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
    wok h b2 hb2
    have hs : id'.size = idSize := by
      have := congrArg UScalar.val hsz
      rw [rbytes_size hid]
      simpa [alloc.vec.Vec.len, cedarc_kernel.schema_check.ID_SIZE, idSize] using this
    unfold encodeSchema
    simp only [hs, ↓reduceIte]
    exact wrel_bind (wu32_rel (cesc_magic_ok hm)
        (by simp [cedarc_kernel.schema_check.VERSION, version]) hb1)
      fun y hy => wrel_bind (encode_tables_rel (rbytes_push_bytes hy hid hv1) hc hb2)
        fun z hz => check_schema_size_wrel hz h
  · simp at h

/-- `compile_schema_encoded id s` writes the bytes of `compileSchemaEncoded id' s'`
    (`SchemaCheck.lean:333`), for any schema id. -/
theorem compile_schema_encoded_rel {id r : alloc.vec.Vec Std.U8} {id' : ByteArray}
    (hid : RBytes id id') {s : cedarc_kernel.types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    (h : cedarc_kernel.schema_check.compile_schema_encoded id s = ok (.Ok r)) :
    WRel r (compileSchemaEncoded id' s') := by
  unfold cedarc_kernel.schema_check.compile_schema_encoded at h
  obtain ⟨g, hg, h⟩ := bind_eq_ok h
  cases g with
  | Err _ => simp at h
  | Ok cs =>
    dsimp only at h
    obtain ⟨cs', e1, e2⟩ := compile_schema_rel hs hg
    unfold compileSchemaEncoded
    rw [e1]
    exact encode_schema_rel hid e2 h

/-- `tables_of s` writes the bytes of `tablesOf s'` (`SchemaCheck.lean:341`). -/
theorem tables_of_rel {s : cedarc_kernel.types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    {r : alloc.vec.Vec Std.U8} (h : cedarc_kernel.schema_check.tables_of s = ok (.Ok r)) :
    WRel r (tablesOf s') := by
  unfold cedarc_kernel.schema_check.tables_of at h
  obtain ⟨g, hg, h⟩ := bind_eq_ok h
  cases g with
  | Err _ => simp at h
  | Ok cs =>
    dsimp only at h
    obtain ⟨cs', e1, e2⟩ := compile_tables_rel hs hg
    unfold tablesOf
    rw [e1]
    exact encode_tables_rel (b' := .empty) (by simp [RBytes, alloc.vec.Vec.new]) e2 h

/-- `cedarc --schema` (`Cli/Cedarc.lean`) for any hash `H`: if `tables_of s` returns `t`,
    the id `d` holds `H` of the bytes of `t`, and `compile_schema_encoded d s` writes `r`, then
    the Lean `tablesOf s' >>= fun t => compileSchemaEncoded (H t) s'` returns the bytes of
    `r`. -/
theorem compile_schema_encoded_h_rel {s : cedarc_kernel.types.Schema} {s' : Cedar.Validation.Schema} (hs : RSchema s s')
    (H : ByteArray → ByteArray) {t d r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.schema_check.tables_of s = ok (.Ok t))
    (hd : ∀ y, RBytes t y → RBytes d (H y))
    (h2 : cedarc_kernel.schema_check.compile_schema_encoded d s = ok (.Ok r)) :
    WRel r (tablesOf s' >>= fun t => compileSchemaEncoded (H t) s') :=
  wrel_bind (tables_of_rel hs h1) fun y hy => compile_schema_encoded_rel (hd y hy) hs h2

end CedarcProofs
