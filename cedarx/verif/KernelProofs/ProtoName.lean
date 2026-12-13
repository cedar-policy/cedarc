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

import KernelProofs.ProtoUtf8
import KernelProofs.Mem
import KernelProofs.Rec
import KernelProofs.Build
import Batteries.Tactic.OpenPrivate

/-!
# Names and UIDs in the protobuf loader

`push_esc`, `name_into`, `uid_parts` and `uid_key` (`kernel/src/proto.rs`) against
`CedarProto`'s `Name` and `EntityUID` messages: the bytes they append are the UTF-8 bytes of
`encName` of the decoded name (`Cedarx.Packed.encName`, the store's encoding of a type).
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedarx.Proto.Thm

namespace KernelProofs.ProtoName


open KernelProofs.ProtoWire KernelProofs.Utf8 KernelProofs.ProtoUtf8

/-- Double every `:` byte. -/
def escB : List UInt8 → List UInt8
  | [] => []
  | x :: xs => if x = 58 then 58 :: 58 :: escB xs else x :: escB xs

theorem escB_append (a b : List UInt8) : escB (a ++ b) = escB a ++ escB b := by
  induction a with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, escB]; split <;> simp [ih]

theorem utf8EncodeChar_colon : String.utf8EncodeChar ':' = [58] := by decide

theorem utf8EncodeChar_ne_colon {c : Char} (h : c ≠ ':') : 58 ∉ String.utf8EncodeChar c := by
  intro hm
  have hv : c.val.toNat ≠ 58 := by
    intro e; apply h; apply Char.ext; apply UInt32.toNat_inj.mp; rw [e]; rfl
  unfold String.utf8EncodeChar at hm
  dsimp only at hm
  have hlt := c.val.toNat_lt
  split at hm
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    apply hv
    have := congrArg UInt8.toNat hm
    simp only [UInt8.toNat_ofNat, UInt8.toNat_ofNat'] at this
    omega
  · split at hm
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with hm | hm <;> have := congrArg UInt8.toNat hm <;>
        simp only [UInt8.toNat_ofNat, UInt8.toNat_ofNat'] at this <;> omega
    · split at hm
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm <;> have := congrArg UInt8.toNat hm <;>
          simp only [UInt8.toNat_ofNat, UInt8.toNat_ofNat'] at this <;> omega
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
        rcases hm with hm | hm | hm | hm <;> have := congrArg UInt8.toNat hm <;>
          simp only [UInt8.toNat_ofNat, UInt8.toNat_ofNat'] at this <;> omega

theorem escB_of_not_mem : ∀ {l : List UInt8}, 58 ∉ l → escB l = l
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [escB, Ne.symm h.1, ↓reduceIte, escB_of_not_mem h.2]

theorem escB_escChars : ∀ (l : List Char),
    (Cedarx.Packed.escChars l).flatMap String.utf8EncodeChar = escB (l.flatMap String.utf8EncodeChar)
  | [] => rfl
  | c :: cs => by
    simp only [Cedarx.Packed.escChars, List.flatMap_cons, escB_append, ← escB_escChars cs]
    split
    · subst_vars; simp [utf8EncodeChar_colon, escB]
    · rename_i h; rw [escB_of_not_mem (utf8EncodeChar_ne_colon h), List.flatMap_cons]

theorem not_mem_encChars {l : List Char} (h : ':' ∉ l) : 58 ∉ encChars l := by
  simp only [encChars, List.mem_flatMap, not_exists, not_and]
  intro c hc
  exact utf8EncodeChar_ne_colon (fun e => h (e ▸ hc))

theorem utf8_escComp (s : String) : utf8 (Cedarx.Packed.escComp s) = escB (utf8 s) := by
  unfold Cedarx.Packed.escComp
  split
  · rw [utf8_eq_encChars, utf8_eq_encChars, String.toList_ofList]
    exact escB_escChars _
  · rename_i h
    have : ':' ∉ s.toList := by
      intro hm; apply h; rw [String.contains_char_eq]; exact decide_eq_true hm
    rw [utf8_eq_encChars, escB_of_not_mem (not_mem_encChars this)]

theorem utf8_append (a b : String) : utf8 (a ++ b) = utf8 a ++ utf8 b := by
  simp [utf8, String.toUTF8, String.toByteArray_append, ByteArray.data_append]

/-- The bytes of an encoded type name: each path component escaped and followed by `:/`, then
    the escaped id. -/
def encB (path : List String) (id : String) : List UInt8 :=
  path.flatMap (fun c => escB (utf8 c) ++ [58, 47]) ++ escB (utf8 id)

theorem utf8_encComps : ∀ (ps : List String) (i : String),
    utf8 (Cedarx.Packed.encComps ps i) = encB ps i
  | [], i => by simp [Cedarx.Packed.encComps, encB, utf8_escComp]
  | p :: ps, i => by
    simp only [Cedarx.Packed.encComps, utf8_append, utf8_escComp, utf8_encComps ps i, encB,
      List.flatMap_cons, List.append_assoc]
    rfl

/-! ### Copying bytes -/

theorem push_range_ok {out out' : alloc.vec.Vec Std.U8} {b : Slice Std.U8} {o q : Std.Usize}
    (hoq : o.val ≤ q.val) (hq : q.val ≤ b.length) (h : proto.push_range out b o q = ok out') :
    out'.val.map toU8 = out.val.map toU8 ++ bs b o.val q.val := by
  unfold proto.push_range at h
  obtain ⟨s1, h1, h⟩ := bind_eq_ok.mp h
  have hs1 := ok_of_spec (core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec
    { start := o, «end» := q } b (by scalar_tac) hq) h1
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨l, hl, h⟩ := bind_eq_ok.mp h
    have hl' := ok_of_spec (List.clone_spec (l := s1.val) (clone := core.clone.CloneU8.clone)
      (fun x _ => rfl)) hl
    have := ok_inj h
    rw [← this]
    simp only [alloc.vec.Vec.from_val, List.map_append, hl'.1, hs1.1, bs]
  · simp at h

theorem find_loop_ok (b : Slice Std.U8) (q : Std.Usize) (c : Std.U8) (hq : q.val ≤ b.length) :
    ∀ (i r : Std.Usize), i.val ≤ q.val → proto.find_loop b q c i = ok r →
      i.val ≤ r.val ∧ r.val ≤ q.val ∧
      (∀ j (hj : j < b.val.length), i.val ≤ j → j < r.val → b.val[j] ≠ c) ∧
      (∀ (hr : r.val < b.val.length), r.val < q.val → b.val[r.val] = c) := by
  intro i r hiq h
  unfold proto.find_loop at h
  split at h
  · obtain ⟨x, hx, h⟩ := bind_eq_ok.mp h
    have hx' := ok_of_spec (Slice.index_usize_spec b i (by scalar_tac)) hx
    split at h
    · obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
      have hi2' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi2
      obtain ⟨h1, h2, h3, h4⟩ := find_loop_ok b q c hq i2 r (by scalar_tac) h
      refine ⟨by scalar_tac, h2, fun j hj hij hjr => ?_, h4⟩
      by_cases e : j = i.val
      · subst e; rw [← hx']; simpa using ‹(x != c) = true›
      · exact h3 j hj (by scalar_tac) hjr
    · have := ok_inj h; subst this
      refine ⟨le_refl _, hiq, fun j _ h1 h2 => absurd h2 (by omega), fun _ _ => ?_⟩
      rw [← hx']; have := ‹¬(x != c) = true›; simp only [bne_iff_ne, ne_eq, Decidable.not_not] at this; exact this
  · have := ok_inj h; subst this
    exact ⟨le_refl _, hiq, fun j _ h1 h2 => absurd h2 (by omega), fun _ h => absurd h (by scalar_tac)⟩
termination_by i => q.val - i.val
decreasing_by scalar_tac

theorem bs_split (b : Slice Std.U8) {i c q : Nat} (h1 : i ≤ c) (h2 : c ≤ q) :
    bs b i q = bs b i c ++ bs b c q := by
  simp only [bs, ← List.map_append]
  congr 1
  simp only [List.slice]
  rw [show q - i = (c - i) + (q - c) by omega, List.take_add, List.drop_drop,
    show i + (c - i) = c by omega]

theorem bs_cons (b : Slice Std.U8) {c q : Nat} (h1 : c < q) (h2 : c < b.val.length) :
    bs b c q = toU8 b.val[c] :: bs b (c + 1) q := by
  simp only [bs, List.slice]
  rw [List.drop_eq_getElem_cons h2, show q - c = (q - (c + 1)) + 1 by omega, List.take_succ_cons]
  rfl

theorem bs_empty (b : Slice Std.U8) (i : Nat) : bs b i i = [] := by
  simp [bs, List.slice]

theorem not_mem_bs {b : Slice Std.U8} {i c : Nat}
    (h : ∀ j (hj : j < b.val.length), i ≤ j → j < c → b.val[j] ≠ 58#u8) : 58 ∉ bs b i c := by
  intro hm
  simp only [bs, List.slice, List.mem_map] at hm
  obtain ⟨x, hx, hx58⟩ := hm
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  simp only [List.length_take, List.length_drop] at hk
  simp only [List.getElem_take, List.getElem_drop] at hx58
  apply h (i + k) (by omega) (by omega) (by omega)
  exact toU8_inj (hx58.trans rfl)

theorem push_esc_loop_ok (b : Slice Std.U8) (q : Std.Usize) (hq : q.val ≤ b.length) :
    ∀ (out out' : alloc.vec.Vec Std.U8) (i : Std.Usize), i.val ≤ q.val →
      proto.push_esc_loop out b q i = ok out' →
      out'.val.map toU8 = out.val.map toU8 ++ escB (bs b i.val q.val) := by
  intro out out' i hiq h
  have hbl : b.length = b.val.length := rfl
  unfold proto.push_esc_loop at h
  split at h
  · obtain ⟨c, hc, h⟩ := bind_eq_ok.mp h
    obtain ⟨hic, hcq, hne, heq⟩ := find_loop_ok b q 58#u8 hq i c (by scalar_tac) hc
    obtain ⟨out1, ho1, h⟩ := bind_eq_ok.mp h
    have e1 := push_range_ok hic (by scalar_tac) ho1
    have hn : 58 ∉ bs b i.val c.val := not_mem_bs hne
    split at h
    · obtain ⟨out2, ho2, h⟩ := bind_eq_ok.mp h
      obtain ⟨out3, ho3, h⟩ := bind_eq_ok.mp h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
      have hi1' := ok_of_spec (UScalar.add_spec (by scalar_tac)) hi1
      have e4 := push_esc_loop_ok b q hq out3 out' i1 (by scalar_tac) h
      have e2 := push_ok ho2
      have e3 := push_ok ho3
      have hc58 : toU8 (b.val[c.val]'(by scalar_tac)) = 58 := by
        rw [heq (by scalar_tac) (by scalar_tac)]; rfl
      rw [e4, e3, e2, List.map_append, List.map_append, e1,
        bs_split b hic hcq, bs_cons b (c := c.val) (q := q.val) (by scalar_tac) (by scalar_tac), hc58,
        escB_append, escB_of_not_mem hn, show c.val + 1 = i1.val by scalar_tac]
      simp [escB, toU8]
    · have e4 := push_esc_loop_ok b q hq out1 out' q (le_refl _) h
      rw [e4, bs_empty, e1]
      have hcq' : c.val = q.val := by scalar_tac
      rw [hcq'] at hn
      rw [escB_of_not_mem hn, hcq']
      simp [escB]
  · have := ok_inj h; subst this
    simp [show i.val = q.val by scalar_tac, bs_empty, escB]
termination_by _ _ i => q.val - i.val
decreasing_by all_goals scalar_tac

theorem extract_bs (b : Slice Std.U8) (o q : Nat) :
    ((sBytes b).extract o q).data.toList = bs b o q := by
  simp only [sBytes, bs, ByteArray.data_extract, Array.toList_extract, List.slice]
  simp [List.extract, List.map_take, List.map_drop]

theorem utf8_of_toUTF8 {b : Slice Std.U8} {o q : Nat} {x : String}
    (hx : x.toUTF8 = (sBytes b).extract o q) : utf8 x = bs b o q := by
  rw [utf8, hx, extract_bs b o q]

/-! ### Names -/

open private parseMessageHelper from Protobuf.Message

/-- The path of a decoded `Name` message, as a list. -/
def pl (n : Cedar.Spec.Proto.Name) : List String := Array.toList n.path

theorem pl_push (n : Cedar.Spec.Proto.Name) (x : String) :
    pl { n with path := _root_.Proto.Field.merge n.path (#[x] : _root_.Proto.Repeated String) } =
      pl n ++ [x] := by
  show Array.toList (Array.append (α := String) n.path #[x]) = _
  exact Array.toList_append

open _root_.Proto in
/-- The path part of an encoded name. -/
def pathB (path : List String) : List UInt8 := path.flatMap (fun c => escB (utf8 c) ++ [58, 47])

theorem encB_eq (path : List String) (id : String) : encB path id = pathB path ++ escB (utf8 id) :=
  rfl

theorem wireOf_two {wt : Std.U8} (h : wt.val = 2) : wireOf (UInt32.ofNat wt.val) = .LEN := by
  rw [h]; rfl

open _root_.Proto in
/-- The loop of `name_into`: fields of the `Name` message from `p`, with the path components so
    far in `out` and the id at `io..iq`. -/
theorem name_into_loop_ok (b : Slice Std.U8) (e : Std.Usize) (he : e.val ≤ b.length)
    (base : List UInt8) :
    ∀ (out out' : alloc.vec.Vec Std.U8) (io iq : Std.Usize) (seen : Bool) (p : Std.Usize)
      (acc : Cedar.Spec.Proto.Name),
      p.val ≤ e.val → io.val ≤ iq.val → iq.val ≤ e.val →
      out.val.map toU8 = base ++ pathB (pl acc) → utf8 acc.id = bs b io.val iq.val →
      proto.name_into_loop b e out io iq seen p = ok (.Ok (), out') →
      ∃ fin : Cedar.Spec.Proto.Name,
        Runs (parseMessageHelper (e.val - p.val) acc) (sBytes b) p.val e.val fin ∧
        out'.val.map toU8 = base ++ encB (pl fin) fin.id := by
  intro out out' io iq seen p acc hpe hio hiq hout hid h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.name_into_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, ht⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
      change (match ((f, wt, q) : Std.U32 × Std.U8 × Std.Usize) with | (f, wt, q) => _) = _ at h
      by_cases hf1 : f = 1#u32
      · -- the id
        have hf : f.val = 1 := by rw [hf1]; rfl
        simp only [hf1] at h
        cases seen
        all_goals simp only [Bool.false_eq_true, ↓reduceIte] at h
        all_goals try simp at h
        obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
        rcases r1 with ⟨o, q2⟩ | err
        · obtain ⟨hw2, hqo, hoq2, hq2e, x, hx, hxb⟩ :=
            string_ok b q e wt he hr1
          simp only [Std.bind_ok] at h
          obtain ⟨fin, hfin, hout'⟩ := name_into_loop_ok b e he base out out' o q2 true q2
            { acc with id := x } (by omega) hoq2 hq2e hout (utf8_of_toUTF8 hxb) h
          have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
              BParsec (MergeFn Cedar.Spec.Proto.Name)) (sBytes b) q.val q2.val
              (fun r => (fun r => { r with id := Field.merge r.id x }) <$> pure r) := by
            simp only [parseField, hf]
            exact runs_fieldElement (wireOf_two hw2) hx
          exact ⟨fin, runs_helper_step (by omega) ht hpf runs_apply_map_pure (by omega) hq2e hfin,
            hout'⟩
        · err_close h
      · have hf1' : f.val ≠ 1 := fun e => hf1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [uncurry_apply_pair, hf1, ↓reduceIte] at h
        by_cases hf2 : f = 2#u32
        · -- a path component
          have hf : f.val = 2 := by rw [hf2]; rfl
          simp only [hf2, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨hw2, hqo, hoq2, hq2e, x, hx, hxb⟩ :=
              string_ok b q e wt he hr1
            simp only [Std.bind_ok] at h
            obtain ⟨out1, ho1, h⟩ := bind_eq_ok.mp h
            obtain ⟨out2, ho2, h⟩ := bind_eq_ok.mp h
            obtain ⟨out3, ho3, h⟩ := bind_eq_ok.mp h
            have e1 := push_esc_loop_ok b q2 (by omega) out out1 o hoq2 ho1
            have e2 := push_ok ho2
            have e3 := push_ok ho3
            have hinv : out3.val.map toU8 =
                base ++ pathB (pl { acc with path := Field.merge acc.path #[x] }) := by
              rw [e3, e2, List.map_append, List.map_append, e1, hout, pl_push]
              simp [pathB, ← utf8_of_toUTF8 hxb]
              exact ⟨rfl, rfl⟩
            obtain ⟨fin, hfin, hout'⟩ := name_into_loop_ok b e he base out3 out' io iq seen q2
              { acc with path := Field.merge acc.path #[x] } (by omega) hio hiq hinv hid h
            have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                BParsec (MergeFn Cedar.Spec.Proto.Name)) (sBytes b) q.val q2.val
                (fun r => (fun r => { r with path := Field.merge r.path #[x] }) <$> pure r) := by
              simp only [parseField, hf]
              exact runs_fieldElement (β := Repeated String) (wireOf_two hw2) (hx.bind Runs.pure)
            exact ⟨fin, runs_helper_step (by omega) ht hpf runs_apply_map_pure (by omega) hq2e hfin,
              hout'⟩
          · err_close h
        · -- another field: skipped
          have hf2' : f.val ≠ 2 := fun e => hf2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
          simp only [↓reduceIte, hf2] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
            simp only [Std.bind_ok] at h
            obtain ⟨fin, hfin, hout'⟩ := name_into_loop_ok b e he base out out' io iq seen q3
              acc (by omega) hio hiq hout hid h
            have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                BParsec (MergeFn Cedar.Spec.Proto.Name)) (sBytes b) q.val q3.val ignore := by
              simp only [parseField]
              exact runs_skip_field (t := (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag)) hsk
            exact ⟨fin, runs_helper_step (by omega) ht hpf runs_ignore (by omega) hq3e hfin, hout'⟩
          · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨out1, ho1, h⟩ := bind_eq_ok.mp h
    have e1 := push_esc_loop_ok b iq (by omega) out out1 io hio ho1
    have := ok_inj h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl⟩ := this
    have hpe2 : p.val = e.val := by scalar_tac
    refine ⟨acc, ?_, ?_⟩
    · rw [hpe2, Nat.sub_self]; exact runs_helper_done
    · rw [e1, hout, encB_eq, ← hid, List.append_assoc]
termination_by _ _ _ _ _ p => e.val - p.val
decreasing_by all_goals scalar_tac

open _root_.Proto in
/-- `name_into` on the `Name` message `b[s..e]`. -/
theorem name_into_ok (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val) (he : e.val ≤ b.length)
    (out out' : alloc.vec.Vec Std.U8) (h : proto.name_into b s e out = ok (.Ok (), out')) :
    ∃ n : Cedar.Spec.Proto.Name,
      Runs (parseMessageHelper (e.val - s.val) default) (sBytes b) s.val e.val n ∧
      out'.val.map toU8 = out.val.map toU8 ++ utf8 (Cedarx.Packed.encName (Cedar.Spec.Proto.Name.toName n)) := by
  obtain ⟨n, hn, ho⟩ := name_into_loop_ok b e he (out.val.map toU8) out out' s s false s default hse
    (le_refl _) hse (by simp [pathB, pl]; intro x hx; cases hx) (by rw [bs_empty]; rfl) h
  refine ⟨n, hn, ?_⟩
  rw [ho, Cedarx.Packed.encName, utf8_encComps]
  rfl

open _root_.Proto in
/-- A `Name` field, as `CedarProto` reads it (`Field Name`, then `Field EntityType`). -/
theorem runs_name_field {d : ByteArray} {p o q : Nat} {n : Cedar.Spec.Proto.Name}
    (hl : Runs Len.parseSize d p o (q - o))
    (hm : Runs (parseMessageHelper (q - o) default) d o q n) :
    Runs (Field.parse : BParsec Cedar.Spec.EntityType) d p q (Cedar.Spec.Proto.Name.toName n) := by
  have h1 : Runs (Message.parseWithLen : BParsec Cedar.Spec.Proto.Name) d p q n := runs_message hl hm
  exact (h1.bind (Runs.pure (a := Cedar.Spec.Proto.Name.toName n))).bind
    (Runs.pure (a := id (Cedar.Spec.Proto.Name.toName n)))

theorem name_merge_default (x : Cedar.Spec.Name) :
    _root_.Proto.Field.merge (default : Cedar.Spec.EntityType) x = x := by
  show Cedar.Spec.Name.merge default x = x
  simp only [Cedar.Spec.Name.merge]
  rfl

open _root_.Proto in
/-- The loop of `uid_parts`: the fields of the `EntityUid` message from `p`. -/
theorem uid_parts_loop_ok (b : Slice Std.U8) (s e : Std.Usize) (he : e.val ≤ b.length)
    (base : List UInt8) :
    ∀ (out out' : alloc.vec.Vec Std.U8) (eo eq : Std.Usize) (ty eid : Bool) (p : Std.Usize)
      (acc : Cedar.Spec.EntityUID) (eo' eq' : Std.Usize),
      p.val ≤ e.val → eo.val ≤ eq.val → eq.val ≤ e.val →
      (ty = false → out.val.map toU8 = base ∧ acc.ty = default) →
      (ty = true → out.val.map toU8 = base ++ utf8 (Cedarx.Packed.encName acc.ty)) →
      utf8 acc.eid = bs b eo.val eq.val →
      proto.uid_parts_loop b s e out eo eq ty eid p = ok (.Ok (eo', eq'), out') →
      ∃ fin : Cedar.Spec.EntityUID,
        Runs (parseMessageHelper (e.val - p.val) acc) (sBytes b) p.val e.val fin ∧
        out'.val.map toU8 = base ++ utf8 (Cedarx.Packed.encName fin.ty) ∧
        utf8 fin.eid = bs b eo'.val eq'.val ∧ eo'.val ≤ eq'.val ∧ eq'.val ≤ e.val := by
  intro out out' eo eq ty eid p acc eo' eq' hpe heo heq hf ht hid h
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.uid_parts_loop at h
  by_cases hpe' : p < e
  · simp only [hpe', ↓reduceIte] at h
    obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
    rcases r with ⟨f, wt, q⟩ | err
    · obtain ⟨hpq, hqe, hwt, htg⟩ := ok_of_spec (tag_spec b p e he) hr f wt q rfl
      simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
      by_cases hf1 : f = 1#u32
      · have hfv : f.val = 1 := by rw [hf1]; rfl
        simp only [uncurry_apply_pair, hf1, ↓reduceIte] at h
        cases ty
        · simp only [Bool.false_eq_true, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with ⟨o, q2⟩ | err
          · obtain ⟨hw2, hqo, hoq2, hq2e, hl⟩ := ok_of_spec (sub_spec b q e wt he) hr1 o q2 rfl
            simp only [Std.bind_ok, uncurry_apply_pair] at h
            obtain ⟨⟨r2, out1⟩, hn, h⟩ := bind_eq_ok.mp h
            rcases r2 with ⟨⟩ | err
            · obtain ⟨n, hnr, hno⟩ := name_into_ok b o q2 hoq2 (by omega) out out1 hn
              simp only [uncurry_apply_pair, Std.bind_ok] at h
              obtain ⟨hb, hty⟩ := hf rfl
              have hacc : ({ acc with ty := Field.merge acc.ty (Cedar.Spec.Proto.Name.toName n) } :
                  Cedar.Spec.EntityUID).ty = Cedar.Spec.Proto.Name.toName n := by
                simp only [hty, name_merge_default]
              obtain ⟨fin, hfin, h1, h2, h3, h4⟩ := uid_parts_loop_ok b s e he base out1 out' eo eq
                true eid q2 { acc with ty := Field.merge acc.ty (Cedar.Spec.Proto.Name.toName n) }
                eo' eq' (by omega) heo heq (fun h => by cases h)
                (fun _ => by rw [hno, hb, hacc]) hid h
              have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                  BParsec (MergeFn Cedar.Spec.EntityUID)) (sBytes b) q.val q2.val
                  (fun r => (fun r => { r with ty := Field.merge r.ty (Cedar.Spec.Proto.Name.toName n) })
                    <$> pure r) := by
                simp only [parseField, hfv]
                exact runs_fieldElement (wireOf_two hw2) (runs_name_field hl hnr)
              exact ⟨fin, runs_helper_step (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin,
                h1, h2, h3, h4⟩
            · err_close h
          · err_close h
        · simp at h
      · have hf1' : f.val ≠ 1 := fun e => hf1 (UScalar.eq_of_val_eq (by rw [e]; rfl))
        simp only [uncurry_apply_pair, hf1, ↓reduceIte] at h
        by_cases hf2 : f = 2#u32
        · have hfv : f.val = 2 := by rw [hf2]; rfl
          simp only [hf2, ↓reduceIte] at h
          cases eid
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
            rcases r1 with ⟨o, q2⟩ | err
            · obtain ⟨hw2, hqo, hoq2, hq2e, x, hx, hxb⟩ :=
                string_ok b q e wt he hr1
              simp only [Std.bind_ok, uncurry_apply_pair] at h
              obtain ⟨fin, hfin, h1, h2, h3, h4⟩ := uid_parts_loop_ok b s e he base out out' o q2
                ty true q2 { acc with eid := Field.merge acc.eid x } eo' eq' (by omega) hoq2 hq2e
                (fun h => hf h) (fun h => ht h) (utf8_of_toUTF8 hxb) h
              have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                  BParsec (MergeFn Cedar.Spec.EntityUID)) (sBytes b) q.val q2.val
                  (fun r => (fun r => { r with eid := Field.merge r.eid x }) <$> pure r) := by
                simp only [parseField, hfv]
                exact runs_fieldElement (wireOf_two hw2) hx
              exact ⟨fin, runs_helper_step (by omega) htg hpf runs_apply_map_pure (by omega) hq2e hfin,
                h1, h2, h3, h4⟩
            · err_close h
          · simp at h
        · simp only [hf2, ↓reduceIte] at h
          obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
          rcases r1 with q3 | err
          · obtain ⟨hq3, hq3e, hsk⟩ := ok_of_spec (skip_spec b q e wt he (by omega)) hr1 q3 rfl
            simp only [Std.bind_ok] at h
            obtain ⟨fin, hfin, h1, h2, h3, h4⟩ := uid_parts_loop_ok b s e he base out out' eo eq
              ty eid q3 acc eo' eq' (by omega) heo heq hf ht hid h
            have hpf : Runs (parseField (⟨f.val, wireOf (UInt32.ofNat wt.val)⟩ : Tag) :
                BParsec (MergeFn Cedar.Spec.EntityUID)) (sBytes b) q.val q3.val ignore := by
              have hf2' : f.val ≠ 2 := fun e => hf2 (UScalar.eq_of_val_eq (by rw [e]; rfl))
              simp only [parseField]
              exact hsk.bind Runs.pure
            exact ⟨fin, runs_helper_step (by omega) htg hpf runs_ignore (by omega) hq3e hfin,
              h1, h2, h3, h4⟩
          · err_close h
    · err_close h
  · simp only [hpe', ↓reduceIte] at h
    cases ty
    · simp at h
    · simp only [↓reduceIte] at h
      have := ok_inj h
      simp only [Prod.mk.injEq, core.result.Result.Ok.injEq] at this
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := this
      have hpe2 : p.val = e.val := by scalar_tac
      refine ⟨acc, ?_, ht rfl, hid, heo, heq⟩
      rw [hpe2, Nat.sub_self]; exact runs_helper_done
termination_by _ _ _ _ _ _ p => e.val - p.val
decreasing_by all_goals scalar_tac

open _root_.Proto in
/-- `uid_parts` on the `EntityUid` message `b[s..e]`: the encoded type appended to `out`, and
    the position of the id. -/
theorem uid_parts_ok (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (out out' : alloc.vec.Vec Std.U8) (eo eq : Std.Usize)
    (h : proto.uid_parts b s e out = ok (.Ok (eo, eq), out')) :
    ∃ u : Cedar.Spec.EntityUID,
      Runs (parseMessageHelper (e.val - s.val) default) (sBytes b) s.val e.val u ∧
      out'.val.map toU8 = out.val.map toU8 ++ utf8 (Cedarx.Packed.encName u.ty) ∧
      utf8 u.eid = bs b eo.val eq.val ∧ eo.val ≤ eq.val ∧ eq.val ≤ e.val :=
  uid_parts_loop_ok b s e he (out.val.map toU8) out out' s s false false s default eo eq hse
    (le_refl _) hse (fun _ => ⟨rfl, rfl⟩) (fun h => by cases h) (by rw [bs_empty]; rfl) h

theorem push_u32_map {v v' : alloc.vec.Vec Std.U8} {x : Std.U32} (h : mem.push_u32 v x = ok v') :
    v'.val.map toU8 = v.val.map toU8 ++ le32 (toU32 x) := by
  obtain ⟨xs, h1, h2⟩ := push_u32_ok h
  rw [h1, List.map_append, h2]

theorem extend_ok {v v' : alloc.vec.Vec Std.U8} {t : Slice Std.U8}
    (h : alloc.vec.Vec.extend_from_slice core.clone.CloneU8 v t = ok v') : v'.val = v.val ++ t.val := by
  unfold alloc.vec.Vec.extend_from_slice at h
  split at h
  · obtain ⟨l, hl, h⟩ := bind_eq_ok.mp h
    have hl' := ok_of_spec (List.clone_spec (l := t.val) (clone := core.clone.CloneU8.clone)
      (fun x _ => rfl)) hl
    have := ok_inj h
    rw [← this]
    simp only [alloc.vec.Vec.from_val, hl'.1]
  · simp at h

theorem toU32_len (n : Std.Usize) {m : Std.U32}
    (hm : m = UScalar.cast .U32 n) : toU32 m = n.val.toUInt32 := by
  apply UInt32.toNat_inj.mp
  rw [hm]
  show (UScalar.cast .U32 n).val = _
  rw [UScalar.cast_val_eq]
  simp only [UScalarTy.numBits, Nat.toUInt32, UInt32.toNat_ofNat']

open _root_.Proto in
/-- `uid_key` on the `EntityUid` message `b[s..e]`: the store key of the decoded UID appended to
    `key` (`uidKeyBytes` of the encoded type and the id). -/
theorem uid_key_ok (b : Slice Std.U8) (s e : Std.Usize) (hse : s.val ≤ e.val)
    (he : e.val ≤ b.length) (key key' tmp tmp' : alloc.vec.Vec Std.U8)
    (h : proto.uid_key b s e key tmp = ok (.Ok (), key', tmp')) :
    ∃ u : Cedar.Spec.EntityUID,
      Runs (parseMessageHelper (e.val - s.val) default) (sBytes b) s.val e.val u ∧
      key'.val.map toU8 = key.val.map toU8 ++ uidKeyBytes (Cedarx.Packed.encName u.ty) u.eid := by
  unfold proto.uid_key at h
  obtain ⟨tmp1, ht1, h⟩ := bind_eq_ok.mp h
  have ht1' : tmp1.val = [] :=
    ok_of_spec (P := fun v' : alloc.vec.Vec Std.U8 => v'.val = []) (alloc.vec.Vec.clear_spec _ tmp) ht1
  obtain ⟨⟨r, tmp2⟩, hr, h⟩ := bind_eq_ok.mp h
  rcases r with ⟨eo, eq⟩ | err
  · obtain ⟨u, hu, htm, hid, heo, heq⟩ := uid_parts_ok b s e hse he tmp1 tmp2 eo eq hr
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
    split at h
    · simp at h
    rename_i hlen
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok.mp h
    have hi1' := ok_of_spec (UScalar.sub_spec (by scalar_tac)) hi1
    split at h
    · simp at h
    rename_i hlen2
    obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
    obtain ⟨key1, hk1, h⟩ := bind_eq_ok.mp h
    obtain ⟨key2, hk2, h⟩ := bind_eq_ok.mp h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok.mp h
    obtain ⟨key3, hk3, h⟩ := bind_eq_ok.mp h
    obtain ⟨key4, hk4, h⟩ := bind_eq_ok.mp h
    have := ok_inj h
    simp only [Prod.mk.injEq] at this
    obtain ⟨-, rfl, -⟩ := this
    have e1 := push_u32_map hk1
    have e2 := extend_ok hk2
    have e3 := push_u32_map hk3
    have e4 := push_range_ok heo (by omega) hk4
    have htm' : tmp2.val.map toU8 = utf8 (Cedarx.Packed.encName u.ty) := by rw [htm, ht1']; rfl
    refine ⟨u, hu, ?_⟩
    rw [e4, e3, e2, List.map_append, e1, show (tmp2.deref : Slice Std.U8).val = tmp2.val by simp [alloc.vec.Vec.deref],
      htm', ← hid, uidKeyBytes]
    have l1 : toU32 i3 = (utf8 (Cedarx.Packed.encName u.ty)).length.toUInt32 := by
      rw [toU32_len tmp2.len (ok_inj hi3).symm, ← htm', List.length_map]
      rfl
    have l2 : toU32 i4 = (utf8 u.eid).length.toUInt32 := by
      rw [toU32_len i1 (ok_inj hi4).symm, hid, hi1'.1]
      simp only [bs, List.length_map, List.slice, List.length_take, List.length_drop]
      congr 1
      have : b.length = b.val.length := rfl
      omega
    rw [l1, l2]
    simp
  · err_close h

end KernelProofs.ProtoName
