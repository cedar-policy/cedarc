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

/-
  CedarxProto.Thm.Wire — what the `Protobuf` parsers that `Cedarx.Proto.entities`
  uses return, stated as `Runs` facts: a parser run at a position of a byte array
  returns a value at a later position.

  These are the facts the proofs of the Rust loader (`cedarx/verif`) establish
  for its readers. They also make `Proto.Map.parse` (a `while` loop, that is a
  `repeatM`) unfoldable, through the `Lean.Order.MonadTail` instance of `BParsec`.
-/
import CedarxProto.Entities
import Init.Internal.Order.While
import Batteries.Tactic.OpenPrivate

open _root_.Proto

namespace Cedarx.Proto.Thm

instance {β} : Nonempty (BParsec.ParseResult β) := ⟨⟨default, .error ""⟩⟩

theorem bind_apply {α β} (x : BParsec α) (f : α → BParsec β) (it) :
    (x >>= f) it = match x it with
      | { pos, res := .ok a } => f a pos
      | { pos, res := .error msg } => { pos, res := .error msg } := rfl

instance : LawfulMonad BParsec := LawfulMonad.mk'
  (id_map := fun x => by
    funext it; show BParsec.map _ x it = x it
    simp only [BParsec.map]; split <;> simp_all)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => by
    funext it; simp only [bind_apply]; rcases x it with ⟨p, e | a⟩ <;> rfl)
  (bind_pure_comp := fun f x => by
    funext it; show BParsec.bind x (fun a => BParsec.pure (f a)) it = BParsec.map f x it
    simp only [BParsec.bind, BParsec.map, BParsec.pure])
  (map_const := by
    intro α β a x; funext it
    show BParsec.mapConst a x it = BParsec.map (Function.const β a) x it
    simp only [BParsec.mapConst, BParsec.map]; split <;> rfl)

open Lean.Order in
/-- `BParsec` with the flat order on each result: its loops (`while`, `repeatM`)
    unfold (`Lean.Loop.forIn_eq_of_monadTail`). -/
instance : MonadTail BParsec where
  instCCPO β _ := inferInstanceAs
    (CCPO (ByteArray.ByteIterator → FlatOrder (b := (⟨default, .error ""⟩ : BParsec.ParseResult β))))
  bind_mono_right {α β} a f₁ f₂ _ h := by
    intro it
    show FlatOrder.rel (BParsec.bind a f₁ it) (BParsec.bind a f₂ it)
    simp only [BParsec.bind]
    split
    · exact h _ _
    · exact FlatOrder.rel.refl

/-! ### `Runs` -/

/-- `P`, run at position `p` of `d`, returns `a` at position `q`. -/
def Runs {α} (P : BParsec α) (d : ByteArray) (p q : Nat) (a : α) : Prop :=
  P ⟨d, p⟩ = ⟨⟨d, q⟩, .ok a⟩

theorem Runs.bind {α β} {P : BParsec α} {f : α → BParsec β} {d : ByteArray} {p q r : Nat}
    {a : α} {b : β} (h1 : Runs P d p q a) (h2 : Runs (f a) d q r b) : Runs (P >>= f) d p r b := by
  unfold Runs at *; rw [bind_apply, h1]; exact h2

theorem Runs.pure {α} {d : ByteArray} {p : Nat} {a : α} : Runs (Pure.pure a : BParsec α) d p p a :=
  rfl

theorem Runs.seq {α β} {P : BParsec α} {Q : BParsec β} {d : ByteArray} {p q r : Nat}
    {a : α} {b : β} (h1 : Runs P d p q a) (h2 : Runs Q d q r b) : Runs (P *> Q) d p r b := by
  show Runs (P >>= fun _ => Q) d p r b
  exact h1.bind h2

theorem Runs.map {α β} {P : BParsec α} {f : α → β} {d : ByteArray} {p q : Nat} {a : α}
    (h : Runs P d p q a) : Runs (f <$> P) d p q (f a) := by
  rw [← bind_pure_comp]; exact h.bind Runs.pure

theorem Runs.ofExcept {α} {d : ByteArray} {p : Nat} {a : α} :
    Runs (BParsec.ofExcept (.ok a)) d p p a := rfl

theorem runs_nextByte {d : ByteArray} {p : Nat} (h : p < d.size) :
    Runs BParsec.nextByte d p (p + 1) (some d[p]) := by
  simp only [Runs, BParsec.nextByte, ByteArray.ByteIterator.next]
  congr
  exact getElem?_pos d p h

theorem runs_pos {d : ByteArray} {p : Nat} : Runs BParsec.pos d p p p := rfl

theorem runs_remaining {d : ByteArray} {p : Nat} : Runs BParsec.remaining d p p (d.size - p) := rfl

/-! ### Varints -/

open private parse_uint64_helper from Protobuf.Varint

/-- One step of the varint parser: byte `k < 10` of the varint, at `i`. -/
theorem uint64_helper_step {d : ByteArray} {k : Nat} {r : UInt64} {i : Nat} (hk : k < 10)
    (hi : i < d.size) :
    parse_uint64_helper k r ⟨d, i⟩ =
      if msb_set8 d[i] then
        parse_uint64_helper (k + 1) (r ||| (clear_msb8 d[i]).toUInt64 <<< (7 * k.toUInt64))
          ⟨d, i + 1⟩
      else ⟨⟨d, i + 1⟩, .ok (r ||| (clear_msb8 d[i]).toUInt64 <<< (7 * k.toUInt64))⟩ := by
  rw [parse_uint64_helper.eq_def]
  rw [dite_eq_right_iff.mpr (fun h => absurd h (by omega)), bind_apply, (runs_nextByte hi : Runs _ _ _ _ _)]
  simp only
  split <;> rfl

/-- The varint parser at byte `k` with the value `r` so far: when the next byte, at
    `i`, has its high bit clear, it returns. -/
theorem runs_uint64_last {d : ByteArray} {k : Nat} {r : UInt64} {i : Nat} (hk : k < 10)
    (hi : i < d.size) (hb : msb_set8 d[i] = false) :
    Runs (parse_uint64_helper k r) d i (i + 1)
      (r ||| (clear_msb8 d[i]).toUInt64 <<< (7 * k.toUInt64)) := by
  unfold Runs; rw [uint64_helper_step hk hi, hb]; rfl

theorem runs_uint64_cont {d : ByteArray} {k : Nat} {r : UInt64} {i q : Nat} {v : UInt64}
    (hk : k < 10) (hi : i < d.size) (hb : msb_set8 d[i] = true)
    (h : Runs (parse_uint64_helper (k + 1) (r ||| (clear_msb8 d[i]).toUInt64 <<< (7 * k.toUInt64)))
      d (i + 1) q v) :
    Runs (parse_uint64_helper k r) d i q v := by
  unfold Runs at *; rw [uint64_helper_step hk hi, hb]; exact h

theorem runs_uint32 {d : ByteArray} {p q : Nat} {v : UInt64} (h : Runs parse_uint64 d p q v) :
    Runs parse_uint32 d p q v.toUInt32 :=
  h.bind Runs.pure

/-- The wire type of the low three bits `x` of a tag, for the four that the loader accepts. -/
def wireOf (x : UInt32) : WireType :=
  if x = 0 then .VARINT else if x = 1 then .I64 else if x = 2 then .LEN else .I32

/-- A tag whose wire type is 0, 1, 2 or 5. -/
theorem runs_tag {d : ByteArray} {p q : Nat} {v : UInt64} (h : Runs parse_uint64 d p q v)
    (hw : v.toUInt32 &&& 7 = 0 ∨ v.toUInt32 &&& 7 = 1 ∨ v.toUInt32 &&& 7 = 2 ∨
      v.toUInt32 &&& 7 = 5) :
    Runs Tag.parse d p q ⟨(v.toUInt32 >>> 3).toNat, wireOf (v.toUInt32 &&& 7)⟩ := by
  unfold Tag.parse
  refine (runs_uint32 h).bind ?_
  rcases hw with hw | hw | hw | hw <;> simp only [hw, wireOf] <;> exact Runs.pure

theorem msb_set32_of_lt {x : UInt32} (h : x.toNat < 2 ^ 31) : msb_set32 x = false := by
  simp only [msb_set32, bne_eq_false_iff_eq]
  apply UInt32.toNat_inj.mp
  rw [UInt32.toNat_and, show (2147483648 : UInt32).toNat = 2 ^ 31 from rfl]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow]
  by_cases hi : i = 31
  · subst hi; simp [Nat.testBit_lt_two_pow h]
  · simp [Ne.symm hi]

/-- A length below `2^31` (`Proto.Len.parseSize`). -/
theorem runs_len {d : ByteArray} {p q : Nat} {v : UInt64} (h : Runs parse_uint64 d p q v)
    (hl : v.toUInt32.toNat < 2 ^ 31) :
    Runs Len.parseSize d p q v.toUInt32.toNat := by
  unfold Len.parseSize parse_int32
  rw [bind_assoc]
  refine ((runs_uint32 h).bind ?_)
  rw [msb_set32_of_lt hl]
  exact Runs.pure

/-! ### Skipping a field -/

theorem runs_forward {d : ByteArray} {p n : Nat} : Runs (BParsec.forward n) d p (p + n) () := rfl

theorem runs_skip_varint {d : ByteArray} {p q : Nat} {v : UInt64} (h : Runs parse_uint64 d p q v) :
    Runs (WireType.skip .VARINT) d p q () := by
  show Runs (discard parse_uint64) d p q ()
  unfold discard; rw [Functor.mapConst]; exact h.bind Runs.pure

theorem runs_skip_i64 {d : ByteArray} {p : Nat} : Runs (WireType.skip .I64) d p (p + 8) () := rfl

theorem runs_skip_i32 {d : ByteArray} {p : Nat} : Runs (WireType.skip .I32) d p (p + 4) () := rfl

theorem runs_skip_len {d : ByteArray} {p o n : Nat} (h : Runs Len.parseSize d p o n) :
    Runs (WireType.skip .LEN) d p (o + n) () :=
  h.bind runs_forward

/-! ### Messages -/

open private parseMessageHelper from Protobuf.Message

theorem runs_empty_false {d : ByteArray} {p : Nat} (h : p < d.size) :
    Runs BParsec.empty d p p false := by
  simp only [Runs, BParsec.empty, BParsec.inspect, ByteArray.ByteIterator.empty,
    ByteArray.ByteIterator.hasNext, ByteArray.ByteIterator.remaining, ByteArray.ByteIterator.size]
  congr; simp; omega

/-- The end of a message: nothing left to parse. -/
theorem runs_helper_done {α} [Inhabited α] [Message α] {d : ByteArray} {p : Nat} {acc : α} :
    Runs (parseMessageHelper 0 acc) d p p acc := by
  unfold Runs; rw [parseMessageHelper.eq_def]; rfl

/-- One field of a message: its tag at `p..q`, its payload at `q..q2`, then the rest of the
    message, which ends at `e`. -/
theorem runs_helper_step {α} [Inhabited α] [Message α] {d : ByteArray} {p q q2 e r : Nat}
    {t : Tag} {f : MergeFn α} {acc acc' out : α} (hp : p < d.size)
    (ht : Runs Tag.parse d p q t) (hf : Runs (parseField t) d q q2 f)
    (hm : Runs (f acc) d q2 q2 acc') (hlt : p < q2) (hle : q2 ≤ e)
    (hrest : Runs (parseMessageHelper (e - q2) acc') d q2 r out) :
    Runs (parseMessageHelper (e - p) acc) d p r out := by
  rw [parseMessageHelper.eq_def, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  refine (runs_empty_false hp).bind ?_
  rw [ite_eq_right_of_eq_false _ _ (by simp)]
  refine runs_pos.bind (ht.bind (hf.bind (runs_pos.bind (hm.bind ?_))))
  simp only
  rw [ite_eq_right_iff.mpr (fun h => absurd h (by omega)), show e - p - (q2 - p) = e - q2 by omega]
  exact hrest

/-- A message field: its length at `p..o`, then the message at `o..o + n`. -/
theorem runs_message {α} [Inhabited α] [Message α] {d : ByteArray} {p o n r : Nat} {out : α}
    (hl : Runs Len.parseSize d p o n)
    (hm : Runs (parseMessageHelper n default) d o r out) :
    Runs (Message.parseWithLen : BParsec α) d p r out :=
  hl.bind hm

/-- `guardedParse` when the wire type is the one of the field. -/
theorem runs_guarded {β} [Field β] {d : ByteArray} {p q : Nat} {t : Tag} {x : β}
    (hw : t.wireType = Field.expectedWireType β) (h : Runs (Field.parse : BParsec β) d p q x) :
    Runs (Field.guardedParse t) d p q x := by
  unfold Field.guardedParse Field.guardWireType
  rw [hw]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte]
  exact (Runs.pure).bind h

/-- The merge function `pureMergeFn h`, applied, returns `h acc` without moving. -/
theorem runs_pureMergeFn {α} {d : ByteArray} {p : Nat} {h : α → α} :
    Runs (pureMergeFn h) d p p (fun r => h <$> pure r) := rfl

theorem runs_apply_map_pure {α} {d : ByteArray} {q : Nat} {h : α → α} {acc : α} :
    Runs ((fun r => h <$> (pure r : BParsec α)) acc) d q q (h acc) := rfl

/-- A field parsed by `parseFieldElement`. -/
theorem runs_fieldElement {α β} [Field β] {d : ByteArray} {p q : Nat} {t : Tag}
    {f : α → β} {g : α → β → α} {x : β}
    (hw : t.wireType = Field.expectedWireType β) (h : Runs (Field.parse : BParsec β) d p q x) :
    Runs (parseFieldElement t f g) d p q (fun r => (fun r => g r (Field.merge (f r) x)) <$> pure r) :=
  (runs_guarded hw h).bind runs_pureMergeFn

/-- A field skipped. -/
theorem runs_skip_field {α} {d : ByteArray} {p q : Nat} {t : Tag}
    (h : Runs t.wireType.skip d p q ()) :
    Runs (do let _ ← t.wireType.skip; pure (ignore : MergeFn α)) d p q ignore :=
  h.bind Runs.pure

theorem runs_ignore {α} {d : ByteArray} {q : Nat} {acc : α} :
    Runs ((ignore : MergeFn α) acc) d q q acc := rfl

/-! ### Strings -/

/-- A string field: its length, then the bytes `o..q`, valid UTF-8 and the bytes of `s`. -/
theorem runs_string {d : ByteArray} {p o q : Nat} {s : String}
    (hl : Runs Len.parseSize d p o (q - o)) (hoq : o ≤ q) (hq : q ≤ d.size)
    (hs : String.fromUTF8? (d.extract o q) = some s) :
    Runs parse_string d p q s := by
  unfold parse_string
  refine hl.bind ?_
  unfold Runs
  rw [bind_apply]
  simp only [BParsec.nextByteArray, ByteArray.ByteIterator.remaining, ByteArray.ByteIterator.size,
    ByteArray.ByteIterator.forward]
  have hn : ¬ (q - o > d.size - o) := by omega
  simp only [hn, ite_false, show o + (q - o) = q by omega, Function.comp, hs]
  rfl

/-! ### Booleans and integers -/

theorem runs_bool_true {d : ByteArray} {p q : Nat} {v : UInt64} (h : Runs parse_uint64 d p q v)
    (h1 : v.toUInt32 = 1) : Runs (Field.parse : BParsec Bool) d p q true := by
  show Runs parse_bool d p q true
  unfold parse_bool parse_int32
  rw [bind_assoc]
  refine (runs_uint32 h).bind ?_
  rw [h1]
  exact Runs.pure

theorem runs_bool_false {d : ByteArray} {p q : Nat} {v : UInt64} (h : Runs parse_uint64 d p q v)
    (h0 : v.toUInt32 = 0) : Runs (Field.parse : BParsec Bool) d p q false := by
  show Runs parse_bool d p q false
  unfold parse_bool parse_int32
  rw [bind_assoc]
  refine (runs_uint32 h).bind ?_
  rw [h0]
  exact Runs.pure

theorem testBit63_of_ge (n : Nat) (h1 : 2 ^ 63 ≤ n) (h2 : n < 2 ^ 64) : n.testBit 63 = true := by
  have : n = 2 ^ 63 + (n - 2 ^ 63) := by omega
  rw [this, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by omega)]
  rfl

theorem and63_eq_zero (n : Nat) : (n &&& 2 ^ 63 = 0) ↔ n.testBit 63 = false := by
  constructor
  · intro h; have := congrArg (Nat.testBit · 63) h
    simp only [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true, Nat.zero_testBit] at this
    exact this
  · intro h; apply Nat.eq_of_testBit_eq; intro i
    rw [Nat.testBit_and, Nat.testBit_two_pow]
    by_cases hi : i = 63
    · subst hi; simp [h]
    · simp [Ne.symm hi]

theorem msb_set64_iff (v : UInt64) : msb_set64 v = true ↔ 2 ^ 63 ≤ v.toNat := by
  have hlt := v.toNat_lt
  simp only [msb_set64, bne_iff_ne, ne_eq]
  rw [← UInt64.toNat_inj, UInt64.toNat_and,
    show (9223372036854775808 : UInt64).toNat = 2 ^ 63 from rfl, UInt64.toNat_zero, and63_eq_zero]
  constructor
  · intro h; by_contra hc; exact h (Nat.testBit_lt_two_pow (by omega))
  · intro h; rw [testBit63_of_ge _ h hlt]; simp

/-- The `int64` of a varint: its 64 bits, two's complement. -/
theorem int64_of (v : UInt64) :
    (if msb_set64 v = true then pure (Int.neg (~~~(v - 1)).toNat) else pure (Int.ofNat v.toNat) :
      BParsec Proto.Int64) = pure (v.toBitVec.toInt : Int) := by
  have hlt := v.toNat_lt
  have hsz : UInt64.size = 2 ^ 64 := rfl
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [UInt64.toNat_toBitVec]
  by_cases hc : 2 ^ 63 ≤ v.toNat
  · simp only [(msb_set64_iff v).mpr hc, ↓reduceIte]
    have hv0 : 1 ≤ v.toNat := by omega
    have e1 : (v - 1).toNat = v.toNat - 1 := by
      rw [UInt64.toNat_sub_of_le]; · rfl
      rw [UInt64.le_iff_toNat_le]; exact hv0
    have : (~~~(v - 1)).toNat = 2 ^ 64 - v.toNat := by
      rw [UInt64.toNat_not, e1, hsz]; omega
    have hn : ¬ 2 * v.toNat < 2 ^ 64 := by omega
    have e : Int.neg ((2 ^ 64 - v.toNat : Nat) : Int) = (v.toNat : Int) - 2 ^ 64 := by
      show -(_ : Int) = _; omega
    simp only [this, hn, ↓reduceIte]
    rw [e]
    norm_cast
  · have hm : msb_set64 v = false := by
      cases h : msb_set64 v
      · rfl
      · exact absurd ((msb_set64_iff v).mp h) hc
    have hn : 2 * v.toNat < 2 ^ 64 := by omega
    simp only [hm, hn, Bool.false_eq_true, ↓reduceIte]
    rfl

theorem runs_int64 {d : ByteArray} {p q : Nat} {v : UInt64} (h : Runs parse_uint64 d p q v) :
    Runs (Field.parse : BParsec Proto.Int64) d p q (v.toBitVec.toInt : Int) := by
  show Runs parse_int64 d p q _
  unfold parse_int64
  refine h.bind ?_
  rw [int64_of]
  exact Runs.pure

/-! ### Maps (`Proto.Map.parse`, a `while` loop) -/

/-- The body of the loop of `Proto.Map.parse`. -/
def mapBody {K V} [Field K] [Field V] (startPos len : Nat) (_ : Unit) (s : K × V) :
    BParsec (ForInStep (K × V)) := do
  let pos ← BParsec.pos
  if pos - startPos < len then do
    let tag ← Tag.parse
    match tag.fieldNum with
    | 1 => do
      let k ← Field.guardedParse tag
      pure (ForInStep.yield (k, s.2))
    | 2 => do
      let v ← Field.guardedParse tag
      pure (ForInStep.yield (s.1, v))
    | n => do
      throw (toString "Unexpected field number (" ++ toString n ++ toString ") within map")
      pure (ForInStep.yield (s.1, s.2))
  else pure (ForInStep.done (s.1, s.2))

theorem forIn_unfold {β} {b : β} {f : Unit → β → BParsec (ForInStep β)} :
    (forIn Lean.Loop.mk b f : BParsec β) = (do
      match ← f () b with
      | .done v => pure v
      | .yield v => forIn Lean.Loop.mk v f) :=
  Lean.Loop.forIn_eq_of_monadTail

theorem runs_map_done {K V} [Field K] [Field V] {d : ByteArray} {p start len : Nat} {kv : K × V}
    (h : ¬ p - start < len) :
    Runs (forIn Lean.Loop.mk kv (mapBody start len)) d p p kv := by
  rw [forIn_unfold]
  refine (?_ : Runs (mapBody start len () kv) d p p (.done kv)).bind Runs.pure
  unfold mapBody
  exact runs_pos.bind (by simp only [h, ↓reduceIte]; exact Runs.pure)

theorem runs_map_key {K V} [Field K] [Field V] {d : ByteArray} {p q q2 r start len : Nat}
    {t : Tag} {kv out : K × V} {k : K} (h : p - start < len) (ht : Runs Tag.parse d p q t)
    (hf : t.fieldNum = 1) (hk : Runs (Field.guardedParse t) d q q2 k)
    (hrest : Runs (forIn Lean.Loop.mk (k, kv.2) (mapBody start len)) d q2 r out) :
    Runs (forIn Lean.Loop.mk kv (mapBody start len)) d p r out := by
  rw [forIn_unfold]
  refine (?_ : Runs (mapBody start len () kv) d p q2 (.yield (k, kv.2))).bind hrest
  unfold mapBody
  refine runs_pos.bind ?_
  simp only [h, ↓reduceIte]
  refine ht.bind ?_
  rw [hf]
  exact hk.bind Runs.pure

theorem runs_map_val {K V} [Field K] [Field V] {d : ByteArray} {p q q2 r start len : Nat}
    {t : Tag} {kv out : K × V} {v : V} (h : p - start < len) (ht : Runs Tag.parse d p q t)
    (hf : t.fieldNum = 2) (hv : Runs (Field.guardedParse t) d q q2 v)
    (hrest : Runs (forIn Lean.Loop.mk (kv.1, v) (mapBody start len)) d q2 r out) :
    Runs (forIn Lean.Loop.mk kv (mapBody start len)) d p r out := by
  rw [forIn_unfold]
  refine (?_ : Runs (mapBody start len () kv) d p q2 (.yield (kv.1, v))).bind hrest
  unfold mapBody
  refine runs_pos.bind ?_
  simp only [h, ↓reduceIte]
  refine ht.bind ?_
  rw [hf]
  exact hv.bind Runs.pure

theorem map_parse_eq {K V} [Inhabited K] [Inhabited V] [Field K] [Field V] :
    (Proto.Map.parse : BParsec (Proto.Map K V)) = (do
      let len ← Len.parseSize
      let startPos ← BParsec.pos
      let r ← forIn Lean.Loop.mk ((default : K), (default : V)) (mapBody startPos len)
      let endPos ← BParsec.pos
      if endPos - startPos = len then pure #[(r.1, r.2)]
      else throw (toString "[Map parse] LEN size invariant not maintained: expected " ++ toString len ++
            toString ", parsed " ++ toString (endPos - startPos))) := by
  rfl

/-- A map entry: its length at `p..o`, then its fields at `o..o + n`, read by the loop. -/
theorem runs_map {K V} [Inhabited K] [Inhabited V] [Field K] [Field V] {d : ByteArray}
    {p o n : Nat} {kv : K × V}
    (hl : Runs Len.parseSize d p o n)
    (hm : Runs (forIn Lean.Loop.mk ((default : K), (default : V)) (mapBody o n)) d o (o + n) kv) :
    Runs (Proto.Map.parse : BParsec (Proto.Map K V)) d p (o + n) #[(kv.1, kv.2)] := by
  rw [map_parse_eq]
  refine hl.bind (runs_pos.bind (hm.bind (runs_pos.bind ?_)))
  simp only [show o + n - o = n by omega, ↓reduceIte]
  exact Runs.pure

end Cedarx.Proto.Thm
