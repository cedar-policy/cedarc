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

import KernelProofs.Authorizer
import CedarxSpec.Exec.Wire

/-!
# The artifact writers

Refinement of `kernel/src/wire.rs` against `CedarxSpec/Exec/Wire.lean:137-393`: when a Rust
writer returns `ok (.Ok r)` on a buffer holding the bytes of `b'` and on related operands, the
Lean writer returns `.ok y` and `r` holds the bytes of `y` (`WRel r`). `encode_policy_set_rel`
is the whole artifact of a set without templates, and `compile_encode_rel` composes it with
`compile_prog_rel` (`Authorizer.lean`): `compile_prog` then `encode_policy_set` writes the
bytes of `compileProg` then `Wire.encodePolicySet`.

`u32`, `str`, `varCode`, `errCode`, `pattern`, `strs`, `optStrs` and `effectCode` are private
to `CedarxSpec.Exec.Wire`; `wire% f` names `f` and `wire_delta f` unfolds it in the goal, as
in `cedarx/verif/KernelProofs/DecodeInstr.lean`. The `for` loops of the Lean writers are
`foldE` of their bodies (`pattern_eq`, `strs_eq`, `optStrs_eq`, `encodeProgram_eq`,
`policies_forIn_eq`), and every Rust loop is related to a `foldE` by `loop_rel`.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec
open Cedarx Cedarx.Packed

namespace KernelProofs

open Lean Elab Meta in
private def wireN (i : Lean.Name) : Lean.Name :=
  (Lean.Name.mkNum `_private.CedarxSpec.Exec.Wire 0) ++ `Cedarx.Packed.Wire ++ i

open Lean Elab Meta in
elab "wire%" i:ident : term => return mkConst (wireN i.getId)

open Lean Elab Meta Tactic in
elab "wire_delta" i:ident : tactic => Lean.Elab.Tactic.deltaTarget #[wireN i.getId]

/-! ### Results and buffers -/

/-- The Lean writer succeeds, with the bytes `r` holds. -/
def WRel (r : alloc.vec.Vec Std.U8) (x : Except String ByteArray) : Prop :=
  ∃ y, x = .ok y ∧ RBytes r y

theorem wrel_ok {r : alloc.vec.Vec Std.U8} {y : ByteArray} (h : RBytes r y) : WRel r (.ok y) :=
  ⟨y, rfl, h⟩

theorem wrel_bind {r b1 : alloc.vec.Vec Std.U8} {x : Except String ByteArray}
    {f : ByteArray → Except String ByteArray} (hx : WRel b1 x)
    (hf : ∀ y, RBytes b1 y → WRel r (f y)) : WRel r (x >>= f) := by
  obtain ⟨y, rfl, hy⟩ := hx
  exact hf y hy

/-- Take apart `let r ← x; match r with | Ok a => … | Err _ => ok r` in `h : … = ok (.Ok _)`:
    `hx : x = ok (.Ok a)` and `h` the rest. -/
macro "wok" h:ident a:ident hx:ident : tactic => `(tactic| (
  obtain ⟨g, $hx, $h⟩ := bind_eq_ok $h
  cases g
  case Err => simp at $h:ident
  rename_i $a:ident
  dsimp only at $h:ident))

theorem rbytes_push_u8 {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {v : Std.U8} (h : cedarc_kernel.arena.push_u8 b v = ok r) :
    RBytes r (pushU8 b' (toU8 v)) := by
  unfold cedarc_kernel.arena.push_u8 at h
  unfold RBytes at *
  rw [push_eq_ok h, pushU8_toList, ← hb]
  simp

theorem rbytes_push_u32 {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {v : Std.U32} (h : cedarc_kernel.arena.push_u32 b v = ok r) (w : UInt32)
    (hw : w.toBitVec = v.bv) : RBytes r (pushU32 b' w) := by
  unfold RBytes at *
  rw [push_u32_ok h w hw, pushU32_toList, hb]

theorem rbytes_push_u64 {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {v : Std.U64} (h : cedarc_kernel.arena.push_u64 b v = ok r) (w : UInt64)
    (hw : w.toBitVec = v.bv) : RBytes r (pushU64 b' w) := by
  unfold RBytes at *
  rw [push_u64_ok h w hw, pushU64_toList, hb]

theorem rbytes_push_bytes {b c r : alloc.vec.Vec Std.U8} {b' c' : ByteArray} (hb : RBytes b b')
    (hc : RBytes c c') (h : cedarc_kernel.arena.push_bytes b c = ok r) :
    RBytes r (pushBytes b' c') := by
  unfold RBytes at *
  rw [push_bytes_ok h, List.map_append, pushBytes_toList, hb, hc]

theorem rbytes_size {v : alloc.vec.Vec Std.U8} {b : ByteArray} (h : RBytes v b) :
    b.size = v.val.length := by
  have := congrArg List.length h
  simp only [List.length_map, Array.length_toList] at this
  rw [ByteArray.size, this]

/-! ### `u32` and `str` -/

theorem u32_rel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {n : Usize}
    (h : cedarc_kernel.wire.u32 b n = ok (.Ok r)) :
    (wire% u32) b' n.val = .ok (pushU32 b' n.val.toUInt32) ∧
      RBytes r (pushU32 b' n.val.toUInt32) := by
  unfold cedarc_kernel.wire.u32 at h
  split at h
  · rename_i hn
    simp only [lift, Std.bind_ok] at h
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := okOk_inj h1; subst this
    have hn' : n.val < 4294967296 := by
      have := (UScalar.le_equiv n 4294967295#usize).mp hn; simp at this; omega
    refine ⟨?_, rbytes_push_u32 hb hv _ (cast32_toBitVec n n.val rfl)⟩
    wire_delta u32
    simp only [hn', ↓reduceIte]
  · simp at h

theorem u32_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') {n : Usize}
    {n' : Nat} (hn : n.val = n') (h : cedarc_kernel.wire.u32 b n = ok (.Ok r)) :
    WRel r ((wire% u32) b' n') := by
  subst hn
  obtain ⟨e1, e2⟩ := u32_rel hb h
  exact ⟨_, e1, e2⟩

theorem str_wrel {b s r : alloc.vec.Vec Std.U8} {b' : ByteArray} {s' : String} (hb : RBytes b b')
    (hs : RStr s s') (h : cedarc_kernel.wire.str b s = ok (.Ok r)) :
    WRel r ((wire% str) b' s') := by
  unfold cedarc_kernel.wire.str at h
  dsimp only at h
  wok h b1 hb1
  obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h
  have := okOk_inj h2; subst this
  wire_delta str
  have hsz : s'.toUTF8.size = (alloc.vec.Vec.len s).val := by
    rw [size_of_rstr hs]; simp [alloc.vec.Vec.len]
  dsimp only
  rw [hsz]
  obtain ⟨e1, e2⟩ := u32_rel hb hb1
  rw [e1]
  exact wrel_ok (rbytes_push_bytes e2 hs hb2)


/-! ### Loops -/

/-- Run the writer `f` on each element of a list, threading the buffer. -/
def foldE {β : Type} (f : ByteArray → β → Except String ByteArray) :
    ByteArray → List β → Except String ByteArray
  | b, [] => .ok b
  | b, y :: ys => (f b y).bind (fun b => foldE f b ys)

/-- A Rust loop over `xs` that extends a buffer and stops on an error, against `foldE f` over
    the related `ys`. `E g r` says that the loop's result `g` is a success with bytes `r`;
    `hstep` is one step of the loop on index `i`. -/
theorem loop_rel {α β γ : Type} {xs : alloc.vec.Vec α} {ys : List β} {R : α → β → Prop}
    (hR : List.Forall₂ R xs.val ys) (f : ByteArray → β → Except String ByteArray)
    (E : γ → alloc.vec.Vec Std.U8 → Prop)
    (loop : alloc.vec.Vec Std.U8 → Usize → Std.Result γ)
    (hstep : ∀ b i g r, loop b i = ok g → E g r →
      (∃ hi : i.val < xs.val.length, ∃ b1 i1,
        (∀ y b', R xs.val[i.val] y → RBytes b b' → WRel b1 (f b' y)) ∧
        i1.val = i.val + 1 ∧ loop b1 i1 = ok g) ∨
      (xs.val.length ≤ i.val ∧ r = b)) :
    ∀ b i g r b', loop b i = ok g → E g r → RBytes b b' →
      WRel r (foldE f b' (ys.drop i.val)) := by
  have hlen := hR.length_eq
  have : ∀ n b i g r b', xs.val.length - i.val = n → loop b i = ok g → E g r → RBytes b b' →
      WRel r (foldE f b' (ys.drop i.val)) := by
    intro n
    induction n with
    | zero =>
      intro b i g r b' hn h he hb
      rcases hstep b i g r h he with ⟨hi, _⟩ | ⟨hi, rfl⟩
      · omega
      · rw [List.drop_eq_nil_of_le (by omega)]; exact wrel_ok hb
    | succ n ih =>
      intro b i g r b' hn h he hb
      rcases hstep b i g r h he with ⟨hi, b1, i1, hs, hi1, h1⟩ | ⟨hi, rfl⟩
      · have hy : i.val < ys.length := by omega
        rw [List.drop_eq_getElem_cons hy]
        have hr := hR.get hi hy
        simp only [List.get_eq_getElem] at hr
        obtain ⟨z, hz, hbz⟩ := hs _ b' hr hb
        simp only [foldE, hz, Except.bind]
        have := ih b1 i1 g r z (by omega) h1 he hbz
        rwa [hi1] at this
      · omega
  intro b i g r b' h he hb
  exact this _ b i g r b' rfl h he hb

/-- `foldE` of a body that never fails is the `for` loop of its body. -/
theorem forIn_foldE {β : Type} (f : ByteArray → β → Except String ByteArray)
    (g : β → ByteArray → Except String (ForInStep ByteArray))
    (hg : ∀ y b, g y b = (f b y).bind (fun x => .ok (.yield x))) :
    ∀ (l : List β) (b : ByteArray), forIn l b g = foldE f b l
  | [], b => rfl
  | y :: l, b => by
    rw [List.forIn_cons, hg]
    simp only [foldE]
    cases f b y with
    | error e => rfl
    | ok x => exact forIn_foldE f g hg l x

/-! ### Patterns, string lists, record keys, `jmpact` tables -/

def patStep (b : ByteArray) : PatElem → Except String ByteArray
  | .star => .ok (pushU8 b 0)
  | .justChar c => (wire% u32) (pushU8 b 1) c.val.toNat

def optStep (b : ByteArray) : Option String → Except String ByteArray
  | none => .ok (pushU8 b 0)
  | some s => (wire% str) (pushU8 b 1) s

theorem pattern_eq (b : ByteArray) (p : Pattern) :
    (wire% pattern) b p = ((wire% u32) b p.length).bind (fun b => foldE patStep b p) := by
  wire_delta pattern
  cases (wire% u32) b p.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction p generalizing b with
    | nil => rfl
    | cons e p ih =>
      cases e with
      | star => simp only [List.forIn_cons, foldE, patStep]; exact ih _
      | justChar c =>
        simp only [List.forIn_cons, foldE, patStep]
        cases (wire% u32) (pushU8 b 1) c.val.toNat with
        | error e => rfl
        | ok b' => exact ih b'

theorem strs_eq (b : ByteArray) (ss : List String) :
    (wire% strs) b ss = ((wire% u32) b ss.length).bind (fun b => foldE (wire% str) b ss) := by
  wire_delta strs
  cases (wire% u32) b ss.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction ss generalizing b with
    | nil => rfl
    | cons s ss ih =>
      simp only [List.forIn_cons, foldE]
      cases (wire% str) b s with
      | error e => rfl
      | ok b' => exact ih b'

theorem optStrs_eq (b : ByteArray) (ks : List (Option String)) :
    (wire% optStrs) b ks = ((wire% u32) b ks.length).bind (fun b => foldE optStep b ks) := by
  wire_delta optStrs
  cases (wire% u32) b ks.length with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    induction ks generalizing b with
    | nil => rfl
    | cons k ks ih =>
      cases k with
      | none => simp only [List.forIn_cons, foldE, optStep]; exact ih _
      | some s =>
        simp only [List.forIn_cons, foldE, optStep]
        cases (wire% str) (pushU8 b 1) s with
        | error e => rfl
        | ok b' => exact ih b'

theorem char_lt (c : Char) : c.val.toNat < 4294967296 := c.val.toNat_lt

theorem pattern_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {p : alloc.vec.Vec cedarc_kernel.types.PatElem} {p' : Pattern} (hp : RPattern p p')
    (h : cedarc_kernel.wire.pattern b p = ok (.Ok r)) : WRel r ((wire% pattern) b' p') := by
  unfold cedarc_kernel.wire.pattern at h
  dsimp only at h
  wok h b0 hb0
  obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
  have := okOk_inj h1; subst this
  rw [pattern_eq]
  have hlen : p'.length = (alloc.vec.Vec.len p).val := by
    simp [alloc.vec.Vec.len, hp.length_eq]
  rw [hlen]
  obtain ⟨e1, e2⟩ := u32_rel hb hb0
  rw [e1]
  simp only [Except.bind]
  have := loop_rel hp patStep (fun g r => g = r)
    (fun b i => cedarc_kernel.wire.pattern_loop p b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.pattern_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
        obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
        refine Or.inl ⟨hi, b2, i1, ?_, add1_eq_ok hi1, h3⟩
        intro y b' hy hb
        cases hx : p.val[i.val] <;> cases y <;> rw [hx] at hb2 hy <;>
          simp only [RPatElem] at hy
        · exact wrel_ok (rbytes_push_u8 hb hb2)
        · rename_i c c'
          obtain ⟨b3, hb3, h4⟩ := bind_eq_ok hb2
          simp only [patStep]
          wire_delta u32
          simp only [char_lt, ↓reduceIte]
          refine wrel_ok (rbytes_push_u32 (rbytes_push_u8 hb hb3) h4 _ ?_)
          rw [hy]; apply BitVec.eq_of_toNat_eq; simp
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b0 0#usize _ _ _ hb1 rfl e2
  simpa using this


theorem strs_body_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray}
    (hb : RBytes b b') {ss : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {ss' : List String}
    (hs : List.Forall₂ RStr ss.val ss')
    (h : cedarc_kernel.wire.strs_body b ss = ok (.Ok r)) : WRel r (foldE (wire% str) b' ss') := by
  have := loop_rel hs (wire% str) (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.strs_body_loop ss b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.strs_body_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, b1, i1, fun y b' hy hb => str_wrel hb hy hb1, add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

theorem strs_cons_wrel {b a r : alloc.vec.Vec Std.U8} {b' : ByteArray} {a' : String}
    (hb : RBytes b b') (ha : RStr a a') {ss : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {ss' : List String} (hs : List.Forall₂ RStr ss.val ss')
    (h : cedarc_kernel.wire.strs_cons b a ss = ok (.Ok r)) :
    WRel r ((wire% strs) b' (a' :: ss')) := by
  unfold cedarc_kernel.wire.strs_cons at h
  dsimp only at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have hc := Usize.checked_add_bv_spec (alloc.vec.Vec.len ss) 1#usize
  simp only [lift, Result.ok.injEq] at ho; subst ho
  cases hco : Usize.checked_add (alloc.vec.Vec.len ss) 1#usize with
  | none => rw [hco] at h; simp at h
  | some n =>
    rw [hco] at h hc
    simp only at h hc
    wok h b1 hb1
    wok h b2 hb2
    rw [strs_eq]
    have hn : n.val = (a' :: ss').length := by
      simp [hc.2.1, alloc.vec.Vec.len, hs.length_eq]
    obtain ⟨e1, e2⟩ := u32_rel hb hb1
    rw [← hn, e1]
    simp only [Except.bind, foldE]
    obtain ⟨y, hy, e3⟩ := str_wrel e2 ha hb2
    rw [hy]
    exact strs_body_wrel e3 hs h

theorem opt_strs_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray}
    (hb : RBytes b b') {ks : alloc.vec.Vec (Option (alloc.vec.Vec Std.U8))}
    {ks' : List (Option String)} (hk : List.Forall₂ (ROpt RStr) ks.val ks')
    (h : cedarc_kernel.wire.opt_strs b ks = ok (.Ok r)) : WRel r ((wire% optStrs) b' ks') := by
  unfold cedarc_kernel.wire.opt_strs at h
  dsimp only at h
  wok h b1 hb1
  rw [optStrs_eq]
  have hlen : ks'.length = (alloc.vec.Vec.len ks).val := by
    simp [alloc.vec.Vec.len, hk.length_eq]
  obtain ⟨e1, e2⟩ := u32_rel hb hb1
  rw [hlen, e1]
  simp only [Except.bind]
  have := loop_rel hk optStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.opt_strs_body_loop ks b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.opt_strs_body_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b2 hb2
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        refine Or.inl ⟨hi, b2, i1, ?_, add1_eq_ok hi1, h2⟩
        intro y b' hy hb
        unfold cedarc_kernel.wire.opt_str at hb2
        cases hx : ks.val[i.val] <;> cases y <;> rw [hx] at hb2 hy <;> simp only [ROpt] at hy
        · obtain ⟨b3, hb3, h3⟩ := bind_eq_ok hb2
          have := okOk_inj h3; subst this
          exact wrel_ok (rbytes_push_u8 hb hb3)
        · obtain ⟨b3, hb3, h3⟩ := bind_eq_ok hb2
          exact str_wrel (rbytes_push_u8 hb hb3) hy h3
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b1 0#usize _ r _ h rfl e2
  simpa using this

def entStep (b : ByteArray) (e : Ref × Nat) : Except String ByteArray :=
  if e.2 < 4294967296 then .ok (pushU32 (pushU32 b e.1) e.2.toUInt32)
  else .error s!"value {e.2} does not fit in u32"

theorem entries_eq : ∀ (b : ByteArray) (es : List (Ref × Nat)),
    Wire.entries b es = foldE entStep b es
  | b, [] => by simp [Wire.entries, foldE]
  | b, (r, t) :: es => by
    simp only [Wire.entries, foldE, entStep]
    split
    · exact entries_eq _ es
    · rfl

theorem entries_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray}
    (hb : RBytes b b') {tbl : alloc.vec.Vec (Std.U32 × Std.Usize)} {tbl' : List (Ref × Nat)}
    (ht : List.Forall₂ RRefPair tbl.val tbl')
    (h : cedarc_kernel.wire.entries b tbl = ok (.Ok r)) : WRel r (Wire.entries b' tbl') := by
  rw [entries_eq]
  have := loop_rel ht entStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.entries_loop tbl b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.entries_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x1, t⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        change (if t ≤ 4294967295#usize then _ else _) = _ at h1
        by_cases htl : t.val ≤ (4294967295#usize).val
        · simp only [UScalar.le_equiv, htl, ↓reduceIte] at h1
          obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
          simp only [lift, Std.bind_ok] at h2
          obtain ⟨b3, hb3, h3⟩ := bind_eq_ok h2
          obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
          refine Or.inl ⟨hi, b3, i1, ?_, add1_eq_ok hi1, h4⟩
          intro y b' hy hb
          rw [← hxe] at hy
          obtain ⟨hy1, hy2⟩ := hy
          have ht' : t.val < 4294967296 := by simp at htl; omega
          simp only [entStep, ← hy2, ht', ↓reduceIte]
          exact wrel_ok (rbytes_push_u32 (rbytes_push_u32 hb hb2 _ hy1.symm) hb3 _
            (cast32_toBitVec t t.val rfl))
        · simp only [UScalar.le_equiv, htl, ↓reduceIte] at h1; simp at h1
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

theorem jmpact_ops_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray}
    (hb : RBytes b b') {tbl : alloc.vec.Vec (Std.U32 × Std.Usize)} {tbl' : List (Ref × Nat)}
    (ht : List.Forall₂ RRefPair tbl.val tbl') {d : Usize} {d' : Nat} (hd : d.val = d')
    (h : cedarc_kernel.wire.jmpact_ops b tbl d = ok (.Ok r)) :
    WRel r (do (wire% u32) (← Wire.entries (← (wire% u32) b' tbl'.length) tbl') d') := by
  unfold cedarc_kernel.wire.jmpact_ops at h
  dsimp only at h
  wok h b1 hb1
  wok h b2 hb2
  have hlen : tbl'.length = (alloc.vec.Vec.len tbl).val := by
    simp [alloc.vec.Vec.len, ht.length_eq]
  rw [hlen]
  obtain ⟨e1, e2⟩ := u32_rel hb hb1
  rw [e1]
  simp only [Bind.bind, Except.bind]
  obtain ⟨y, hy, e3⟩ := entries_wrel e2 ht hb2
  rw [hy]
  exact u32_wrel e3 hd h

theorem getatr_ops_wrel {b a r : alloc.vec.Vec Std.U8} {b' : ByteArray} {a' : String}
    (hb : RBytes b b') (ha : RStr a a') {g : Usize} {g' : Nat} (hg : g.val = g')
    (h : cedarc_kernel.wire.getatr_ops b a g = ok (.Ok r)) :
    WRel r (do (wire% u32) (← (wire% str) b' a') g') := by
  unfold cedarc_kernel.wire.getatr_ops at h
  wok h b1 hb1
  obtain ⟨y, hy, e1⟩ := str_wrel hb ha hb1
  rw [hy]
  exact u32_wrel e1 hg h


/-! ### Instructions -/

theorem push_u8_lit {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {v : Std.U8} (h : cedarc_kernel.arena.push_u8 b v = ok r) (k : UInt8) (hk : toU8 v = k) :
    RBytes r (pushU8 b' k) := hk ▸ rbytes_push_u8 hb h

theorem var_code_rel {v : cedarc_kernel.types.Var} {c : Std.U8}
    (h : cedarc_kernel.wire.var_code v = ok c) : toU8 c = (wire% varCode) (absVar v) := by
  unfold cedarc_kernel.wire.var_code at h
  wire_delta varCode
  cases v <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem err_code_rel {e : cedarc_kernel.bytecode.Error} {c : Std.U8}
    (h : cedarc_kernel.wire.err_code e = ok c) : toU8 c = (wire% errCode) (absError e) := by
  unfold cedarc_kernel.wire.err_code at h
  wire_delta errCode
  cases e <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem effect_code_rel {e : cedarc_kernel.types.Effect} {c : Std.U8}
    (h : cedarc_kernel.wire.effect_code e = ok c) : toU8 c = (wire% effectCode) (absEffect e) := by
  unfold cedarc_kernel.wire.effect_code at h
  wire_delta effectCode
  cases e <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem kind_code_rel {k : cedarc_kernel.bytecode.Kind} {c : Std.U8}
    (h : cedarc_kernel.wire.kind_code k = ok c) : toU8 c = Wire.kindCode (absProgKind k) := by
  unfold cedarc_kernel.wire.kind_code at h
  cases k <;> simp only [Result.ok.injEq] at h <;> subst h <;> rfl

theorem i64_bits {n : Std.I64} {i : Int64} (h : RI64 n i) :
    i.toUInt64.toBitVec = (IScalar.hcast .U64 n).bv := by
  rw [IScalar.hcast_bv_eq]
  show i.toUInt64.toBitVec = BitVec.signExtend 64 n.bv
  have h' : (n.bv : BitVec 64) = i.toBitVec := h
  rw [h']
  simp

theorem encode_jmpact_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray}
    (hb : RBytes b b') {v : cedarc_kernel.types.Var}
    {tbl : alloc.vec.Vec (Std.U32 × Std.Usize)} {tbl' : List (Ref × Nat)}
    (ht : List.Forall₂ RRefPair tbl.val tbl') {d : Usize} {d' : Nat} (hd : d.val = d')
    (h : cedarc_kernel.wire.encode_jmpact b v tbl d = ok (.Ok r)) :
    WRel r (Wire.encodeInstr b' (.jmpact (absVar v) tbl' d')) := by
  unfold cedarc_kernel.wire.encode_jmpact at h
  cases v
  case Context => simp at h
  case Action =>
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    simp only [absVar, Wire.encodeInstr]
    exact jmpact_ops_wrel (push_u8_lit hb hv1 _ rfl) ht hd h1
  all_goals
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
    simp only [absVar, Wire.encodeInstr]
    exact jmpact_ops_wrel (push_u8_lit (push_u8_lit hb hv1 _ rfl) hv2 _ (var_code_rel hc)) ht hd h3

/-- `encode_instr` writes the bytes of `encodeInstr`. -/
theorem encode_instr_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {i : cedarc_kernel.bytecode.PInstr} {i' : PInstr} (hi : RPInstr i i')
    (h : cedarc_kernel.wire.encode_instr b i = ok (.Ok r)) : WRel r (Wire.encodeInstr b' i') := by
  unfold cedarc_kernel.wire.encode_instr at h
  cases i <;> cases i' <;> simp only [RPInstr] at hi
  all_goals try (
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    have := okOk_inj h1; subst this
    exact wrel_ok (push_u8_lit hb hv _ rfl))
  all_goals try (
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Wire.encodeInstr]
    first
    | exact u32_wrel (push_u8_lit hb hv _ rfl) hi h1
    | exact str_wrel (push_u8_lit hb hv _ rfl) hi h1
    | exact pattern_wrel (push_u8_lit hb hv _ rfl) hi h1
    | exact getatr_ops_wrel (push_u8_lit hb hv _ rfl) hi.1 hi.2 h1
    | exact strs_cons_wrel (push_u8_lit hb hv _ rfl) hi.1 hi.2 h1
    | exact opt_strs_wrel (push_u8_lit hb hv _ rfl) hi h1)
  case Jmpact.jmpact v tbl d v' tbl' d' =>
    obtain ⟨rfl, ht, hd⟩ := hi
    exact encode_jmpact_wrel hb ht hd h
  case Pshbol.pshbol v v' =>
    subst hi
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
    have := okOk_inj h3; subst this
    unfold cedarc_kernel.wire.bool_code at hc
    simp only [Wire.encodeInstr]
    cases v <;> simp only [Bool.false_eq_true, ↓reduceIte, Result.ok.injEq] at hc <;> subst hc <;>
      exact wrel_ok (push_u8_lit (push_u8_lit hb hv1 _ rfl) hv2 _ rfl)
  case Ldvar.ldvar_ v v' =>
    subst hi
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
    have := okOk_inj h3; subst this
    simp only [Wire.encodeInstr]
    exact wrel_ok (push_u8_lit (push_u8_lit hb hv1 _ rfl) hv2 _ (var_code_rel hc))
  case Errhlt.errhlt e e' =>
    subst hi
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
    obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
    have := okOk_inj h3; subst this
    have hast : Cedarx.isAstError (absError e) = true := by cases e <;> rfl
    simp only [Wire.encodeInstr, hast, if_true]
    exact wrel_ok (push_u8_lit (push_u8_lit hb hv1 _ rfl) hv2 _ (err_code_rel hc))
  case Pshref.pshref t x t' x' =>
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
    obtain ⟨v3, hv3, h3⟩ := bind_eq_ok h2
    have := okOk_inj h3; subst this
    simp only [Wire.encodeInstr]
    exact wrel_ok (rbytes_push_u32 (push_u8_lit (push_u8_lit hb hv1 _ rfl) hv2 _ hi.1) hv3 _
      hi.2.symm)
  case Pshint.pshint n n' =>
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    simp only [lift, Std.bind_ok] at h1
    obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
    have := okOk_inj h2; subst this
    simp only [Wire.encodeInstr, pushI64]
    exact wrel_ok (rbytes_push_u64 (push_u8_lit hb hv1 _ rfl) hv2 _ (i64_bits hi))
  case Pshnum.pshnum t n t' n' =>
    obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
    obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
    simp only [lift, Std.bind_ok] at h2
    obtain ⟨v3, hv3, h3⟩ := bind_eq_ok h2
    have := okOk_inj h3; subst this
    simp only [Wire.encodeInstr, pushI64]
    exact wrel_ok (rbytes_push_u64 (push_u8_lit (push_u8_lit hb hv1 _ rfl) hv2 _ hi.1) hv3 _
      (i64_bits hi.2))


/-! ### Programs -/

theorem encodeProgram_eq (b : ByteArray) (prog : PProgram) (arena : Arena) :
    Wire.encodeProgram b prog arena = ((wire% u32) b arena.data.size).bind (fun b =>
      ((wire% u32) (pushBytes b arena.data) prog.size).bind (fun b =>
        foldE Wire.encodeInstr b prog.toList)) := by
  unfold Wire.encodeProgram
  cases (wire% u32) b arena.data.size with
  | error e => rfl
  | ok b =>
    simp only [Bind.bind, Except.bind]
    cases (wire% u32) (pushBytes b arena.data) prog.size with
    | error e => rfl
    | ok b =>
      simp only
      rw [← Array.forIn_toList]
      generalize prog.toList = l
      induction l generalizing b with
      | nil => rfl
      | cons i is ih =>
        simp only [List.forIn_cons, foldE]
        cases Wire.encodeInstr b i with
        | error e => rfl
        | ok b' => exact ih b'

theorem encode_instrs_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray}
    (hb : RBytes b b') {prog : alloc.vec.Vec cedarc_kernel.bytecode.PInstr} {prog' : List PInstr}
    (hp : List.Forall₂ RPInstr prog.val prog')
    (h : cedarc_kernel.wire.encode_instrs b prog = ok (.Ok r)) :
    WRel r (foldE Wire.encodeInstr b' prog') := by
  have := loop_rel hp Wire.encodeInstr (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.encode_instrs_loop prog b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.encode_instrs_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, b1, i1, fun y b' hy hb => encode_instr_wrel hb hy hb1, add1_eq_ok hi1,
          h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

/-- `encode_program` writes the bytes of `encodeProgram`. -/
theorem encode_program_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {prog : alloc.vec.Vec cedarc_kernel.bytecode.PInstr} {prog' : PProgram}
    (hp : List.Forall₂ RPInstr prog.val prog'.toList) {a : cedarc_kernel.bytecode.Arena}
    {a' : Arena} (ha : RArena a a')
    (h : cedarc_kernel.wire.encode_program b prog a = ok (.Ok r)) :
    WRel r (Wire.encodeProgram b' prog' a') := by
  unfold cedarc_kernel.wire.encode_program at h
  dsimp only at h
  wok h b1 hb1
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  wok h b3 hb3
  rw [encodeProgram_eq, rarena_size ha]
  obtain ⟨e1, e2⟩ := u32_rel hb hb1
  have hlen : (alloc.vec.Vec.len a.data).val = a.data.val.length := by simp [alloc.vec.Vec.len]
  rw [hlen] at e1 e2
  rw [e1]
  simp only [Except.bind]
  have e3 := rbytes_push_bytes e2 ha hb2
  obtain ⟨e4, e5⟩ := u32_rel e3 hb3
  have hl2 : prog'.size = (alloc.vec.Vec.len prog).val := by
    simp [alloc.vec.Vec.len, hp.length_eq]
  rw [hl2, e4]
  exact encode_instrs_wrel e5 hp h

/-- `encode_prog` writes the bytes of `encodeProg`. -/
theorem encode_prog_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {p : cedarc_kernel.bytecode.PProg} {p' : PProg} (hp : RPProg p p')
    (h : cedarc_kernel.wire.encode_prog b p = ok (.Ok r)) : WRel r (Wire.encodeProg b' p') := by
  unfold cedarc_kernel.wire.encode_prog at h
  wok h b1 hb1
  unfold Wire.encodeProg
  obtain ⟨y, hy, e1⟩ := u32_wrel hb hp.2.2 hb1
  simp only [Bind.bind, hy, Except.bind]
  exact encode_program_wrel e1 hp.1 hp.2.1 h

/-! ### Metadata -/

def secStep (b : ByteArray) (x : UInt32 × ByteArray) : Except String ByteArray :=
  if x.2.size < 4294967296 then .ok (pushBytes (pushU32 (pushU32 b x.1) x.2.size.toUInt32) x.2)
  else .error s!"a section of {x.2.size} bytes does not fit in u32"

theorem sectionsBody_eq : ∀ (b : ByteArray) (ss : List (UInt32 × ByteArray)),
    Wire.sectionsBody b ss = foldE secStep b ss
  | b, [] => by simp [Wire.sectionsBody, foldE]
  | b, (i, s) :: ss => by
    simp only [Wire.sectionsBody, foldE, secStep]
    split
    · exact sectionsBody_eq _ ss
    · rfl

theorem sections_body_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)} {ss' : List (UInt32 × ByteArray)}
    (hs : List.Forall₂ RSection ss.val ss')
    (h : cedarc_kernel.wire.sections_body b ss = ok (.Ok r)) :
    WRel r (Wire.sectionsBody b' ss') := by
  rw [sectionsBody_eq]
  have := loop_rel hs secStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.sections_body_loop ss b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.sections_body_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x1, v⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        change (if alloc.vec.Vec.len v ≤ 4294967295#usize then _ else _) = _ at h1
        by_cases htl : (alloc.vec.Vec.len v).val ≤ (4294967295#usize).val
        · simp only [UScalar.le_equiv, htl, ↓reduceIte] at h1
          obtain ⟨b2, hb2, h2⟩ := bind_eq_ok h1
          simp only [lift, Std.bind_ok] at h2
          obtain ⟨b3, hb3, h3⟩ := bind_eq_ok h2
          obtain ⟨b4, hb4, h4⟩ := bind_eq_ok h3
          obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
          refine Or.inl ⟨hi, b4, i1, ?_, add1_eq_ok hi1, h5⟩
          intro y b' hy hb
          rw [← hxe] at hy
          obtain ⟨hy1, hy2⟩ := hy
          have hsz := rbytes_size hy2
          have hlv : (alloc.vec.Vec.len v).val = v.val.length := by simp [alloc.vec.Vec.len]
          have ht' : y.2.size < 4294967296 := by simp at htl hsz; omega
          simp only [secStep, ht', ↓reduceIte]
          refine wrel_ok (rbytes_push_bytes (rbytes_push_u32 (rbytes_push_u32 hb hb2 _ hy1.symm)
            hb3 _ (cast32_toBitVec _ _ (by rw [hlv, hsz]))) hy2 hb4)
        · simp only [UScalar.le_equiv, htl, ↓reduceIte] at h1; simp at h1
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

theorem encode_sections_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)} {ss' : List (UInt32 × ByteArray)}
    (hs : List.Forall₂ RSection ss.val ss')
    (h : cedarc_kernel.wire.encode_sections b ss = ok (.Ok r)) :
    WRel r (Wire.encodeSections b' ss') := by
  unfold cedarc_kernel.wire.encode_sections at h
  dsimp only at h
  wok h b1 hb1
  unfold Wire.encodeSections
  have hlen : (alloc.vec.Vec.len ss).val = ss'.length := by
    simp [alloc.vec.Vec.len, hs.length_eq]
  obtain ⟨y, hy, e1⟩ := u32_wrel hb hlen hb1
  simp only [Bind.bind, hy, Except.bind]
  exact sections_body_wrel e1 hs h

/-- `encode_metadata` writes the bytes of `encodeMetadata`. -/
theorem encode_metadata_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {md : cedarc_kernel.bytecode.Metadata} {md' : Wire.Metadata} (hm : RMetadata md md')
    (h : cedarc_kernel.wire.encode_metadata b md = ok (.Ok r)) :
    WRel r (Wire.encodeMetadata b' md') := by
  obtain ⟨hh, hs, hp, hsec⟩ := hm
  unfold cedarc_kernel.wire.encode_metadata at h
  dsimp only at h
  split at h
  · rename_i e1
    split at h
    · rename_i e2
      obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
      obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
      obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
      wok h b4 hb4
      have hl1 : md'.hash.size = Wire.hashSize := by
        rw [rbytes_size hh]
        have := congrArg (·.val) e1
        simp [alloc.vec.Vec.len, cedarc_kernel.wire.HASH_SIZE] at this
        simp [this, Wire.hashSize]
      have hl2 : md'.schemaId.size = Wire.hashSize := by
        rw [rbytes_size hs]
        have := congrArg (·.val) e2
        simp [alloc.vec.Vec.len, cedarc_kernel.wire.HASH_SIZE] at this
        simp [this, Wire.hashSize]
      unfold Wire.encodeMetadata
      simp only [hl1, hl2, and_self, ↓reduceIte]
      have e3 := rbytes_push_bytes (rbytes_push_bytes (rbytes_push_u32 hb hb1 Wire.version
        (by simp [cedarc_kernel.wire.VERSION, Wire.version])) hh hb2) hs hb3
      obtain ⟨y, hy, e4⟩ := str_wrel e3 hp hb4
      simp only [Bind.bind, hy, Except.bind]
      exact encode_sections_wrel e4 hsec h
    · simp at h
  · simp at h

theorem any_critical_false {ss : alloc.vec.Vec (Std.U32 × alloc.vec.Vec Std.U8)}
    {ss' : List (UInt32 × ByteArray)} (hs : List.Forall₂ RSection ss.val ss')
    (h : cedarc_kernel.wire.any_critical ss = ok false) :
    ss'.any (fun s => decide (Wire.sectionCritical ≤ s.1)) = false := by
  have hlen := hs.length_eq
  have : ∀ n (i : Usize), ss.val.length - i.val = n →
      cedarc_kernel.wire.any_critical_loop ss i = ok false →
      ∀ k (hk : k < ss.val.length), i.val ≤ k → ss.val[k].1.val < 2147483648 := by
    intro n
    induction n with
    | zero =>
      intro i hn h k hk hik; omega
    | succ n ih =>
      intro i hn h k hk hik
      rw [cedarc_kernel.wire.any_critical_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨x1, v⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        change (if cedarc_kernel.wire.SECTION_CRITICAL ≤ x1 then _ else _) = _ at h1
        split at h1
        · simp at h1
        · rename_i hc
          obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
          have e := add1_eq_ok hi1
          rcases Nat.lt_or_ge i.val k with hlt | hge
          · exact ih i1 (by omega) h2 k hk (by omega)
          · have hk' : k = i.val := by omega
            subst hk'
            rw [← hxe]
            simp only [UScalar.le_equiv, cedarc_kernel.wire.SECTION_CRITICAL] at hc
            simp at hc
            omega
      · rename_i hi; rw [usize_lt_len] at hi; omega
  have h' := this _ 0#usize rfl h
  rw [List.any_eq_false]
  intro x hx
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hx
  have hk' : k < ss.val.length := by omega
  have e := hs.get hk' hk
  simp only [List.get_eq_getElem, RSection] at e
  have hlt := h' k hk' (by simp)
  have : ss'[k].1.toNat < 2147483648 := by
    rw [← UInt32.toNat_toBitVec, ← e.1]; simpa using hlt
  simp only [Wire.sectionCritical]
  intro hc
  have := UInt32.le_iff_toNat_le.mp (of_decide_eq_true hc)
  simp at this
  omega


/-! ### The policy set -/

def polStep (b : ByteArray) (x : PolicyID × Effect) : Except String ByteArray :=
  ((wire% str) b x.1).bind (fun b => .ok (pushU8 b ((wire% effectCode) x.2)))

theorem encode_policies_wrel {b r : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {ps' : List (PolicyID × Effect)} (hp : List.Forall₂ RHeader ps.val ps')
    (h : cedarc_kernel.wire.encode_policies b ps = ok (.Ok r)) :
    WRel r (foldE polStep b' ps') := by
  have := loop_rel hp polStep (fun g r => g = .Ok r)
    (fun b i => cedarc_kernel.wire.encode_policies_loop ps b i) (by
      intro b i g r h he
      subst he
      rw [cedarc_kernel.wire.encode_policies_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨⟨v, e⟩, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, hxe⟩ := index_eq_ok hx
        wok h1 b1 hb1
        obtain ⟨c, hc, h2⟩ := bind_eq_ok h1
        obtain ⟨b2, hb2, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        refine Or.inl ⟨hi, b2, i1, ?_, add1_eq_ok hi1, h4⟩
        intro y b' hy hb
        rw [← hxe] at hy
        obtain ⟨hy1, hy2⟩ := hy
        obtain ⟨z, hz, e1⟩ := str_wrel hb hy1 hb1
        simp only [polStep, hz, Except.bind]
        rw [← hy2]
        exact wrel_ok (push_u8_lit e1 hb2 _ (effect_code_rel hc))
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) b 0#usize _ r b' h rfl hb
  simpa using this

theorem magic_rel {r : alloc.vec.Vec Std.U8} (h : cedarc_kernel.wire.magic = ok r) :
    RBytes r "CEPA".toUTF8 := by
  unfold cedarc_kernel.wire.magic at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  obtain ⟨b2, hb2, h⟩ := bind_eq_ok h
  obtain ⟨b3, hb3, h⟩ := bind_eq_ok h
  unfold RBytes
  rw [push_eq_ok h, push_eq_ok hb3, push_eq_ok hb2, push_eq_ok hb1]
  decide


/-- `encode_policy_set` writes the bytes of `encodePolicySet` on a set without templates
    (`encode_policy_set_t_rel` in `WireLinks.lean` is the set with or without templates). -/
theorem encode_policy_set_rel {md : cedarc_kernel.bytecode.Metadata} {md' : Wire.Metadata}
    (hm : RMetadata md md') {cps : cedarc_kernel.bytecode.PCompiledPolicySet}
    {cps' : PCompiledPolicySet} (hc : RPCompiledPolicySet cps cps') (hT' : cps'.templates = [])
    {r : alloc.vec.Vec Std.U8}
    (h : cedarc_kernel.wire.encode_policy_set md cps = ok (.Ok r)) :
    WRel r (Wire.encodePolicySet md' cps') := by
  obtain ⟨hk, hp, hps, ht, -, -, -⟩ := hc
  rw [hT'] at ht
  have hT : cps.templates.val = [] := List.forall₂_nil_right_iff.mp ht
  unfold cedarc_kernel.wire.encode_policy_set at h
  obtain ⟨crit, hcrit, h⟩ := bind_eq_ok h
  cases crit
  case true => simp at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · rename_i hlen
    simp [alloc.vec.Vec.len, hT] at hlen
  unfold cedarc_kernel.wire.encode_set_body at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  wok h b1 hb1
  wok h b2 hb2
  wok h b3 hb3
  obtain ⟨c, hcd, h⟩ := bind_eq_ok h
  obtain ⟨b4, hb4, h⟩ := bind_eq_ok h
  have hnc := any_critical_false hm.2.2.2 hcrit
  unfold Wire.encodePolicySet
  simp only [hnc, Bool.false_eq_true, ↓reduceIte, hT', List.isEmpty_nil, pure_bind]
  obtain ⟨y0, hy0, e0⟩ := encode_metadata_wrel (magic_rel hv) hm hb1
  have hl : (alloc.vec.Vec.len cps.policies).val = cps'.policies.length := by
    simp [alloc.vec.Vec.len, hps.length_eq]
  obtain ⟨e1, e2⟩ := u32_rel e0 hb2
  rw [hl] at e1 e2
  simp only [Bind.bind, Except.bind, hy0, e1]
  rw [forIn_foldE polStep _ (by
    intro y b; simp only [polStep]; cases (wire% str) b y.1 <;> rfl)]
  obtain ⟨y3, hy3, e3⟩ := encode_policies_wrel e2 hps hb3
  simp only [hy3]
  rw [← hk]
  exact encode_prog_wrel (push_u8_lit e3 hb4 _ (kind_code_rel hcd)) hp h

/-- `compile_prog` then `encode_policy_set`, as the glue's `encode_from_code` calls them
    (`cedarc/src/lib.rs`), writes the bytes of `compileProg` then `Wire.encodePolicySet`. -/
theorem compile_encode_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry}
    {ets' : Cedar.Validation.EntitySchema} (he : REts ets ets') {c : cedarc_kernel.ir.Code}
    {c' : Cedarc.IR.Code} (hc : RCode c c') (nres : Usize) {md : cedarc_kernel.bytecode.Metadata}
    {md' : Wire.Metadata} (hm : RMetadata md md') (kind : cedarc_kernel.bytecode.Kind)
    {ps : alloc.vec.Vec (alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect)}
    {ps' : List (PolicyID × Effect)} (hps : List.Forall₂ RHeader ps.val ps')
    {p : cedarc_kernel.bytecode.PProg} {r : alloc.vec.Vec Std.U8}
    (h1 : cedarc_kernel.prog.compile_prog ets nres c = ok (.Ok p))
    (h2 : cedarc_kernel.wire.encode_policy_set md
      { kind, prog := p, policies := ps, templates := alloc.vec.Vec.new _,
        links := alloc.vec.Vec.new _, forbids := none, links_digest := alloc.vec.Vec.new _ } =
      ok (.Ok r)) :
    WRel r (Cedarc.compileProg ets' nres.val c' >>= fun q =>
      Wire.encodePolicySet md' { kind := absProgKind kind, prog := q, policies := ps' }) := by
  obtain ⟨q, hq, hpq⟩ := compile_prog_rel he hc nres h1
  rw [hq]
  refine encode_policy_set_rel (cps' := { kind := absProgKind kind, prog := q, policies := ps' })
    hm ?_ rfl h2
  exact ⟨rfl, hpq, hps, .nil, .nil, trivial, by simp [RBytes, alloc.vec.Vec.new]⟩

end KernelProofs
