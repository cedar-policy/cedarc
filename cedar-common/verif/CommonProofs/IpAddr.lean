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

import CommonProofs.Strings
import Cedar.Spec.Ext.IPAddr
import CedarxSpec.Exec.Arena

/-!
# The kernel's `ip` parser is Cedar's

`ip_rel`: when the bytes of `b[o..q]` are those of `str` and the kernel's `ipaddr::ip b o q`
(`kernel/src/ext/ipaddr.rs`) returns `ok w`, `w` and `IPAddr.ip str`
(`Cedar/Spec/Ext/IPAddr.lean:237`) have the same version, address and prefix (`absIp`,
`absIP`).

The parse functions of `IPAddr.lean` other than `ip` are private. `IpC` restates their bodies
(`IpC.ip_eq` checks the copy by `rfl`); the proofs then work on the copies. Each Lean function
is first stated on character lists (`prefL`, `segsV4L`, `hexL`, `segsNumL`, `dcP`, ...), and
each kernel function is related to the same character-list function.

`String.splitOn "::"` has no library lemma; `splitOn_dcolon` states it as `dcP ':'`, a
left-to-right split at non-overlapping `::`, by following `String.splitOnAux`; `dcP_found` gives
its pieces from the index the kernel's `find_dcolon` returns. The kernel appends the segments to
a `u128` as base-`2^16` digits (`segAcc`) instead of collecting them.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec.Ext Cedar.Spec.Ext.IPAddr

namespace CommonProofs

/-! ### Copies of the private functions of `IPAddr.lean` (lines 141-235) -/

namespace IpC

def pOfNat (w : Nat) (pre : Nat) : IPNetPrefix w :=
  if pre < ADDR_SIZE w then .some (BitVec.ofNat w pre) else .none

def parsePrefixNat (str : String) (digits : Nat) (size : Nat) : Option (Fin (size + 1)) :=
  let len := str.length
  if 0 < len && len ≤ digits && (str.startsWith "0" → str = "0")
  then do
    let n ← toNat?' str
    if n ≤ size then .some (Fin.ofNat (size+1) n) else .none
  else .none

def parseNumV4 (str : String) : Option (BitVec 8) :=
  let len := str.length
  if 0 < len && len ≤ 3 && (str.startsWith "0" → str = "0")
  then do
    let n ← toNat?' str
    if n ≤ 0xff then .some n else .none
  else .none

def parseSegsV4 (str : String) : Option IPv4Addr :=
  match str.splitToList (· = '.') with
  | [s₀, s₁, s₂, s₃] => do
    let a₀ ← parseNumV4 s₀
    let a₁ ← parseNumV4 s₁
    let a₂ ← parseNumV4 s₂
    let a₃ ← parseNumV4 s₃
    .some (IPv4Addr.mk a₀ a₁ a₂ a₃)
  | _ => .none

def parseIPv4Net (str : String) : Option IPNet :=
  match str.splitToList (· = '/') with
  | strV4 :: rest => do
    let pre ←
      match rest with
      | []       => .some (ADDR_SIZE V4_WIDTH)
      | [strPre] => parsePrefixNat strPre 2 (ADDR_SIZE V4_WIDTH)
      | _        => .none
    let v4 ← parseSegsV4 strV4
    .some (IPNet.V4 ⟨v4, pOfNat V4_WIDTH pre⟩)
  | _ => .none

def isHexDigit (c : Char) : Bool :=
  c.isDigit || ('a' ≤ c && c ≤ 'f') || ('A' ≤ c && c ≤ 'F')

def toHexNat (c : Char) : Nat :=
  if c.isDigit
  then c.toNat - '0'.toNat
  else if 'a' ≤ c && c ≤ 'f'
  then c.toNat - 'a'.toNat + 10
  else if 'A' ≤ c && c ≤ 'F'
  then c.toNat - 'A'.toNat + 10
  else c.toNat

def parseNumV6 (str : String) : Option (BitVec 16) :=
  let len := str.length
  if 0 < len && len ≤ 4 && str.all isHexDigit
  then
    let n := str.foldl (fun n c => n * 16 + toHexNat c) 0
    if n ≤ 0xffff then .some n else .none
  else .none

def parseNumSegsV6 (str : String) : Option (List (BitVec 16)) :=
  if str.isEmpty
  then .some []
  else (str.splitToList (· = ':')).mapM parseNumV6

def parseSegsV6 (str : String) : Option IPv6Addr := do
  let segs ←
    match str.splitOn "::" with
    | [s₁] => parseNumSegsV6 s₁
    | [s₁, s₂] => do
      let ns₁ ← parseNumSegsV6 s₁
      let ns₂ ← parseNumSegsV6 s₂
      let len := ns₁.length + ns₂.length
      if len < 8
      then .some (ns₁ ++ (List.replicate (8 - len) 0) ++ ns₂)
      else .none
    | _ => .none
  match segs with
  | [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] =>
    .some (IPv6Addr.mk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇)
  | _ => .none

def parseIPv6Net (str : String) : Option IPNet :=
  match str.splitToList (· = '/') with
  | strV6 :: rest => do
    let pre ←
      match rest with
      | []       => .some (ADDR_SIZE V6_WIDTH)
      | [strPre] => parsePrefixNat strPre 3 (ADDR_SIZE V6_WIDTH)
      | _        => .none
    let v6 ← parseSegsV6 strV6
    .some (IPNet.V6 ⟨v6, pOfNat V6_WIDTH pre⟩)
  | _ => .none

def parse (str : String) : Option IPNet :=
  let ip := parseIPv4Net str
  if ip.isSome then ip else parseIPv6Net str

theorem ip_eq (s : String) : IPAddr.ip s = parse s := by
  unfold IPAddr.ip; rfl

end IpC

/-! ### `String.splitOn "::"` -/

/-- Splitting at non-overlapping pairs of `sep`, left to right; `acc` is the current piece,
reversed. -/
def dcP {α} [DecidableEq α] (sep : α) : List α → List α → List (List α)
  | x :: y :: r, acc =>
    if x = sep ∧ y = sep then acc.reverse :: dcP sep r [] else dcP sep (y :: r) (x :: acc)
  | [x], acc => [(x :: acc).reverse]
  | [], acc => [acc.reverse]

theorem dcP_cons_ne {α} [DecidableEq α] {sep x : α} (h : x ≠ sep) (r acc : List α) :
    dcP sep (x :: r) acc = dcP sep r (x :: acc) := by
  cases r with
  | nil => simp [dcP]
  | cons y r => simp [dcP, h]

theorem dcP_sep_ne {α} [DecidableEq α] {sep y : α} (h : y ≠ sep) (r acc : List α) :
    dcP sep (sep :: y :: r) acc = dcP sep (y :: r) (sep :: acc) := by
  simp [dcP, h]

theorem dcP_sep_sep {α} [DecidableEq α] (sep : α) (r acc : List α) :
    dcP sep (sep :: sep :: r) acc = acc.reverse :: dcP sep r [] := by
  simp [dcP]

theorem dcP_nosep {α} [DecidableEq α] {sep : α} (u : List α) (hu : ∀ x ∈ u, x ≠ sep) (r acc : List α) :
    dcP sep (u ++ r) acc = dcP sep r (u.reverse ++ acc) := by
  induction u generalizing acc with
  | nil => rfl
  | cons x u ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hu
    rw [List.cons_append, dcP_cons_ne hu.1, ih hu.2]
    simp

section
open String

theorem get_at (p : List Char) (c : Char) (r : List Char) (n : Nat) (hn : n = utf8Len p) :
    Pos.Raw.get (ofList (p ++ c :: r)) ⟨n⟩ = c := by
  subst hn; simpa using get_of_valid p (c :: r)

theorem next_at (p : List Char) (c : Char) (r : List Char) (n : Nat) (hn : n = utf8Len p) :
    Pos.Raw.next (ofList (p ++ c :: r)) ⟨n⟩ = ⟨n + c.utf8Size⟩ := by
  subst hn; exact next_of_valid p c r

theorem colon_size : (':' : Char).utf8Size = 1 := rfl

/-- `String.splitOnAux s "::"` in the two states it reaches: no `:` of the separator matched
(`j = 0`), or one matched (`j = 1`), with `m` the current piece. -/
theorem dcolon_aux (n : Nat) : ∀ (l m r : List Char) (acc : List String),
    (2 * r.length ≤ n →
      splitOnAux (ofList (l ++ m ++ r)) "::" ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m⟩ 0 acc =
        acc.reverse ++ (dcP ':' r m.reverse).map ofList) ∧
    (2 * r.length + 1 ≤ n →
      splitOnAux (ofList (l ++ m ++ ':' :: r)) "::" ⟨utf8Len l⟩ ⟨utf8Len l + utf8Len m + 1⟩ ⟨1⟩ acc =
        acc.reverse ++ (dcP ':' (':' :: r) m.reverse).map ofList) := by
  induction n with
  | zero =>
    intro l m r acc
    refine ⟨fun h => ?_, fun h => by omega⟩
    have : r = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this
    rw [splitOnAux.eq_1]
    simp only [List.append_nil, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk,
      Nat.le_refl, ite_true]
    simpa [dcP] using extract_of_valid l m []
  | succ n ih =>
    intro l m r acc
    constructor
    · intro h
      rw [splitOnAux.eq_1]
      cases r with
      | nil =>
        simp only [List.append_nil, atEnd_iff, rawEndPos_ofList, utf8Len_append, Pos.Raw.mk_le_mk,
          Nat.le_refl, ite_true]
        simpa [dcP] using extract_of_valid l m []
      | cons c r =>
        have hne : ¬ (utf8Len l + utf8Len m + (utf8Len r + c.utf8Size) ≤ utf8Len l + utf8Len m) := by
          have := c.utf8Size_pos; omega
        have hg : Pos.Raw.get (ofList (l ++ m ++ c :: r)) ⟨utf8Len l + utf8Len m⟩ = c :=
          get_at _ _ _ _ (by simp)
        have hn : Pos.Raw.next (ofList (l ++ m ++ c :: r)) ⟨utf8Len l + utf8Len m⟩ =
            ⟨utf8Len l + utf8Len m + c.utf8Size⟩ := next_at _ _ _ _ (by simp)
        simp only [atEnd_iff, rawEndPos_ofList, utf8Len_append, utf8Len_cons, Pos.Raw.mk_le_mk, hne,
          ite_false, hg, hn]
        by_cases hc : c = ':'
        · subst hc
          simp only [show (0 : Pos.Raw).get "::" = ':' from rfl, beq_self_eq_true, ite_true,
            show (0 : Pos.Raw).next "::" = ⟨1⟩ from rfl, colon_size]
          have := (ih l m r acc).2 (by simp at h; omega)
          simpa [show "::".rawEndPos = ⟨2⟩ from rfl] using this
        · simp only [show (0 : Pos.Raw).get "::" = ':' from rfl, beq_iff_eq, hc, ite_false]
          have e : (⟨utf8Len l + utf8Len m⟩ : Pos.Raw).unoffsetBy 0 = ⟨utf8Len l + utf8Len m⟩ := rfl
          rw [e, hn]
          have := (ih l (m ++ [c]) r acc).1 (by simp at h; omega)
          simp only [List.append_assoc, utf8Len_append, utf8Len, Nat.zero_add, List.cons_append,
            List.nil_append] at this ⊢
          rw [← Nat.add_assoc] at this
          rw [this, dcP_cons_ne hc]
          simp
    · intro h
      rw [splitOnAux.eq_1]
      cases r with
      | nil =>
        simp only [List.append_assoc, atEnd_iff, rawEndPos_ofList, utf8Len_append,
          utf8Len, colon_size, Pos.Raw.mk_le_mk, Nat.zero_add]
        have := extract_of_valid l (m ++ [':']) []
        simp only [List.append_nil, utf8Len_append, utf8Len, colon_size, Nat.zero_add] at this
        rw [← Nat.add_assoc] at this
        split
        · rw [List.reverse_cons, this]; simp [dcP]
        · rename_i hh; exact absurd (by omega) hh
      | cons c r =>
        have hne : ¬ (utf8Len l + utf8Len m + (utf8Len r + c.utf8Size + 1) ≤ utf8Len l + utf8Len m + 1) := by
          have := c.utf8Size_pos; omega
        have e3 : l ++ m ++ ':' :: c :: r = (l ++ m ++ [':']) ++ c :: r := by simp
        have hg : Pos.Raw.get (ofList (l ++ m ++ ':' :: c :: r)) ⟨utf8Len l + utf8Len m + 1⟩ = c := by
          rw [e3]; exact get_at _ _ _ _ (by simp [colon_size]; omega)
        have hn : Pos.Raw.next (ofList (l ++ m ++ ':' :: c :: r)) ⟨utf8Len l + utf8Len m + 1⟩ =
            ⟨utf8Len l + utf8Len m + 1 + c.utf8Size⟩ := by
          rw [e3]; exact next_at _ _ _ _ (by simp [colon_size]; omega)
        have hn0 : Pos.Raw.next (ofList (l ++ m ++ ':' :: c :: r)) ⟨utf8Len l + utf8Len m⟩ =
            ⟨utf8Len l + utf8Len m + 1⟩ := by
          rw [next_at _ _ _ _ (by simp)]; rfl
        simp only [atEnd_iff, rawEndPos_ofList, utf8Len_append, utf8Len_cons, colon_size,
          Pos.Raw.mk_le_mk, hne, ite_false, hg, hn,
          show (⟨1⟩ : Pos.Raw).get "::" = ':' from rfl]
        by_cases hc : c = ':'
        · subst hc
          simp only [beq_self_eq_true, ite_true, show (⟨1⟩ : Pos.Raw).next "::" = ⟨2⟩ from rfl,
            show "::".rawEndPos = ⟨2⟩ from rfl, Pos.Raw.mk_le_mk, Nat.le_refl, colon_size]
          have hu : (⟨utf8Len l + utf8Len m + 1 + 1⟩ : Pos.Raw).unoffsetBy ⟨2⟩ =
              ⟨utf8Len l + utf8Len m⟩ := by
            simp [Pos.Raw.unoffsetBy]
          rw [hu]
          have hx := extract_of_valid l m (':' :: ':' :: r)
          simp only [List.append_assoc] at hx ⊢
          rw [hx]
          have := (ih (l ++ m ++ [':', ':']) [] r (ofList m :: acc)).1 (by simp at h; omega)
          simp only [List.append_nil, List.append_assoc, List.cons_append, List.nil_append,
            utf8Len_append, utf8Len, colon_size, Nat.zero_add, Nat.add_zero,
            List.reverse_cons, List.reverse_nil] at this
          rw [show utf8Len l + utf8Len m + 1 + 1 = utf8Len l + (utf8Len m + (1 + 1)) by omega, this,
            dcP_sep_sep]
          simp
        · simp only [beq_iff_eq, hc, ite_false]
          have hu : (⟨utf8Len l + utf8Len m + 1⟩ : Pos.Raw).unoffsetBy ⟨1⟩ =
              ⟨utf8Len l + utf8Len m⟩ := by
            simp [Pos.Raw.unoffsetBy]
          rw [hu, hn0]
          have := (ih l (m ++ [':']) (c :: r) acc).1 (by simp at h ⊢; omega)
          simp only [List.append_assoc, List.cons_append, List.nil_append, utf8Len_append,
            utf8Len, colon_size, Nat.zero_add] at this ⊢
          rw [← Nat.add_assoc] at this
          rw [this, dcP_sep_ne hc]
          simp

/-- `String.splitOn "::"` on the character list. -/
theorem splitOn_dcolon (s : String) : (s.splitOn "::").map String.toList = dcP ':' s.toList [] := by
  have := (dcolon_aux (2 * s.toList.length) [] [] s.toList []).1 (Nat.le_refl _)
  simp only [List.nil_append, utf8Len, Nat.add_zero, String.ofList_toList, List.reverse_nil] at this
  unfold String.splitOn
  rw [show ("::" == "") = false from rfl, ]
  simp only [Bool.false_eq_true, ite_false]
  exact (congrArg (List.map String.toList) this).trans (by simp)

end

theorem utf8EncodeChar_colon : String.utf8EncodeChar ':' = [58] := rfl

theorem enc_ne_colon {c : Char} (hc : c ≠ ':') : ∀ b ∈ String.utf8EncodeChar c, b ≠ 58 := by
  intro b hb e; subst e
  have := (utf8EncodeChar_mem_ascii (a := 58) (by decide) hb).2
  exact hc (Char.ext (by apply UInt32.toNat_inj.1; change c.toNat = ':'.toNat; rw [this]; rfl))

theorem dcP_enc_aux (n : Nat) : ∀ (cs a : List Char), cs.length ≤ n →
    dcP (58 : UInt8) (enc cs) (enc a.reverse).reverse = (dcP ':' cs a).map enc := by
  induction n with
  | zero =>
    intro cs a h
    have : cs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.1 h)
    subst this; simp [dcP]
  | succ n ih =>
    intro cs a h
    match cs with
    | [] => simp [dcP]
    | c :: t =>
      by_cases hc : c = ':'
      · subst hc
        match t with
        | [] => simp [dcP, utf8EncodeChar_colon]
        | d :: t =>
          by_cases hd : d = ':'
          · subst hd
            simp only [enc_cons, utf8EncodeChar_colon, List.cons_append, List.nil_append, dcP_sep_sep]
            have := ih t [] (by simp at h; omega)
            simp only [List.reverse_nil, enc_nil] at this
            rw [this]; simp
          · obtain ⟨b, bs', hb⟩ := List.exists_cons_of_ne_nil (String.utf8EncodeChar_ne_nil (c := d))
            have hb58 : b ≠ 58 := enc_ne_colon hd b (by rw [hb]; exact List.mem_cons_self)
            have e : enc (':' :: d :: t) = 58 :: b :: (bs' ++ enc t) := by
              simp [utf8EncodeChar_colon, hb]
            rw [e, dcP_sep_ne hb58, dcP_sep_ne hd]
            have e2 : b :: (bs' ++ enc t) = enc (d :: t) := by simp [hb]
            have := ih (d :: t) (':' :: a) (by simp at h ⊢; omega)
            simp only [List.reverse_cons, enc_append, enc_cons, utf8EncodeChar_colon, enc_nil,
              List.append_nil, List.reverse_append, List.reverse_cons, List.reverse_nil,
              List.nil_append, List.cons_append] at this
            rw [e2, enc_cons]; exact this
      · obtain ⟨u, hu⟩ : ∃ u, u = String.utf8EncodeChar c := ⟨_, rfl⟩
        rw [enc_cons, ← hu, dcP_nosep u (by rw [hu]; exact enc_ne_colon hc), dcP_cons_ne hc]
        have := ih t (c :: a) (by simp at h; omega)
        simp only [List.reverse_cons, enc_append, enc_cons, enc_nil, List.append_nil,
          List.reverse_append, ← hu] at this
        rw [← this]

/-- Splitting the encoding at `::` is encoding the pieces of the characters split at `::`. -/
theorem dcP_enc (cs : List Char) : dcP (58 : UInt8) (enc cs) [] = (dcP ':' cs []).map enc := by
  simpa using dcP_enc_aux cs.length cs [] (Nat.le_refl _)

/-! ### The Lean functions on character lists -/

/-- `parsePrefixNat` (and `parseNumV4`, with 3 digits and size 255) on a character list. -/
def prefL (cs : List Char) (digits size : Nat) : Option Nat :=
  if 0 < cs.length ∧ cs.length ≤ digits ∧ (cs.head? = some '0' → cs = ['0']) then
    (natL cs).bind (fun n => if n ≤ size then some n else none)
  else none

theorem startsWith0 (s : String) : s.startsWith "0" = true ↔ s.toList.head? = some '0' := by
  rw [String.startsWith_string_iff]
  cases h : s.toList <;> simp [show "0".toList = ['0'] from rfl, eq_comm]

theorem eq0 (s : String) : s = "0" ↔ s.toList = ['0'] :=
  ⟨fun h => by subst h; rfl, fun h => by rw [← String.ofList_toList (s := s), h]⟩

theorem prefixNat_eq (s : String) (d sz : Nat) :
    (IpC.parsePrefixNat s d sz).map Fin.val = prefL s.toList d sz := by
  unfold IpC.parsePrefixNat prefL
  simp only [← String.length_toList, toNat?'_eq, startsWith0, eq0, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  split
  · cases natL s.toList with
    | none => rfl
    | some n =>
      by_cases hn : n ≤ sz
      · simp [hn, Nat.mod_eq_of_lt (Nat.lt_succ_of_le hn)]
      · simp [hn]
  · rfl

theorem numV4_eq (s : String) : (IpC.parseNumV4 s).map BitVec.toNat = prefL s.toList 3 255 := by
  unfold IpC.parseNumV4 prefL
  simp only [← String.length_toList, toNat?'_eq, startsWith0, eq0, Bool.and_eq_true,
    decide_eq_true_eq, and_assoc]
  split
  · cases natL s.toList with
    | none => rfl
    | some n =>
      by_cases hn : n ≤ 255
      · simp [hn]; omega
      · simp [hn]
  · rfl

/-- The number whose base-`2^w` digits are `l`, most significant first. -/
def bval (w : Nat) (l : List Nat) : Nat := l.foldl (fun a x => a * 2 ^ w + x) 0

theorem toNat_append_mul {m n : Nat} (x : BitVec m) (y : BitVec n) :
    (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem mk4_toNat (a0 a1 a2 a3 : BitVec 8) :
    (IPv4Addr.mk a0 a1 a2 a3).toNat = bval 8 [a0.toNat, a1.toNat, a2.toNat, a3.toNat] := by
  unfold IPv4Addr.mk
  simp only [toNat_append_mul, bval, List.foldl]
  omega

theorem mk6_toNat (a0 a1 a2 a3 a4 a5 a6 a7 : BitVec 16) :
    (IPv6Addr.mk a0 a1 a2 a3 a4 a5 a6 a7).toNat =
      bval 16 [a0.toNat, a1.toNat, a2.toNat, a3.toNat, a4.toNat, a5.toNat, a6.toNat, a7.toNat] := by
  unfold IPv6Addr.mk
  simp only [toNat_append_mul, bval, List.foldl]
  omega

/-- `parseSegsV4` on a character list. -/
def segsV4L (cs : List Char) : Option Nat :=
  match List.splitOnP (fun c => decide (c = '.')) cs with
  | [s0, s1, s2, s3] =>
    (prefL s0 3 255).bind fun a0 => (prefL s1 3 255).bind fun a1 =>
      (prefL s2 3 255).bind fun a2 => (prefL s3 3 255).bind fun a3 =>
        some (bval 8 [a0, a1, a2, a3])
  | _ => none

theorem segsV4_eq (s : String) : (IpC.parseSegsV4 s).map BitVec.toNat = segsV4L s.toList := by
  unfold IpC.parseSegsV4 segsV4L
  rw [String.splitToList_of_valid]
  generalize List.splitOnP (fun c => decide (c = '.')) s.toList = L
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> try rfl
  simp only [List.map_cons, List.map_nil]
  have ha := numV4_eq (String.ofList a)
  have hb := numV4_eq (String.ofList b)
  have hc := numV4_eq (String.ofList c)
  have hd := numV4_eq (String.ofList d)
  rw [String.toList_ofList] at ha hb hc hd
  rw [← ha, ← hb, ← hc, ← hd]
  cases IpC.parseNumV4 (String.ofList a) <;> cases IpC.parseNumV4 (String.ofList b) <;>
    cases IpC.parseNumV4 (String.ofList c) <;> cases IpC.parseNumV4 (String.ofList d) <;>
    simp [mk4_toNat]

/-- The prefix of `parseIPv4Net` and `parseIPv6Net` from the pieces after the first `/`. -/
def netPreL (rest : List (List Char)) (digits size : Nat) : Option Nat :=
  match rest with
  | [] => some size
  | [p] => prefL p digits size
  | _ => none

/-- `IPNetPrefix.ofNat` on the value. -/
def preOf (size p : Nat) : Option Nat := if p < size then some p else none

/-- `parseIPv4Net` on a character list: the address and the prefix before `IPNetPrefix.ofNat`. -/
def v4NetL (cs : List Char) : Option (Nat × Nat) :=
  match List.splitOnP (fun c => decide (c = '/')) cs with
  | x :: rest => (netPreL rest 2 32).bind fun p => (segsV4L x).map fun a => (a, p)
  | [] => none

/-- The version, address and prefix of an `IPNet`. -/
def absIP : IPNet → Bool × Nat × Option Nat
  | .V4 c => (true, c.addr.toNat, c.pre.map BitVec.toNat)
  | .V6 c => (false, c.addr.toNat, c.pre.map BitVec.toNat)

theorem pOfNat_map (w p : Nat) :
    (IpC.pOfNat w p).map BitVec.toNat = preOf (2 ^ w) p := by
  unfold IpC.pOfNat preOf
  split
  · rename_i h
    simp only [Option.map_some, BitVec.toNat_ofNat, Option.some.injEq]
    exact Nat.mod_eq_of_lt h
  · rfl

theorem v4Net_eq (s : String) :
    (IpC.parseIPv4Net s).map absIP = (v4NetL s.toList).map fun q => (true, q.1, preOf 32 q.2) := by
  unfold IpC.parseIPv4Net v4NetL
  rw [String.splitToList_of_valid]
  generalize List.splitOnP (fun c => decide (c = '/')) s.toList = L
  rcases L with _ | ⟨x, _ | ⟨p, _ | ⟨q, t⟩⟩⟩
  · rfl
  · simp only [List.map_cons, List.map_nil, netPreL]
    have hx := segsV4_eq (String.ofList x)
    rw [String.toList_ofList] at hx
    rw [← hx]
    cases IpC.parseSegsV4 (String.ofList x) <;> simp [absIP, pOfNat_map, show (2 : Nat) ^ V4_WIDTH = 32 from rfl]
  · simp only [List.map_cons, List.map_nil, netPreL]
    have hx := segsV4_eq (String.ofList x)
    have hp := prefixNat_eq (String.ofList p) 2 32
    rw [String.toList_ofList] at hx hp
    rw [← hx, ← hp]
    cases IpC.parsePrefixNat (String.ofList p) 2 32 <;>
      cases IpC.parseSegsV4 (String.ofList x) <;> simp [absIP, pOfNat_map, show (2 : Nat) ^ V4_WIDTH = 32 from rfl]
  · rfl

/-- `parseNumV6` on a character list. -/
def hexL (cs : List Char) : Option Nat :=
  if 0 < cs.length ∧ cs.length ≤ 4 ∧ cs.all IpC.isHexDigit = true then
    if cs.foldl (fun n c => n * 16 + IpC.toHexNat c) 0 ≤ 0xffff then
      some (cs.foldl (fun n c => n * 16 + IpC.toHexNat c) 0)
    else none
  else none

theorem numV6_eq (s : String) : (IpC.parseNumV6 s).map BitVec.toNat = hexL s.toList := by
  unfold IpC.parseNumV6 hexL
  simp only [← String.length_toList, String.all_bool_eq, String.foldl_eq_foldl_toList,
    Bool.and_eq_true, decide_eq_true_eq, and_assoc]
  split
  · split
    · rename_i h; simp only [Option.map_some, BitVec.natCast_eq_ofNat, BitVec.toNat_ofNat]
      congr 1; omega
    · rfl
  · rfl

theorem mapM_map_toList {β γ : Type} (f : String → Option β) (g : β → γ) (k : List Char → Option γ)
    (hk : ∀ x, (f x).map g = k x.toList) :
    ∀ l : List String, (l.mapM f).map (List.map g) = (l.map String.toList).mapM fun x =>
      (k x).map id := by
  intro l
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp only [List.mapM_cons, List.map_cons, Option.map_id_fun, id_eq]
    rw [← hk x]
    cases f x with
    | none => rfl
    | some b =>
      simp only [Option.map_some, Option.pure_def, Option.bind_eq_bind, Option.bind_some]
      simp only [Option.map_id_fun, id_eq] at ih
      rw [← ih]
      cases l.mapM f <;> rfl

/-- `parseNumSegsV6` on a character list. -/
def segsNumL (cs : List Char) : Option (List Nat) :=
  if cs = [] then some [] else (List.splitOnP (fun c => decide (c = ':')) cs).mapM hexL

theorem numSegsV6_eq (s : String) :
    (IpC.parseNumSegsV6 s).map (List.map BitVec.toNat) = segsNumL s.toList := by
  unfold IpC.parseNumSegsV6 segsNumL
  by_cases h : s = ""
  · subst h; rfl
  · have h' : s.toList ≠ [] := fun e => h (String.toList_eq_nil_iff.1 e)
    rw [show s.isEmpty = false by simpa [String.isEmpty_iff] using h, ite_eq_right h']
    simp only [Bool.false_eq_true, ite_false]
    rw [String.splitToList_of_valid,
      mapM_map_toList _ _ hexL (fun x => by rw [numV6_eq]) _]
    simp only [List.map_map, Option.map_id_fun, id_eq]
    congr 1
    rw [List.map_congr_left (fun x _ => by rw [Function.comp_apply, String.toList_ofList])]
    simp

/-- The segments of `parseSegsV6` from the pieces of `splitOn "::"`. -/
def segs6P (L : List (List Char)) : Option (List Nat) :=
  match L with
  | [a] => segsNumL a
  | [a, b] => (segsNumL a).bind fun x => (segsNumL b).bind fun y =>
      if x.length + y.length < 8 then some (x ++ List.replicate (8 - (x.length + y.length)) 0 ++ y)
      else none
  | _ => none

/-- `parseSegsV6` on a character list. -/
def segsV6L (cs : List Char) : Option Nat :=
  (segs6P (dcP ':' cs [])).bind fun l => if l.length = 8 then some (bval 16 l) else none

theorem mk6_match (segs : List (BitVec 16)) :
    (match segs with
      | [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇] => some (IPv6Addr.mk a₀ a₁ a₂ a₃ a₄ a₅ a₆ a₇)
      | _ => none).map BitVec.toNat =
    if (segs.map BitVec.toNat).length = 8 then some (bval 16 (segs.map BitVec.toNat)) else none := by
  split
  · simp [mk6_toNat]
  · rename_i hn
    have h8 : segs.length ≠ 8 := fun h8 => by
      match segs, h8 with
      | [a₀, a₁, a₂, a₃, a₄, a₅, a₆, a₇], _ => exact hn _ _ _ _ _ _ _ _ rfl
    rw [List.length_map, ite_eq_right h8]; rfl

theorem segsV6_eq (s : String) : (IpC.parseSegsV6 s).map BitVec.toNat = segsV6L s.toList := by
  unfold IpC.parseSegsV6 segsV6L
  rw [← splitOn_dcolon]
  generalize s.splitOn "::" = L
  have hn := fun x : String => numSegsV6_eq x
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · rfl
  · simp only [List.map_cons, List.map_nil, segs6P]
    rw [← hn a]
    cases IpC.parseNumSegsV6 a with
    | none => rfl
    | some l => simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some]; exact mk6_match l
  · simp only [List.map_cons, List.map_nil, segs6P]
    rw [← hn a, ← hn b]
    cases IpC.parseNumSegsV6 a with
    | none => rfl
    | some x =>
      cases IpC.parseNumSegsV6 b with
      | none => rfl
      | some y =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.map_some, List.length_map]
        split
        · simp only [Option.bind_some]
          have := mk6_match (x ++ List.replicate (8 - (x.length + y.length)) 0 ++ y)
          rw [this]
          simp [List.map_replicate]
        · rfl
  · rfl

/-- `parseIPv6Net` on a character list. -/
def v6NetL (cs : List Char) : Option (Nat × Nat) :=
  match List.splitOnP (fun c => decide (c = '/')) cs with
  | x :: rest => (netPreL rest 3 128).bind fun p => (segsV6L x).map fun a => (a, p)
  | [] => none

theorem v6Net_eq (s : String) :
    (IpC.parseIPv6Net s).map absIP = (v6NetL s.toList).map fun q => (false, q.1, preOf 128 q.2) := by
  unfold IpC.parseIPv6Net v6NetL
  rw [String.splitToList_of_valid]
  generalize List.splitOnP (fun c => decide (c = '/')) s.toList = L
  rcases L with _ | ⟨x, _ | ⟨p, _ | ⟨q, t⟩⟩⟩
  · rfl
  · simp only [List.map_cons, List.map_nil, netPreL]
    have hx := segsV6_eq (String.ofList x)
    rw [String.toList_ofList] at hx
    rw [← hx]
    cases IpC.parseSegsV6 (String.ofList x) <;> simp [absIP, pOfNat_map, show (2 : Nat) ^ V6_WIDTH = 128 from rfl]
  · simp only [List.map_cons, List.map_nil, netPreL]
    have hx := segsV6_eq (String.ofList x)
    have hp := prefixNat_eq (String.ofList p) 3 128
    rw [String.toList_ofList] at hx hp
    rw [← hx, ← hp]
    cases IpC.parsePrefixNat (String.ofList p) 3 128 <;>
      cases IpC.parseSegsV6 (String.ofList x) <;> simp [absIP, pOfNat_map, show (2 : Nat) ^ V6_WIDTH = 128 from rfl]
  · rfl

/-- `IPAddr.ip` on a character list. -/
def ipL (cs : List Char) : Option (Bool × Nat × Option Nat) :=
  match v4NetL cs with
  | some q => some (true, q.1, preOf 32 q.2)
  | none => (v6NetL cs).map fun q => (false, q.1, preOf 128 q.2)

theorem ip_eq_L (s : String) : (IPAddr.ip s).map absIP = ipL s.toList := by
  rw [IpC.ip_eq]
  unfold IpC.parse ipL
  have h4 := v4Net_eq s
  cases h : IpC.parseIPv4Net s with
  | none =>
    rw [h] at h4
    have : v4NetL s.toList = none := by
      cases e : v4NetL s.toList with
      | none => rfl
      | some q => rw [e] at h4; simp at h4
    simp only [Option.isSome_none, Bool.false_eq_true, ite_false, this]
    exact v6Net_eq s
  | some n =>
    rw [h] at h4
    simp only [Option.isSome_some, ite_true, Option.map_some]
    cases e : v4NetL s.toList with
    | none => rw [e] at h4; simp at h4
    | some q => rw [e] at h4; simpa using h4

/-! ### The kernel side: prefixes and IPv4 -/

theorem is_zero_ok {v : Slice Std.U8} {b : Bool}
    (h : cedar_common_kernel.ext.ipaddr.is_zero v = ok b) : b = decide (bs v = [48]) := by
  unfold cedar_common_kernel.ext.ipaddr.is_zero at h
  dsimp only at h
  split at h
  · rename_i hl
    have hl' : v.val.length = 1 := by have := congrArg UScalar.val hl; simpa using this
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨hi, rfl⟩ := sindex_eq_ok hx
    simp only [Result.ok.injEq] at h1; subst h1
    obtain ⟨y, hy⟩ := List.length_eq_one_iff.1 hl'
    simp only [hy, bs, List.map_cons, List.map_nil, List.cons.injEq, and_true]
    show decide (y = 48#u8) = decide (toU8 y = toU8 48#u8)
    rw [decide_eq_decide]; exact ⟨congrArg toU8, fun e => toU8_inj e⟩
  · rename_i hl
    simp only [Result.ok.injEq] at h; subst h
    have hl' : v.val.length ≠ 1 := fun e => hl (UScalar.eq_of_val_eq (by simpa using e))
    symm; rw [decide_eq_false_iff_not]
    intro e; apply hl'; simpa [bs] using congrArg List.length e

/-- What the digit tests of `parse_prefix_nat` and `parse_num_v4` see when the characters are
digits. -/
theorem digits_facts {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs) {n : Nat}
    (hn : natL cs = some n) :
    s.val.length = cs.length ∧ (((bs s).head? == some (toU8 48#u8)) = true ↔ cs.head? = some '0') ∧
      (bs s = [48] ↔ cs = ['0']) := by
  obtain ⟨-, hd, -⟩ := natL_some hn
  refine ⟨?_, ?_, ?_⟩
  · have := congrArg List.length hs
    simpa [bs, enc_digits hd] using this
  · rw [hs, beq_iff_eq]; exact enc_head (by decide) rfl
  · rw [hs]; exact ⟨fun e => enc_inj (e.trans rfl), fun e => by subst e; rfl⟩

/-- The kernel's `parse_prefix_nat` is `parsePrefixNat` (`IPAddr.lean:141`) on the value. -/
theorem parse_prefix_nat_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {digits : Usize} {size : Std.U64} (hsz : size.val < natSat) {o : Option Std.U64}
    (h : cedar_common_kernel.ext.ipaddr.parse_prefix_nat s digits size = ok o) :
    o.map (·.val) = prefL cs digits.val size.val := by
  have hlen : (Slice.len s).val = s.val.length := by simp
  unfold cedar_common_kernel.ext.ipaddr.parse_prefix_nat at h
  unfold prefL
  cases hn : natL cs with
  | none =>
    suffices ho : o = none by subst ho; split <;> rfl
    have tail : ∀ o', cedar_common_kernel.ext.util.to_nat s = ok o' → o' = none := by
      intro o' h'; have := to_nat_rel hs h'; rw [hn] at this; simpa using this
    dsimp only at h
    split at h
    · split at h
      · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        split at h1
        · obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
          split at h2
          · obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
            rw [tail o1 ho1] at h3; simp only [Result.ok.injEq] at h3; exact h3.symm
          · simp only [Result.ok.injEq] at h2; exact h2.symm
        · obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h1
          rw [tail o1 ho1] at h3; simp only [Result.ok.injEq] at h3; exact h3.symm
      · simp only [Result.ok.injEq] at h; exact h.symm
    · simp only [Result.ok.injEq] at h; exact h.symm
  | some n =>
    obtain ⟨el, eh, ez⟩ := digits_facts hs hn
    have tail : ∀ o', cedar_common_kernel.ext.util.to_nat s = ok o' →
        ∀ o'', (match (generalizing := false) o' with
          | none => ok none
          | some n => if n ≤ size then ok o' else ok none) = ok o'' →
        o''.map (·.val) = if n ≤ size.val then some n else none := by
      intro o' h' o'' h''
      have t := to_nat_rel hs h'
      rw [hn] at t
      cases o' with
      | none => simp at t
      | some m =>
        simp only [Option.map_some, Option.some.injEq] at t
        dsimp only at h''
        split at h''
        · rename_i hle; rw [UScalar.le_equiv] at hle
          simp only [Result.ok.injEq] at h''; subst h''
          rw [ite_eq_left (by omega)]; simp only [Option.map_some, Option.some.injEq]; omega
        · rename_i hle; rw [UScalar.le_equiv] at hle
          simp only [Result.ok.injEq] at h''; subst h''
          rw [ite_eq_right (by omega)]; rfl
    simp only [Option.bind_some]
    dsimp only at h
    split at h
    · rename_i h0; rw [UScalar.lt_equiv, hlen, el, show (0#usize).val = 0 from rfl] at h0
      split at h
      · rename_i hd; rw [UScalar.le_equiv, hlen, el] at hd
        obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        have eb := starts_with_ok hb
        split at h1
        · rename_i hbt
          obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
          have eb1 := is_zero_ok hb1
          split at h2
          · rename_i hzt
            obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
            rw [ite_eq_left ⟨h0, hd, fun _ => ez.1 (by simpa [hzt] using eb1)⟩]
            exact tail o1 ho1 o h3
          · rename_i hzt
            simp only [Result.ok.injEq] at h2; subst h2
            rw [ite_eq_right]; · rfl
            intro ⟨_, _, hz⟩
            have h48 : cs.head? = some '0' := eh.1 (by rw [← eb]; exact hbt)
            exact hzt (by rw [eb1]; simpa using ez.2 (hz h48))
        · rename_i hbt
          obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h1
          rw [ite_eq_left ⟨h0, hd, fun e => absurd (eb ▸ eh.2 e) hbt⟩]
          exact tail o1 ho1 o h3
      · rename_i hd; rw [UScalar.le_equiv, hlen, el] at hd
        simp only [Result.ok.injEq] at h; subst h
        rw [ite_eq_right (by omega)]; rfl
    · rename_i h0; rw [UScalar.lt_equiv, hlen, el, show (0#usize).val = 0 from rfl] at h0
      simp only [Result.ok.injEq] at h; subst h
      rw [ite_eq_right (by omega)]; rfl

/-- The kernel's `parse_num_v4` is `parseNumV4` (`IPAddr.lean:149`) on the value. -/
theorem parse_num_v4_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {o : Option Std.U8} (h : cedar_common_kernel.ext.ipaddr.parse_num_v4 s = ok o) :
    o.map (·.val) = prefL cs 3 255 := by
  have hlen : (Slice.len s).val = s.val.length := by simp
  unfold cedar_common_kernel.ext.ipaddr.parse_num_v4 at h
  unfold prefL
  cases hn : natL cs with
  | none =>
    suffices ho : o = none by subst ho; split <;> rfl
    have tail : ∀ o', cedar_common_kernel.ext.util.to_nat s = ok o' → o' = none := by
      intro o' h'; have := to_nat_rel hs h'; rw [hn] at this; simpa using this
    dsimp only at h
    split at h
    · split at h
      · obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        split at h1
        · obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
          split at h2
          · obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
            rw [tail o1 ho1] at h3; simp only [Result.ok.injEq] at h3; exact h3.symm
          · simp only [Result.ok.injEq] at h2; exact h2.symm
        · obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h1
          rw [tail o1 ho1] at h3; simp only [Result.ok.injEq] at h3; exact h3.symm
      · simp only [Result.ok.injEq] at h; exact h.symm
    · simp only [Result.ok.injEq] at h; exact h.symm
  | some n =>
    obtain ⟨el, eh, ez⟩ := digits_facts hs hn
    have tail : ∀ o', cedar_common_kernel.ext.util.to_nat s = ok o' →
        ∀ o'', (match (generalizing := false) o' with
          | none => ok none
          | some n => if n ≤ 255#u64 then do
              let i ← lift (UScalar.cast .U8 n)
              ok (some i)
            else ok none) = ok o'' →
        o''.map (·.val) = if n ≤ 255 then some n else none := by
      intro o' h' o'' h''
      have t := to_nat_rel hs h'
      have hS : natSat = 100000000000000000 := rfl
      rw [hn] at t
      cases o' with
      | none => simp at t
      | some m =>
        simp only [Option.map_some, Option.some.injEq] at t
        dsimp only at h''
        split at h''
        · rename_i hle; rw [UScalar.le_equiv] at hle
          obtain ⟨i, hi, h2⟩ := bind_eq_ok h''
          simp only [lift, Result.ok.injEq] at hi h2; subst hi h2
          have : m.val ≤ 255 := by simpa using hle
          rw [ite_eq_left (by omega)]; simp only [Option.map_some, Option.some.injEq]
          rw [UScalar.cast_val_eq]; simp; omega
        · rename_i hle; rw [UScalar.le_equiv] at hle
          simp only [Result.ok.injEq] at h''; subst h''
          have : ¬ m.val ≤ 255 := by simpa using hle
          rw [ite_eq_right (by omega)]; rfl
    simp only [Option.bind_some]
    dsimp only at h
    split at h
    · rename_i h0; rw [UScalar.lt_equiv, hlen, el, show (0#usize).val = 0 from rfl] at h0
      split at h
      · rename_i hd; rw [UScalar.le_equiv, hlen, el] at hd
        have hd' : cs.length ≤ 3 := by simpa using hd
        obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        have eb := starts_with_ok hb
        split at h1
        · rename_i hbt
          obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
          have eb1 := is_zero_ok hb1
          split at h2
          · rename_i hzt
            obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h2
            rw [ite_eq_left ⟨h0, hd', fun _ => ez.1 (by simpa [hzt] using eb1)⟩]
            exact tail o1 ho1 o h3
          · rename_i hzt
            simp only [Result.ok.injEq] at h2; subst h2
            rw [ite_eq_right]; · rfl
            intro ⟨_, _, hz⟩
            have h48 : cs.head? = some '0' := eh.1 (by rw [← eb]; exact hbt)
            exact hzt (by rw [eb1]; simpa using ez.2 (hz h48))
        · rename_i hbt
          obtain ⟨o1, ho1, h3⟩ := bind_eq_ok h1
          rw [ite_eq_left ⟨h0, hd', fun e => absurd (eb ▸ eh.2 e) hbt⟩]
          exact tail o1 ho1 o h3
      · rename_i hd; rw [UScalar.le_equiv, hlen, el] at hd
        have hd' : ¬ cs.length ≤ 3 := by simpa using hd
        simp only [Result.ok.injEq] at h; subst h
        rw [ite_eq_right (by omega)]; rfl
    · rename_i h0; rw [UScalar.lt_equiv, hlen, el, show (0#usize).val = 0 from rfl] at h0
      simp only [Result.ok.injEq] at h; subst h
      rw [ite_eq_right (by omega)]; rfl

theorem ucast_val {src tgt} {x : UScalar src} {y : UScalar tgt} (hb : x.val < 2 ^ tgt.numBits)
    (h : lift (UScalar.cast tgt x) = ok y) : y.val = x.val := by
  simp only [lift, Result.ok.injEq] at h; subst h
  rw [UScalar.cast_val_eq, Nat.mod_eq_of_lt hb]

theorem ipv4_mk_ok {a0 a1 a2 a3 : Std.U8} {r : Std.U32}
    (h : cedar_common_kernel.ext.ipaddr.ipv4_mk a0 a1 a2 a3 = ok r) :
    r.val = bval 8 [a0.val, a1.val, a2.val, a3.val] := by
  unfold cedar_common_kernel.ext.ipaddr.ipv4_mk at h
  have b0 := a0.hBounds; have b1 := a1.hBounds; have b2 := a2.hBounds; have b3 := a3.hBounds
  simp only [UScalarTy.numBits] at b0 b1 b2 b3
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
  obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
  obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
  obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
  obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
  obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
  obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
  have e := ucast_val (by simp; omega) hi
  have e2 := ucast_val (by simp; omega) hi2
  have e5 := ucast_val (by simp; omega) hi5
  have e8 := ucast_val (by simp; omega) hi8
  rw [uadd_ok h, uadd_ok hi7, umul_ok hi6, uadd_ok hi4, umul_ok hi3, umul_ok hi1, e, e2, e5, e8]
  simp [bval]; ring

/-- `segsV4L` when the split does not have four pieces. -/
theorem segsV4L_ne4 {cs : List Char} (h : (List.splitOnP (fun c => decide (c = '.')) cs).length ≠ 4) :
    segsV4L cs = none := by
  unfold segsV4L
  generalize List.splitOnP (fun c => decide (c = '.')) cs = L at h
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;> simp_all

/-- The kernel's `parse_segs_v4` is `parseSegsV4` (`IPAddr.lean:157`) on the value. -/
theorem parse_segs_v4_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {o : Option Std.U32} (h : cedar_common_kernel.ext.ipaddr.parse_segs_v4 s = ok o) :
    o.map (·.val) = segsV4L cs := by
  unfold cedar_common_kernel.ext.ipaddr.parse_segs_v4 at h
  obtain ⟨j0, hj0, h1⟩ := bind_eq_ok h
  obtain ⟨hl0, x0, r0, hL, e0, er0⟩ := find_pieces hs '.' (c := 46#u8) (by decide) rfl hj0
  clear h hj0
  dsimp only at h1
  have hlen : r0.length + 1 ≠ 4 → o = none → o.map (·.val) = segsV4L cs := by
    intro hn ho; subst ho; rw [segsV4L_ne4 (by rw [hL]; simpa using hn)]; rfl
  split at h1
  · rename_i c; have c' : j0.val = s.val.length := by simpa using congrArg UScalar.val c
    simp only [Result.ok.injEq] at h1
    rw [ite_eq_right (by omega)] at er0
    exact hlen (by simp at er0; simp [er0]) h1.symm
  rename_i c0; have c0' : j0.val ≠ s.val.length := fun e => c0 (UScalar.eq_of_val_eq (by simpa using e))
  rw [ite_eq_left (by omega)] at er0
  obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
  have ei1 := add1_eq_ok hi1
  rw [← ei1] at er0
  obtain ⟨j1, hj1, h3⟩ := bind_eq_ok h2
  obtain ⟨-, hl1, x1, r1, rfl, e1, er1⟩ := find_pieces_from (by omega) hj1 er0
  clear h1 h2 hj1
  split at h3
  · rename_i c; have c' : j1.val = s.val.length := by simpa using congrArg UScalar.val c
    simp only [Result.ok.injEq] at h3
    rw [ite_eq_right (by omega)] at er1
    exact hlen (by simp at er1; simp [er1]) h3.symm
  rename_i c1; have c1' : j1.val ≠ s.val.length := fun e => c1 (UScalar.eq_of_val_eq (by simpa using e))
  rw [ite_eq_left (by omega)] at er1
  obtain ⟨i2, hi2, h4⟩ := bind_eq_ok h3
  have ei2 := add1_eq_ok hi2
  rw [← ei2] at er1
  obtain ⟨j2, hj2, h5⟩ := bind_eq_ok h4
  obtain ⟨-, hl2, x2, r2, rfl, e2, er2⟩ := find_pieces_from (by omega) hj2 er1
  clear h3 h4 hj2
  split at h5
  · rename_i c; have c' : j2.val = s.val.length := by simpa using congrArg UScalar.val c
    simp only [Result.ok.injEq] at h5
    rw [ite_eq_right (by omega)] at er2
    exact hlen (by simp at er2; simp [er2]) h5.symm
  rename_i c2; have c2' : j2.val ≠ s.val.length := fun e => c2 (UScalar.eq_of_val_eq (by simpa using e))
  rw [ite_eq_left (by omega)] at er2
  obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
  have ei3 := add1_eq_ok hi3
  rw [← ei3] at er2
  obtain ⟨j3, hj3, h7⟩ := bind_eq_ok h6
  obtain ⟨-, hl3, x3, r3, rfl, e3, er3⟩ := find_pieces_from (by omega) hj3 er2
  clear h5 h6 hj3
  split at h7
  · rename_i c3
    have c3' : j3.val ≠ s.val.length := fun e => (bne_iff_ne).1 c3 (UScalar.eq_of_val_eq (by simpa using e))
    simp only [Result.ok.injEq] at h7
    rw [ite_eq_left (by omega)] at er3
    have := List.splitOnP_ne_nil (· == toU8 46#u8) ((bs s).drop (j3.val + 1))
    refine hlen ?_ h7.symm
    intro e; simp at e; subst e; simp at er3
  rename_i c3; have c3' : j3.val = s.val.length := by simpa using c3
  rw [ite_eq_right (by omega)] at er3
  simp only [List.map_eq_nil_iff] at er3; subst er3
  unfold segsV4L
  rw [hL]
  simp only
  obtain ⟨v0, hv0, h8⟩ := bind_eq_ok h7
  have b0 : bs v0 = enc x0 := by
    rw [(bs_sub hv0).2.2, ← e0]; simp
  obtain ⟨o0, ho0, h9⟩ := bind_eq_ok h8
  have q0 := parse_num_v4_rel b0 ho0
  clear h7 h8
  cases o0 with
  | none => simp only [Result.ok.injEq] at h9; subst h9; simp [← q0]
  | some a0 =>
  obtain ⟨v1, hv1, h10⟩ := bind_eq_ok h9
  have b1 : bs v1 = enc x1 := by rw [(bs_sub hv1).2.2, ← e1, ei1]
  obtain ⟨o1, ho1, h11⟩ := bind_eq_ok h10
  have q1 := parse_num_v4_rel b1 ho1
  simp only [Option.map_some] at q0
  clear h9 h10
  cases o1 with
  | none => simp only [Result.ok.injEq] at h11; subst h11; simp [← q0, ← q1]
  | some a1 =>
  obtain ⟨v2, hv2, h12⟩ := bind_eq_ok h11
  have b2 : bs v2 = enc x2 := by rw [(bs_sub hv2).2.2, ← e2, ei2]
  obtain ⟨o2, ho2, h13⟩ := bind_eq_ok h12
  have q2 := parse_num_v4_rel b2 ho2
  simp only [Option.map_some] at q1
  clear h11 h12
  cases o2 with
  | none => simp only [Result.ok.injEq] at h13; subst h13; simp [← q0, ← q1, ← q2]
  | some a2 =>
  obtain ⟨v3, hv3, h14⟩ := bind_eq_ok h13
  have b3 : bs v3 = enc x3 := by
    rw [(bs_sub hv3).2.2, ← e3, ei3, c3', Slice.len_val]
  obtain ⟨o3, ho3, h15⟩ := bind_eq_ok h14
  have q3 := parse_num_v4_rel b3 ho3
  simp only [Option.map_some] at q2
  clear h13 h14
  cases o3 with
  | none => simp only [Result.ok.injEq] at h15; subst h15; simp [← q0, ← q1, ← q2, ← q3]
  | some a3 =>
  obtain ⟨i, hi, h16⟩ := bind_eq_ok h15
  simp only [Result.ok.injEq] at h16; subst h16
  simp only [Option.map_some] at q3
  simp [← q0, ← q1, ← q2, ← q3, ipv4_mk_ok hi]

/-- The kernel's `net_prefix` at the first `/` is the prefix of `parseIPv4Net` and
`parseIPv6Net`. -/
theorem net_prefix_rel {s : Slice Std.U8} {j : Usize} {rest : List (List Char)}
    (hjl : j.val ≤ s.val.length)
    (er : rest.map enc = (if j.val < s.val.length
        then List.splitOnP (· == toU8 47#u8) ((bs s).drop (j.val + 1)) else []))
    {digits : Usize} {size : Std.U64} (hsz : size.val < natSat) {o : Option Std.U64}
    (h : cedar_common_kernel.ext.ipaddr.net_prefix s j digits size = ok o) :
    o.map (·.val) = netPreL rest digits.val size.val := by
  unfold cedar_common_kernel.ext.ipaddr.net_prefix at h
  dsimp only at h
  split at h
  · rename_i c; have c' : j.val = s.val.length := by simpa using congrArg UScalar.val c
    simp only [Result.ok.injEq] at h; subst h
    rw [ite_eq_right (by omega)] at er
    simp only [List.map_eq_nil_iff] at er; subst er; rfl
  rename_i c; have c' : j.val ≠ s.val.length := fun e => c (UScalar.eq_of_val_eq (by simpa using e))
  rw [ite_eq_left (by omega)] at er
  obtain ⟨i1, hi1, h1⟩ := bind_eq_ok h
  have ei1 := add1_eq_ok hi1
  rw [← ei1] at er
  obtain ⟨k, hk, h2⟩ := bind_eq_ok h1
  obtain ⟨-, hkl, x, r', rfl, ex, er'⟩ := find_pieces_from (by omega) hk er
  split at h2
  · rename_i c2; have c2' : k.val = s.val.length := by simpa using congrArg UScalar.val c2
    rw [ite_eq_right (by omega)] at er'
    simp only [List.map_eq_nil_iff] at er'; subst er'
    obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
    have bv : bs v = enc x := by rw [(bs_sub hv).2.2, ← ex, c2', Slice.len_val]
    exact parse_prefix_nat_rel bv hsz h3
  · rename_i c2; have c2' : k.val ≠ s.val.length := fun e => c2 (UScalar.eq_of_val_eq (by simpa using e))
    simp only [Result.ok.injEq] at h2; subst h2
    rw [ite_eq_left (by omega)] at er'
    have := List.splitOnP_ne_nil (· == toU8 47#u8) ((bs s).drop (k.val + 1))
    cases r' with
    | nil => simp at er'
    | cons y t => rfl

theorem prefix_of_nat_ok {n size : Std.U64} {o : Option Std.U8} (hsz : size.val ≤ 256)
    (h : cedar_common_kernel.ext.ipaddr.prefix_of_nat n size = ok o) :
    o.map (·.val) = preOf size.val n.val := by
  unfold cedar_common_kernel.ext.ipaddr.prefix_of_nat at h
  unfold preOf
  split at h
  · rename_i hlt; rw [UScalar.lt_equiv] at hlt
    obtain ⟨i, hi, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    rw [ite_eq_left hlt, Option.map_some, ucast_val (by simp; omega) hi]
  · rename_i hlt; rw [UScalar.lt_equiv] at hlt
    simp only [Result.ok.injEq] at h; subst h
    rw [ite_eq_right hlt]; rfl

/-- The version, address and prefix of the kernel's `IpNet`. -/
def absIp : cedar_common_kernel.ext.ipaddr.IpNet → Bool × Nat × Option Nat
  | .V4 c => (true, c.addr.val, c.pre.map (·.val))
  | .V6 c => (false, c.addr.val, c.pre.map (·.val))

/-- The kernel's `parse_ipv4_net` at the first `/` is `parseIPv4Net` (`IPAddr.lean:167`). -/
theorem parse_ipv4_net_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs) {j : Usize}
    (hj : cedar_common_kernel.ext.util.find s 0#usize 47#u8 = ok j)
    {o : Option cedar_common_kernel.ext.ipaddr.IpNet}
    (h : cedar_common_kernel.ext.ipaddr.parse_ipv4_net s j = ok o) :
    o.map absIp = (v4NetL cs).map fun q => (true, q.1, preOf 32 q.2) := by
  unfold cedar_common_kernel.ext.ipaddr.parse_ipv4_net at h
  obtain ⟨hjl, x, rest, hL, ex, er⟩ := find_pieces hs '/' (c := 47#u8) (by decide) rfl hj
  unfold v4NetL
  rw [hL]
  simp only
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  have e : bs v = enc x := by rw [(bs_sub hv).2.2, ← ex]; simp
  obtain ⟨o1, ho1, h2⟩ := bind_eq_ok h1
  have r1 := parse_segs_v4_rel e ho1
  clear h h1 hv
  cases o1 with
  | none =>
    simp only [Result.ok.injEq] at h2; subst h2
    cases netPreL rest 2 32 <;> simp [← r1]
  | some a =>
  obtain ⟨op, hop, h3⟩ := bind_eq_ok h2
  have rp := net_prefix_rel hjl er (by decide) hop
  simp only [show (32#u64).val = 32 from rfl, show (2#usize).val = 2 from rfl] at rp
  simp only [Option.map_some] at r1
  cases op with
  | none =>
    simp only [Result.ok.injEq] at h3; subst h3
    simp [← rp]
  | some pre =>
  obtain ⟨o2, ho2, h4⟩ := bind_eq_ok h3
  simp only [Result.ok.injEq] at h4; subst h4
  have r2 := prefix_of_nat_ok (by decide) ho2
  simp only [show (32#u64).val = 32 from rfl] at r2
  simp only [Option.map_some] at rp
  simp [← rp, ← r1, absIp, r2]

/-! ### The kernel side: IPv6 -/

/-- `isHexDigit` on a byte. -/
def hexB (x : UInt8) : Bool :=
  decide (48 ≤ x.toNat ∧ x.toNat ≤ 57) || decide (97 ≤ x.toNat ∧ x.toNat ≤ 102) ||
    decide (65 ≤ x.toNat ∧ x.toNat ≤ 70)

/-- `toHexNat` on a byte. -/
def hexVB (x : UInt8) : Nat :=
  if 48 ≤ x.toNat ∧ x.toNat ≤ 57 then x.toNat - 48
  else if 97 ≤ x.toNat ∧ x.toNat ≤ 102 then x.toNat - 97 + 10
  else if 65 ≤ x.toNat ∧ x.toNat ≤ 70 then x.toNat - 65 + 10
  else x.toNat

theorem charLe (a c : Char) : (a ≤ c) ↔ a.toNat ≤ c.toNat := by
  show a.val ≤ c.val ↔ _; rw [UInt32.le_iff_toNat_le]; rfl

theorem hex_ascii (c : Char) (hl : c.toNat < 128) :
    hexB c.toNat.toUInt8 = IpC.isHexDigit c ∧ hexVB c.toNat.toUInt8 = IpC.toHexNat c := by
  have hc : c.isDigit = decide (48 ≤ c.toNat ∧ c.toNat ≤ 57) := by
    rw [Bool.eq_iff_iff, isDigit_iff, decide_eq_true_iff]
  have e : (c.toNat.toUInt8).toNat = c.toNat := by simp [Nat.toUInt8]; omega
  have h0 : '0'.toNat = 48 := rfl
  have ha : 'a'.toNat = 97 := rfl
  have hf : 'f'.toNat = 102 := rfl
  have hA : 'A'.toNat = 65 := rfl
  have hF : 'F'.toNat = 70 := rfl
  unfold IpC.isHexDigit IpC.toHexNat hexB hexVB
  simp only [hc, charLe, h0, ha, hf, hA, hF, e]
  by_cases h1 : 48 ≤ c.toNat ∧ c.toNat ≤ 57 <;> by_cases h2 : 97 ≤ c.toNat ∧ c.toNat ≤ 102 <;>
    by_cases h3 : 65 ≤ c.toNat ∧ c.toNat ≤ 70 <;> simp_all

theorem hex_high (c : Char) (hl : 128 ≤ c.toNat) : IpC.isHexDigit c = false := by
  have hc : c.isDigit = false := by
    cases h : c.isDigit
    · rfl
    · have := (isDigit_iff c).1 h; omega
  have hf : 'f'.toNat = 102 := rfl
  have hF : 'F'.toNat = 70 := rfl
  unfold IpC.isHexDigit
  simp only [hc, charLe, hf, hF, Bool.false_or, Bool.or_eq_false_iff, Bool.and_eq_false_iff,
    decide_eq_false_iff_not]
  omega

theorem hexB_high (x : UInt8) (h : 128 ≤ x.toNat) : hexB x = false := by
  unfold hexB; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega

/-- A character is a hex digit exactly when its encoding is hex-digit bytes; then it is one
byte, with the same value. -/
theorem hex_enc (c : Char) : (String.utf8EncodeChar c).all hexB = IpC.isHexDigit c ∧
    (IpC.isHexDigit c = true → String.utf8EncodeChar c = [c.toNat.toUInt8] ∧
      hexVB c.toNat.toUInt8 = IpC.toHexNat c) := by
  rcases Nat.lt_or_ge c.toNat 128 with hl | hl
  · rw [utf8EncodeChar_ascii hl]
    have := hex_ascii c hl
    simp only [List.all_cons, List.all_nil, Bool.and_true]
    exact ⟨this.1, fun _ => ⟨trivial, this.2⟩⟩
  · rw [hex_high c hl]
    refine ⟨?_, by simp⟩
    obtain ⟨b, l, hb⟩ := List.exists_cons_of_ne_nil (String.utf8EncodeChar_ne_nil (c := c))
    rw [hb, List.all_cons, hexB_high b (utf8EncodeChar_high hl b (by rw [hb]; exact List.mem_cons_self)),
      Bool.false_and]

theorem hex_enc_all (cs : List Char) : (enc cs).all hexB = cs.all IpC.isHexDigit := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [enc_cons, List.all_append, ih, (hex_enc c).1, List.all_cons]

theorem hex_enc_map {cs : List Char} (h : cs.all IpC.isHexDigit = true) :
    enc cs = cs.map (fun c => c.toNat.toUInt8) ∧
      ∀ a, (enc cs).foldl (fun n x => n * 16 + hexVB x) a =
        cs.foldl (fun n c => n * 16 + IpC.toHexNat c) a := by
  induction cs with
  | nil => exact ⟨rfl, fun _ => rfl⟩
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨e1, e2⟩ := (hex_enc c).2 h.1
    obtain ⟨i1, i2⟩ := ih h.2
    refine ⟨by rw [enc_cons, e1, i1]; rfl, fun a => ?_⟩
    rw [enc_cons, e1, List.singleton_append, List.foldl_cons, List.foldl_cons, i2, e2]

theorem hexVB_lt {x : UInt8} (h : hexB x = true) : hexVB x < 16 := by
  unfold hexB at h; unfold hexVB
  simp only [Bool.or_eq_true, decide_eq_true_eq] at h
  split_ifs <;> omega

theorem hexB_58 : hexB 58 = false := by decide

set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.unnecessarySeqFocus false in
/-- The kernel's `hex_val`: `toHexNat` of a hex digit, else 16. -/
theorem hex_val_ok {c : Std.U8} {d : Std.U32}
    (h : cedar_common_kernel.ext.ipaddr.hex_val c = ok d) :
    d.val = if hexB (toU8 c) then hexVB (toU8 c) else 16 := by
  unfold cedar_common_kernel.ext.ipaddr.hex_val at h
  have hb := c.hBounds
  simp only [UScalarTy.numBits] at hb
  obtain ⟨c1, hc1, h1⟩ := bind_eq_ok h
  clear h
  have e1 := ucast_val (by simp; omega) hc1
  clear hc1
  unfold hexB hexVB; rw [toU8_toNat]
  split_ifs at h1 <;> simp only [UScalar.le_equiv] at * <;> first
    | (simp only [Result.ok.injEq] at h1; subst h1; split_ifs <;> simp_all <;> omega)
    | (have := usub_ok h1; split_ifs <;> simp_all <;> omega)

/-- The bytes of `l` from `i` to `j`. -/
def pc (l : List UInt8) (i j : Nat) : List UInt8 := (l.take j).drop i

theorem pc_succ {l : List UInt8} {i j : Nat} (hij : i ≤ j) (hj : j < l.length) :
    pc l i (j + 1) = pc l i j ++ [l[j]] := by
  unfold pc
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.drop_append_of_le_length (by simp; omega)]

theorem pc_length {l : List UInt8} {i j : Nat} (hj : j ≤ l.length) : (pc l i j).length = j - i := by
  simp [pc]; omega

theorem pc_all {l : List UInt8} {i j k : Nat} (ha : (pc l i j).all hexB = true) (h1 : i ≤ k)
    (h2 : k < j) (hk : k < l.length) : hexB l[k] = true := by
  have hlen : k - i < (pc l i j).length := by simp [pc]; omega
  have := List.all_eq_true.1 ha _ (List.getElem_mem hlen)
  simpa [pc, Nat.add_sub_cancel' h1] using this

theorem hex_fold_lt : ∀ (l : List UInt8) (a m : Nat), l.all hexB = true → a < 16 ^ m →
    l.foldl (fun a x => a * 16 + hexVB x) a < 16 ^ (m + l.length)
  | [], a, m, _, h => by simpa using h
  | x :: l, a, m, hl, h => by
    simp only [List.all_cons, Bool.and_eq_true] at hl
    have := hexVB_lt hl.1
    have h' : a * 16 + hexVB x < 16 ^ (m + 1) := by rw [Nat.pow_succ]; omega
    have := hex_fold_lt l _ (m + 1) hl.2 h'
    simp only [List.foldl_cons, List.length_cons]
    rw [show m + (l.length + 1) = m + 1 + l.length by omega]; exact this

/-- `parseNumV6` of the piece of `l` from `i` to `J`, on its bytes. -/
theorem hexL_pc {l : List UInt8} {x : List Char} {i J : Nat} (hJ : J ≤ l.length)
    (ex : pc l i J = enc x) :
    hexL x = if 0 < J - i ∧ J - i ≤ 4 ∧ (pc l i J).all hexB = true then
      some ((pc l i J).foldl (fun a x => a * 16 + hexVB x) 0) else none := by
  unfold hexL
  rw [ex, hex_enc_all]
  by_cases ha : x.all IpC.isHexDigit = true
  · obtain ⟨em, ef⟩ := hex_enc_map ha
    have el : x.length = J - i := by rw [← pc_length (i := i) hJ, ex, em, List.length_map]
    rw [el, ← ef 0]
    by_cases hc : 0 < J - i ∧ J - i ≤ 4
    · have hl : (enc x).all hexB = true := by rw [hex_enc_all]; exact ha
      have := hex_fold_lt (enc x) 0 0 hl (by decide)
      have hle : 16 ^ (0 + (enc x).length) ≤ 16 ^ 4 :=
        Nat.pow_le_pow_right (by decide) (by rw [← ex, pc_length hJ]; omega)
      have h3 : (enc x).foldl (fun n x => n * 16 + hexVB x) 0 ≤ 65535 := by omega
      simp only [hc.1, hc.2, ha, h3, and_self, ite_true]
    · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]
  · rw [ite_eq_right (by tauto), ite_eq_right (by tauto)]

/-- A first index at or after `i` that `p` accepts, or the length, exists. -/
theorem found_exists (p : UInt8 → Bool) (l : List UInt8) :
    ∀ i, i ≤ l.length → ∃ J, Found p l i J := by
  intro i hi
  induction hm : l.length - i generalizing i with
  | zero => exact ⟨i, le_refl _, hi, fun k hk h1 h2 => absurd h2 (by omega), fun hj => by omega⟩
  | succ m ih =>
    have hil : i < l.length := by omega
    by_cases hp : p l[i] = true
    · exact ⟨i, le_refl _, hi, fun k hk h1 h2 => absurd h2 (by omega), fun _ => hp⟩
    · obtain ⟨J, h1, h2, h3, h4⟩ := ih (i + 1) (by omega) (by omega)
      refine ⟨J, by omega, h2, fun k hk hk1 hk2 => ?_, h4⟩
      rcases Nat.eq_or_lt_of_le hk1 with e | e
      · subst e; simpa using hp
      · exact h3 k hk (by omega) hk2

/-- The hex digits the kernel reads from `i`, at most 5, end at `j`. The piece from `i` to the
first `:` (`J`) is a segment exactly when 1 to 4 of them end at a `:` or at the end, and then
`J = j`. -/
theorem seg_scan {l : List UInt8} {i j J : Nat} (hf : Found (· == (58 : UInt8)) l i J)
    (hij : i ≤ j) (hjl : j ≤ l.length) (ha : (pc l i j).all hexB = true)
    (hstop : ∀ h : j < l.length, j - i < 5 → hexB l[j] = false) :
    ((0 < j - i ∧ j - i ≤ 4 ∧ ∀ h : j < l.length, l[j] = 58) → J = j) ∧
    ((0 < J - i ∧ J - i ≤ 4 ∧ (pc l i J).all hexB = true) →
      (0 < j - i ∧ j - i ≤ 4 ∧ ∀ h : j < l.length, l[j] = 58)) := by
  obtain ⟨hiJ, hJl, hno, hyes⟩ := hf
  have lt_J : J < j → False := fun hJ => by
    have e := hyes (by omega)
    have := pc_all ha hiJ hJ (by omega)
    rw [beq_iff_eq] at e; rw [e, hexB_58] at this; exact absurd this (by decide)
  refine ⟨fun ⟨_, _, h58⟩ => ?_, fun ⟨h0, h4, hJa⟩ => ?_⟩
  · rcases Nat.lt_trichotomy j J with h | h | h
    · have := hno j (by omega) hij h
      rw [h58 (by omega)] at this; exact absurd this (by decide)
    · exact h.symm
    · exact (lt_J h).elim
  · have hjJ : j = J := by
      rcases Nat.lt_trichotomy j J with h | h | h
      · have e1 := pc_all hJa hij h (by omega)
        by_cases h5 : j - i < 5
        · rw [hstop (by omega) h5] at e1; exact absurd e1 (by decide)
        · omega
      · exact h
      · exact (lt_J h).elim
    subst hjJ
    exact ⟨h0, h4, fun h => by have := hyes h; rwa [beq_iff_eq] at this⟩

/-- The inner loop of the kernel's `parse_num_segs_v6`: from `j`, it reads hex digits while
fewer than 5 have been read from `i`, and stops at the end, at the fifth or at another byte. -/
theorem hex_scan_ok (s : Slice Std.U8) (i : Usize) :
    ∀ (j : Usize) (n : Std.U32) (r : Usize × Std.U32), i.val ≤ j.val → j.val ≤ s.val.length →
      j.val - i.val ≤ 5 → (pc (bs s) i.val j.val).all hexB = true →
      n.val = (pc (bs s) i.val j.val).foldl (fun a x => a * 16 + hexVB x) 0 →
      cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0_loop0 s i j n = ok r →
      i.val ≤ r.1.val ∧ r.1.val ≤ s.val.length ∧ r.1.val - i.val ≤ 5 ∧
        (pc (bs s) i.val r.1.val).all hexB = true ∧
        r.2.val = (pc (bs s) i.val r.1.val).foldl (fun a x => a * 16 + hexVB x) 0 ∧
        (∀ h : r.1.val < (bs s).length, r.1.val - i.val < 5 → hexB (bs s)[r.1.val] = false) := by
  intro j n r hij hjl h5 ha hn h
  induction hm : s.val.length - j.val generalizing j n with
  | zero =>
    rw [cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0_loop0.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt; omega
    · simp only [Result.ok.injEq] at h; subst h; dsimp only
      exact ⟨hij, hjl, h5, ha, hn, fun hl => by simp [bs] at hl; omega⟩
  | succ m ih =>
    rw [cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0_loop0.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt
      obtain ⟨i2, hi2, h1⟩ := bind_eq_ok h
      have e2 := usub_ok hi2
      split at h1
      · rename_i h5'; rw [UScalar.lt_equiv] at h5'
        obtain ⟨x, hx, h2⟩ := bind_eq_ok h1
        obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
        obtain ⟨d, hd, h3⟩ := bind_eq_ok h2
        have ed := hex_val_ok hd
        have hget : (bs s)[j.val]'(by simp [bs]; omega) = toU8 s.val[j.val] := by simp [bs]
        split at h3
        · rename_i hd16; rw [UScalar.lt_equiv] at hd16
          have hh : hexB (toU8 s.val[j.val]) = true := by
            by_contra hc; simp only [Bool.not_eq_true] at hc; rw [hc] at ed; simp at ed hd16; omega
          rw [ite_eq_left hh] at ed
          obtain ⟨i5, hi5, h4⟩ := bind_eq_ok h3
          obtain ⟨i6, hi6, h5⟩ := bind_eq_ok h4
          have ed6 := hex_val_ok hi6; rw [ite_eq_left hh] at ed6
          obtain ⟨n1, hn1, h6⟩ := bind_eq_ok h5
          obtain ⟨j1, hj1, h7⟩ := bind_eq_ok h6
          have ej1 := add1_eq_ok hj1
          have hp := pc_succ (l := bs s) hij (by simp [bs]; omega)
          refine ih j1 n1 (by omega) (by omega) (by simp at h5'; omega) ?_ ?_ h7 (by omega)
          · rw [ej1, hp, List.all_append, ha, hget]; simp [hh]
          · rw [ej1, hp, List.foldl_append, ← hn, uadd_ok hn1, umul_ok hi5, ed6, hget]; simp
        · rename_i hd16; rw [UScalar.lt_equiv] at hd16
          simp only [Result.ok.injEq] at h3; subst h3; dsimp only
          refine ⟨hij, hjl, h5, ha, hn, fun hl _ => ?_⟩
          rw [hget]
          by_contra hc; simp only [Bool.not_eq_false] at hc
          rw [ite_eq_left hc] at ed; have := hexVB_lt hc; simp at hd16; omega
      · rename_i h5'; rw [UScalar.lt_equiv] at h5'
        simp only [Result.ok.injEq] at h1; subst h1; dsimp only
        exact ⟨hij, hjl, h5, ha, hn, fun hl h5'' => by simp at h5'; omega⟩
    · rename_i hlt; rw [susize_lt_len] at hlt; omega

/-- `segs` appended, as base-`2^16` digits, to `acc`, which holds `k` segments; `none` above 8
segments. What the kernel's `parse_num_segs_v6` computes. -/
def segAcc (acc k : Nat) (o : Option (List Nat)) : Option (Nat × Nat) :=
  o.bind fun l => if k + l.length ≤ 8 then some (l.foldl (fun a x => a * 2 ^ 16 + x) acc, k + l.length)
    else none

theorem toU8_58 : toU8 58#u8 = 58 := rfl

theorem parse_num_segs_v6_loop_ok (s : Slice Std.U8) :
    ∀ (acc : Std.U128) (k i : Usize) (rest : List (List Char)) (o : Option (Std.U128 × Usize)),
      i.val ≤ s.val.length →
      rest.map enc = List.splitOnP (· == toU8 58#u8) ((bs s).drop i.val) →
      cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0 s acc k i false = ok o →
      o.map (fun p => (p.1.val, p.2.val)) = segAcc acc.val k.val (rest.mapM hexL) := by
  intro acc k i rest o hil er h
  obtain ⟨n, hm⟩ : ∃ n, s.val.length - i.val = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing acc k i rest o with
  | _ n ih =>
  rw [cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0.eq_1] at h
  simp only [Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨⟨j, nv⟩, hjn, h1⟩ := bind_eq_ok h
  obtain ⟨hij, hjl, h5, ha, hn, hstop⟩ := hex_scan_ok s i i 0#u32 (j, nv) (le_refl _) hil (by simp)
    (by simp [pc]) (by simp [pc]) hjn
  simp only at hij hjl h5 ha hn hstop
  simp only [uncurry_apply_pair] at h1
  clear h hjn
  have hlb : (bs s).length = s.val.length := by simp [bs]
  obtain ⟨J, hJ⟩ := found_exists (· == toU8 58#u8) (bs s) i.val (by omega)
  rw [splitOnP_found hJ] at er
  obtain ⟨x, r', rfl, ex, er'⟩ : ∃ x r', rest = x :: r' ∧ pc (bs s) i.val J = enc x ∧
      r'.map enc = (if J < (bs s).length
        then List.splitOnP (· == toU8 58#u8) ((bs s).drop (J + 1)) else []) := by
    match rest, er with
    | x :: r', er => rw [List.map_cons, List.cons.injEq] at er; exact ⟨x, r', rfl, er.1.symm, er.2⟩
  have hxL := hexL_pc (by have := hJ.2.1; omega) ex
  obtain ⟨sc1, sc2⟩ := seg_scan hJ hij (by omega) ha hstop
  rw [List.mapM_cons]
  have none_of : hexL x = none → o = none → o.map (fun p => (p.1.val, p.2.val)) =
      segAcc acc.val k.val (do let a ← hexL x; let l ← r'.mapM hexL; pure (a :: l)) := by
    intro hx ho; subst ho; rw [hx]; rfl
  have bad : ¬ (0 < j.val - i.val ∧ j.val - i.val ≤ 4 ∧
      ∀ h : j.val < (bs s).length, (bs s)[j.val] = 58) → hexL x = none := by
    intro hc; rw [hxL, ite_eq_right (fun hg => hc (sc2 hg))]
  have good : (0 < j.val - i.val ∧ j.val - i.val ≤ 4 ∧
      ∀ h : j.val < (bs s).length, (bs s)[j.val] = 58) → hexL x = some nv.val ∧
      r'.map enc = (if j.val < s.val.length
        then List.splitOnP (· == toU8 58#u8) ((bs s).drop (j.val + 1)) else []) := by
    intro hc
    have e := sc1 hc; subst e
    refine ⟨?_, by rw [er', hlb]⟩
    rw [hxL, ite_eq_left ⟨hc.1, hc.2.1, ha⟩, ← hn]
  by_cases hji : j = i
  · rw [ite_eq_left hji] at h1
    simp only [Result.ok.injEq] at h1
    have : j.val = i.val := by rw [hji]
    exact none_of (bad (by omega)) h1.symm
  rw [ite_eq_right hji] at h1
  have hji' : j.val ≠ i.val := fun e => hji (UScalar.eq_of_val_eq e)
  obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
  have e1 := usub_ok hi1
  by_cases h4 : i1 > 4#usize
  · rw [ite_eq_left h4] at h2
    rw [gt_iff_lt, UScalar.lt_equiv] at h4
    simp only [Result.ok.injEq] at h2
    exact none_of (bad (by simp at h4; omega)) h2.symm
  rw [ite_eq_right h4] at h2
  rw [gt_iff_lt, UScalar.lt_equiv] at h4; simp at h4
  by_cases hlt : j < s.len
  rotate_left
  -- The end of the slice.
  rw [ite_eq_right hlt] at h2
  rw [susize_lt_len] at hlt
  have a1 : 0 < j.val - i.val := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hij (Ne.symm hji'))
  have a2 : j.val - i.val ≤ 4 := by rw [← e1, Nat.add_sub_cancel]; exact h4
  have hc : 0 < j.val - i.val ∧ j.val - i.val ≤ 4 ∧
      ∀ h : j.val < (bs s).length, (bs s)[j.val] = 58 :=
    ⟨a1, a2, fun h => absurd h (by omega)⟩
  obtain ⟨hg, er''⟩ := good hc
  have hb := h2
  clear h2 hc
  rotate_left
  -- A byte after the digits.
  rw [ite_eq_left hlt] at h2
  rw [susize_lt_len] at hlt
  obtain ⟨b3, hb3, h3⟩ := bind_eq_ok h2
  obtain ⟨hix, rfl⟩ := sindex_eq_ok hb3
  have hget : (bs s)[j.val]'(by omega) = toU8 s.val[j.val] := by simp [bs]
  by_cases hne : (s.val[j.val] != 58#u8) = true
  · rw [ite_eq_left hne] at h3
    simp only [Result.ok.injEq] at h3
    refine none_of (bad fun ⟨_, _, h58⟩ => ?_) h3.symm
    have := h58 (by omega)
    rw [hget, ← toU8_58] at this
    exact (bne_iff_ne).1 hne (toU8_inj this)
  rw [ite_eq_right hne] at h3
  have hc : 0 < j.val - i.val ∧ j.val - i.val ≤ 4 ∧
      ∀ h : j.val < (bs s).length, (bs s)[j.val] = 58 := by
    have a1 : 0 < j.val - i.val := Nat.sub_pos_of_lt (Nat.lt_of_le_of_ne hij (Ne.symm hji'))
    have a2 : j.val - i.val ≤ 4 := by rw [← e1, Nat.add_sub_cancel]; exact h4
    refine ⟨a1, a2, fun _ => ?_⟩
    have : s.val[j.val] = 58#u8 := UScalar.eq_of_val_eq (by simpa using hne)
    rw [hget, this]; rfl
  obtain ⟨hg, er''⟩ := good hc
  have hb := h3
  clear h3 h2 hb3 hne hc
  all_goals
    rw [hg]
    simp only [Option.pure_def, Option.bind_eq_bind, Option.bind_some]
    by_cases hk : k >= 8#usize
    · rw [ite_eq_left hk] at hb
      simp only [Result.ok.injEq] at hb; subst hb
      rw [ge_iff_le, UScalar.le_equiv] at hk; simp at hk
      unfold segAcc
      cases (r'.mapM hexL) with
      | none => rfl
      | some l => simp; omega
    rw [ite_eq_right hk] at hb
    rw [ge_iff_le, UScalar.le_equiv] at hk; simp at hk
    obtain ⟨i4, hi4, h5⟩ := bind_eq_ok hb
    obtain ⟨i5, hi5, h6⟩ := bind_eq_ok h5
    obtain ⟨acc1, hacc1, h7⟩ := bind_eq_ok h6
    obtain ⟨k1, hk1, h8⟩ := bind_eq_ok h7
    have ea : acc1.val = acc.val * 2 ^ 16 + nv.val := by
      rw [uadd_ok hacc1, umul_ok hi4, ucast_val (by have := nv.hBounds; simp at this ⊢; omega) hi5]; rfl
    have ek := add1_eq_ok hk1
    clear hb h5 h6 h7
    by_cases hlt2 : j < s.len
    · rw [ite_eq_left hlt2] at h8
      rw [susize_lt_len] at hlt2
      rw [ite_eq_left hlt2] at er''
      obtain ⟨i6, hi6, h9⟩ := bind_eq_ok h8
      have e6 := add1_eq_ok hi6
      rw [← e6] at er''
      rw [ih _ (by omega) acc1 k1 i6 r' o (by omega) er'' h9 rfl]
      cases r'.mapM hexL with
      | none => rfl
      | some l =>
        show segAcc acc1.val k1.val (some l) = segAcc acc.val k.val (some (nv.val :: l))
        simp only [segAcc, Option.bind_some, List.length_cons, List.foldl_cons, ea, ek]
        split_ifs <;> first
          | (exfalso; omega)
          | rfl
          | (simp only [Option.some.injEq, Prod.mk.injEq, true_and]; omega)
    · rw [ite_eq_right hlt2] at h8
      rw [susize_lt_len] at hlt2
      rw [ite_eq_right hlt2] at er''
      simp only [List.map_eq_nil_iff] at er''; subst er''
      rw [cedar_common_kernel.ext.ipaddr.parse_num_segs_v6_loop0.eq_1] at h8
      simp only [↓reduceIte, Result.ok.injEq] at h8; subst h8
      show _ = Option.bind (some [nv.val]) _
      simp only [Option.bind_some, List.length_singleton, List.foldl_cons, List.foldl_nil]
      rw [ite_eq_left (by omega), Option.map_some, ea, ek]

/-- The kernel's `parse_num_segs_v6` is `parseNumSegsV6` (`IPAddr.lean:199`) on the values,
appended to `acc`. -/
theorem parse_num_segs_v6_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {acc : Std.U128} {k : Usize} (hk : k.val ≤ 8) {o : Option (Std.U128 × Usize)}
    (h : cedar_common_kernel.ext.ipaddr.parse_num_segs_v6 s acc k = ok o) :
    o.map (fun p => (p.1.val, p.2.val)) = segAcc acc.val k.val (segsNumL cs) := by
  unfold cedar_common_kernel.ext.ipaddr.parse_num_segs_v6 at h
  unfold segsNumL
  dsimp only at h
  split at h
  · rename_i h0
    simp only [Result.ok.injEq] at h; subst h
    have : s.val = [] := by have := congrArg UScalar.val h0; simpa using this
    have hc : cs = [] := enc_eq_nil.1 (by rw [← hs]; simp [bs, this])
    subst hc; simp [segAcc, hk]
  · rename_i h0
    have hne : cs ≠ [] := by
      rintro rfl
      apply h0; apply UScalar.eq_of_val_eq
      have : s.val.length = 0 := by simpa [bs] using congrArg List.length hs
      simpa using this
    rw [ite_eq_right hne]
    have er := splitOnP_enc_ascii ':' (toU8 58#u8) (by decide) rfl cs
    rw [← hs] at er
    exact parse_num_segs_v6_loop_ok s acc k 0#usize _ o (by simp) (by simpa using er.symm) h

theorem pad_loop_ok (z : Usize) :
    ∀ (a : Std.U128) (i : Usize) (r : Std.U128),
      cedar_common_kernel.ext.ipaddr.pad_segs_loop z a i = ok r →
      r.val = (List.replicate (z.val - i.val) 0).foldl (fun a x => a * 2 ^ 16 + x) a.val := by
  intro a i r h
  induction hm : z.val - i.val generalizing a i with
  | zero =>
    rw [cedar_common_kernel.ext.ipaddr.pad_segs_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt; omega
    · simp only [Result.ok.injEq] at h; subst h; rfl
  | succ m ih =>
    rw [cedar_common_kernel.ext.ipaddr.pad_segs_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt
      obtain ⟨a1, ha1, h1⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
      have e1 := add1_eq_ok hi1
      rw [ih a1 i1 h2 (by omega), List.replicate_succ, List.foldl_cons, umul_ok ha1]
      simp
    · rename_i hlt; rw [UScalar.lt_equiv] at hlt; omega

/-- The kernel's `pad_segs`: `z` zero segments appended. -/
theorem pad_segs_ok {acc : Std.U128} {k z : Usize} {r : Std.U128 × Usize}
    (h : cedar_common_kernel.ext.ipaddr.pad_segs acc k z = ok r) :
    r.1.val = (List.replicate z.val 0).foldl (fun a x => a * 2 ^ 16 + x) acc.val ∧
      r.2.val = k.val + z.val := by
  unfold cedar_common_kernel.ext.ipaddr.pad_segs at h
  obtain ⟨a, ha, h1⟩ := bind_eq_ok h
  obtain ⟨i, hi, h2⟩ := bind_eq_ok h1
  simp only [Result.ok.injEq] at h2; subst h2
  exact ⟨by simpa using pad_loop_ok z acc 0#usize a ha, uadd_ok hi⟩

/-! ### `find_dcolon` -/

/-- `p` is the first index at or after `i` where `::` starts, or the length of `l`. -/
def FoundD (l : List UInt8) (i p : Nat) : Prop :=
  i ≤ p ∧ p ≤ l.length ∧
    (∀ k (hk : k + 1 < l.length), i ≤ k → k < p → ¬ (l[k] = 58 ∧ l[k + 1] = 58)) ∧
    (∀ hp : p < l.length, ∃ hp1 : p + 1 < l.length, l[p] = 58 ∧ l[p + 1] = 58)

theorem dcP_ne_nil {α} [DecidableEq α] (sep : α) : ∀ (l acc : List α), dcP sep l acc ≠ []
  | x :: y :: r, acc => by
    unfold dcP
    split
    · simp
    · exact dcP_ne_nil sep (y :: r) (x :: acc)
  | [x], acc => by simp [dcP]
  | [], acc => by simp [dcP]
termination_by l => l.length

/-- The piece of `dcP` that starts at `i` ends at the index `FoundD` gives. -/
theorem dcP_found {l : List UInt8} :
    ∀ {i p : Nat} (acc : List UInt8), FoundD l i p →
      dcP (58 : UInt8) (l.drop i) acc = (acc.reverse ++ (l.take p).drop i) ::
        (if p < l.length then dcP (58 : UInt8) (l.drop (p + 2)) [] else []) := by
  intro i p acc h
  obtain ⟨hip, hpl, hno, hyes⟩ := h
  induction hm : p - i generalizing i acc with
  | zero =>
    have hi : i = p := by omega
    subst hi
    rw [List.drop_take_self, List.append_nil]
    split
    · rename_i hp
      obtain ⟨hp1, e1, e2⟩ := hyes hp
      rw [List.drop_eq_getElem_cons hp, List.drop_eq_getElem_cons hp1, e1, e2, dcP_sep_sep]
    · rename_i hp
      rw [List.drop_eq_nil_of_le (by omega)]; simp [dcP]
  | succ m ih =>
    have hil : i < l.length := by omega
    have ht : (l.take p).drop i = l[i] :: (l.take p).drop (i + 1) := by
      rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
    rw [ht]
    by_cases hx : l[i] = 58
    · by_cases hi1 : i + 1 < l.length
      · have hy : l[i + 1] ≠ 58 := fun e => hno i hi1 (by omega) (by omega) ⟨hx, e⟩
        rw [List.drop_eq_getElem_cons hil, List.drop_eq_getElem_cons hi1, hx, dcP_sep_ne hy,
          ← List.drop_eq_getElem_cons hi1,
          ih (i := i + 1) (58 :: acc) (by omega) (fun k hk h1 h2 => hno k hk (by omega) h2) (by omega)]
        simp
      · have hp : p = l.length := by omega
        subst hp
        have : l.drop i = [l[i]] := by
          rw [List.drop_eq_getElem_cons hil, List.drop_eq_nil_of_le (by omega)]
        have h2 : (l.take l.length).drop (i + 1) = [] := List.drop_eq_nil_of_le (by simp; omega)
        rw [this, h2]
        simp [dcP]
    · rw [List.drop_eq_getElem_cons hil, dcP_cons_ne hx,
        ih (i := i + 1) (l[i] :: acc) (by omega) (fun k hk h1 h2 => hno k hk (by omega) h2) (by omega)]
      simp

theorem find_dcolon_loop_ok (s : Slice Std.U8) (i : Nat) :
    ∀ (j r : Usize), i ≤ j.val → j.val ≤ s.val.length →
      (∀ k (hk : k + 1 < (bs s).length), i ≤ k → k < j.val →
        ¬ ((bs s)[k] = 58 ∧ (bs s)[k + 1] = 58)) →
      cedar_common_kernel.ext.util.find_dcolon_loop s j = ok r → FoundD (bs s) i r.val := by
  intro j r hij hjl hno h
  have hbl := bs_length s
  induction hm : s.val.length - j.val generalizing j with
  | zero =>
    rw [cedar_common_kernel.ext.util.find_dcolon_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt; omega
    · simp only [Result.ok.injEq] at h; subst h
      have : j.val = s.val.length := by omega
      refine ⟨by simp; omega, by simp [hbl], fun k hk h1 h2 => hno k hk h1 (by simp at h2; omega),
        fun hp => by simp [hbl] at hp⟩
  | succ m ih =>
    rw [cedar_common_kernel.ext.util.find_dcolon_loop.eq_1] at h
    split at h
    · rename_i hlt; rw [susize_lt_len] at hlt
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨hix, rfl⟩ := sindex_eq_ok hx
      have gx : (bs s)[j.val]'(by omega) = toU8 s.val[j.val] := by simp [bs]
      split at h1
      · rename_i hx58
        obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
        have e2 := add1_eq_ok hi2
        dsimp only at h2
        split at h2
        · rename_i hlt2; rw [susize_lt_len] at hlt2
          obtain ⟨y, hy, h3⟩ := bind_eq_ok h2
          obtain ⟨hiy, rfl⟩ := sindex_eq_ok hy
          have gy : (bs s)[j.val + 1]'(by omega) = toU8 s.val[i2.val] := by simp [bs, e2]
          split at h3
          · rename_i hy58
            simp only [Result.ok.injEq] at h3; subst h3
            refine ⟨hij, by omega, hno, fun hp => ⟨by omega, ?_, ?_⟩⟩
            · rw [gx, hx58]; rfl
            · rw [gy, hy58]; rfl
          · rename_i hy58
            refine ih i2 (by omega) (by omega) (fun k hk h1 h2 => ?_) h3 (by omega)
            rcases Nat.lt_or_ge k j.val with h4 | h4
            · exact hno k hk h1 h4
            · have : k = j.val := by omega
              subst this
              rintro ⟨-, e⟩; apply hy58; apply toU8_inj; rw [← gy, e]; rfl
        · rename_i hlt2; rw [susize_lt_len] at hlt2
          refine ih i2 (by omega) (by omega) (fun k hk h1 h2 => ?_) h2 (by omega)
          rcases Nat.lt_or_ge k j.val with h4 | h4
          · exact hno k hk h1 h4
          · omega
      · rename_i hx58
        obtain ⟨j1, hj1, h2⟩ := bind_eq_ok h1
        have e1 := add1_eq_ok hj1
        refine ih j1 (by omega) (by omega) (fun k hk h1 h2 => ?_) h2 (by omega)
        rcases Nat.lt_or_ge k j.val with h4 | h4
        · exact hno k hk h1 h4
        · have : k = j.val := by omega
          subst this
          rintro ⟨e, -⟩; apply hx58; apply toU8_inj; rw [← gx, e]; rfl
    · rename_i hlt; rw [susize_lt_len] at hlt; omega

/-- The kernel's `find_dcolon` (`util.rs`). -/
theorem find_dcolon_ok {s : Slice Std.U8} {i p : Usize} (hi : i.val ≤ s.val.length)
    (h : cedar_common_kernel.ext.util.find_dcolon s i = ok p) : FoundD (bs s) i.val p.val :=
  find_dcolon_loop_ok s i.val i p (Nat.le_refl _) hi (fun _ _ h1 h2 => absurd h2 (by omega)) h

/-- `dcP_found` for `find_dcolon`, with the pieces from `i` encoding `rest`. -/
theorem find_dcolon_pieces {s : Slice Std.U8} {i p : Usize} {rest : List (List Char)}
    (hi : i.val ≤ s.val.length) (h : cedar_common_kernel.ext.util.find_dcolon s i = ok p)
    (hr : rest.map enc = dcP (58 : UInt8) ((bs s).drop i.val) []) :
    p.val ≤ s.val.length ∧ (p.val < s.val.length → p.val + 1 < s.val.length) ∧
      ∃ x rest', rest = x :: rest' ∧ ((bs s).take p.val).drop i.val = enc x ∧
      rest'.map enc = (if p.val < s.val.length then dcP (58 : UInt8) ((bs s).drop (p.val + 2)) [] else []) := by
  have hf := find_dcolon_ok hi h
  have hbl := bs_length s
  have hp1 : p.val < s.val.length → p.val + 1 < s.val.length := fun hp =>
    by obtain ⟨hh, -⟩ := hf.2.2.2 (by omega); omega
  rw [dcP_found [] hf, hbl] at hr
  refine ⟨by have := hf.2.1; omega, hp1, ?_⟩
  match rest, hr with
  | x :: rest', hr =>
    rw [List.map_cons, List.cons.injEq] at hr
    exact ⟨x, rest', rfl, by simpa using hr.1.symm, hr.2⟩

theorem foldl_seg_append (a b : List Nat) (acc : Nat) :
    (a ++ b).foldl (fun a x => a * 2 ^ 16 + x) acc =
      b.foldl (fun a x => a * 2 ^ 16 + x) (a.foldl (fun a x => a * 2 ^ 16 + x) acc) := List.foldl_append

/-- The kernel's `parse_segs_v6` is `parseSegsV6` (`IPAddr.lean:204`) on the value. -/
theorem parse_segs_v6_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs)
    {o : Option Std.U128} (h : cedar_common_kernel.ext.ipaddr.parse_segs_v6 s = ok o) :
    o.map (·.val) = segsV6L cs := by
  unfold cedar_common_kernel.ext.ipaddr.parse_segs_v6 at h
  unfold segsV6L
  have ed : (dcP ':' cs []).map enc = dcP (58 : UInt8) ((bs s).drop (0#usize).val) [] := by
    rw [hs, ← dcP_enc]; rfl
  obtain ⟨p, hp, h1⟩ := bind_eq_ok h
  obtain ⟨hpl, hp1, x, rest, hL, ex, er⟩ := find_dcolon_pieces (by simp) hp ed
  rw [hL]
  clear h hp
  dsimp only at h1
  split at h1
  · rename_i c; have c' : p.val = s.val.length := by simpa using congrArg UScalar.val c
    rw [ite_eq_right (by omega)] at er
    simp only [List.map_eq_nil_iff] at er; subst er
    have hx : bs s = enc x := by rw [← ex]; simp [c', bs]
    obtain ⟨r, hr, h2⟩ := bind_eq_ok h1
    have q := parse_num_segs_v6_rel hx (by simp) hr
    simp only [segs6P]
    cases hn : segsNumL x with
    | none =>
      rw [hn] at q; cases r with
      | none => simp only [Result.ok.injEq] at h2; subst h2; rfl
      | some _ => simp [segAcc] at q
    | some l =>
      rw [hn] at q
      cases r with
      | none =>
        simp only [Result.ok.injEq] at h2; subst h2
        simp only [segAcc, Option.bind_some, show (0#u128).val = 0 from rfl,
          show (0#usize).val = 0 from rfl, Nat.zero_add] at q
        split at q
        · simp at q
        · simp only [Option.bind_some]; rw [ite_eq_right (by omega)]; rfl
      | some r =>
        obtain ⟨ra, rb⟩ := r
        simp only [segAcc, Option.bind_some, show (0#u128).val = 0 from rfl,
          show (0#usize).val = 0 from rfl, Nat.zero_add] at q
        split at q
        swap; · simp at q
        simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at q
        change (if rb = 8#usize then ok (some ra) else ok none) = ok o at h2
        simp only [Option.bind_some]
        split at h2
        · rename_i c8
          have c8' : rb.val = 8 := by simpa using congrArg UScalar.val c8
          simp only [Result.ok.injEq] at h2; subst h2
          rw [ite_eq_left (by omega)]
          simp [q.1, bval]
        · rename_i c8
          have c8' : rb.val ≠ 8 := fun e => c8 (UScalar.eq_of_val_eq (by simpa using e))
          simp only [Result.ok.injEq] at h2; subst h2
          rw [ite_eq_right (by omega)]; rfl
  rename_i c; have c' : p.val ≠ s.val.length := fun e => c (UScalar.eq_of_val_eq (by simpa using e))
  have hp1' := hp1 (by omega)
  rw [ite_eq_left (by omega)] at er
  obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
  have e2 := uadd_ok hi2
  simp only [show (2#usize).val = 2 from rfl] at e2
  rw [← e2] at er
  obtain ⟨p2, hp2, h3⟩ := bind_eq_ok h2
  obtain ⟨hpl2, -, y, rest2, rfl, ey, er2⟩ := find_dcolon_pieces (by omega) hp2 er
  clear h1 h2 hp2
  split at h3
  · rename_i c2
    have c2' : p2.val ≠ s.val.length := fun e => (bne_iff_ne).1 c2 (UScalar.eq_of_val_eq (by simpa using e))
    simp only [Result.ok.injEq] at h3; subst h3
    rw [ite_eq_left (by omega)] at er2
    cases rest2 with
    | nil =>
      have := dcP_ne_nil (58 : UInt8) ((bs s).drop (p2.val + 2)) []
      simp at er2
      exact absurd er2 (dcP_ne_nil _ _ _)
    | cons z t => rfl
  rename_i c2; have c2' : p2.val = s.val.length := by simpa using c2
  rw [ite_eq_right (by omega)] at er2
  simp only [List.map_eq_nil_iff] at er2; subst er2
  obtain ⟨s1, hs1, h4⟩ := bind_eq_ok h3
  obtain ⟨s2, hs2, h5⟩ := bind_eq_ok h4
  have b1 : bs s1 = enc x := by rw [(bs_sub hs1).2.2, ← ex]
  have b2 : bs s2 = enc y := by rw [(bs_sub hs2).2.2, ← ey, c2', Slice.len_val, e2]
  clear h3 h4 hs1 hs2
  simp only [segs6P]
  obtain ⟨r1, hr1, h6⟩ := bind_eq_ok h5
  have q1 := parse_num_segs_v6_rel b1 (by simp) hr1
  simp only [show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl] at q1
  cases hn1 : segsNumL x with
  | none =>
    rw [hn1] at q1
    cases r1 with
    | none => simp only [Result.ok.injEq] at h6; subst h6; rfl
    | some _ => simp [segAcc] at q1
  | some a =>
  rw [hn1] at q1
  simp only [Option.bind_some]
  cases r1 with
  | none =>
    simp only [Result.ok.injEq] at h6; subst h6
    simp only [segAcc, Option.bind_some, Nat.zero_add] at q1
    split at q1
    · simp at q1
    · cases segsNumL y with
      | none => rfl
      | some b => simp only [Option.bind_some]; rw [ite_eq_right (by omega)]; rfl
  | some r1 =>
  obtain ⟨ra1, rb1⟩ := r1
  simp only [segAcc, Option.bind_some, Nat.zero_add] at q1
  split at q1
  swap; · simp at q1
  rename_i ha8
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at q1
  simp only at h6
  obtain ⟨r2, hr2, h7⟩ := bind_eq_ok h6
  have q2 := parse_num_segs_v6_rel b2 (by simp) hr2
  simp only [show (0#u128).val = 0 from rfl, show (0#usize).val = 0 from rfl] at q2
  cases hn2 : segsNumL y with
  | none =>
    rw [hn2] at q2
    cases r2 with
    | none => simp only [Result.ok.injEq] at h7; subst h7; rfl
    | some _ => simp [segAcc] at q2
  | some b =>
  rw [hn2] at q2
  simp only [Option.bind_some]
  cases r2 with
  | none =>
    simp only [Result.ok.injEq] at h7; subst h7
    simp only [segAcc, Option.bind_some, Nat.zero_add] at q2
    split at q2
    · simp at q2
    · rw [ite_eq_right (by omega)]; rfl
  | some r2 =>
  obtain ⟨ra2, rb2⟩ := r2
  simp only [segAcc, Option.bind_some, Nat.zero_add] at q2
  split at q2
  swap; · simp at q2
  rename_i hb8
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at q2
  change (if rb1 < 8#usize then (do
      let i8 ← 8#usize - rb1
      if rb2 < i8 then (do
        let i9 ← rb1 + rb2
        let i10 ← 8#usize - i9
        let (i11, i12) ← cedar_common_kernel.ext.ipaddr.pad_segs ra1 rb1 i10
        let o2 ← cedar_common_kernel.ext.ipaddr.parse_num_segs_v6 s2 i11 i12
        match o2 with
        | none => ok none
        | some r => let (i13, _) := r; ok (some i13))
      else ok none)
    else ok none) = ok o at h7
  clear h5 h6 hr1 hr2
  split at h7
  swap
  · rename_i c3; rw [UScalar.lt_equiv] at c3
    simp only [Result.ok.injEq] at h7; subst h7
    rw [ite_eq_right (by simp at c3; omega)]; rfl
  rename_i c3; rw [UScalar.lt_equiv] at c3; simp at c3
  obtain ⟨i8, hi8, h8⟩ := bind_eq_ok h7
  have e8 := usub_ok hi8
  simp only [show (8#usize).val = 8 from rfl] at e8
  split at h8
  swap
  · rename_i c4; rw [UScalar.lt_equiv] at c4
    simp only [Result.ok.injEq] at h8; subst h8
    rw [ite_eq_right (by omega)]; rfl
  rename_i c4; rw [UScalar.lt_equiv] at c4
  rw [ite_eq_left (by omega)]
  obtain ⟨i9, hi9, h9⟩ := bind_eq_ok h8
  have e9 := uadd_ok hi9
  obtain ⟨i10, hi10, h10⟩ := bind_eq_ok h9
  have e10 := usub_ok hi10
  simp only [show (8#usize).val = 8 from rfl] at e10
  obtain ⟨zz, hzz, h11⟩ := bind_eq_ok h10
  obtain ⟨za, zb⟩ := zz
  obtain ⟨pz1, pz2⟩ := pad_segs_ok hzz
  simp only at h11 pz1 pz2
  obtain ⟨r3, hr3, h12⟩ := bind_eq_ok h11
  have q3 := parse_num_segs_v6_rel b2 (by omega) hr3
  rw [hn2] at q3
  simp only [segAcc, Option.bind_some] at q3
  rw [ite_eq_left (by omega)] at q3
  cases r3 with
  | none => simp at q3
  | some r3 =>
  obtain ⟨ra3, rb3⟩ := r3
  simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at q3
  change ok (some ra3) = ok o at h12
  simp only [Result.ok.injEq] at h12; subst h12
  simp only [Option.map_some, Option.bind_some, List.length_append, List.length_replicate]
  rw [ite_eq_left (by omega)]
  simp only [Option.some.injEq, bval]
  rw [q3.1, pz1, q1.1, List.foldl_append, List.foldl_append]
  congr 3
  omega

/-- The kernel's `parse_ipv6_net` at the first `/` is `parseIPv6Net` (`IPAddr.lean:221`). -/
theorem parse_ipv6_net_rel {s : Slice Std.U8} {cs : List Char} (hs : bs s = enc cs) {j : Usize}
    (hj : cedar_common_kernel.ext.util.find s 0#usize 47#u8 = ok j)
    {o : Option cedar_common_kernel.ext.ipaddr.IpNet}
    (h : cedar_common_kernel.ext.ipaddr.parse_ipv6_net s j = ok o) :
    o.map absIp = (v6NetL cs).map fun q => (false, q.1, preOf 128 q.2) := by
  unfold cedar_common_kernel.ext.ipaddr.parse_ipv6_net at h
  obtain ⟨hjl, x, rest, hL, ex, er⟩ := find_pieces hs '/' (c := 47#u8) (by decide) rfl hj
  unfold v6NetL
  rw [hL]
  simp only
  clear hj
  obtain ⟨op, hop, h2⟩ := bind_eq_ok h
  have rp := net_prefix_rel hjl er (by decide) hop
  simp only [show (128#u64).val = 128 from rfl, show (3#usize).val = 3 from rfl] at rp
  cases op with
  | none =>
    simp only [Result.ok.injEq] at h2; subst h2
    simp [← rp]
  | some pre =>
  obtain ⟨v, hv, h3⟩ := bind_eq_ok h2
  have e : bs v = enc x := by rw [(bs_sub hv).2.2, ← ex]; simp
  obtain ⟨o1, ho1, h4⟩ := bind_eq_ok h3
  have r1 := parse_segs_v6_rel e ho1
  simp only [Option.map_some] at rp
  cases o1 with
  | none =>
    simp only [Result.ok.injEq] at h4; subst h4
    simp [← rp, ← r1]
  | some a =>
  obtain ⟨o2, ho2, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq] at h5; subst h5
  have r2 := prefix_of_nat_ok (by decide) ho2
  simp only [show (128#u64).val = 128 from rfl] at r2
  simp only [Option.map_some] at r1
  simp [← rp, ← r1, absIp, r2]

/-- The kernel's `ip` of `b[o..q]` is Cedar's `IPAddr.ip` (`IPAddr.lean:237`): when the bytes of
`b[o..q]` are those of `str` and it returns `ok w`, `w` and `IPAddr.ip str` have the same
version, address and prefix. -/
theorem ip_rel {b : Slice Std.U8} {o q : Usize} {str : String}
    (hv : (b.val.slice o.val q.val).map toU8 = str.toUTF8.data.toList)
    {w : Option cedar_common_kernel.ext.ipaddr.IpNet} (h : cedar_common_kernel.ext.ipaddr.ip b o q = ok w) :
    w.map absIp = (IPAddr.ip str).map absIP := by
  rw [ip_eq_L]
  unfold cedar_common_kernel.ext.ipaddr.ip at h
  obtain ⟨s, hsl, h0⟩ := bind_eq_ok h
  have hs := entry_rel hv hsl
  clear h hv hsl
  generalize str.toList = cs at hs
  unfold ipL
  obtain ⟨j, hj, h2⟩ := bind_eq_ok h0
  obtain ⟨o1, ho1, h1⟩ := bind_eq_ok h2
  have r1 := parse_ipv4_net_rel hs hj ho1
  cases o1 with
  | none =>
    have : v4NetL cs = none := by
      cases e : v4NetL cs with
      | none => rfl
      | some q => rw [e] at r1; simp at r1
    rw [this]
    exact parse_ipv6_net_rel hs hj h1
  | some n =>
    simp only [Result.ok.injEq] at h1; subst h1
    cases e : v4NetL cs with
    | none => rw [e] at r1; simp at r1
    | some q => rw [e] at r1; simpa using r1

/-- The parser's `IpNet` and Cedar's `IPNet` have the same version, address and prefix. -/
def RIp (n : cedar_common_kernel.ext.ipaddr.IpNet) (n' : Cedar.Spec.Ext.IPAddr.IPNet) : Prop := absIp n = absIP n'

theorem prefix_to_u8_rel {w : Nat} {p : Option Std.U8} {p' : Cedar.Spec.Ext.IPAddr.IPNetPrefix w}
    (hp : p.map (·.val) = p'.map BitVec.toNat) {d : Std.U8} (hd : d.val = 2 ^ w) {r}
    (h : cedar_common_kernel.ext.ipaddr.prefix_to_u8 p d = ok r) :
    toU8 r = (Cedar.Spec.Ext.IPAddr.IPNetPrefix.toNat p').toUInt8 := by
  unfold cedar_common_kernel.ext.ipaddr.prefix_to_u8 at h
  apply UInt8.toBitVec_inj.mp
  apply BitVec.eq_of_toNat_eq
  cases p <;> cases p' <;> simp only [Option.map_none, Option.map_some, reduceCtorEq,
    Option.some.injEq] at hp <;> simp only [Result.ok.injEq] at h <;> subst h
  · simp only [toU8, Cedar.Spec.Ext.IPAddr.IPNetPrefix.toNat, Cedar.Spec.Ext.IPAddr.ADDR_SIZE]
    rw [← hd, UScalar.bv_toNat]
    have := d.hBounds; simp at this ⊢
  · rename_i x y
    simp only [toU8, Cedar.Spec.Ext.IPAddr.IPNetPrefix.toNat]
    rw [← hp, UScalar.bv_toNat]
    have := x.hBounds; simp at this ⊢

/-- `ip_fields` is `ipFields`. -/
theorem ip_fields_rel {n : cedar_common_kernel.ext.ipaddr.IpNet} {n' : Cedar.Spec.IPAddr} (hn : RIp n n')
    {r} (h : cedar_common_kernel.ext.ipaddr.ip_fields n = ok r) :
    r.1 = (Cedarx.Packed.ipFields n').1 ∧ toU8 r.2.1 = (Cedarx.Packed.ipFields n').2.1 ∧
      r.2.2.1.bv = (Cedarx.Packed.ipFields n').2.2.1.toBitVec ∧
      r.2.2.2.bv = (Cedarx.Packed.ipFields n').2.2.2.toBitVec := by
  unfold cedar_common_kernel.ext.ipaddr.ip_fields at h
  cases n <;> cases n' <;> simp only [RIp, absIp, absIP, Prod.mk.injEq, 
    false_and, Bool.true_eq_false, Bool.false_eq_true] at hn
  · rename_i c c'
    obtain ⟨_, ha, hp⟩ := hn
    simp only [lift, Std.bind_ok] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h; subst h
    refine ⟨rfl, prefix_to_u8_rel hp rfl hi, rfl, ?_⟩
    apply BitVec.eq_of_toNat_eq
    simp [UScalar.bv_toNat, Cedarx.Packed.ipFields, ha]
  · rename_i c c'
    obtain ⟨_, ha, hp⟩ := hn
    simp only [lift, Std.bind_ok] at h
    obtain ⟨i, hi, h⟩ := bind_eq_ok h
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h; subst h
    have e1 := (ok_of_spec (UScalar.ShiftRight_IScalar_spec c.addr 64#i32 (by decide) (by decide)) hi1).2
    refine ⟨rfl, prefix_to_u8_rel hp rfl hi, ?_, ?_⟩
    · apply BitVec.eq_of_toNat_eq
      have e2 := congrArg BitVec.toNat e1
      simp only [BitVec.toNat_ushiftRight, UScalar.bv_toNat] at e2
      simp [UScalar.bv_toNat, Cedarx.Packed.ipFields, ← ha, e2]
    · apply BitVec.eq_of_toNat_eq
      simp [UScalar.bv_toNat, Cedarx.Packed.ipFields, ha]

end CommonProofs
