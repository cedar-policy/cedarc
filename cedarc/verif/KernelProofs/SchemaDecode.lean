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

import KernelProofs.Read
import KernelProofs.WireLinks
import KernelProofs.Assemble
import CedarcSpec.Exec.SchemaDecode

/-!
# The decoder of the compiled schema

Refinement of `kernel/src/schema_decode.rs` against `CedarcSpec/Exec/SchemaDecode.lean`, with
`action_order` (`schema_check.rs`) against `actionOrder` (`SchemaCheck.lean:309`) and
`eid_ok` (`schema_tables.rs`) against `eidOk` (`CedarxSpec/Exec/SchemaTables.lean:81`).

`dec_name` reads bytes where `decName` (`CedarxSpec/Exec/Arena.lean:249`) reads characters.
`decB` is the byte loop in Lean: `dec_name_loop_ok` relates the Rust loop to it, and `decB_enc`
relates it on the UTF-8 bytes of a character list to `decName.go`, which is private to
`CedarxSpec.Exec.Arena` (named here with `go%`). The bytes `:` and `/` are one-byte
characters, and no other character has them in its encoding (`utf8EncodeChar_mem_ascii`).

The readers of `SchemaDecode.lean` are private; `sd% f` names `f` and `sd_unfold f` unfolds it.
-/

open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec
open Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace KernelProofs

open Lean Elab Meta in
private def sdN (i : Lean.Name) : Lean.Name :=
  (Lean.Name.mkNum `_private.CedarcSpec.Exec.SchemaDecode 0) ++ `Cedarc.Schema ++ i

open Lean Elab Meta in
elab "sd%" i:ident : term => return mkConst (sdN i.getId)

open Lean Elab Tactic in
elab "sd_unfold" i:ident : tactic => do
  evalTactic (← `(tactic| unfold $(mkIdent (sdN i.getId)):ident))

open Lean Elab Meta in
private def goN : Lean.Name :=
  (Lean.Name.mkNum `_private.CedarxSpec.Exec.Arena 0) ++ `Cedarx.Packed.decName.go

open Lean Elab Meta in
elab "go%" : term => return mkConst goN

open Lean Elab Tactic in
elab "go_rw" : tactic => do evalTactic (← `(tactic| rw [$(mkIdent (goN ++ `eq_def)):ident]))

/-! ### Names -/

/-- The loop of `dec_name` on bytes: the current component and the components before. -/
def decB : List UInt8 → List UInt8 → List (List UInt8) → Option (List UInt8 × List (List UInt8))
  | [], cur, acc => some (cur, acc)
  | 58 :: 58 :: r, cur, acc => decB r (cur ++ [58]) acc
  | 58 :: 47 :: r, cur, acc => decB r [] (acc ++ [cur])
  | 58 :: _, _, _ => none
  | x :: r, cur, acc => decB r (cur ++ [x]) acc

theorem decB_other {x : UInt8} (hx : x ≠ 58) (r cur acc) :
    decB (x :: r) cur acc = decB r (cur ++ [x]) acc := by
  rw [decB.eq_def]; split <;> simp_all

theorem decB_nosep : ∀ (l : List UInt8), (∀ x ∈ l, x ≠ 58) → ∀ r cur acc,
    decB (l ++ r) cur acc = decB r (cur ++ l) acc
  | [], _, r, cur, acc => by simp
  | x :: l, h, r, cur, acc => by
    rw [List.cons_append, decB_other (h x (by simp)), decB_nosep l (fun y hy => h y (by simp [hy]))]
    simp

theorem char_of_byte {c : Char} {a : UInt8} (ha : a.toNat < 128) (h : a ∈ String.utf8EncodeChar c)
    (d : Char) (hd : d.toNat = a.toNat) : c = d := by
  have := (utf8EncodeChar_mem_ascii ha h).2
  exact Char.ext (UInt32.toNat_inj.mp (by
    have e1 : c.val.toNat = c.toNat := rfl
    have e2 : d.val.toNat = d.toNat := rfl
    omega))

theorem char_enc_ne_colon {c : Char} (hc : c ≠ ':') : ∀ x ∈ String.utf8EncodeChar c, x ≠ 58 := by
  intro x hx e
  subst e
  exact hc (char_of_byte (by decide) hx ':' rfl)

theorem char_enc_head {c : Char} : ∃ x t, String.utf8EncodeChar c = x :: t := by
  cases h : String.utf8EncodeChar c with
  | nil => exact absurd h (String.utf8EncodeChar_ne_nil)
  | cons x t => exact ⟨x, t, rfl⟩

theorem decB_enc : ∀ (n : Nat) (cs cur' : List Char) (acc' : List String) r, cs.length < n →
    decB (enc cs) (enc cur'.reverse) (acc'.reverse.map (enc ·.toList)) = some r →
    ∃ n', (go%) cs cur' acc' = some n' ∧ r = (enc n'.id.toList, n'.path.map (enc ·.toList)) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro cs cur' acc' r hn h
    match cs with
    | [] =>
      simp only [enc_nil, decB, Option.some.injEq] at h
      subst h
      refine ⟨_, by go_rw, ?_⟩
      simp [String.toList_ofList]
    | c :: rest =>
      by_cases hc : c = ':'
      · subst hc
        match rest with
        | [] => simp [decB, String.utf8EncodeChar] at h
        | c2 :: rest2 =>
          by_cases h2 : c2 = ':'
          · subst h2
            have e : (go%) (':' :: ':' :: rest2) cur' acc' = (go%) rest2 (':' :: cur') acc' := by
              go_rw; rfl
            rw [e]
            have h' : decB (enc rest2) (enc (':' :: cur').reverse) (acc'.reverse.map (enc ·.toList)) =
                some r := by
              simpa [decB, String.utf8EncodeChar] using h
            exact ih rest2 _ acc' r (by simp at hn; omega) h'
          · by_cases h3 : c2 = '/'
            · subst h3
              have e : (go%) (':' :: '/' :: rest2) cur' acc' =
                  (go%) rest2 [] (String.ofList cur'.reverse :: acc') := by
                go_rw; rfl
              rw [e]
              have h' : decB (enc rest2) (enc ([] : List Char).reverse)
                  ((String.ofList cur'.reverse :: acc').reverse.map (enc ·.toList)) = some r := by
                simpa [decB, String.utf8EncodeChar, String.toList_ofList] using h
              exact ih rest2 _ _ r (by simp at hn; omega) h'
            · exfalso
              obtain ⟨x, t, hxt⟩ := char_enc_head (c := c2)
              simp only [enc_cons, hxt, List.cons_append] at h
              have hx : x ∈ String.utf8EncodeChar c2 := by rw [hxt]; simp
              have h58 : x ≠ 58 := fun e => h2 (char_of_byte (by decide) (e ▸ hx) ':' rfl)
              have h47 : x ≠ 47 := fun e => h3 (char_of_byte (by decide) (e ▸ hx) '/' rfl)
              simp [String.utf8EncodeChar, decB, h58, h47] at h
      · have e : (go%) (c :: rest) cur' acc' = (go%) rest (c :: cur') acc' := by
          go_rw; split <;> simp_all
        rw [e]
        rw [enc_cons, decB_nosep _ (char_enc_ne_colon hc)] at h
        have h' : decB (enc rest) (enc (c :: cur').reverse) (acc'.reverse.map (enc ·.toList)) =
            some r := by simpa using h
        exact ih rest _ acc' r (by simp at hn; omega) h'

/-- The bytes of a vector (`CommonProofs.bs` is the bytes of a slice). -/
abbrev vbs (v : alloc.vec.Vec Std.U8) : List UInt8 := v.val.map toU8

theorem bs_drop_cons {s : alloc.vec.Vec Std.U8} {i : Nat} (hi : i < s.val.length) :
    (vbs s).drop i = toU8 s.val[i] :: (vbs s).drop (i + 1) := by
  simp only [vbs]
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp

theorem toU8_eq_of {x y : Std.U8} (h : x = y) : toU8 x = toU8 y := h ▸ rfl

theorem toU8_ne_of {x y : Std.U8} (h : ¬ x = y) : toU8 x ≠ toU8 y := fun e => h (toU8_inj e)

theorem dec_name_loop_ok (s : alloc.vec.Vec Std.U8) : ∀ (n : Nat) (cur : alloc.vec.Vec Std.U8)
    (acc : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) r, s.val.length - i.val < n →
    i.val ≤ s.val.length →
    cedarc_kernel.schema_decode.dec_name_loop s cur acc i = ok (some r) →
    decB ((vbs s).drop i.val) (vbs cur) (acc.val.map vbs) = some (vbs r.id, r.path.val.map vbs) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro cur acc i r hn hi h
    rw [cedarc_kernel.schema_decode.dec_name_loop.eq_1] at h
    dsimp only at h
    split at h
    · rename_i hlt
      have hlt' : i.val < s.val.length := hlt
      obtain ⟨x, hx, h⟩ := bind_eq_ok h
      obtain ⟨_, rfl⟩ := index_eq_ok hx
      rw [bs_drop_cons hlt']
      split at h
      · rename_i h58
        have e58 : toU8 s.val[i.val] = 58 := toU8_eq_of h58
        rw [e58]
        obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
        have e4 := usub_ok hi4; simp only [len_val] at e4
        -- the two `:/` tests of the Rust code, at `s.len() - i > 1`
        have slash : ∀ (i5 : Usize), i5.val = i.val + 1 → i.val + 1 < s.val.length →
            (∀ i9 h', s.val[i5.val]'h' = i9 → i9 = 47#u8 → ∀ acc1 (i10 : Usize), acc.push cur = ok acc1 →
              i10.val = i.val + 2 → cedarc_kernel.schema_decode.dec_name_loop s
                (alloc.vec.Vec.new Std.U8) acc1 i10 = ok (some r) →
              decB (58 :: (vbs s).drop (i.val + 1)) (vbs cur) (acc.val.map vbs) =
                some (vbs r.id, r.path.val.map vbs)) := by
          intro i5 e5 h1 i9 h' e9 h47 acc1 i10 ha e10 h
          have e47 : toU8 s.val[i.val + 1] = 47 := by
            have := toU8_eq_of h47; rw [← e9] at this; simp only [e5] at this; exact this
          rw [bs_drop_cons h1, e47]
          have := ih _ acc1 i10 r (by omega) (by omega) h
          simp only [decB, push_eq_ok ha, List.map_append, List.map_cons, List.map_nil] at this ⊢
          rw [show i.val + 1 + 1 = i10.val by omega]
          simpa [vbs] using this
        split at h
        · rename_i g4
          have g4' : 1 < i4.val := g4
          obtain ⟨i5, hi5, h⟩ := bind_eq_ok h
          have e5 := add1_eq_ok hi5
          obtain ⟨y, hy, h⟩ := bind_eq_ok h
          obtain ⟨hl5, rfl⟩ := index_eq_ok hy
          split at h
          · rename_i h58'
            have e58' : toU8 s.val[i.val + 1] = 58 := by
              have := toU8_eq_of h58'; simp only [e5] at this; exact this
            obtain ⟨cur1, hc1, h⟩ := bind_eq_ok h
            obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
            have e7 : i7.val = i.val + 2 := by have := uadd_ok hi7; simpa using this
            rw [bs_drop_cons (by omega), e58']
            have := ih cur1 acc i7 r (by omega) (by omega) h
            simp only [decB]
            rw [show i.val + 1 + 1 = i7.val by omega]
            have t58 : toU8 58#u8 = 58 := rfl
            simpa [vbs, push_eq_ok hc1, t58] using this
          · obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
            split at h
            · obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
              obtain ⟨_, rfl⟩ := index_eq_ok hi9
              split at h
              · rename_i h47
                obtain ⟨acc1, ha1, h⟩ := bind_eq_ok h
                obtain ⟨i10, hi10, h⟩ := bind_eq_ok h
                have e10 : i10.val = i.val + 2 := by have := uadd_ok hi10; simpa using this
                exact slash i5 e5 (by omega) _ _ rfl h47 acc1 i10 ha1 e10 h
              · simp at h
            · simp at h
        · obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
          have e6 := usub_ok hi6; simp only [len_val] at e6
          split at h
          · rename_i g6
            have g6' : 1 < i6.val := g6
            obtain ⟨i7, hi7, h⟩ := bind_eq_ok h
            have e7 := add1_eq_ok hi7
            obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hi8
            split at h
            · rename_i h47
              obtain ⟨acc1, ha1, h⟩ := bind_eq_ok h
              obtain ⟨i9, hi9, h⟩ := bind_eq_ok h
              have e9 : i9.val = i.val + 2 := by have := uadd_ok hi9; simpa using this
              exact slash i7 e7 (by omega) _ _ rfl h47 acc1 i9 ha1 e9 h
            · simp at h
          · simp at h
      · rename_i h58
        obtain ⟨cur1, hc1, h⟩ := bind_eq_ok h
        obtain ⟨i3, hi3, h⟩ := bind_eq_ok h
        have e3 := add1_eq_ok hi3
        rw [decB_other (toU8_ne_of h58)]
        have := ih cur1 acc i3 r (by omega) (by omega) h
        rw [e3] at this
        simpa [vbs, push_eq_ok hc1] using this
    · rename_i hge
      have hge' : ¬ i.val < s.val.length := hge
      simp only [rc_new_bind, Result.ok.injEq, Option.some.injEq] at h
      subst h
      rw [List.drop_eq_nil_of_le (by simp [vbs]; omega)]
      rfl

theorem forall₂_of_map_eq {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l : List α} {l' : List β}, l.map f = l'.map g → List.Forall₂ (fun a b => f a = g b) l l'
  | [], [], _ => .nil
  | a :: l, b :: l', h => by
    simp only [List.map_cons, List.cons.injEq] at h
    exact .cons h.1 (forall₂_of_map_eq h.2)
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h

theorem dec_name_rel {s : alloc.vec.Vec Std.U8} {str : String} (hs : RStr s str) {r : cedarc_kernel.types.Name}
    (h : cedarc_kernel.schema_decode.dec_name s = ok (some r)) :
    ∃ n', Cedarx.Packed.decName str = some n' ∧ RName r n' := by
  have h1 := dec_name_loop_ok s (s.val.length + 1) _ _ 0#usize r (by simp) (by simp) h
  have e0 : vbs (alloc.vec.Vec.new Std.U8) = [] := rfl
  rw [e0] at h1
  have e : vbs s = enc str.toList := (rstr_iff s str).mp hs
  rw [e] at h1
  obtain ⟨n', hg, hr⟩ := decB_enc (str.toList.length + 1) str.toList [] [] _ (by omega) (by simpa [vbs] using h1)
  refine ⟨n', hg, ?_, ?_⟩
  · rw [rstr_iff]; exact (Prod.mk.inj hr).1
  · have := forall₂_of_map_eq (Prod.mk.inj hr).2
    exact this.imp (fun a b hab => (rstr_iff a b).mpr hab)

/-! ### Relations of the tables -/

def REids : cedarc_kernel.schema_tables.Eids → Eids → Prop
  | .Any, .any => True
  | .OneOf es, .oneOf es' => List.Forall₂ RStr es.val es'
  | _, _ => False

def RNat (x : Usize) (y : Nat) : Prop := x.val = y

def RField (f : alloc.vec.Vec Std.U8 × Bool × Usize) (f' : Attr × Bool × Nat) : Prop :=
  RStr f.1 f'.1 ∧ f.2.1 = f'.2.1 ∧ f.2.2.val = f'.2.2

def RNode : cedarc_kernel.schema_tables.Node → Node → Prop
  | .BoolAny, .boolAny | .BoolTrue, .boolTrue | .BoolFalse, .boolFalse => True
  | .Long, .long | .String, .string => True
  | .Entity t es, .entity t' es' => RName t t' ∧ REids es es'
  | .Set i, .set i' => i.val = i'
  | .Record fs, .record fs' => List.Forall₂ RField fs.val fs'
  | .Decimal, .decimal | .Datetime, .datetime | .Duration, .duration | .Ipaddr, .ipaddr => True
  | _, _ => False

def REntityEntry (e : cedarc_kernel.schema_tables.EntityEntry) (e' : EntityEntry) : Prop :=
  RName e.ety e'.ety ∧ REids e.eids e'.eids ∧ e.attrs.val = e'.attrs ∧
    List.Forall₂ RNat e.ancestors.val e'.ancestors ∧ ROpt RNat e.tags e'.tags

def RActionEntry (a : cedarc_kernel.schema_tables.ActionEntry) (a' : ActionEntry) : Prop :=
  RUid a.uid a'.uid ∧ List.Forall₂ RUid a.ancestors.val a'.ancestors ∧
    List.Forall₂ RNat a.principals.val a'.principals ∧
    List.Forall₂ RNat a.resources.val a'.resources ∧ a.context.val = a'.context

def RCompiledSchema (cs : cedarc_kernel.schema_tables.CompiledSchema) (cs' : CompiledSchema) : Prop :=
  List.Forall₂ RNode cs.nodes.val cs'.nodes.toList ∧ List.Forall₂ REntityEntry cs.ets.val cs'.ets ∧
    List.Forall₂ RActionEntry cs.acts.val cs'.acts

/-! ### Readers -/

/-- Take apart `let r ← x; match r with | Ok (t, q) => … | Err e => ok (Err e)` in
    `h : … = ok (.Ok _)`. -/
macro "rok" h:ident t:ident q:ident ha:ident : tactic => `(tactic| (
  obtain ⟨g, $ha, $h⟩ := bind_eq_ok $h
  rcases g with ⟨⟨$t, $q⟩⟩ | g
  rotate_left
  · simp at $h:ident
  try simp only [Std.uncurry_apply_pair] at $h:ident))

theorem rd_name_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_name b) ((sd% rdName) b') RName := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_name at h
  wok h a ha
  obtain ⟨s, q1⟩ := a
  obtain ⟨y, hy, hrs⟩ := read_str_rel hb p s q1 ha
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  cases o with
  | none => simp at h
  | some n =>
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨n', hd, hr⟩ := dec_name_rel hrs ho
    refine ⟨n', ?_, hr⟩
    sd_unfold rdName
    rw [run_bind_ok (run_get _), run_bind_ok hy]
    simp only [hd]
    rfl

theorem rd_eids_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_eids b) ((sd% rdEids) b') REids := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_eids at h
  rok h t q1 ha
  obtain ⟨y, hy, rfl⟩ := read_u8_rel hb p t q1 ha
  split at h
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.any, ?_, trivial⟩
    sd_unfold rdEids
    rw [run_bind_ok hy]
    rfl
  · rok h es r2 hl
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨y2, hy2, hr⟩ := read_list_rel _ () hb _ _ (rd_str_inst_rel hb) q1 es r2 hl
    refine ⟨.oneOf y2, ?_, hr⟩
    sd_unfold rdEids
    rw [run_bind_ok hy]
    simp only [show toU8 (1#8#uscalar) = 1 from rfl]
    rw [run_bind_ok hy2]
    rfl
  · simp at h

theorem rd_field_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_field b) ((sd% rdField) b') RField := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_field at h
  rok h k q1 hk
  obtain ⟨k', hk', rk⟩ := read_str_rel hb p k q1 hk
  rok h r q2 hr
  unfold cedarc_kernel.schema_decode.rd_req at hr
  rok hr t q3 ht
  obtain ⟨y, hy, rfl⟩ := read_u8_rel hb q1 t q3 ht
  rok h i q4 hi
  obtain ⟨i', hi', ri⟩ := read_u32_rel hb q2 i q4 hi
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  split at hr
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨(k', false, i'), ?_, rk, rfl, ri⟩
    sd_unfold rdField
    rw [run_bind_ok hk', run_bind_ok hy]
    simp only [show toU8 (0#8#uscalar) = 0 from rfl]
    rw [run_bind_ok (run_pure _ _), run_bind_ok hi']
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hr
    obtain ⟨rfl, rfl⟩ := hr
    refine ⟨(k', true, i'), ?_, rk, rfl, ri⟩
    sd_unfold rdField
    rw [run_bind_ok hk', run_bind_ok hy]
    simp only [show toU8 (1#8#uscalar) = 1 from rfl]
    rw [run_bind_ok (run_pure _ _), run_bind_ok hi']
    rfl
  · simp at hr

theorem rd_field_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.RdField.Insts.Cedarc_kernelReadRdTupleVecU8BoolUsize.rd () b)
      ((sd% rdField) b') RField :=
  rd_field_rel hb

theorem rd_node_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_node b) ((sd% rdNode) b') RNode := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_node at h
  rok h c q1 hc
  obtain ⟨y, hy, rfl⟩ := read_u8_rel hb p c q1 hc
  split at h
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.boolAny, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.boolTrue, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.boolFalse, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.long, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.string, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · rename' h => hn
    unfold cedarc_kernel.schema_decode.rd_entity_node at hn
    rok hn t q3 ht
    obtain ⟨t', ht', rt⟩ := rd_name_rel hb q1 t q3 ht
    rok hn es q4 he
    obtain ⟨es', he', re⟩ := rd_eids_rel hb q3 es q4 he
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hn
    obtain ⟨rfl, rfl⟩ := hn
    refine ⟨.entity t' es', ?_, rt, re⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    simp only [show toU8 (5#8#uscalar) = 5 from rfl]
    rw [run_bind_ok ht', run_bind_ok he']
    rfl
  · rok h i q2 hi
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨i', hi', ri⟩ := read_u32_rel hb q1 i q2 hi
    refine ⟨.set i', ?_, ri⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    simp only [show toU8 (6#8#uscalar) = 6 from rfl]
    rw [run_bind_ok hi']
    rfl
  · rok h fs q2 hf
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨fs', hf', rf⟩ := read_list_rel _ () hb _ _ (rd_field_inst_rel hb) q1 fs q2 hf
    refine ⟨.record fs', ?_, rf⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    simp only [show toU8 (7#8#uscalar) = 7 from rfl]
    rw [run_bind_ok hf']
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.decimal, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.datetime, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.duration, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨.ipaddr, ?_, trivial⟩
    sd_unfold rdNode
    rw [run_bind_ok hy]
    rfl
  · simp at h

theorem rd_node_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.RdNode.Insts.Cedarc_kernelReadRdNode.rd () b)
      ((sd% rdNode) b') RNode :=
  rd_node_rel hb

theorem rd_entry_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_entry b) ((sd% rdEntry) b') REntityEntry := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_entry at h
  rok h ety q1 h1
  obtain ⟨ety', h1', r1⟩ := rd_name_rel hb p ety q1 h1
  rok h eids q2 h2
  obtain ⟨eids', h2', r2⟩ := rd_eids_rel hb q1 eids q2 h2
  rok h attrs q3 h3
  obtain ⟨attrs', h3', r3⟩ := read_u32_rel hb q2 attrs q3 h3
  rok h anc q4 h4
  obtain ⟨anc', h4', r4⟩ := read_list_rel _ () hb _ _ (rd_u32_inst_rel hb) q3 anc q4 h4
  rok h tags q5 h5
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold cedarc_kernel.schema_decode.rd_tags at h5
  rok h5 t q6 h6
  obtain ⟨y, hy, rfl⟩ := read_u8_rel hb q4 t q6 h6
  split at h5
  · simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    refine ⟨{ ety := ety', eids := eids', attrs := attrs', ancestors := anc', tags := none }, ?_,
      r1, r2, r3, r4, trivial⟩
    sd_unfold rdEntry
    rw [run_bind_ok h1', run_bind_ok h2', run_bind_ok h3', run_bind_ok h4', run_bind_ok hy]
    rfl
  · rok h5 i q7 h7
    obtain ⟨i', h7', r7⟩ := read_u32_rel hb q6 i q7 h7
    simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h5
    obtain ⟨rfl, rfl⟩ := h5
    refine ⟨{ ety := ety', eids := eids', attrs := attrs', ancestors := anc', tags := some i' }, ?_,
      r1, r2, r3, r4, r7⟩
    sd_unfold rdEntry
    rw [run_bind_ok h1', run_bind_ok h2', run_bind_ok h3', run_bind_ok h4', run_bind_ok hy]
    simp only [show toU8 (1#8#uscalar) = 1 from rfl]
    rw [run_bind_ok h7']
    rfl
  · simp at h5

theorem rd_entry_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.RdEntry.Insts.Cedarc_kernelReadRdEntityEntry.rd () b)
      ((sd% rdEntry) b') REntityEntry :=
  rd_entry_rel hb

theorem rd_uid_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_uid b) ((sd% rdUid) b') RUid := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_uid at h
  rok h ty q1 h1
  obtain ⟨ty', h1', r1⟩ := rd_name_rel hb p ty q1 h1
  rok h eid q2 h2
  obtain ⟨eid', h2', r2⟩ := read_str_rel hb q1 eid q2 h2
  simp only [rc_new_bind, Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨{ ty := ty', eid := eid' }, ?_, r1, r2⟩
  sd_unfold rdUid
  rw [run_bind_ok h1', run_bind_ok h2']
  rfl

theorem rd_uid_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.RdUid.Insts.Cedarc_kernelReadRdUid.rd () b)
      ((sd% rdUid) b') RUid :=
  rd_uid_rel hb

theorem rd_action_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_action b) ((sd% rdAction) b') RActionEntry := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_action at h
  rok h uid q1 h1
  obtain ⟨uid', h1', r1⟩ := rd_uid_rel hb p uid q1 h1
  rok h anc q2 h2
  obtain ⟨anc', h2', r2⟩ := read_list_rel _ () hb _ _ (rd_uid_inst_rel hb) q1 anc q2 h2
  rok h pr q3 h3
  obtain ⟨pr', h3', r3⟩ := read_list_rel _ () hb _ _ (rd_u32_inst_rel hb) q2 pr q3 h3
  rok h rs q4 h4
  obtain ⟨rs', h4', r4⟩ := read_list_rel _ () hb _ _ (rd_u32_inst_rel hb) q3 rs q4 h4
  rok h ctx q5 h5
  obtain ⟨ctx', h5', r5⟩ := read_u32_rel hb q4 ctx q5 h5
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨{ uid := uid', ancestors := anc', principals := pr', resources := rs', context := ctx' },
    ?_, r1, r2, r3, r4, r5⟩
  sd_unfold rdAction
  rw [run_bind_ok h1', run_bind_ok h2', run_bind_ok h3', run_bind_ok h4', run_bind_ok h5']
  rfl

theorem rd_action_inst_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.RdAction.Insts.Cedarc_kernelReadRdActionEntry.rd () b)
      ((sd% rdAction) b') RActionEntry :=
  rd_action_rel hb

/-! ### The action order -/

theorem range_rel {n : Usize} {v : alloc.vec.Vec Usize}
    (h : cedarc_kernel.schema_check.range n = ok v) : List.Forall₂ RNat v.val (List.range n.val) := by
  have := map_loop n.val (fun j (y : Usize) => y.val = j)
    (fun out i => cedarc_kernel.schema_check.range_loop n out i) (by
      intro out i r h
      rw [cedarc_kernel.schema_check.range_loop.eq_1] at h
      split at h
      · rename_i hi
        obtain ⟨out1, ho, h1⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        exact Or.inl ⟨hi, i, out1, i1, rfl, push_eq_ok ho, add1_eq_ok hi1, h2⟩
      · rename_i hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by have : ¬ i.val < n.val := hi; omega, h.symm⟩) _ 0#usize v h
  obtain ⟨ys, hv, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hv
  rw [hv, List.range_eq_range']
  exact (by simpa using hf.flip : List.Forall₂ (fun (y : Usize) j => y.val = j) _ _)

theorem schema_uid_key_eq (u : EntityUID) : Cedarc.Schema.uidKey u = Cedarc.IR.uidKey u := rfl

theorem schema_action_keys_rel {acts : alloc.vec.Vec cedarc_kernel.schema_tables.ActionEntry}
    {acts' : List ActionEntry} (ha : List.Forall₂ RActionEntry acts.val acts')
    {ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)} (h : cedarc_kernel.schema_check.action_keys acts = ok ks) :
    List.Forall₂ RBL ks.val (acts'.map (Cedarc.Schema.uidKey ·.uid)) := by
  have hl := ha.length_eq
  have := map_loop acts.val.length
    (fun j (y : alloc.vec.Vec Std.U8) => ∃ hj : j < acts'.length, RBL y (Cedarc.Schema.uidKey acts'[j].uid))
    (fun out i => cedarc_kernel.schema_check.action_keys_loop acts out i) (by
      intro out i r h
      rw [cedarc_kernel.schema_check.action_keys_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨ae, hae, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hae
        obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        have hj : i.val < acts'.length := by omega
        have hr : RActionEntry acts.val[i.val] acts'[i.val] := List.forall₂_iff_get.mp ha |>.2 _ _ _
        refine Or.inl ⟨hi, v, out1, i1, ⟨hj, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h4⟩
        rw [schema_uid_key_eq]
        exact uid_key_rel hr.1 hv
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize ks h
  obtain ⟨ys, hv, hf⟩ := this
  simp only [alloc.vec.Vec.new] at hv
  rw [hv]
  have hlen : acts.val.length = (acts'.map (Cedarc.Schema.uidKey ·.uid)).length := by
    rw [List.length_map]; exact hl
  rw [hlen] at hf
  refine map_loop_forall₂ hf ?_
  intro j hj y ⟨hj', hy⟩
  rw [List.getElem_map]
  exact hy

theorem key_le_ok {a c : alloc.vec.Vec Std.U8} {r : Bool}
    (h : cedarc_kernel.schema_check.key_le a c = ok r) :
    r = keyLe (a.val.map toU8) (c.val.map toU8) := by
  unfold cedarc_kernel.schema_check.key_le at h
  dsimp only at h
  simp only [keyLe, List.length_map]
  split at h
  · rename_i hl
    simp only [Result.ok.injEq] at h; subst h
    have : a.val.length < c.val.length := by simpa [alloc.vec.Vec.len] using hl
    simp [this]
  · rename_i hl
    have hl' : ¬ a.val.length < c.val.length := by simpa [alloc.vec.Vec.len] using hl
    split at h
    · rename_i he
      have he' : a.val.length = c.val.length := by
        have := congrArg UScalar.val he; simpa [alloc.vec.Vec.len] using this
      have := bytes_le_loop_ok a c 0#usize r (by simpa [cedarc_kernel.wire.bytes_le] using h)
      simp [he', this]
    · rename_i he
      simp only [Result.ok.injEq] at h; subst h
      have he' : a.val.length ≠ c.val.length := by
        intro e; apply he; apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len] using e
      simp [hl', he']

theorem key_at_ok {ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {ks' : Array (List UInt8)}
    (hk : List.Forall₂ RBL ks.val ks'.toList) {i : Usize} {a : alloc.vec.Vec Std.U8}
    (h : cedarc_kernel.schema_check.key_at ks (alloc.vec.Vec.new Std.U8) i = ok a) :
    a.val.map toU8 = ks'[i.val]! := by
  have hl := hk.length_eq
  unfold cedarc_kernel.schema_check.key_at at h
  dsimp only at h
  split at h
  · rename_i hi; rw [usize_lt_len] at hi
    obtain ⟨_, rfl⟩ := index_eq_ok h
    have hi' : i.val < ks'.size := by simp at hl; omega
    rw [getElem!_pos ks' i.val hi']
    have := List.forall₂_iff_get.mp hk |>.2 i.val hi (by simpa using hi')
    simpa [RBL] using this
  · rename_i hi; rw [usize_lt_len] at hi
    simp only [Result.ok.injEq] at h; subst h
    have hi' : ¬ i.val < ks'.size := by simp at hl; omega
    rw [getElem!_neg ks' i.val hi']
    rfl

theorem order_le_lerel {ks : alloc.vec.Vec (alloc.vec.Vec Std.U8)} {ks' : Array (List UInt8)}
    (hk : List.Forall₂ RBL ks.val ks'.toList) :
    LeRel cedarc_kernel.schema_check.OrderLe.Insts.Cedarc_kernelSortLeUsize
      { ks := ks, empty := alloc.vec.Vec.new Std.U8 } RNat (fun i j => keyLe ks'[i]! ks'[j]!) := by
  refine ⟨fun x' y' x y b hx hy h => ?_, fun x' x z hx h => ?_⟩
  · simp only [cedarc_kernel.schema_check.OrderLe.Insts.Cedarc_kernelSortLeUsize.le] at h
    obtain ⟨a, ha, h⟩ := bind_eq_ok h
    obtain ⟨c, hc, h⟩ := bind_eq_ok h
    rw [key_le_ok h, key_at_ok hk ha, key_at_ok hk hc, hx, hy]
  · simp only [cedarc_kernel.schema_check.OrderLe.Insts.Cedarc_kernelSortLeUsize.dup,
      Result.ok.injEq] at h
    subst h; exact hx

theorem action_order_rel {acts : alloc.vec.Vec cedarc_kernel.schema_tables.ActionEntry}
    {acts' : List ActionEntry} (ha : List.Forall₂ RActionEntry acts.val acts')
    {v : alloc.vec.Vec Usize} (h : cedarc_kernel.schema_check.action_order acts = ok v) :
    List.Forall₂ RNat v.val (actionOrder acts') := by
  unfold cedarc_kernel.schema_check.action_order at h
  dsimp only at h
  obtain ⟨ks, hks, h⟩ := bind_eq_ok h
  obtain ⟨rg, hrg, h⟩ := bind_eq_ok h
  have hk := schema_action_keys_rel ha hks
  have hr := range_rel hrg
  have hl : (alloc.vec.Vec.len acts).val = acts'.length := by
    simp [alloc.vec.Vec.len, ha.length_eq]
  rw [hl] at hr
  have hk' : List.Forall₂ RBL ks.val (acts'.map (Cedarc.Schema.uidKey ·.uid)).toArray.toList := by
    simpa using hk
  exact merge_sort_rel (order_le_lerel hk') hr h

/-! ### The schema -/

theorem nats_eq_ok {xs ys : alloc.vec.Vec Usize} (h : cedarc_kernel.schema_decode.nats_eq xs ys = ok true) :
    xs.val = ys.val := by
  unfold cedarc_kernel.schema_decode.nats_eq at h
  dsimp only at h
  split at h
  · simp at h
  · rename_i hl
    have hl' : xs.val.length = ys.val.length := by
      simpa using hl
    have := all_loop xs.val.length
      (fun j => ∃ (h1 : j < xs.val.length) (h2 : j < ys.val.length), xs.val[j] = ys.val[j])
      (fun i => cedarc_kernel.schema_decode.nats_eq_loop xs ys i) (by
        intro i r h
        rw [cedarc_kernel.schema_decode.nats_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h⟩ := bind_eq_ok h
          obtain ⟨_, rfl⟩ := index_eq_ok hx
          obtain ⟨y, hy, h⟩ := bind_eq_ok h
          obtain ⟨hy', rfl⟩ := index_eq_ok hy
          split at h
          · rename_i hne
            simp only [Result.ok.injEq] at h
            refine Or.inl ⟨hi, Or.inl ⟨fun ⟨_, _, e⟩ => ?_, h.symm⟩⟩
            simp_all
          · rename_i hne
            obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
            refine Or.inl ⟨hi, Or.inr ⟨⟨hi, hy', UScalar.eq_of_val_eq (by simpa using hne)⟩, i1,
              add1_eq_ok hi1, h⟩⟩
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize true h
    have hall := this.mp rfl
    rw [list_eq_iff]
    refine ⟨hl', fun j hj => ?_⟩
    obtain ⟨h1, h2, e⟩ := hall j (by simp) hj
    rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, e]

theorem forall₂_rnat_fun : ∀ {l : List Usize} {a b : List Nat},
    List.Forall₂ RNat l a → List.Forall₂ RNat l b → a = b
  | [], [], [], _, _ => rfl
  | _ :: _, _ :: _, _ :: _, .cons h1 t1, .cons h2 t2 => by
    rw [forall₂_rnat_fun t1 t2]; simp only [RNat] at h1 h2; rw [← h1, ← h2]

theorem run_unless_true {c : Bool} (hc : c = true) (x : R Unit) (p : Nat) :
    (unless c do x).run p = .ok ((), p) := by
  subst hc; rfl

theorem cesc_magic_ok {m : alloc.vec.Vec Std.U8} (h : cedarc_kernel.schema_decode.cesc_magic = ok m) :
    m.val.map toU8 = "CESC".toUTF8.data.toList := by
  unfold cedarc_kernel.schema_decode.cesc_magic at h
  obtain ⟨m1, h1, h⟩ := bind_eq_ok h
  obtain ⟨m2, h2, h⟩ := bind_eq_ok h
  obtain ⟨m3, h3, h⟩ := bind_eq_ok h
  rw [push_eq_ok h, push_eq_ok h3, push_eq_ok h2, push_eq_ok h1]
  decide

theorem rd_schema_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b') :
    RdOk (cedarc_kernel.schema_decode.rd_schema b) ((sd% rdSchema) b')
      (fun x y => RBytes x.1 y.1 ∧ RCompiledSchema x.2 y.2) := by
  intro p x q h
  unfold cedarc_kernel.schema_decode.rd_schema at h
  rok h m q1 hm
  obtain ⟨m', hm', rm⟩ := read_bytes_rel hb 4#usize p m q1 hm
  obtain ⟨cm, hcm, h⟩ := bind_eq_ok h
  obtain ⟨bm, hbm, h⟩ := bind_eq_ok h
  split at h
  swap
  · simp at h
  rename_i hbm'
  subst hbm'
  have e1 := (bytes_eq_ok _ _ _ hbm).mp rfl
  have hmagic : (m'.data == "CESC".toUTF8.data) = true := by
    have : m'.data = "CESC".toUTF8.data := by
      apply Array.ext'
      have rm' : m.val.map toU8 = m'.data.toList := rm
      rw [← rm', e1, cesc_magic_ok hcm]
    simp [this]
  rok h v q2 hv
  obtain ⟨v', hv', rv⟩ := read_u32_rel hb q1 v q2 hv
  split at h
  swap
  · simp at h
  rename_i hver
  have hver' : (v' == version) = true := by
    rw [← rv, hver]; simp [cedarc_kernel.schema_check.VERSION, version]
  rok h id q3 hid
  obtain ⟨id', hid', rid⟩ := read_bytes_rel hb _ q2 id q3 hid
  rok h cs q4 hcs
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  unfold cedarc_kernel.schema_decode.rd_tables at hcs
  rok hcs nodes q5 hn
  obtain ⟨nodes', hn', rn⟩ := read_list_rel _ () hb _ _ (rd_node_inst_rel hb) q3 nodes q5 hn
  rok hcs ets q6 he
  obtain ⟨ets', he', re⟩ := read_list_rel _ () hb _ _ (rd_entry_inst_rel hb) q5 ets q6 he
  rok hcs acts q7 ha
  obtain ⟨acts', ha', ra⟩ := read_list_rel _ () hb _ _ (rd_action_inst_rel hb) q6 acts q7 ha
  rok hcs order q8 ho
  obtain ⟨order', ho', ro⟩ := read_list_rel _ () hb _ _ (rd_u32_inst_rel hb) q7 order q8 ho
  obtain ⟨v1, hv1, hcs⟩ := bind_eq_ok hcs
  obtain ⟨b1, hb1, hcs⟩ := bind_eq_ok hcs
  split at hcs
  swap
  · simp at hcs
  rename_i hb1'
  subst hb1'
  rok hcs u q9 hend
  obtain ⟨u', hend', -⟩ := read_at_end_rel hb q8 u q9 hend
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq, Prod.mk.injEq] at hcs
  obtain ⟨rfl, rfl⟩ := hcs
  have hord : (order' == actionOrder acts') = true := by
    have e := nats_eq_ok hb1
    have hao := action_order_rel ra hv1
    rw [← e] at hao
    rw [forall₂_rnat_fun ro hao]
    simp
  refine ⟨(id', { nodes := nodes'.toArray, ets := ets', acts := acts' }), ?_, rid, ?_, re, ra⟩
  · have hsz : cedarc_kernel.schema_check.ID_SIZE.val = idSize := by
      simp [cedarc_kernel.schema_check.ID_SIZE, idSize]
    rw [hsz] at hid'
    have h4 : (4#usize : Usize).val = 4 := by simp
    rw [h4] at hm'
    sd_unfold rdSchema
    rw [run_bind_ok hm']
    simp only [hmagic, ↓reduceIte]
    rw [run_bind_ok hv']
    simp only [hver', ↓reduceIte]
    rw [run_bind_ok hid', run_bind_ok hn', run_bind_ok he', run_bind_ok ha', run_bind_ok ho']
    simp only [hord, ↓reduceIte]
    rw [run_bind_ok hend']
    rfl
  · simpa using rn

/-- `decode_schema` returns the schema id and the tables of `decodeSchema`. -/
theorem decode_schema_rel {b : alloc.vec.Vec Std.U8} {b' : ByteArray} (hb : RBytes b b')
    {id : alloc.vec.Vec Std.U8} {cs : cedarc_kernel.schema_tables.CompiledSchema}
    (h : cedarc_kernel.schema_decode.decode_schema b = ok (.Ok (id, cs))) :
    ∃ id' cs', decodeSchema b' = .ok (id', cs') ∧ RBytes id id' ∧ RCompiledSchema cs cs' := by
  unfold cedarc_kernel.schema_decode.decode_schema at h
  rok h r q hr
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h
  subst h
  obtain ⟨y, hy, ry1, ry2⟩ := rd_schema_rel hb 0#usize _ q hr
  refine ⟨y.1, y.2, ?_, ry1, ry2⟩
  have hy' : ((sd% rdSchema) b').run 0 = .ok (y, q.val) := by simpa using hy
  show (fun x => x.1) <$> ((sd% rdSchema) b').run 0 = _
  rw [hy']
  rfl

/-! ### Slot uids -/

theorem eid_ok_rel {es : cedarc_kernel.schema_tables.Eids} {es' : Eids} (he : REids es es')
    {e : alloc.vec.Vec Std.U8} {e' : String} (hr : RStr e e') {r : Bool}
    (h : cedarc_kernel.schema_tables.eid_ok es e = ok r) : r = eidOk es' e' := by
  unfold cedarc_kernel.schema_tables.eid_ok at h
  cases es with
  | Any =>
    cases es' with
    | any => simp only [Result.ok.injEq] at h; subst h; rfl
    | oneOf _ => exact absurd he id
  | OneOf l =>
    cases es' with
    | any => exact absurd he id
    | oneOf l' =>
      have hl := (he : List.Forall₂ RStr l.val l').length_eq
      have := any_loop l.val.length (fun j => ∃ hj : j < l'.length, l'[j] = e')
        (fun i => cedarc_kernel.schema_tables.contains_bytes_loop l e i) (by
          intro i r h
          rw [cedarc_kernel.schema_tables.contains_bytes_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨v, hv, h⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hv
            obtain ⟨c, hc, h⟩ := bind_eq_ok h
            have hj : i.val < l'.length := by omega
            have hx : RStr l.val[i.val] l'[i.val] := List.forall₂_iff_get.mp he |>.2 _ _ _
            have ec := bytes_eq_rel hx hr hc
            split at h
            · simp only [Result.ok.injEq] at h
              rename_i hc'
              subst hc'
              exact Or.inl ⟨hi, Or.inl ⟨⟨hj, by simpa using ec.symm⟩, h.symm⟩⟩
            · rename_i hc'
              obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
              refine Or.inl ⟨hi, Or.inr ⟨fun ⟨_, e2⟩ => ?_, i2, add1_eq_ok hi2, h⟩⟩
              rw [ec] at hc'; simp_all
          · rename_i hi; rw [usize_lt_len] at hi
            simp only [Result.ok.injEq] at h
            exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
      simp only [eidOk]
      apply Bool.eq_iff_iff.mpr
      rw [this, List.contains_iff_mem]
      constructor
      · rintro ⟨j, -, hj, hj', rfl⟩; exact List.getElem_mem _
      · intro hm
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
        exact ⟨j, by simp, by omega, hj, rfl⟩

theorem entity_valid_in_rel {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hcs : RCompiledSchema cs cs') {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    {r : Bool} (h : cedarc_kernel.schema_decode.entity_valid_in cs u = ok r) :
    r = (match cs'.ets.find? (·.ety == u'.ty) with
      | some e => eidOk e.eids u'.eid
      | none => false) := by
  have he := hcs.2.1
  have hl := he.length_eq
  unfold cedarc_kernel.schema_decode.entity_valid_in at h
  obtain ⟨o, ho, h⟩ := bind_eq_ok h
  have := find_loop cs.ets.val.length (fun j => ∃ hj : j < cs'.ets.length, cs'.ets[j].ety = u'.ty)
    (fun i => cedarc_kernel.schema_decode.find_ety_loop cs.ets u.ty i) (by
      intro i r h
      rw [cedarc_kernel.schema_decode.find_ety_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        have hj : i.val < cs'.ets.length := by omega
        have hx : REntityEntry cs.ets.val[i.val] cs'.ets[i.val] := List.forall₂_iff_get.mp he |>.2 _ _ _
        have ec := name_eq_rel hx.1 hu.1 hc
        split at h
        · simp only [Result.ok.injEq] at h
          rename_i hc'
          subst hc'
          exact Or.inl ⟨hi, Or.inl ⟨⟨hj, by simpa using ec.symm⟩, h.symm⟩⟩
        · rename_i hc'
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          refine Or.inl ⟨hi, Or.inr ⟨fun ⟨_, e2⟩ => ?_, i2, add1_eq_ok hi2, h⟩⟩
          rw [ec] at hc'; simp_all
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize o ho
  obtain ⟨hnone, hsome⟩ := this
  cases o with
  | none =>
    simp only [Result.ok.injEq] at h; subst h
    have : cs'.ets.find? (·.ety == u'.ty) = none := by
      rw [List.find?_eq_none]
      intro x hx e
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      exact hnone rfl j (by simp) (by omega) ⟨hj, by simpa using e⟩
    rw [this]
  | some k =>
    obtain ⟨-, hk, ⟨hk', ek⟩, hpre⟩ := hsome k rfl
    obtain ⟨v, hv, h⟩ := bind_eq_ok h
    obtain ⟨_, rfl⟩ := index_eq_ok hv
    have : cs'.ets.find? (·.ety == u'.ty) = some cs'.ets[k.val] := by
      rw [List.find?_eq_some_iff_getElem]
      refine ⟨by simp [ek], k.val, hk', rfl, fun j hj => ?_⟩
      have := hpre j (by simp) hj
      simp only [Bool.not_eq_true']
      by_contra hc
      exact this ⟨by omega, by simpa using hc⟩
    rw [this]
    have hx : REntityEntry cs.ets.val[k.val] cs'.ets[k.val] := List.forall₂_iff_get.mp he |>.2 _ _ _
    simp only [deref_bind] at h
    exact eid_ok_rel hx.2.1 hu.2 h

theorem schema_any_action_rel {acts : alloc.vec.Vec cedarc_kernel.schema_tables.ActionEntry}
    {acts' : List ActionEntry} (ha : List.Forall₂ RActionEntry acts.val acts')
    {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u') {r : Bool}
    (h : cedarc_kernel.schema_decode.any_action acts u = ok r) : r = acts'.any (·.uid == u') := by
  have hl := ha.length_eq
  have := any_loop acts.val.length (fun j => ∃ hj : j < acts'.length, acts'[j].uid = u')
    (fun i => cedarc_kernel.schema_decode.any_action_loop acts u i) (by
      intro i r h
      rw [cedarc_kernel.schema_decode.any_action_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨v, hv, h⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hv
        obtain ⟨c, hc, h⟩ := bind_eq_ok h
        have hj : i.val < acts'.length := by omega
        have hx : RActionEntry acts.val[i.val] acts'[i.val] := List.forall₂_iff_get.mp ha |>.2 _ _ _
        have ec := uid_eq_rel hx.1 hu hc
        split at h
        · simp only [Result.ok.injEq] at h
          rename_i hc'
          subst hc'
          exact Or.inl ⟨hi, Or.inl ⟨⟨hj, by simpa using ec.symm⟩, h.symm⟩⟩
        · rename_i hc'
          obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
          refine Or.inl ⟨hi, Or.inr ⟨fun ⟨_, e2⟩ => ?_, i2, add1_eq_ok hi2, h⟩⟩
          rw [ec] at hc'; simp_all
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  apply Bool.eq_iff_iff.mpr
  rw [this, List.any_eq_true]
  constructor
  · rintro ⟨j, -, hj, hj', e⟩; exact ⟨_, List.getElem_mem hj', by simp [e]⟩
  · rintro ⟨x, hm, e⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    exact ⟨j, by simp, by omega, hj, by simpa using e⟩

/-- `uid_valid_in` is `uidValidIn` on related tables and uids. -/
theorem uid_valid_in_rel {cs : cedarc_kernel.schema_tables.CompiledSchema} {cs' : CompiledSchema}
    (hcs : RCompiledSchema cs cs') {u : cedarc_kernel.types.Uid} {u' : EntityUID} (hu : RUid u u')
    {r : Bool} (h : cedarc_kernel.schema_decode.uid_valid_in cs u = ok r) : r = uidValidIn cs' u' := by
  unfold cedarc_kernel.schema_decode.uid_valid_in at h
  obtain ⟨b1, hb1, h⟩ := bind_eq_ok h
  have e1 := entity_valid_in_rel hcs hu hb1
  have key : r = (b1 || cs'.acts.any (·.uid == u')) := by
    split at h
    · rename_i hb; subst hb
      simp only [Result.ok.injEq] at h; subst h; simp
    · rename_i hb
      simp only [Bool.not_eq_true] at hb; subst hb
      simp only [Bool.false_or]
      exact schema_any_action_rel hcs.2.2 hu h
  rw [key, e1]
  rfl

end KernelProofs
