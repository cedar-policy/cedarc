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

import KernelProofs.Eq
import CommonProofs.IpAddr
import CedarcSpec.Exec.IR
import CedarxSpec.Exec.Wire

/-!
# The bytecode, IR and packed types

The relations between the kernel's `bytecode.rs` and `ir.rs` types and the Lean types of
`CedarxSpec/Exec/{Bytecode,Arena,VM,Authorizer,Wire}.lean` and `CedarcSpec/Exec/IR.lean`, and
the clone and equality lemmas of the functions on them (`clone.rs`, `eq.rs`). A Lean `Nat` is
related to the value of a `usize`, an `Int64` to an `i64` with the same bits, a `ByteArray` to
a `Vec<u8>` with the same bytes, and an IP address to the parser's `IpNet` with the same
version, address and prefix (`absIp`, `absIP` of `IpAddr.lean`).
-/

open Aeneas Aeneas.Std Result
open CommonProofs
open Cedar.Spec Cedar.Data

namespace KernelProofs

/-! ### Relations -/

/-- `ROpt R` relates `none` to `none` and `some a` to `some b` with `R a b`. -/
def ROpt {α β : Type} (R : α → β → Prop) : Option α → Option β → Prop
  | none, none => True
  | some a, some b => R a b
  | _, _ => False

/-- `v` holds the bytes of `b`. -/
def RBytes (v : alloc.vec.Vec Std.U8) (b : ByteArray) : Prop :=
  v.val.map toU8 = b.data.toList

def RI64 (i : Std.I64) (j : Int64) : Prop := i.bv = j.toBitVec

def absExtOp : cedarc_kernel.bytecode.ExtOp → Cedarx.ExtOp
  | .Offset => .offset
  | .DurationSince => .durationSince
  | .DecimalLt => .decimalLt
  | .DecimalLe => .decimalLe
  | .DecimalGt => .decimalGt
  | .DecimalGe => .decimalGe
  | .ToMilliseconds => .toMilliseconds
  | .ToSeconds => .toSeconds
  | .ToMinutes => .toMinutes
  | .ToHours => .toHours
  | .ToDays => .toDays
  | .ToTime => .toTime
  | .ToDate => .toDate
  | .IsIpv4 => .isIpv4
  | .IsIpv6 => .isIpv6
  | .IsLoopback => .isLoopback
  | .IsMulticast => .isMulticast
  | .IsInRange n => .isInRange n.val

def RAttrHint : cedarc_kernel.bytecode.AttrHint → Cedarx.AttrHint → Prop
  | .None, .none => True
  | .Pos i, .pos j => i.val = j
  | .Ety t, .ety t' => RName t t'
  | _, _ => False

def absNumKind : cedarc_kernel.bytecode.NumKind → Cedarx.NumKind
  | .Decimal => .decimal
  | .Datetime => .datetime
  | .Duration => .duration

def absError : cedarc_kernel.bytecode.Error → Cedar.Spec.Error
  | .EntityDoesNotExist => .entityDoesNotExist
  | .AttrDoesNotExist => .attrDoesNotExist
  | .TagDoesNotExist => .tagDoesNotExist
  | .TypeError => .typeError
  | .ArithBoundsError => .arithBoundsError
  | .ExtensionError => .extensionError

/-- A `jmpAct` table entry: (literal, target). -/
def RNatPair (p : Std.Usize × Std.Usize) (q : Nat × Nat) : Prop := p.1.val = q.1 ∧ p.2.val = q.2

def RInstr : cedarc_kernel.bytecode.Instr → Cedarx.Instr → Prop
  | .PushBool b, .pushBool b' => b = b'
  | .PushInt i, .pushInt i' => RI64 i i'
  | .PushNum k i, .pushNum k' i' => absNumKind k = k' ∧ RI64 i i'
  | .PushStr l, .pushStr l' => l.val = l'
  | .PushUid l, .pushUid l' => l.val = l'
  | .PushIp l, .pushIp l' => l.val = l'
  | .LoadVar v, .loadVar v' => absVar v = v'
  | .Jmp t, .jmp t' => t.val = t'
  | .JmpIfFalse t, .jmpIfFalse t' => t.val = t'
  | .JmpIfTrue t, .jmpIfTrue t' => t.val = t'
  | .JmpAct v tbl d, .jmpAct v' tbl' d' =>
    absVar v = v' ∧ List.Forall₂ RNatPair tbl.val tbl' ∧ d.val = d'
  | .Not, .not => True
  | .Neg, .neg => True
  | .IsEmpty, .isEmpty => True
  | .IsType t, .isType t' => RName t t'
  | .Like p, .like p' => RPattern p p'
  | .Eq, .eq => True
  | .Less, .less => True
  | .LessEq, .lessEq => True
  | .Add, .add => True
  | .Sub, .sub => True
  | .Mul, .mul => True
  | .Mem, .mem => True
  | .Contains, .contains => True
  | .ContainsAll, .containsAll => True
  | .ContainsAny, .containsAny => True
  | .HasTag, .hasTag => True
  | .GetTag, .getTag => True
  | .GetAttr a h, .getAttr a' h' => RStr a a' ∧ RAttrHint h h'
  | .HasAttr a, .hasAttr a' => RStr a a'
  | .HasAttrs a rs, .hasAttrs a' rs' => RStr a a' ∧ List.Forall₂ RStr rs.val rs'
  | .MkSet n, .mkSet n' => n.val = n'
  | .MkRecord ks, .mkRecord ks' => List.Forall₂ RStr ks.val ks'
  | .Ext o, .ext o' => absExtOp o = o'
  | .Raise e, .raise e' => absError e = e'
  | .Dup k, .dup k' => k.val = k'
  | .Nip, .nip => True
  | .Ret, .ret => True
  | .SetRes k, .setRes k' => k.val = k'
  | .SetErr k, .setErr k' => k.val = k'
  | .TryBeg t, .tryBeg t' => t.val = t'
  | .TryEnd, .tryEnd => True
  | .Pick d, .pick d' => d.val = d'
  | .Halt, .halt => True
  | _, _ => False


def RLit : cedarc_kernel.bytecode.Lit → Cedarx.Lit → Prop
  | .Str s, .str s' => RStr s s'
  | .Uid u, .uid u' => RUid u u'
  | .Ip n, .ip n' => RIp n n'
  | _, _ => False

def RCompiled (c : cedarc_kernel.bytecode.Compiled) (c' : Cedarx.Compiled) : Prop :=
  List.Forall₂ RInstr c.instrs.val c'.instrs.toList ∧ List.Forall₂ RLit c.lits.val c'.lits.toList

def RCompiledProg (c : cedarc_kernel.bytecode.CompiledProg) (c' : Cedarx.CompiledProg) : Prop :=
  List.Forall₂ RInstr c.instrs.val c'.instrs.toList ∧
    List.Forall₂ RLit c.lits.val c'.lits.toList ∧ c.nres.val = c'.nres

def RArena (a : cedarc_kernel.bytecode.Arena) (a' : Cedarx.Packed.Arena) : Prop :=
  RBytes a.data a'.data

/-- A `jmpact` table entry: (ref, target). -/
def RRefPair (p : Std.U32 × Std.Usize) (q : UInt32 × Nat) : Prop :=
  p.1.bv = q.1.toBitVec ∧ p.2.val = q.2

def RPInstr : cedarc_kernel.bytecode.PInstr → Cedarx.Packed.PInstr → Prop
  | .Pshbol b, .pshbol b' => b = b'
  | .Pshint i, .pshint i' => RI64 i i'
  | .Pshnum t i, .pshnum t' i' => toU8 t = t' ∧ RI64 i i'
  | .Pshref t r, .pshref t' r' => toU8 t = t' ∧ r.bv = r'.toBitVec
  | .Ldvar v, .ldvar_ v' => absVar v = v'
  | .Jmpalw t, .jmpalw t' => t.val = t'
  | .Jmpfal t, .jmpfal t' => t.val = t'
  | .Jmptru t, .jmptru t' => t.val = t'
  | .Jmpact v tbl d, .jmpact v' tbl' d' =>
    absVar v = v' ∧ List.Forall₂ RRefPair tbl.val tbl' ∧ d.val = d'
  | .Retval, .retval => True
  | .Notbol, .notbol => True
  | .Negint, .negint => True
  | .Isempt, .isempt => True
  | .Istype t, .istype t' => RStr t t'
  | .Strlik p, .strlik p' => RPattern p p'
  | .Eqcell, .eqcell => True
  | .Lssint, .lssint => True
  | .Leqint, .leqint => True
  | .Addint, .addint => True
  | .Subint, .subint => True
  | .Mulint, .mulint => True
  | .Inuids, .inuids => True
  | .Setcon, .setcon => True
  | .Setall, .setall => True
  | .Setany, .setany => True
  | .Hastag, .hastag => True
  | .Gettag, .gettag => True
  | .Getatr a g, .getatr a' g' => RStr a a' ∧ g.val = g'
  | .Hasatr a, .hasatr a' => RStr a a'
  | .Hasatc a rs, .hasatc a' rs' => RStr a a' ∧ List.Forall₂ RStr rs.val rs'
  | .Mkset n, .mkset_ n' => n.val = n'
  | .Mkrec ks, .mkrec_ ks' => List.Forall₂ (ROpt RStr) ks.val ks'
  | .Dtoffs, .dtoffs => True
  | .Dtsinc, .dtsinc => True
  | .Declss, .declss => True
  | .Decleq, .decleq => True
  | .Decgtr, .decgtr => True
  | .Decgeq, .decgeq => True
  | .Dumsec, .dumsec => True
  | .Dusecs, .dusecs => True
  | .Dumins, .dumins => True
  | .Duhour, .duhour => True
  | .Dudays, .dudays => True
  | .Dttime, .dttime => True
  | .Dtdate, .dtdate => True
  | .Ipisv4, .ipisv4 => True
  | .Ipisv6, .ipisv6 => True
  | .Iploop, .iploop => True
  | .Ipmcst, .ipmcst => True
  | .Iprnge n, .iprnge n' => n.val = n'
  | .Errhlt e, .errhlt e' => absError e = e'
  | .Dupcel k, .dupcel k' => k.val = k'
  | .Nipcel, .nipcel => True
  | .Setres k, .setres k' => k.val = k'
  | .Seterr k, .seterr k' => k.val = k'
  | .Trybeg t, .trybeg t' => t.val = t'
  | .Tryend, .tryend => True
  | .Pickst d, .pickst d' => d.val = d'
  | .Haltpg, .haltpg => True
  | _, _ => False

def RPProg (p : cedarc_kernel.bytecode.PProg) (p' : Cedarx.Packed.PProg) : Prop :=
  List.Forall₂ RPInstr p.prog.val p'.prog.toList ∧ RArena p.arena p'.arena ∧ p.nres.val = p'.nres

def absProgKind : cedarc_kernel.bytecode.Kind → Cedarx.Packed.Kind
  | .Full => .full
  | .Decision => .decision

def absSlotTest : cedarc_kernel.bytecode.SlotTest → Cedarx.Packed.SlotTest
  | .None => .none
  | .Eq => .eq
  | .Mem => .mem

def RPTemplate (t : cedarc_kernel.bytecode.PTemplate) (t' : Cedarx.Packed.PTemplate) : Prop :=
  RStr t.id t'.id ∧ absEffect t.effect = t'.effect ∧ absSlotTest t.ptest = t'.ptest ∧
    absSlotTest t.rtest = t'.rtest ∧ RPProg t.prog t'.prog

def RPLink (l : cedarc_kernel.bytecode.PLink) (l' : Cedarx.Packed.PLink) : Prop :=
  RStr l.id l'.id ∧ l.tpl.val = l'.tpl ∧ List.Forall₂ RUid l.uids.val l'.uids

/-- A header entry: a policy id and its effect. -/
def RHeader (p : alloc.vec.Vec Std.U8 × cedarc_kernel.types.Effect) (q : PolicyID × Effect) :
    Prop :=
  RStr p.1 q.1 ∧ absEffect p.2 = q.2

def RPCompiledPolicySet (c : cedarc_kernel.bytecode.PCompiledPolicySet)
    (c' : Cedarx.Packed.PCompiledPolicySet) : Prop :=
  absProgKind c.kind = c'.kind ∧ RPProg c.prog c'.prog ∧
    List.Forall₂ RHeader c.policies.val c'.policies ∧
    List.Forall₂ RPTemplate c.templates.val c'.templates ∧
    List.Forall₂ RPLink c.links.val c'.links ∧ ROpt RPProg c.forbids c'.forbids ∧
    RBytes c.links_digest c'.linksDigest

/-- A metadata section: its id and its bytes. -/
def RSection (p : Std.U32 × alloc.vec.Vec Std.U8) (q : UInt32 × ByteArray) : Prop :=
  p.1.bv = q.1.toBitVec ∧ RBytes p.2 q.2

def RMetadata (m : cedarc_kernel.bytecode.Metadata) (m' : Cedarx.Packed.Wire.Metadata) : Prop :=
  RBytes m.hash m'.hash ∧ RBytes m.schema_id m'.schemaId ∧ RStr m.payload m'.payload ∧
    List.Forall₂ RSection m.sections.val m'.sections

def RCode : cedarc_kernel.ir.Code → Cedarc.IR.Code → Prop
  | .Expr m, .expr m' => RMExpr m m'
  | .ActionEq u, .actionEq u' => RUid u u'
  | .UidIn v us t e, .uidIn v' us' t' e' =>
    absVar v = v' ∧ List.Forall₂ RUid us.val us' ∧ RCode t t' ∧ RCode e e'
  | .TypeIs v n t e, .typeIs v' n' t' e' => absVar v = v' ∧ RName n n' ∧ RCode t t' ∧ RCode e e'
  | .Lit b, .lit b' => b = b'
  | .Pick d, .pick d' => d.val = d'
  | .SetRes k, .setRes k' => k.val = k'
  | .SetErr k, .setErr k' => k.val = k'
  | .Seq a b, .seq a' b' => RCode a a' ∧ RCode b b'
  | .Cond t e, .cond t' e' => RCode t t' ∧ RCode e e'
  | .Handle b h, .handle b' h' => RCode b b' ∧ RCode h h'
  | .Guard m t, .guard m' t' => RMExpr m m' ∧ RCode t t'
  | .Halt, .halt => True
  | .Skip, .skip => True
  | _, _ => False

/-! ### Clones -/

open cedarc_kernel.clone in
theorem clone_ext_op_ok (o : cedarc_kernel.bytecode.ExtOp) (r) (h : clone_ext_op o = ok r) :
    r = o := by
  unfold clone_ext_op at h; cases o <;> simpa using h.symm

open cedarc_kernel.clone in
theorem clone_attr_hint_ok (a : cedarc_kernel.bytecode.AttrHint) (r)
    (h : clone_attr_hint a = ok r) : r = a := by
  unfold clone_attr_hint at h
  cases a with
  | Ety t =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_name_ok _ _ hv]
  | _ => simpa using h.symm

open cedarc_kernel.clone in
theorem clone_num_kind_ok (k : cedarc_kernel.bytecode.NumKind) (r) (h : clone_num_kind k = ok r) :
    r = k := by
  unfold clone_num_kind at h; cases k <;> simpa using h.symm

open cedarc_kernel.clone in
theorem clone_error_ok (e : cedarc_kernel.bytecode.Error) (r) (h : clone_error e = ok r) :
    r = e := by
  unfold clone_error at h; cases e <;> simpa using h.symm

open cedarc_kernel.clone in
theorem clone_opt_u8_ok (p : Option Std.U8) (r) (h : clone_opt_u8 p = ok r) : r = p := by
  unfold clone_opt_u8 at h; cases p <;> simpa using h.symm

open cedarc_kernel.clone in
theorem clone_ip_net_ok (n : cedar_common_kernel.ext.ipaddr.IpNet) (r) (h : clone_ip_net n = ok r) :
    r = n := by
  unfold clone_ip_net at h
  cases n with
  | V4 c =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_opt_u8_ok _ _ hv]
  | V6 c =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_opt_u8_ok _ _ hv]

open cedarc_kernel.clone in
theorem clone_lit_ok (l : cedarc_kernel.bytecode.Lit) (r) (h : clone_lit l = ok r) : r = l := by
  unfold clone_lit at h
  cases l with
  | Str s =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_bytes_ok _ _ hv]
  | Uid u =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_uid_ok _ _ hv]
  | Ip n =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_ip_net_ok _ _ hv]

open cedarc_kernel.clone in
theorem clone_lits_ok (a : alloc.vec.Vec cedarc_kernel.bytecode.Lit) (r) (h : clone_lits a = ok r) :
    r = a :=
  clone_loop a clone_lit (fun _ _ y h => clone_lit_ok _ y h) (clone_lits_loop a)
    (fun out i => by rw [clone_lits_loop.eq_1]) r h

open cedarc_kernel.clone in
theorem clone_jmp_tbl_ok (a : alloc.vec.Vec (Std.Usize × Std.Usize)) (r)
    (h : clone_jmp_tbl a = ok r) : r = a :=
  clone_loop a (fun x => ok x) (fun _ _ y h => by simpa using h.symm)
    (clone_jmp_tbl_loop a) (fun out i => by rw [clone_jmp_tbl_loop.eq_1]; simp; rfl) r h

open cedarc_kernel.clone in
theorem clone_instr_ok (x : cedarc_kernel.bytecode.Instr) (r) (h : clone_instr x = ok r) :
    r = x := by
  unfold clone_instr at h
  cases x with
  | PushNum k i =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_num_kind_ok _ _ hv]
  | LoadVar v =>
    obtain ⟨v1, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_var_ok _ _ hv]
  | JmpAct v tbl d =>
    obtain ⟨v1, hv, h1⟩ := bind_eq_ok h
    obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2; rw [clone_var_ok _ _ hv, clone_jmp_tbl_ok _ _ hv2]
  | IsType t =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_name_ok _ _ hv]
  | Like p =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_pattern_ok _ _ hv]
  | GetAttr a g =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2; rw [clone_bytes_ok _ _ hv, clone_attr_hint_ok _ _ hv2]
  | HasAttr a =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_bytes_ok _ _ hv]
  | HasAttrs a rs =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
    simp only [Result.ok.injEq] at h2; subst h2; rw [clone_bytes_ok _ _ hv, clone_path_ok _ _ hv2]
  | MkRecord ks =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_path_ok _ _ hv]
  | Ext o =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_ext_op_ok _ _ hv]
  | Raise e =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_error_ok _ _ hv]
  | _ => simpa using h.symm

open cedarc_kernel.clone in
theorem clone_instrs_ok (a : alloc.vec.Vec cedarc_kernel.bytecode.Instr) (r)
    (h : clone_instrs a = ok r) : r = a :=
  clone_loop a clone_instr (fun _ _ y h => clone_instr_ok _ y h) (clone_instrs_loop a)
    (fun out i => by rw [clone_instrs_loop.eq_1]) r h

/-- A clone of related instructions (literals) is related to the same Lean ones. -/
theorem clone_instrs_rel {a : alloc.vec.Vec cedarc_kernel.bytecode.Instr} {l : List Cedarx.Instr}
    (ha : List.Forall₂ RInstr a.val l) {r} (h : cedarc_kernel.clone.clone_instrs a = ok r) :
    List.Forall₂ RInstr r.val l := by
  rw [clone_instrs_ok a r h]; exact ha

theorem clone_lits_rel {a : alloc.vec.Vec cedarc_kernel.bytecode.Lit} {l : List Cedarx.Lit}
    (ha : List.Forall₂ RLit a.val l) {r} (h : cedarc_kernel.clone.clone_lits a = ok r) :
    List.Forall₂ RLit r.val l := by
  rw [clone_lits_ok a r h]; exact ha

/-! ### Equality -/

theorem opt_u8_eq_ok (a b : Option Std.U8) {r : Bool} (h : cedarc_kernel.eq.opt_u8_eq a b = ok r) :
    r = decide (a = b) := by
  unfold cedarc_kernel.eq.opt_u8_eq at h
  cases a <;> cases b <;> simp_all

theorem ip_net_eq_ok (a b : cedar_common_kernel.ext.ipaddr.IpNet) {r : Bool}
    (h : cedarc_kernel.eq.ip_net_eq a b = ok r) : (r = true ↔ a = b) := by
  unfold cedarc_kernel.eq.ip_net_eq at h
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      dsimp only at h
      split at h
      · rename_i e
        rw [opt_u8_eq_ok _ _ h]
        cases x; cases y; simp_all
      · rename_i e
        simp only [Result.ok.injEq] at h; subst h
        cases x; cases y; simp_all
    | V6 y => simp_all
  | V6 x =>
    cases b with
    | V4 y => simp_all
    | V6 y =>
      dsimp only at h
      split at h
      · rename_i e
        rw [opt_u8_eq_ok _ _ h]
        cases x; cases y; simp_all
      · rename_i e
        simp only [Result.ok.injEq] at h; subst h
        cases x; cases y; simp_all

theorem opt_map_val_inj {n : Nat} {p q : Option (BitVec n)}
    (h : p.map BitVec.toNat = q.map BitVec.toNat) : p = q := by
  cases p <;> cases q <;> simp_all [BitVec.toNat_inj]

theorem opt_map_u8_inj {p q : Option Std.U8} (h : p.map (·.val) = q.map (·.val)) : p = q := by
  cases p <;> cases q <;> simp_all
  exact UScalar.eq_of_val_eq h

theorem absIp_inj {a b : cedar_common_kernel.ext.ipaddr.IpNet} (h : absIp a = absIp b) : a = b := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      simp only [absIp, Prod.mk.injEq, true_and] at h
      have e1 : x.addr = y.addr := UScalar.eq_of_val_eq h.1
      have e2 := opt_map_u8_inj h.2
      cases x; cases y; simp_all
    | V6 y => simp [absIp] at h
  | V6 x =>
    cases b with
    | V4 y => simp [absIp] at h
    | V6 y =>
      simp only [absIp, Prod.mk.injEq, true_and] at h
      have e1 : x.addr = y.addr := UScalar.eq_of_val_eq h.1
      have e2 := opt_map_u8_inj h.2
      cases x; cases y; simp_all

theorem absIP_inj {a b : Cedar.Spec.Ext.IPAddr.IPNet} (h : absIP a = absIP b) : a = b := by
  cases a with
  | V4 x =>
    cases b with
    | V4 y =>
      simp only [absIP, Prod.mk.injEq, true_and] at h
      have e1 : x.addr = y.addr := BitVec.toNat_inj.mp h.1
      have e2 := opt_map_val_inj h.2
      cases x; cases y; simp_all
    | V6 y => simp [absIP] at h
  | V6 x =>
    cases b with
    | V4 y => simp [absIP] at h
    | V6 y =>
      simp only [absIP, Prod.mk.injEq, true_and] at h
      have e1 : x.addr = y.addr := BitVec.toNat_inj.mp h.1
      have e2 := opt_map_val_inj h.2
      cases x; cases y; simp_all

theorem ip_net_eq_rel {a b : cedar_common_kernel.ext.ipaddr.IpNet} {a' b' : Cedar.Spec.Ext.IPAddr.IPNet} (ha : RIp a a')
    (hb : RIp b b') {r : Bool} (h : cedarc_kernel.eq.ip_net_eq a b = ok r) : r = decide (a' = b') := by
  have e := ip_net_eq_ok a b h
  have : a = b ↔ a' = b' := by
    constructor
    · intro e; subst e; exact absIP_inj (by rw [← ha, ← hb])
    · intro e; subst e; exact absIp_inj (by rw [ha, hb])
  rw [this] at e
  cases r <;> simp_all

/-- `lit_eq` is `==` on `Lit`, as `internLit` (`Compiler.lean:67`) uses it. -/
theorem lit_eq_rel {a b : cedarc_kernel.bytecode.Lit} {a' b' : Cedarx.Lit} (ha : RLit a a')
    (hb : RLit b b') {r : Bool} (h : cedarc_kernel.eq.lit_eq a b = ok r) : r = decide (a' = b') := by
  unfold cedarc_kernel.eq.lit_eq at h
  cases a <;> cases a' <;> simp only [RLit] at ha <;> cases b <;> cases b' <;>
    simp only [RLit] at hb <;> simp only [Result.ok.injEq] at h
  all_goals first
    | (subst h; simp)
    | (rw [bytes_eq_rel ha hb h]; simp)
    | (rw [uid_eq_rel ha hb h]; simp)
    | (rw [ip_net_eq_rel ha hb h]; simp)

end KernelProofs
