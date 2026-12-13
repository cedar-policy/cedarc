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
  CedarxSpec.Thm.VM.SimIp — `SimOK` for the IP extension opcodes
  `.ext .isIpv4`, `.ext .isIpv6`, `.ext .isLoopback`, `.ext .isMulticast` and
  `.ext .isInRange` (packed `ipisv4`, `ipisv6`, `iploop`, `ipmcst`, `iprnge`).

  An operand that is not an `ipaddr` makes Cedar's `call` return `typeError`, so
  the abstract step faults (`ext_ip1_err`, `call_isInRange_cases`). On `ipaddr` operands
  the cell holds an arena ref whose packed fields are `ipFields ip` (the IP
  clause of `VCorr`), and the `Thm/VM/IpOps.lean` lemmas equate the VM's result
  with the Cedar function. `isInRange n` is variadic: the deepest of its `n`
  cells (`pays[sp-n]`) is the target, and `ipInRangeAny` scans the `n - 1` range
  cells above it, as Cedar's `List.any` scans the ranges (`ipInRangeAny_eq`).
-/
module

public import CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Thm.VM.SimFrame
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.VM
import all CedarxSpec.Thm.VM.ValCorrEq
import all CedarxSpec.Thm.VM.ValCorrBasic
import all CedarxSpec.Thm.VM.ValCorrCopy
import CedarxSpec.Thm.VM.SimScalar
import CedarxSpec.Thm.VM.IpOps

namespace Cedarx.Simulate

open Cedar.Spec
open Cedarx.Packed
open Cedarx.Packed.IpOps
open Cedarx.InstrSem

/-! ### Operand shapes -/

private theorem ip_or_not (v : Value) :
    (∃ ip, v = .ext (.ipaddr ip)) ∨ ∀ ip, v ≠ .ext (.ipaddr ip) := by
  by_cases h : ∃ ip, v = .ext (.ipaddr ip)
  · exact .inl h
  · exact .inr fun ip he => h ⟨ip, he⟩

private theorem ext_ip1_err {op : ExtOp} {v : Value} (h : ∀ ip, v ≠ .ext (.ipaddr ip))
    (hop : op = .isIpv4 ∨ op = .isIpv6 ∨ op = .isLoopback ∨ op = .isMulticast) :
    extCall op [v] = .error .typeError := by
  rcases hop with rfl | rfl | rfl | rfl <;>
  (rcases v with _ | _ | _ | x
   all_goals try (simp [extCall, ExtOp.fn, call]; done)
   cases x <;> simp_all [extCall, ExtOp.fn, call])

/-- The shape of Cedar's `IPAddr.ip` operand list for `mapM` in `isInRange`. -/
private theorem mapM_ip_cases : ∀ (vs : List Value),
    (vs.mapM fun | Value.ext (Ext.ipaddr a) => Except.ok a | _ => Except.error Error.typeError) =
      .error .typeError ∨
    ∃ ips : List IPAddr, vs = ips.map (fun ip => .ext (.ipaddr ip)) ∧
      (vs.mapM fun | Value.ext (Ext.ipaddr a) => Except.ok a | _ => Except.error Error.typeError) =
        .ok ips
  | [] => .inr ⟨[], rfl, rfl⟩
  | v :: vs => by
    rcases mapM_ip_cases vs with h | ⟨ips, rfl, h⟩
    · left
      simp only [List.mapM_cons, bind, Except.bind]
      split
      · rename_i heq; split at heq <;> simp_all
      · simp_all
    · rcases v with _ | _ | _ | x
      all_goals try (left; simp [List.mapM_cons, bind, Except.bind]; done)
      cases x
      all_goals try (left; simp [List.mapM_cons, bind, Except.bind]; done)
      rename_i ip
      right
      exact ⟨ip :: ips, rfl, by simp [List.mapM_cons, bind, Except.bind, h, pure, Except.pure]⟩

/-- Cedar's variadic `isInRange` either is a `typeError`, or its operands are a
    target IP and a list of range IPs and it returns whether any range holds the
    target. -/
private theorem call_isInRange_cases (vs : List Value) :
    call .isInRange vs = .error .typeError ∨
    ∃ (tip : IPAddr) (ips : List IPAddr),
      vs = .ext (.ipaddr tip) :: ips.map (fun ip => .ext (.ipaddr ip)) ∧
      call .isInRange vs = .ok (.prim (.bool (ips.any (tip.inRange ·)))) := by
  rcases vs with _ | ⟨t, _ | ⟨r, rs⟩⟩
  · simp [call]
  · simp [call]
  have hc : call .isInRange (t :: r :: rs) = (do
      let t ← match t with | .ext (.ipaddr a) => .ok a | _ => .error .typeError
      let rs ← (r :: rs).mapM fun
        | Value.ext (Ext.ipaddr a) => Except.ok a | _ => Except.error Error.typeError
      .ok (.prim (.bool (rs.any (t.inRange ·))))) := rfl
  rw [hc]
  rcases mapM_ip_cases (r :: rs) with h | ⟨ips, he, h⟩
  · left
    simp only [bind, Except.bind]
    split <;> simp_all
  · rcases t with _ | _ | _ | x
    all_goals try (left; simp [bind, Except.bind]; done)
    cases x
    all_goals try (left; simp [bind, Except.bind]; done)
    rename_i tip
    right
    refine ⟨tip, ips, by rw [he], ?_⟩
    simp only [bind, Except.bind, h]

/-- The IP clause of `CellCorr`. -/
private theorem cell_ip {a : Arena} {ip : IPAddr} {t : UInt8} {p : UInt64}
    (h : CellCorr a (.ext (.ipaddr ip)) t p) :
    (a.ipIsV6 p.toUInt32, a.ipPre p.toUInt32, a.ipHi p.toUInt32, a.ipLo p.toUInt32) =
      ipFields ip := by
  simp only [CellCorr, VCorr] at h
  exact h.2.2.2

set_option hygiene false in
/-- Split one IP operand; leaves the `ipaddr` case with `hf` the field equation. -/
local macro "sim_ip1" : tactic => `(tactic| (
  sim_intro
  simp only [toPInstr, exec1, popN, extArity]
  rcases stk with _ | ⟨v, rest⟩
  · simp [stepRel_fault]
  obtain ⟨h₁, _, hrest⟩ := hst
  simp only [List.length_cons, Nat.add_sub_cancel, sub_two] at *
  simp only [Nat.le_add_left, ↓reduceIte, List.take, List.drop, List.reverse_cons,
    List.reverse_nil, List.nil_append]
  rcases ip_or_not v with ⟨ip, rfl⟩ | hn
  case inr => rw [ext_ip1_err hn (by simp), finish_fault]; exact stepRel_fault _
  have hf := cell_ip h₁
  simp only [extCall, ExtOp.fn, call, finish, stepInstr, Nat.add_sub_cancel, StepRel]
  refine rel_put hts hps (by omega) hrest hl ?_ (canonical_prim _)))

/-- On cells holding the IPs `ips`, `ipInRangeAny` is Cedar's `any` over them. -/
private theorem ipInRangeAny_eq {a : Arena} {tags : ByteArray} {pays : Array UInt64} {t : Ref}
    {tip : IPAddr} (ht : (a.ipIsV6 t, a.ipPre t, a.ipHi t, a.ipLo t) = ipFields tip) :
    ∀ {start : Nat} {ips : List IPAddr},
      CellsCorr a tags pays start (ips.map fun ip => .ext (.ipaddr ip)) →
      ipInRangeAny a t pays start ips.length = ips.any (tip.inRange ·)
  | _, [], _ => rfl
  | _, _ :: _, ⟨h, hr⟩ => by
    simp only [List.length_cons, ipInRangeAny, List.any_cons]
    rw [ipInRange_eq ht (cell_ip h), ipInRangeAny_eq ht hr]

/-! ### Opcodes -/

public theorem sim_isIpv4 : SimOK (.ext .isIpv4) := by
  sim_ip1
  exact cell_bool_of_eq (ipisv4_eq hf)

public theorem sim_isIpv6 : SimOK (.ext .isIpv6) := by
  sim_ip1
  exact cell_bool_of_eq (ipisv6_eq hf)

public theorem sim_isLoopback : SimOK (.ext .isLoopback) := by
  sim_ip1
  exact cell_bool_of_eq (ipIsLoopback_eq hf)

public theorem sim_isMulticast : SimOK (.ext .isMulticast) := by
  sim_ip1
  exact cell_bool_of_eq (ipIsMulticast_eq hf)

public theorem sim_isInRange (n : Nat) : SimOK (.ext (.isInRange n)) := by
  sim_intro
  simp only [toPInstr, exec1, extArity]
  by_cases hn : n ≤ stk.length
  case neg => simp [popN, hn, stepRel_fault]
  obtain ⟨xs, rest, rfl, rfl⟩ : ∃ xs rest, stk = xs ++ rest ∧ xs.length = n :=
    ⟨stk.take n, stk.drop n, (List.take_append_drop n stk).symm, by simp; omega⟩
  rw [popN_append]
  obtain ⟨hcells, -, hrest⟩ := stackRel_split xs rest hst
  simp only [extCall, ExtOp.fn]
  rcases call_isInRange_cases xs.reverse with h | ⟨tip, ips, he, h⟩
  · rw [h, finish_fault]; exact stepRel_fault _
  have hlx : xs.length = ips.length + 1 := by
    simpa using congrArg List.length he
  rw [he] at hcells
  obtain ⟨ht, hr⟩ := hcells
  rw [h]
  simp only [finish, stepInstr, StepRel, List.length_append,
    show xs.length + rest.length - xs.length = rest.length by omega,
    show xs.length - 1 = ips.length by omega]
  refine rel_put hts hps (by simp at hlen; omega) hrest hl ?_ (canonical_prim _)
  exact cell_bool_of_eq (ipInRangeAny_eq (cell_ip ht) hr)

end Cedarx.Simulate
