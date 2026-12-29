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
import CedarcProofs.Total.Load
import CedarcProofs.Total.Wire

/-!
# Totality of the arena seeding

`seed_lit`, `seed_lits_list` and `seed_lits` return `ok` when the arena `seedLits` returns has at
most `Usize.max` bytes: the kernel arena is a `Vec<u8>`, and the bytes of the arena are written
in the compiled policy set, so this follows from the bound on the size of the output.
-/
open Aeneas Aeneas.Std Result
open Cedarx Cedarx.Packed
namespace CedarcProofs
open cedarc_kernel

theorem size_pushStr (a : Arena) (s : String) :
    (a.pushStr s).1.data.size = a.data.size + 5 + s.toUTF8.size := by
  simp only [Arena.pushStr, size_pushBytes, size_pushU32, size_pushU8]

theorem size_pushUid (a : Arena) (t e : String) :
    (a.pushUid t e).1.data.size = a.data.size + 9 + t.toUTF8.size + e.toUTF8.size := by
  simp only [Arena.pushUid, size_pushBytes, size_pushU32, size_pushU8]; omega

theorem size_pushIpNet (a : Arena) (n : Cedar.Spec.IPAddr) :
    (a.pushIpNet n).1.data.size = a.data.size + 19 := by
  unfold Arena.pushIpNet
  obtain ⟨v6, pre, hi, lo⟩ := ipFields n
  simp only [Arena.pushIp, size_pushU64, size_pushU8]

theorem seedOne_size (a : Arena) (l : Cedarx.Lit) : a.data.size ≤ (seedOne a l).1.data.size := by
  cases l <;> simp [seedOne, size_pushStr, size_pushUid, size_pushIpNet] <;> omega

theorem seedLitsList_size (ls : List Cedarx.Lit) :
    ∀ (a : Arena) (refs : Array Ref), a.data.size ≤ (seedLitsList a refs ls).1.data.size := by
  induction ls with
  | nil => intro a refs; simp [seedLitsList]
  | cons l ls ih =>
    intro a refs
    rw [seedLitsList_cons]
    exact Nat.le_trans (seedOne_size a l) (ih _ _)

theorem seed_lit_total {a : bytecode.Arena} {a' : Arena} (ha : RArena a a')
    {l : bytecode.Lit} {l' : Cedarx.Lit} (hl : RLit l l')
    (hb : (seedOne a' l').1.data.size ≤ Usize.max) :
    ∃ r, load.seed_lit a l = ok r := by
  have hsz := rarena_size ha
  unfold load.seed_lit
  cases l <;> cases l' <;> simp only [RLit] at hl
  · rename_i s s'
    simp only [seedOne, size_pushStr] at hb
    have hs := size_of_rstr hl
    obtain ⟨r, hr, -⟩ := spec_ok_exists (push_str_total a s (by omega))
    exact ⟨r, hr⟩
  · rename_i u u'
    simp only [seedOne, size_pushUid] at hb
    obtain ⟨v, hv⟩ := enc_name_total hl.1 (by omega)
    have hvs := size_of_rstr (enc_name_rel hl.1 hv)
    have hes := size_of_rstr hl.2
    obtain ⟨r, hr, -⟩ := spec_ok_exists (push_uid_total a v u.eid (by omega))
    exact ⟨r, by simp [hv, hr]⟩
  · rename_i n n'
    simp only [seedOne, size_pushIpNet] at hb
    obtain ⟨r, hr, -⟩ := spec_ok_exists (push_ip_net_total a n (by omega))
    exact ⟨r, hr⟩

theorem seed_lits_list_loop_total {ls : alloc.vec.Vec bytecode.Lit} {ls' : List Cedarx.Lit}
    (hl : List.Forall₂ RLit ls.val ls') :
    ∀ n (a : bytecode.Arena) (refs : alloc.vec.Vec Std.U32) (i : Usize) (a' : Arena)
      (refs' : Array Ref), ls.val.length - i.val = n → RArena a a' → refs.val.length = i.val →
      (seedLitsList a' refs' (ls'.drop i.val)).1.data.size ≤ Usize.max →
      ∃ r, load.seed_lits_list_loop ls a refs i = ok r := by
  have hlen := hl.length_eq
  have hll := vec_len_le ls
  intro n
  induction n with
  | zero =>
    intro a refs i a' refs' hn ha hr hb
    rw [load.seed_lits_list_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    simp only [this, ↓reduceIte]
    exact ⟨_, rfl⟩
  | succ n ih =>
    intro a refs i a' refs' hn ha hr hb
    rw [load.seed_lits_list_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len ls := by rw [usize_lt_len]; omega
    have hlt' : i.val < ls.val.length := by rw [usize_lt_len] at hlt; exact hlt
    simp only [hlt, ↓reduceIte]
    rw [index_ok _ _ hlt', Std.bind_ok]
    have hil : i.val < ls'.length := by omega
    have ec := hl.get hlt' hil
    simp only [List.get_eq_getElem] at ec
    rw [List.drop_eq_getElem_cons hil, seedLitsList_cons] at hb
    have hb1 := seedLitsList_size (ls'.drop (i.val + 1)) (seedOne a' ls'[i.val]).1
      (refs'.push (seedOne a' ls'[i.val]).2)
    obtain ⟨⟨a1, rf⟩, hs⟩ := seed_lit_total ha ec (by omega)
    obtain ⟨e1, e2⟩ := seed_lit_rel ha ec hs
    rw [hs, Std.bind_ok]
    show ∃ r, (do
      let refs1 ← refs.push rf
      let i2 ← i + 1#usize
      load.seed_lits_list_loop ls a1 refs1 i2) = ok r
    obtain ⟨refs1, hr1, er1⟩ := push_ok refs rf (by omega)
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
    rw [hr1, Std.bind_ok, hi1, Std.bind_ok]
    refine ih a1 refs1 i1 _ (refs'.push (seedOne a' ls'[i.val]).2) (by omega) e1
      (by rw [er1]; simp; omega) ?_
    rw [ei1]; exact hb

theorem seed_lits_total {ls : alloc.vec.Vec bytecode.Lit} {ls' : Array Cedarx.Lit}
    (hl : List.Forall₂ RLit ls.val ls'.toList)
    (hb : (seedLits ls').1.data.size ≤ Usize.max) : ∃ r, load.seed_lits ls = ok r := by
  unfold load.seed_lits load.seed_lits_list
  have := seed_lits_list_loop_total hl _ (⟨alloc.vec.Vec.new Std.U8⟩ : bytecode.Arena)
    (alloc.vec.Vec.new Std.U32) 0#usize {} #[] rfl
    (by simp [RArena, RBytes, alloc.vec.Vec.new, ByteArray.emptyWithCapacity]; rfl) (by simp)
    (by simpa [seedLits] using hb)
  exact this

theorem to_packed_prog_total {c : bytecode.CompiledProg} {c' : Cedarx.CompiledProg}
    (hc : RCompiledProg c c') (hb : (seedLits c'.lits).1.data.size ≤ Usize.max)
    (hn : ∀ n', Cedarx.Instr.isType n' ∈ c'.instrs.toList →
      (encName n').toUTF8.size ≤ Usize.max) :
    ∃ r, load.to_packed_prog c = ok r := by
  unfold load.to_packed_prog
  obtain ⟨⟨arena, refs⟩, hs⟩ := seed_lits_total hc.2.1 hb
  rw [hs, Std.bind_ok]
  show ∃ r, (do
    let prog ← load.to_packed_prog_loop c.instrs refs (alloc.vec.Vec.new bytecode.PInstr) 0#usize
    ok (prog, arena)) = ok r
  have hlen := hc.1.length_eq
  obtain ⟨p, hp, -⟩ := spec_ok_exists (to_packed_prog_loop_spec c.instrs refs
    (alloc.vec.Vec.new bytecode.PInstr) 0#usize (by simp) (by
      intro j hj n hjn
      have hr := hc.1.get hj (by omega)
      simp only [List.get_eq_getElem] at hr
      rw [hjn] at hr
      generalize hx : c'.instrs.toList[j] = x at hr
      cases x <;> simp only [RInstr] at hr
      rename_i t'
      exact enc_name_total hr (hn t' (by rw [← hx]; exact List.getElem_mem _))))
  exact ⟨(p, arena), by rw [hp, Std.bind_ok]⟩

end CedarcProofs
