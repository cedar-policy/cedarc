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

import CedarxKernel
import CedarxProofs.Heights

/-!
# `prog.verify` accepts a program with a consistent height assignment

`Heights.verify_wf` says that a program `verify` accepts is well formed. This file proves the
converse for the programs the compiler writes. A partial assignment `H` of stack heights to
instruction indices (`HCons`) is consistent if `H 0 = some 0` and, at each instruction `pc` with
`H pc = some k`, the instruction can run at height `k` (`LocalOk`: its operands are well formed,
it pops at most `k` cells) and each successor `s` of `pc` is a later instruction with
`H s = some (k - pop + push)`. Then `verify` returns `Ok`.

* `join_ok`, `join_table_loop_ok`, `join_extra_ok`: the joins return `Ok` when the target is
  later, in range, and has no height yet or the height of the join.
* `verify_complete`: `verify ops lits` returns `Ok p` when `ops` has a consistent assignment,
  fewer than `NO_HEIGHT` instructions and, for each of its instructions, `OpOk` (the operand
  checks of `pre`) at the assigned height.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel

namespace CedarxProofs.Heights

/-- `join` returns `Ok` when the target `t` is a later instruction in range that has no height
    or the height `h`; it then has the height `h`, and no other height changes. -/
theorem join_ok (hs : alloc.vec.Vec Std.U32) (n pc t : Std.Usize) (h : Std.U32)
    (hl : hs.length = n.val) (hpt : pc.val < t.val) (htn : t.val < n.val)
    (hc : hgt hs.val t.val = NOH ∨ hgt hs.val t.val = h.val) (hh : h.val ≠ NOH) :
    prog.join hs n pc t h ⦃ r hs' => r = .Ok () ∧ hs'.length = n.val ∧
      (∀ k, hgt hs.val k ≠ NOH → hgt hs'.val k = hgt hs.val k) ∧
      (∀ k, k ≠ t.val → hgt hs'.val k = hgt hs.val k) ∧ hgt hs'.val t.val = h.val ⦄ := by
  unfold prog.join
  have hn1 : ¬ (t ≤ pc) := by scalar_tac
  have hn2 : ¬ (t ≥ n) := by scalar_tac
  simp only [hn1, hn2, ↓reduceIte, Bool.false_eq_true]
  step as ⟨cur, hcur⟩
  have hcur' : hgt hs.val t.val = cur.val := by rw [hgt_of_lt _ _ (by scalar_tac), hcur]
  split
  next he =>
    step as ⟨x, back, hx, hback⟩
    simp only [hback, alloc.vec.Vec.set_length]
    refine ⟨hl, fun k hk => ?_, fun k hk => ?_, ?_⟩
    · simp only [alloc.vec.Vec.set_val_eq, hgt_set]
      split
      · next hh' => obtain ⟨rfl, _⟩ := hh'; rw [hcur'] at hk; exact absurd ((eq_noh_iff _).mp he) hk
      · rfl
    · simp only [alloc.vec.Vec.set_val_eq, hgt_set]; simp [hk]
    · simp only [alloc.vec.Vec.set_val_eq, hgt_set]; simp; scalar_tac
  split
  next _ he =>
    simp only [WP.spec_ok]
    exact ⟨rfl, hl, fun _ _ => rfl, fun _ _ => rfl, by rw [hcur', he]⟩
  · next hne1 hne2 =>
    exfalso
    rcases hc with hc | hc
    · apply hne1; rw [hcur'] at hc; simp [(eq_noh_iff _).mpr hc]
    · apply hne2; rw [hcur'] at hc; simp [UScalar.eq_of_val_eq hc]

/-- `join_table_loop` returns `Ok` when every target of the table is a later instruction in range
    that has no height or the height `h`. -/
theorem join_table_loop_ok (op : prog.Op) (hs : alloc.vec.Vec Std.U32) (n pc : Std.Usize)
    (tbl : alloc.vec.Vec (Std.U32 × Std.U32 × Std.U32)) (d h : Std.U32) (i : Std.Usize)
    (hop : ∀ t, TblTarget op t ↔ (t = d.val ∨ ∃ e ∈ tbl.val, t = e.2.1.val))
    (hl : hs.length = n.val) (hh : h.val ≠ NOH)
    (hT : ∀ t, TblTarget op t → pc.val < t ∧ t < n.val ∧ (hgt hs.val t = NOH ∨ hgt hs.val t = h.val))
    (hdone : ∀ j (hj : j < tbl.val.length), j < i.val → hgt hs.val (tbl.val[j]).2.1.val = h.val) :
    prog.join_table_loop hs n pc tbl d h i ⦃ r hs' =>
      r = .Ok () ∧ hs'.length = n.val ∧ Grow hs.val hs'.val pc.val h.val ∧
        (∀ t, TblTarget op t → hgt hs'.val t = h.val) ∧
        (∀ k, hgt hs'.val k ≠ hgt hs.val k → TblTarget op k) ⦄ := by
  rw [prog.join_table_loop.eq_1]
  split
  · next hlt =>
    have hil : i.val < tbl.val.length := by simpa [alloc.vec.Vec.len] using hlt
    step as ⟨e1, e2, e3, he⟩
    step as ⟨i2, hi2⟩
    have hev : (tbl.val[i.val]).2.1 = e2 := by rw [← he]
    have hi2v : i2.val = e2.val := by rw [hi2]; scalar_tac
    have ht2 : TblTarget op i2.val := by
      rw [hop, hi2v]; exact Or.inr ⟨tbl.val[i.val], List.getElem_mem hil, by rw [hev]⟩
    obtain ⟨b1, b2, b3⟩ := hT _ ht2
    step with join_ok hs n pc i2 h hl b1 b2 b3 hh as ⟨r, hs1, hr, hl1, hk1, hu1, ho1⟩
    subst hr
    have hl1v : hs1.val.length = hs.val.length := by
      simp only [alloc.vec.Vec.length] at hl1 hl; omega
    have g1 : Grow hs.val hs1.val pc.val h.val := Grow.join hl1v hk1 hu1 ⟨b1, ho1⟩
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    step as ⟨i3, hi3⟩
    apply WP.spec_mono (join_table_loop_ok op hs1 n pc tbl d h i3 hop hl1 hh ?_ ?_)
    · rintro ⟨r, hs'⟩ ⟨hr, a, g2, c, chg⟩
      refine ⟨hr, a, Grow.trans g1 g2, c, fun k hk => ?_⟩
      by_cases e : hgt hs1.val k = hgt hs.val k
      · exact chg k (by rw [e]; exact hk)
      · have : k = i2.val := by
          by_contra hne; exact e (hu1 k hne)
        rw [this]; exact ht2
    · intro t ht
      obtain ⟨c1, c2, c3⟩ := hT t ht
      refine ⟨c1, c2, ?_⟩
      by_cases ht' : t = i2.val
      · right; rw [ht', ho1]
      · rw [hu1 t ht']; exact c3
    · intro j hj hji
      by_cases hji' : j < i.val
      · have := hdone j hj hji'
        rw [hk1 _ (by rw [this]; exact hh), this]
      · have : j = i.val := by scalar_tac
        subst this
        rw [hev, ← hi2v, ho1]
  · next hge =>
    have hil : tbl.val.length ≤ i.val := by simp [alloc.vec.Vec.len] at hge; scalar_tac
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = d.val := by rw [hi2]; scalar_tac
    have ht2 : TblTarget op i2.val := by rw [hop, hi2v]; exact Or.inl rfl
    obtain ⟨b1, b2, b3⟩ := hT _ ht2
    step with join_ok hs n pc i2 h hl b1 b2 b3 hh as ⟨r, hs1, hr, hl1, hk1, hu1, ho1⟩
    subst hr
    have hl1v : hs1.val.length = hs.val.length := by
      simp only [alloc.vec.Vec.length] at hl1 hl; omega
    refine ⟨rfl, hl1, Grow.join hl1v hk1 hu1 ⟨b1, ho1⟩, fun t ht => ?_, fun k hk => ?_⟩
    · rcases (hop t).1 ht with rfl | ⟨e, hem, rfl⟩
      · rw [← hi2v]; exact ho1
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hem
        have := hdone j hj (by omega)
        rw [hk1 _ (by rw [this]; exact hh), this]
    · have : k = i2.val := by
        by_contra hne; exact hk (hu1 k hne)
      rw [this]; exact ht2
termination_by tbl.length - i.val
decreasing_by scalar_decr_tac

theorem join_extra_ok (hs : alloc.vec.Vec Std.U32) (n pc : Std.Usize) (op : prog.Op)
    (h : Std.U32) (hl : hs.length = n.val) (hh : h.val ≠ NOH)
    (hT : ∀ t, TblTarget op t →
      pc.val < t ∧ t < n.val ∧ (hgt hs.val t = NOH ∨ hgt hs.val t = h.val)) :
    prog.join_extra hs n pc op h ⦃ r hs' =>
      r = .Ok () ∧ hs'.length = n.val ∧ Grow hs.val hs'.val pc.val h.val ∧
        (∀ t, TblTarget op t → hgt hs'.val t = h.val) ∧
        (∀ k, hgt hs'.val k ≠ hgt hs.val k → TblTarget op k) ⦄ := by
  unfold prog.join_extra
  cases op
  case JmpAct tbl d =>
    simp only [prog.join_table]
    exact join_table_loop_ok _ hs n pc tbl d h 0#usize (fun t => Iff.rfl) hl hh hT
      (by intro j _ hj; simp at hj)
  case JmpUid v tbl d =>
    simp only [prog.join_table]
    exact join_table_loop_ok _ hs n pc tbl d h 0#usize (fun t => Iff.rfl) hl hh hT
      (by intro j _ hj; simp at hj)
  all_goals
    simp only [WP.spec_ok]
    exact ⟨rfl, hl, Grow.refl _ _ _, fun t ht => by simp [TblTarget] at ht, fun k hk => absurd rfl hk⟩

theorem mkrec_ok_loop_ok (m : Std.U32) (v : alloc.vec.Vec Std.U32) (i : Std.Usize)
    (hv : ∀ k (hk : k < v.val.length), v.val[k].val < m.val) :
    prog.mkrec_ok_loop m v i ⦃ b => b = true ⦄ := by
  rw [prog.mkrec_ok_loop.eq_1]
  split
  · step as ⟨x, hx⟩
    have : x.val < m.val := by
      rw [hx]; exact hv _ (by rename_i hlt; have : i.val < v.val.length := by simpa [alloc.vec.Vec.len] using hlt
                              exact this)
    split
    · exfalso; scalar_tac
    · step as ⟨i1, hi1⟩
      exact mkrec_ok_loop_ok m v i1 hv
  · simp
termination_by v.length - i.val
decreasing_by scalar_decr_tac

theorem mkrec_ok_ok (m : prog.MkRec) (hm : MkRecWf m) : prog.mkrec_ok m ⦃ b => b = true ⦄ := by
  unfold prog.mkrec_ok
  simp only
  have : alloc.vec.Vec.len m.keys = alloc.vec.Vec.len m.idx := by
    obtain ⟨h1, _⟩ := hm
    apply UScalar.eq_of_val_eq; simpa [alloc.vec.Vec.len, alloc.vec.Vec.length] using h1
  simp only [this, ne_eq, not_true_eq_false, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
  exact mkrec_ok_loop_ok m.n m.idx 0#usize hm.2

/-- The checks of `pre` pass when `OpOk` holds. -/
theorem pre_ok {Q : (core.result.Result Std.U32 prog.VerifyError × alloc.vec.Vec Std.U32) → Prop}
    (hs : alloc.vec.Vec Std.U32) (pc : Std.Usize) (h : Std.U32) (op : prog.Op)
    (k : Result ((core.result.Result Std.U32 prog.VerifyError) × (alloc.vec.Vec Std.U32)))
    (hok : OpOk op h.val) (hk : k ⦃ r => Q r ⦄) : pre hs pc h op k ⦃ r => Q r ⦄ := by
  cases op
  case HasAttrs c =>
    simp only [pre]
    have : ¬ (alloc.vec.Vec.len c = 0#usize) := by
      intro e; have := congrArg Std.UScalar.val e
      simp only [OpOk, alloc.vec.Vec.len, alloc.vec.Vec.length] at hok this
      scalar_tac
    simp [this, hk]
  case MkRec m =>
    simp only [pre]
    step with mkrec_ok_ok m hok as ⟨b, hb⟩
    simp [hb, hk]
  case IpRange i =>
    simp only [pre]
    have : i ≠ 0#uscalar := by
      intro e; subst e; simp only [OpOk] at hok; exact absurd hok (by decide)
    split
    · exfalso; exact this rfl
    · exact hk
  case Pick d =>
    simp only [pre]
    simp only [OpOk] at hok
    split
    · exfalso; scalar_tac
    · exact hk
  case Dup d =>
    simp only [pre]
    simp only [OpOk] at hok
    split
    · exfalso; scalar_tac
    · exact hk
  case TryBeg t =>
    simp only [pre]
    simp only [OpOk] at hok
    split
    · exfalso; rename_i hne
      have : h = 0#u32 := UScalar.eq_of_val_eq (by rw [hok]; rfl)
      rw [this] at hne; simp at hne
    · exact hk
  all_goals exact hk

/-! ### The assignment and the loop invariant -/

/-- At an instruction of the program at `pc` with height `k`: the operands pass the checks of
    `pre`, the instruction pops at most `k` cells, and each successor is a later instruction in
    range with the height after the instruction. -/
def LocalOk (n : Nat) (H : Nat → Option Nat) (pc k : Nat) (op : prog.Op) : Prop :=
  OpOk op k ∧ (effN op).1 ≤ k ∧
    ∀ s, SuccOf op pc s → pc < s ∧ s < n ∧ H s = some (k - (effN op).1 + (effN op).2)

/-- `H` assigns the heights of a program: instruction 0 has height 0, and each instruction with a
    height satisfies `LocalOk`. Instructions without a height are not constrained. -/
structure HCons (ops : List prog.Op) (H : Nat → Option Nat) : Prop where
  ne : 0 < ops.length
  nlt : ops.length < NOH
  h0 : H 0 = some 0
  loc : ∀ pc op k, ops[pc]? = some op → H pc = some k → LocalOk ops.length H pc k op

theorem effN_net (op : prog.Op) : (effN op).2 ≤ (effN op).1 + 1 := by
  cases op <;> simp [effN]

/-- The heights `hs` recorded so far are those of `H`. -/
def Agree (H : Nat → Option Nat) (hs : List Std.U32) : Prop :=
  ∀ q, hgt hs q = NOH ∨ H q = some (hgt hs q)

/-- The invariant of `heights_loop` at `pc` for the assignment `H`. -/
structure ICons (ops : List prog.Op) (H : Nat → Option Nat) (hs : List Std.U32) (pc : Nat) :
    Prop where
  len : hs.length = ops.length
  agree : Agree H hs
  bound : ∀ q, hgt hs q ≠ NOH → hgt hs q ≤ q
  h0 : hgt hs 0 = 0
  pcle : pc ≤ ops.length
  done : ∀ p, p < pc → hgt hs p ≠ NOH → ∀ op, ops[p]? = some op → ∀ s, SuccOf op p s →
    hgt hs s ≠ NOH

/-- One instruction at `pc` with height `h` preserves the invariant, for any `hs'` that agrees
    with `H`, differs from `hs` only at successors of `pc` and gives each of them the height
    after the instruction. -/
theorem icons_next {ops : List prog.Op} {H : Nat → Option Nat} {hs hs' : List Std.U32}
    {pc h h2 : Nat} {op : prog.Op}
    (hI : ICons ops H hs pc) (hop : ops[pc]? = some op) (hh : hgt hs pc = h) (hnoh : h ≠ NOH)
    (hlt : h2 < NOH) (hh2 : h2 ≤ pc + 1) (hl : hs'.length = ops.length) (hag : Agree H hs')
    (hchg : ∀ k, hgt hs' k ≠ hgt hs k → SuccOf op pc k ∧ pc < k ∧ hgt hs' k = h2)
    (hset : ∀ s, SuccOf op pc s → hgt hs' s = h2) :
    ICons ops H hs' (pc + 1) := by
  have heq : ∀ k, k ≤ pc → hgt hs' k = hgt hs k := fun k hk =>
    Classical.byContradiction fun h => by have := (hchg k h).2.1; omega
  have hpcl : pc < ops.length := by
    have := List.getElem?_eq_some_iff.mp hop; exact this.1
  refine ⟨hl, hag, fun q hq => ?_, (heq 0 (Nat.zero_le _)).trans hI.h0, by omega,
    fun p hp hpn op' hop' s hsu => ?_⟩
  · by_cases e : hgt hs' q = hgt hs q
    · rw [e] at hq ⊢; exact hI.bound q hq
    · have := hchg q e
      omega
  · rcases Nat.lt_or_ge p pc with hp' | hp'
    · rw [heq p (by omega)] at hpn
      have := hI.done p hp' hpn op' hop' s hsu
      by_cases e : hgt hs' s = hgt hs s
      · rw [e]; exact this
      · rw [(hchg s e).2.2]; omega
    · have : p = pc := by omega
      subst this
      rw [hop] at hop'; cases hop'
      rw [hset s hsu]; omega

/-- `hs'` differs from `hs` only at positions in `S`, where it has the value `h2`. -/
def Chg (S : Nat → Prop) (h2 : Nat) (hs hs' : List Std.U32) : Prop :=
  ∀ k, hgt hs' k ≠ hgt hs k → S k ∧ hgt hs' k = h2

theorem Chg.refl (S : Nat → Prop) (h2 : Nat) (hs : List Std.U32) : Chg S h2 hs hs :=
  fun _ h => absurd rfl h

theorem Chg.trans {S : Nat → Prop} {h2 : Nat} {hs hs1 hs2 : List Std.U32}
    (c1 : Chg S h2 hs hs1) (c2 : Chg S h2 hs1 hs2) : Chg S h2 hs hs2 := by
  intro k hk
  by_cases e : hgt hs2 k = hgt hs1 k
  · rw [e] at hk; obtain ⟨a, b⟩ := c1 k hk; exact ⟨a, by rw [e]; exact b⟩
  · exact c2 k e

theorem Chg.mono {S T : Nat → Prop} {h2 : Nat} {hs hs' : List Std.U32} (c : Chg S h2 hs hs')
    (hST : ∀ k, S k → T k) : Chg T h2 hs hs' :=
  fun k hk => let ⟨a, b⟩ := c k hk; ⟨hST k a, b⟩

/-- `join` on a target whose height `H` assigns: the invariants are kept. -/
theorem join_agree (H : Nat → Option Nat) (hs : alloc.vec.Vec Std.U32) (n pc t : Std.Usize)
    (h : Std.U32) (hl : hs.length = n.val) (hag : Agree H hs.val) (hpt : pc.val < t.val)
    (htn : t.val < n.val) (hHt : H t.val = some h.val) (hh : h.val ≠ NOH) :
    prog.join hs n pc t h ⦃ r hs' => r = .Ok () ∧ hs'.length = n.val ∧ Agree H hs'.val ∧
      hgt hs'.val t.val = h.val ∧ Chg (fun k => k = t.val) h.val hs.val hs'.val ∧
      (∀ k, hgt hs.val k ≠ NOH → hgt hs'.val k = hgt hs.val k) ⦄ := by
  have hc : hgt hs.val t.val = NOH ∨ hgt hs.val t.val = h.val := by
    rcases hag t.val with e | e
    · exact Or.inl e
    · right; rw [hHt] at e; exact (Option.some.inj e).symm
  apply WP.spec_mono (join_ok hs n pc t h hl hpt htn hc hh)
  rintro hs' ⟨hr, hl', hk, hu, ho⟩
  refine ⟨hr, hl', fun q => ?_, ho, fun k hk' => ?_, hk⟩
  · by_cases e : q = t.val
    · subst e; right; rw [ho, hHt]
    · rw [hu q e]; exact hag q
  · by_cases e : k = t.val
    · exact ⟨e, by rw [e]; exact ho⟩
    · exact absurd (hu k e) hk'

/-- The postcondition of the loop: it returns `Ok`. -/
def OkPost (r : core.result.Result Std.U32 prog.VerifyError × alloc.vec.Vec Std.U32) : Prop :=
  ∃ c, r.1 = .Ok c

theorem body_ok (H : Nat → Option Nat) (ops : alloc.vec.Vec prog.Op) (hs : alloc.vec.Vec Std.U32)
    (n : Std.Usize) (cap : Std.U32) (pc : Std.Usize) (h : Std.U32) (op : prog.Op)
    (hc : HCons ops.val H) (hI : ICons ops.val H hs.val pc.val) (hnl : n.val = ops.length)
    (hpc : pc.val < n.val) (hop : ops.val[pc.val]? = some op) (hh : hgt hs.val pc.val = h.val)
    (hnoh : h.val ≠ NOH)
    (IH : ∀ (hs' : alloc.vec.Vec Std.U32) (cap' : Std.U32) (pc1 : Std.Usize),
      pc1.val = pc.val + 1 → ICons ops.val H hs'.val pc1.val →
      prog.heights_loop ops hs' n cap' pc1 ⦃ r => OkPost r ⦄) :
    body ops hs n cap pc h op ⦃ r => OkPost r ⦄ := by
  have hNO : prog.NO_HEIGHT.val = 4294967295 := noh_val
  have hNO' : NOH = 4294967295 := rfl
  have hlen : hs.length = n.val := by have := hI.len; simp_all [alloc.vec.Vec.length]
  have hnlt := hc.nlt
  have hnl' : n.val = ops.val.length := by simpa [alloc.vec.Vec.length] using hnl
  have hH : H pc.val = some h.val := by
    rcases hI.agree pc.val with e | e
    · exact absurd (hh ▸ e) hnoh
    · rw [hh] at e; exact e
  obtain ⟨hok, hpopk, hsucc⟩ := hc.loc pc.val op h.val hop hH
  have hbd : h.val ≤ pc.val := by
    have := hI.bound pc.val (by rw [hh]; exact hnoh); rwa [hh] at this
  have hnet := effN_net op
  unfold body
  step as ⟨pop, push, hpop, hpush⟩
  split
  · exfalso; scalar_tac
  step as ⟨h2, hh2⟩
  step as ⟨i, hi⟩
  split
  · exfalso; scalar_tac
  step as ⟨i1, hi1⟩
  split
  · exfalso; scalar_tac
  step as ⟨h21, hh21⟩
  have hlt : h21.val < NOH := by scalar_tac
  have hnoh21 : h21.val ≠ NOH := by omega
  have hh21' : h.val - (effN op).1 + (effN op).2 = h21.val := by scalar_tac
  have hpcl : pc.val < ops.length := by omega
  have hle : h21.val ≤ pc.val + 1 := by omega
  have hsuccS : ∀ s, SuccOf op pc.val s →
      pc.val < s ∧ s < ops.length ∧ H s = some h21.val := by
    intro s hs; rw [← hh21']; exact hsucc s hs
  -- Finish a branch: `hs'` is the vector after the joins.
  have fin : ∀ (hs' : alloc.vec.Vec Std.U32) (pc1 : Std.Usize) (cap1 : Std.U32),
      pc1.val = pc.val + 1 → hs'.length = n.val → Agree H hs'.val →
      Chg (SuccOf op pc.val) h21.val hs.val hs'.val →
      (∀ s, SuccOf op pc.val s → hgt hs'.val s = h21.val) →
      prog.heights_loop ops hs' n cap1 pc1 ⦃ r => OkPost r ⦄ := by
    intro hs' pc1 cap1 hp hl' hag hchg hset
    apply IH hs' cap1 pc1 hp
    rw [hp]
    refine icons_next hI hop hh hnoh hlt hle (by simp only [alloc.vec.Vec.length] at hl'; omega)
      hag (fun k hk => ?_) hset
    obtain ⟨a, b⟩ := hchg k hk
    exact ⟨a, (hsuccS k a).1, b⟩
  have hlen' : ∀ hs' : alloc.vec.Vec Std.U32, hs'.length = n.val → hs'.val.length = hs.val.length := by
    intro hs' h; simp only [alloc.vec.Vec.length] at h hlen; omega
  -- The table joins.
  have hT : ∀ t, TblTarget op t → pc.val < t ∧ t < n.val ∧
      (hgt hs.val t = NOH ∨ hgt hs.val t = h21.val) := by
    intro t ht
    obtain ⟨a, b, c⟩ := hsuccS t (Or.inr (Or.inr ht))
    refine ⟨a, by omega, ?_⟩
    rcases hI.agree t with e | e
    · exact Or.inl e
    · right; rw [c] at e; exact (Option.some.inj e).symm
  step with join_extra_ok hs n pc op h21 hlen hnoh21 hT as ⟨r0, hs0, hr0, hl0, g0, hs0set, hs0chg⟩
  subst hr0
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  have c0 : Chg (SuccOf op pc.val) h21.val hs.val hs0.val := fun k hk =>
    ⟨Or.inr (Or.inr (hs0chg k hk)), (g0.wr k hk).2⟩
  have ag0 : Agree H hs0.val := by
    intro q
    by_cases e : hgt hs0.val q = hgt hs.val q
    · rw [e]; exact hI.agree q
    · right; obtain ⟨a, b⟩ := c0 q e
      rw [b]; exact (hsuccS q a).2.2
  have hl0' : hs0.length = n.val := hl0
  step as ⟨j, t, f, hj, ht, hf⟩
  have hjv : (succN op).1 = j := hj.symm
  have hfv : (succN op).2.2 = f := hf.symm
  split
  · next hjt =>
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = t.val := by rw [hi2]; scalar_tac
    have hjt' : (succN op).1 = true := by rw [hjv]; simpa using hjt
    have hs2 : SuccOf op pc.val i2.val := Or.inl ⟨hjt', by rw [hi2v, ht]⟩
    obtain ⟨a1, a2, a3⟩ := hsuccS _ hs2
    step with join_agree H hs0 n pc i2 h21 hl0' ag0 a1 (by omega) a3 hnoh21 as
      ⟨r, hs1, hr, hl1, ag1, ho1, c1, hk1⟩
    subst hr
    simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have c01 : Chg (SuccOf op pc.val) h21.val hs.val hs1.val :=
      Chg.trans c0 (c1.mono fun k hk => by rw [hk]; exact hs2)
    split
    · next hft =>
      step as ⟨i3, hi3⟩
      have hfs : SuccOf op pc.val (pc.val + 1) := Or.inr (Or.inl ⟨by rw [hfv]; simpa using hft, rfl⟩)
      obtain ⟨b1, b2, b3⟩ := hsuccS _ hfs
      have hi3v : i3.val = pc.val + 1 := hi3
      step with join_agree H hs1 n pc i3 h21 hl1 ag1 (by omega) (by omega) (by rw [hi3v]; exact b3)
        hnoh21 as ⟨r1, hs2', hr1, hl2, ag2, ho2, c2, hk2⟩
      subst hr1
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with cap_spec h21 cap as ⟨cap1, hc1⟩
      refine fin hs2' i3 cap1 hi3 hl2 ag2
        (Chg.trans c01 (c2.mono fun k hk => by rw [hk, hi3v]; exact hfs)) ?_
      intro s hss
      rcases hss with ⟨hj1, hse⟩ | ⟨hf1, hse⟩ | htb
      · have : s = i2.val := by rw [hse, hi2v, ht]
        subst this
        rw [hk2 _ (by rw [ho1]; exact hnoh21), ho1]
      · have : s = i3.val := by rw [hse, hi3v]
        subst this
        rw [ho2]
      · rw [hk2 _ (by rw [hk1 _ (by rw [hs0set _ htb]; exact hnoh21), hs0set _ htb]; exact hnoh21),
          hk1 _ (by rw [hs0set _ htb]; exact hnoh21), hs0set _ htb]
    · next hft =>
      step with cap_spec h21 cap as ⟨cap1, hc1⟩
      step as ⟨pc1, hpc1⟩
      refine fin hs1 pc1 cap1 hpc1 hl1 ag1 c01 ?_
      intro s hss
      rcases hss with ⟨hj1, hse⟩ | ⟨hf1, hse⟩ | htb
      · have : s = i2.val := by rw [hse, hi2v, ht]
        subst this
        rw [ho1]
      · exfalso; apply hft; rw [← hfv]; exact hf1
      · rw [hk1 _ (by rw [hs0set _ htb]; exact hnoh21), hs0set _ htb]
  · next hjt =>
    split
    · next hft =>
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = pc.val + 1 := hi2
      have hfs : SuccOf op pc.val (pc.val + 1) := Or.inr (Or.inl ⟨by rw [hfv]; simpa using hft, rfl⟩)
      obtain ⟨b1, b2, b3⟩ := hsuccS _ hfs
      step with join_agree H hs0 n pc i2 h21 hl0' ag0 (by omega) (by omega) (by rw [hi2v]; exact b3)
        hnoh21 as ⟨r, hs1, hr, hl1, ag1, ho1, c1, hk1⟩
      subst hr
      simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
      step with cap_spec h21 cap as ⟨cap1, hc1⟩
      refine fin hs1 i2 cap1 hi2 hl1 ag1
        (Chg.trans c0 (c1.mono fun k hk => by rw [hk, hi2v]; exact hfs)) ?_
      intro s hss
      rcases hss with ⟨hj1, hse⟩ | ⟨hf1, hse⟩ | htb
      · exfalso; apply hjt; rw [← hjv]; exact hj1
      · have : s = i2.val := by rw [hse, hi2v]
        subst this
        rw [ho1]
      · rw [hk1 _ (by rw [hs0set _ htb]; exact hnoh21), hs0set _ htb]
    · next hft =>
      step with cap_spec h21 cap as ⟨cap1, hc1⟩
      step as ⟨pc1, hpc1⟩
      refine fin hs0 pc1 cap1 hpc1 hl0' ag0 c0 ?_
      intro s hss
      rcases hss with ⟨hj1, hse⟩ | ⟨hf1, hse⟩ | htb
      · exfalso; apply hjt; rw [← hjv]; exact hj1
      · exfalso; apply hft; rw [← hfv]; exact hf1
      · exact hs0set _ htb

theorem icons_skip {ops : List prog.Op} {H : Nat → Option Nat} {hs : List Std.U32} {pc : Nat}
    (hI : ICons ops H hs pc) (hpc : pc < ops.length) (hn : hgt hs pc = NOH) :
    ICons ops H hs (pc + 1) := by
  refine ⟨hI.len, hI.agree, hI.bound, hI.h0, by omega, fun p hp hpn op hop s hs' => ?_⟩
  rcases Nat.lt_or_ge p pc with hp' | hp'
  · exact hI.done p hp' hpn op hop s hs'
  · have : p = pc := by omega
    subst this
    exact absurd hn hpn

theorem heights_loop_ok (H : Nat → Option Nat) (ops : alloc.vec.Vec prog.Op) (n : Std.Usize)
    (hc : HCons ops.val H) (hn : n.val = ops.length)
    (hs : alloc.vec.Vec Std.U32) (cap : Std.U32) (pc : Std.Usize)
    (hI : ICons ops.val H hs.val pc.val) :
    prog.heights_loop ops hs n cap pc ⦃ r => OkPost r ⦄ := by
  have hNO : prog.NO_HEIGHT.val = 4294967295 := noh_val
  have hNO' : NOH = 4294967295 := rfl
  have hlen : hs.val.length = n.val := by have := hI.len; simp_all [alloc.vec.Vec.length]
  rw [heights_loop_unfold]
  split
  · next hpc =>
    step as ⟨h, hh⟩
    have hgh : hgt hs.val pc.val = h.val := by rw [hgt_of_lt _ _ (by scalar_tac), hh]
    split
    · next hne =>
      have hnoh : h.val ≠ NOH := by
        intro e; apply (bne_iff_ne.mp hne); exact (eq_noh_iff h).mpr e
      step as ⟨op, hop⟩
      have hop' : ops.val[pc.val]? = some op := by
        rw [hop]; exact List.getElem?_eq_getElem (by scalar_tac)
      have hH : H pc.val = some h.val := by
        rcases hI.agree pc.val with e | e
        · exact absurd (hgh ▸ e) hnoh
        · rw [hgh] at e; exact e
      obtain ⟨hok, _, _⟩ := hc.loc pc.val op h.val hop' hH
      apply pre_ok hs pc h op _ hok
      exact body_ok H ops hs n cap pc h op hc hI hn hpc hop' hgh hnoh
        (fun hs' cap' pc1 hp hI' => heights_loop_ok H ops n hc hn hs' cap' pc1 hI')
    · next hne =>
      have hnoh : h.val = NOH := by
        have : h.val = prog.NO_HEIGHT.val := by simpa using hne
        rw [this, noh_val]
      step as ⟨pc1, hpc1⟩
      apply heights_loop_ok H ops n hc hn hs cap pc1
      rw [hpc1]; exact icons_skip hI (by scalar_tac) (hgh.trans hnoh)
  · next hpc =>
    simp only [WP.spec_ok]
    exact ⟨cap, rfl⟩
termination_by n.val - pc.val
decreasing_by all_goals scalar_decr_tac

/-- **`verify` accepts a program with a consistent height assignment.** If `ops` has fewer than
    `NO_HEIGHT` instructions and `H` assigns heights to them as `HCons` says, `verify ops lits`
    returns a program. -/
theorem verify_complete (H : Nat → Option Nat) (ops : alloc.vec.Vec prog.Op)
    (lits : alloc.vec.Vec Std.U8) (hc : HCons ops.val H) :
    prog.verify ops lits ⦃ r => ∃ p, r = .Ok p ⦄ := by
  have hNO : prog.NO_HEIGHT.val = 4294967295 := noh_val
  have hNO' : NOH = 4294967295 := rfl
  have hnlt := hc.nlt
  have hne := hc.ne
  unfold prog.verify
  simp only
  have hn : (alloc.vec.Vec.len ops).val = ops.val.length := by simp [alloc.vec.Vec.len]
  split
  · exfalso; rename_i h; simp at h; scalar_tac
  next hnn =>
  step as ⟨i, hi⟩
  split
  · exfalso; rename_i h; scalar_tac
  step as ⟨hs, hl, hv⟩
  step as ⟨x, back, hx, hback⟩
  have hl' : hs.val.length = ops.val.length := by rw [hn] at hl; exact hl
  have hI : ICons ops.val H (back 0#u32).val 0 := by
    have h0 : hgt (back 0#u32).val 0 = 0 := by
      rw [hback, alloc.vec.Vec.set_val_eq, hgt_set]; simp; scalar_tac
    refine ⟨?_, fun q => ?_, fun q hq => ?_, h0, by omega, fun p hp => by omega⟩
    · simp [hback, hl']
    · rw [hback, alloc.vec.Vec.set_val_eq, hgt_set]
      split
      · next hq => obtain ⟨rfl, _⟩ := hq; right; exact hc.h0
      · left
        by_cases hqn : q < hs.val.length
        · exact hv q (by rw [hn]; omega)
        · exact hgt_of_ge _ _ (by omega)
    · rw [hback, alloc.vec.Vec.set_val_eq, hgt_set] at hq ⊢
      split
      · next hq0 => obtain ⟨rfl, _⟩ := hq0; exact Nat.zero_le _
      · next hq0 =>
        exfalso; apply hq
        simp only [hq0, ↓reduceIte]
        by_cases hqn : q < hs.val.length
        · exact hv q (by rw [hn]; omega)
        · exact hgt_of_ge _ _ (by omega)
  unfold prog.heights
  step with heights_loop_ok H ops _ hc hn (back 0#u32) 0#u32 0#usize hI as ⟨r, hs2, hpost⟩
  obtain ⟨c, hcr⟩ := hpost
  simp only at hcr
  subst hcr
  simp only [core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
  step with uses_entities_ok ops as ⟨fp, fr⟩
  exact ⟨_, rfl⟩

end CedarxProofs.Heights
