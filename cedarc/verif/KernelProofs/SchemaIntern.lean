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

import KernelProofs.SchemaDecode
import KernelProofs.Eq
import CedarcSpec.Exec.SchemaCheck

/-!
# Node interning

Refinement of `push` and `intern` of `kernel/src/schema_check.rs` against `push` and `intern`
(`CedarcSpec/Exec/SchemaCheck.lean:128,117`).

The Lean `Tbl` holds the nodes and a `Std.HashMap` from a node to an index; `intern` uses the
map's answer `j` only if `t.nodes[j]? == some n` and `n.below j`. `TblInv t` says the map
answers the last index: `push` overwrites the entry of `n` with the new last index
(`Std.HashMap.getElem?_insert`), so `push` and `intern` keep `TblInv`, and it holds of the empty
table. Under `TblInv` the check `t.nodes[j]? == some n` holds (`lastIndexOf_some`).

The Rust `Tbl` holds the nodes and buckets of their indices by `node_hash`, and `intern` takes
the largest index of an equal node in the bucket of `n` (`lookup`). `IdxInv t` says every index
is in the bucket of the hash of its node; `push` keeps it, and `grow` rebuilds the buckets so it
holds again. Only the determinism of `node_hash` is used: by `rnode_inj` every node equal to `n`
has the hash of `n`, so the bucket of `n` holds every index of `n`, and `lookup` answers the last
index (`lookup_rel`, through `IsMax`). The two `intern`s then choose the same index.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec
open Cedarc.Schema

namespace KernelProofs

/-! ### The last index of a node -/

/-- The last index of `n` in `l`, whose first element is at index `i`, or `r` if there is none. -/
def lastFrom (n : Node) : List Node → Nat → Option Nat → Option Nat
  | [], _, r => r
  | x :: l, i, r => lastFrom n l (i + 1) (if x = n then some i else r)

/-- The last index of `n` in `l`. -/
def lastIndexOf (l : List Node) (n : Node) : Option Nat := lastFrom n l 0 none

theorem lastFrom_append (n x : Node) :
    ∀ (l : List Node) (i : Nat) (r : Option Nat),
      lastFrom n (l ++ [x]) i r = if x = n then some (i + l.length) else lastFrom n l i r
  | [], i, r => by simp [lastFrom]
  | y :: l, i, r => by
    simp only [List.cons_append, lastFrom, lastFrom_append n x l, List.length_cons]
    split <;> simp [Nat.add_assoc, Nat.add_comm 1]

theorem lastIndexOf_append (l : List Node) (x n : Node) :
    lastIndexOf (l ++ [x]) n = if x = n then some l.length else lastIndexOf l n := by
  simp [lastIndexOf, lastFrom_append]

theorem lastIndexOf_some {l : List Node} {n : Node} {j : Nat} (h : lastIndexOf l n = some j) :
    l[j]? = some n := by
  induction l using List.reverseRecOn generalizing j with
  | nil => simp [lastIndexOf, lastFrom] at h
  | append_singleton l x ih =>
    rw [lastIndexOf_append] at h
    split at h
    · rename_i hx
      simp only [Option.some.injEq] at h
      subst h hx
      simp
    · have := ih h
      rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp this).1]
      exact this

/-! ### The invariant of the Lean table -/

/-- The map of `t` answers the last index of each node. -/
def TblInv (t : Tbl) : Prop := ∀ n, t.idx[n]? = lastIndexOf t.nodes.toList n

theorem tblInv_empty : TblInv {} := by
  intro n
  simp [lastIndexOf, lastFrom]

theorem tblInv_push {t : Tbl} (ht : TblInv t) (n : Node) : TblInv (push t n).1 := by
  intro m
  simp only [push, Std.HashMap.getElem?_insert, beq_iff_eq, Array.toList_push,
    lastIndexOf_append, ht m, Array.length_toList]

/-- Under `TblInv`, `intern` is the lookup of the last index. -/
theorem intern_eq {t : Tbl} (ht : TblInv t) (n : Node) :
    intern t n = match lastIndexOf t.nodes.toList n with
      | some j => if n.below j then (t, j) else push t n
      | none => push t n := by
  unfold intern
  rw [ht n]
  cases hj : lastIndexOf t.nodes.toList n with
  | none => rfl
  | some j =>
    have e : t.nodes[j]? = some n := by
      rw [← Array.getElem?_toList]; exact lastIndexOf_some hj
    simp [e]

theorem tblInv_intern {t : Tbl} (ht : TblInv t) (n : Node) : TblInv (intern t n).1 := by
  rw [intern_eq ht]
  split
  · split
    · exact ht
    · exact tblInv_push ht n
  · exact tblInv_push ht n

/-! ### Equality and `below` of nodes -/

theorem eids_eq_rel {a b : cedarc_kernel.schema_tables.Eids} {a' b' : Eids} (ha : REids a a')
    (hb : REids b b') {r : Bool} (h : cedarc_kernel.schema_check.eids_eq a b = ok r) :
    r = decide (a' = b') := by
  cases a <;> cases a' <;> simp only [REids] at ha <;> cases b <;> cases b' <;>
    simp only [REids] at hb <;>
    simp only [cedarc_kernel.schema_check.eids_eq, Result.ok.injEq] at h <;> try (subst h; simp)
  have := path_eq_rel ha hb h
  subst this; simp

theorem node_fields_eq_rel {a b : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Bool × Usize)}
    {l m : List (Attr × Bool × Nat)} (ha : List.Forall₂ RField a.val l)
    (hb : List.Forall₂ RField b.val m) {r : Bool}
    (h : cedarc_kernel.schema_check.node_fields_eq a b = ok r) : r = decide (l = m) := by
  have hla := ha.length_eq
  have hlb := hb.length_eq
  unfold cedarc_kernel.schema_check.node_fields_eq at h
  dsimp only at h
  split at h
  · rename_i hne
    simp only [Result.ok.injEq] at h; subst h
    rw [usize_ne_len] at hne
    simp only [false_eq_decide_iff]; intro h; subst h; exact hne (by omega)
  · rename_i hne
    have hl : a.val.length = b.val.length := by
      by_contra hc; exact hne ((usize_ne_len a b).mpr hc)
    have := all_loop a.val.length (fun j => l[j]? = m[j]?)
      (cedarc_kernel.schema_check.node_fields_eq_loop a b)
      (by
        intro i r h
        rw [cedarc_kernel.schema_check.node_fields_eq_loop.eq_1] at h
        split at h
        · rename_i hi; rw [usize_lt_len] at hi
          obtain ⟨x, hx, h1⟩ := bind_eq_ok h
          obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
          obtain ⟨_, ex⟩ := index_eq_ok hx
          obtain ⟨hlt', ey⟩ := index_eq_ok hy
          obtain ⟨xv, xb, xi⟩ := x
          obtain ⟨yv, yb, yi⟩ := y
          simp only at h2
          obtain ⟨b3, hb3, h3⟩ := bind_eq_ok h2
          have ea : RField a.val[i.val] l[i.val] := ha.get hi (by omega)
          have eb : RField b.val[i.val] m[i.val] := hb.get hlt' (by omega)
          rw [← ex] at ea; rw [← ey] at eb
          obtain ⟨ea1, ea2, ea3⟩ := ea
          obtain ⟨eb1, eb2, eb3⟩ := eb
          have hd := bytes_eq_rel ea1 eb1 hb3
          rw [List.getElem?_eq_getElem (by omega : i.val < l.length),
            List.getElem?_eq_getElem (by omega : i.val < m.length)]
          refine Or.inl ⟨hi, ?_⟩
          have key : (l[i.val]'(by omega) = m[i.val]'(by omega)) ↔
              (b3 = true ∧ xb = yb ∧ xi = yi) := by
            subst hd
            rw [Prod.ext_iff, Prod.ext_iff]
            simp only at ea2 ea3 eb2 eb3
            rw [← ea2, ← ea3, ← eb2, ← eb3, decide_eq_true_iff]
            constructor
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, UScalar.eq_of_val_eq h3⟩
            · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, by rw [h3]⟩
          simp only [Option.some.injEq, key]
          split at h3
          · rename_i hb4
            split at h3
            · rename_i hb5
              split at h3
              · rename_i hb6
                obtain ⟨i4, hi4, h4⟩ := bind_eq_ok h3
                exact Or.inr ⟨⟨hb4, hb5, hb6⟩, i4, add1_eq_ok hi4, h4⟩
              · rename_i hb6
                simp only [Result.ok.injEq] at h3; subst h3
                exact Or.inl ⟨fun h => hb6 h.2.2, rfl⟩
            · rename_i hb5
              simp only [Result.ok.injEq] at h3; subst h3
              exact Or.inl ⟨fun h => hb5 h.2.1, rfl⟩
          · rename_i hb4
            simp only [Result.ok.injEq] at h3; subst h3
            exact Or.inl ⟨fun h => hb4 h.1, rfl⟩
        · rename_i hi; rw [usize_lt_len] at hi
          simp only [Result.ok.injEq] at h
          exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
    have : r = true ↔ l = m := by
      rw [this, list_eq_iff l m]; simp [← hla, ← hlb, hl]
    cases r <;> simp_all

theorem node_eq_rel {a b : cedarc_kernel.schema_tables.Node} {a' b' : Node} (ha : RNode a a')
    (hb : RNode b b') {r : Bool} (h : cedarc_kernel.schema_check.node_eq a b = ok r) :
    r = decide (a' = b') := by
  cases a <;> cases a' <;> simp only [RNode] at ha <;> cases b <;> cases b' <;>
    simp only [RNode] at hb <;>
    simp only [cedarc_kernel.schema_check.node_eq, Result.ok.injEq] at h <;>
    try (subst h; simp; done)
  · -- entity
    obtain ⟨b1, hb1, h1⟩ := bind_eq_ok h
    have e1 := name_eq_rel ha.1 hb.1 hb1
    split at h1
    · have e2 := eids_eq_rel ha.2 hb.2 h1
      subst e1 e2; simp_all
    · simp only [Result.ok.injEq] at h1; subst h1 e1; simp_all
  · -- set
    subst h ha hb
    simp only [Node.set.injEq, decide_eq_decide]
    exact ⟨fun h => by rw [h], fun h => UScalar.eq_of_val_eq h⟩
  · -- record
    have := node_fields_eq_rel ha hb h
    subst this; simp

theorem fields_below_rel {i : Usize} {fs : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Bool × Usize)}
    {fs' : List (Attr × Bool × Nat)} (hf : List.Forall₂ RField fs.val fs') {r : Bool}
    (h : cedarc_kernel.schema_check.fields_below i fs = ok r) : r = fs'.all (·.2.2 < i.val) := by
  have hl := hf.length_eq
  have := all_loop fs.val.length (fun j => ∀ hj : j < fs'.length, fs'[j].2.2 < i.val)
    (cedarc_kernel.schema_check.fields_below_loop i fs)
    (by
      intro k r h
      rw [cedarc_kernel.schema_check.fields_below_loop.eq_1] at h
      split at h
      · rename_i hk; rw [usize_lt_len] at hk
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, ex⟩ := index_eq_ok hx
        obtain ⟨xv, xb, xi⟩ := x
        change (if xi < i then _ else _) = ok r at h1
        have e : RField fs.val[k.val] fs'[k.val] := hf.get hk (by omega)
        rw [← ex] at e
        have e3 : xi.val = fs'[k.val].2.2 := e.2.2
        refine Or.inl ⟨hk, ?_⟩
        split at h1
        · rename_i hlt
          obtain ⟨k1, hk1, h2⟩ := bind_eq_ok h1
          refine Or.inr ⟨fun _ => ?_, k1, add1_eq_ok hk1, h2⟩
          rw [← e3]; exact hlt
        · rename_i hlt
          simp only [Result.ok.injEq] at h1; subst h1
          exact Or.inl ⟨fun hp => hlt (by have := hp (by omega); rw [← e3] at this; exact this),
            rfl⟩
      · rename_i hk; rw [usize_lt_len] at hk
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) 0#usize r h
  have e : r = true ↔ fs'.all (·.2.2 < i.val) = true := by
    rw [this, List.all_eq_true]
    constructor
    · intro hall x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simpa using hall j (Nat.zero_le _) (by omega) hj
    · intro hall j _ hj hj'
      simpa using hall _ (List.getElem_mem hj')
  cases r <;> cases hb : fs'.all (·.2.2 < i.val) <;> simp_all

theorem node_below_rel {i : Usize} {n : cedarc_kernel.schema_tables.Node} {n' : Node}
    (hn : RNode n n') {r : Bool} (h : cedarc_kernel.schema_check.node_below i n = ok r) :
    r = n'.below i.val := by
  cases n <;> cases n' <;> simp only [RNode] at hn <;>
    simp only [cedarc_kernel.schema_check.node_below, Result.ok.injEq] at h <;>
    try (subst h; rfl)
  · subst h hn; simp [Node.below]
  · rw [fields_below_rel hn h]; rfl

/-! ### Injectivity of the relations of nodes -/

theorem rstr_inj {a b : alloc.vec.Vec Std.U8} {s : String} (ha : RStr a s) (hb : RStr b s) :
    a = b :=
  alloc.vec.Vec.ext _ _ (List.map_injective_iff.mpr toU8_inj (ha.trans hb.symm))

theorem forall₂_inj {α β : Type} {R : α → β → Prop} (hR : ∀ a b x, R a x → R b x → a = b)
    {l m : List α} {L : List β} (h1 : List.Forall₂ R l L) (h2 : List.Forall₂ R m L) : l = m := by
  induction h1 generalizing m with
  | nil => cases h2; rfl
  | cons hab _ ih => cases h2 with | cons hb t => rw [hR _ _ _ hab hb, ih t]

theorem vec_inj {α β : Type} {R : α → β → Prop} (hR : ∀ a b x, R a x → R b x → a = b)
    {a b : alloc.vec.Vec α} {L : List β} (ha : List.Forall₂ R a.val L)
    (hb : List.Forall₂ R b.val L) : a = b :=
  alloc.vec.Vec.ext _ _ (forall₂_inj hR ha hb)

theorem rname_inj {a b : cedarc_kernel.types.Name} {x : Name} (ha : RName a x) (hb : RName b x) :
    a = b := by
  obtain ⟨ai, ap⟩ := a
  obtain ⟨bi, bp⟩ := b
  unfold RName at ha hb
  have e1 := rstr_inj ha.1 hb.1
  have e2 : ap = bp := vec_inj (R := RStr) (fun _ _ _ => rstr_inj) ha.2 hb.2
  subst e1 e2; rfl

theorem rfield_inj {f g : alloc.vec.Vec Std.U8 × Bool × Usize} {x : Attr × Bool × Nat}
    (hf : RField f x) (hg : RField g x) : f = g := by
  obtain ⟨f1, f2, f3⟩ := f
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨h1, h2, h3⟩ := hf
  obtain ⟨h4, h5, h6⟩ := hg
  simp only at h1 h2 h3 h4 h5 h6
  rw [rstr_inj h1 h4, h2.trans h5.symm, UScalar.eq_of_val_eq (h3.trans h6.symm)]

theorem reids_inj {a b : cedarc_kernel.schema_tables.Eids} {x : Eids} (ha : REids a x)
    (hb : REids b x) : a = b := by
  cases a <;> cases x <;> simp only [REids] at ha <;> cases b <;> simp only [REids] at hb
  · rfl
  · rw [vec_inj (R := RStr) (fun _ _ _ => rstr_inj) ha hb]

/-- Two Rust nodes related to the same Lean node are equal. -/
theorem rnode_inj {a b : cedarc_kernel.schema_tables.Node} {x : Node} (ha : RNode a x)
    (hb : RNode b x) : a = b := by
  cases a <;> cases x <;> simp only [RNode] at ha <;> cases b <;> simp only [RNode] at hb <;>
    try rfl
  · rw [rname_inj ha.1 hb.1, reids_inj ha.2 hb.2]
  · rw [UScalar.eq_of_val_eq (ha.trans hb.symm)]
  · rw [vec_inj (R := RField) (fun _ _ _ => rfield_inj) ha hb]

/-! ### The largest index with a property -/

/-- `o` is the largest `x` with `P x`, or `none` if there is none. -/
def IsMax (P : Nat → Prop) : Option Nat → Prop
  | none => ∀ x, ¬ P x
  | some j => P j ∧ ∀ x, P x → x ≤ j

theorem isMax_unique {P : Nat → Prop} :
    ∀ {a b : Option Nat}, IsMax P a → IsMax P b → a = b
  | none, none, _, _ => rfl
  | none, some j, ha, hb => absurd hb.1 (ha j)
  | some i, none, ha, hb => absurd ha.1 (hb i)
  | some i, some j, ha, hb => by rw [Nat.le_antisymm (hb.2 i ha.1) (ha.2 j hb.1)]

theorem isMax_congr {P Q : Nat → Prop} (h : ∀ x, P x ↔ Q x) :
    ∀ {o : Option Nat}, IsMax P o → IsMax Q o
  | none, ho => fun x hx => ho x ((h x).mpr hx)
  | some _, ho => ⟨(h _).mp ho.1, fun x hx => ho.2 x ((h x).mpr hx)⟩

theorem lastIndexOf_isMax (l : List Node) (n : Node) :
    IsMax (fun x => l[x]? = some n) (lastIndexOf l n) := by
  induction l using List.reverseRecOn with
  | nil => simp [lastIndexOf, lastFrom, IsMax]
  | append_singleton l y ih =>
    rw [lastIndexOf_append]
    split
    · rename_i hy
      subst hy
      refine ⟨by simp, fun x hx => ?_⟩
      have := (List.getElem?_eq_some_iff.mp hx).1
      simp only [List.length_append, List.length_singleton] at this
      omega
    · rename_i hy
      refine isMax_congr (fun x => ⟨fun hx => ?_, fun hx => ?_⟩) ih
      · rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]; exact hx
      · rcases Nat.lt_or_ge x l.length with h | h
        · rwa [List.getElem?_append_left h] at hx
        · rw [List.getElem?_append_right h] at hx
          cases hk : x - l.length with
          | zero => simp [hk] at hx; exact absurd hx hy
          | succ k => simp [hk] at hx

theorem isMax_take {P : Nat → Prop} {Q : Prop} {e : Nat} {r : Option Nat} (hr : IsMax P r)
    (hQ : Q) (he : ∀ j, r = some j → j < e) : IsMax (fun x => P x ∨ (x = e ∧ Q)) (some e) := by
  refine ⟨Or.inr ⟨rfl, hQ⟩, fun x hx => ?_⟩
  rcases hx with hx | ⟨rfl, _⟩
  · cases r with
    | none => exact absurd hx (hr x)
    | some j => exact Nat.le_of_lt (Nat.lt_of_le_of_lt (hr.2 x hx) (he j rfl))
  · exact Nat.le_refl _

theorem isMax_keep {P : Nat → Prop} {Q : Prop} {e j : Nat} (hr : IsMax P (some j)) (he : e ≤ j) :
    IsMax (fun x => P x ∨ (x = e ∧ Q)) (some j) := by
  refine ⟨Or.inl hr.1, fun x hx => ?_⟩
  rcases hx with hx | ⟨rfl, _⟩
  · exact hr.2 x hx
  · exact he

theorem isMax_skip {P : Nat → Prop} {Q : Prop} {e : Nat} {r : Option Nat} (hr : IsMax P r)
    (hQ : ¬ Q) : IsMax (fun x => P x ∨ (x = e ∧ Q)) r :=
  isMax_congr (fun x => ⟨Or.inl, fun h => h.elim id (fun h' => absurd h'.2 hQ)⟩) hr

/-! ### The index of the Rust table -/

/-- `j` is in the bucket of hash `h` of `bs`. -/
def InBucket (bs : List (alloc.vec.Vec Usize)) (h : Usize) (j : Nat) : Prop :=
  ∃ v, bs[h.val % bs.length]? = some v ∧ j ∈ v.val.map (·.val)

/-- Every node of `t` is in the bucket of its hash. -/
def IdxInv (t : cedarc_kernel.schema_check.Tbl) : Prop :=
  ∀ j (hj : j < t.nodes.val.length), ∃ h,
    cedarc_kernel.schema_check.node_hash t.nodes.val[j] = ok h ∧ InBucket t.buckets.val h j

/-- The Rust table holds the nodes of the Lean table, and its buckets index them. -/
def RTbl (t : cedarc_kernel.schema_check.Tbl) (t' : Tbl) : Prop :=
  List.Forall₂ RNode t.nodes.val t'.nodes.toList ∧ IdxInv t

theorem rtbl_empty : RTbl ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ {} :=
  ⟨by simp [alloc.vec.Vec.new], fun j hj => by simp [alloc.vec.Vec.new] at hj⟩

theorem rem_ok {x y z : Usize} (h : (x % y : Aeneas.Std.Result Usize) = ok z) :
    z.val = x.val % y.val ∧ y.val ≠ 0 := by
  simp only [HMod.hMod, UScalar.rem] at h
  split at h
  · rename_i hy
    simp only [Result.ok.injEq] at h; subst h
    simp only [bne_iff_ne, ne_eq] at hy
    exact ⟨BitVec.toNat_umod, hy⟩
  · simp at h

/-- Pushing `x` on bucket `b` keeps every index in its bucket and puts `x` in bucket `b`. -/
theorem inBucket_set {bs : List (alloc.vec.Vec Usize)} {b : Nat} {w v : alloc.vec.Vec Usize}
    {x : Usize} (hw : bs[b]? = some w) (hv : v.val = w.val ++ [x]) :
    (∀ h j, InBucket bs h j → InBucket (bs.set b v) h j) ∧
      (∀ h, h.val % bs.length = b → InBucket (bs.set b v) h x.val) := by
  have hb : b < bs.length := (List.getElem?_eq_some_iff.mp hw).1
  constructor
  · rintro h j ⟨u, hu, hj⟩
    unfold InBucket
    rw [List.length_set]
    by_cases e : h.val % bs.length = b
    · rw [e] at hu ⊢
      rw [hw] at hu
      cases hu
      exact ⟨v, by simp [hb], by rw [hv]; simp only [List.map_append, List.mem_append]; exact Or.inl hj⟩
    · exact ⟨u, by rw [List.getElem?_set_ne (Ne.symm e)]; exact hu, hj⟩
  · intro h e
    refine ⟨v, ?_, by rw [hv]; simp⟩
    rw [List.length_set, e]
    simp [hb]

theorem rebuild_loop0_rel (nb : Usize) :
    ∀ (k : Usize) (bs r : alloc.vec.Vec (alloc.vec.Vec Usize)), bs.val.length = k.val →
      k.val ≤ nb.val → cedarc_kernel.schema_check.rebuild_loop0 nb bs k = ok r →
      r.val.length = nb.val := by
  intro k bs r hk hle h
  induction hm : nb.val - k.val generalizing k bs with
  | zero =>
    rw [cedarc_kernel.schema_check.rebuild_loop0.eq_1] at h
    split at h
    · rename_i hi; have := (UScalar.lt_equiv k nb).mp hi; omega
    · simp only [Result.ok.injEq] at h; subst h; omega
  | succ m ih =>
    rw [cedarc_kernel.schema_check.rebuild_loop0.eq_1] at h
    split at h
    · rename_i hi
      have hlt := (UScalar.lt_equiv k nb).mp hi
      obtain ⟨bs1, hb1, h1⟩ := bind_eq_ok h
      obtain ⟨k1, hk1, h2⟩ := bind_eq_ok h1
      have e1 := push_eq_ok hb1
      have e2 := add1_eq_ok hk1
      exact ih k1 bs1 (by simp [e1, hk, e2]) (by omega) h2 (by omega)
    · rename_i hi
      have : ¬ k.val < nb.val := fun h' => hi ((UScalar.lt_equiv k nb).mpr h')
      omega

theorem rebuild_loop1_rel (ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node) (nb : Usize) :
    ∀ (i : Usize) (bs r : alloc.vec.Vec (alloc.vec.Vec Usize)), bs.val.length = nb.val →
      (∀ j (hj : j < ns.val.length), j < i.val → ∃ h,
        cedarc_kernel.schema_check.node_hash ns.val[j] = ok h ∧ InBucket bs.val h j) →
      cedarc_kernel.schema_check.rebuild_loop1 ns nb bs i = ok r →
      r.val.length = nb.val ∧ ∀ j (hj : j < ns.val.length), ∃ h,
        cedarc_kernel.schema_check.node_hash ns.val[j] = ok h ∧ InBucket r.val h j := by
  intro i bs r hl hinv h
  induction hm : ns.val.length - i.val generalizing i bs with
  | zero =>
    rw [cedarc_kernel.schema_check.rebuild_loop1.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      exact ⟨hl, fun j hj => hinv j hj (by omega)⟩
  | succ m ih =>
    rw [cedarc_kernel.schema_check.rebuild_loop1.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨x, hx, h1⟩ := bind_eq_ok h
      obtain ⟨_, ex⟩ := index_eq_ok hx
      obtain ⟨hv, hhv, h2⟩ := bind_eq_ok h1
      obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
      obtain ⟨⟨w, back⟩, hw, h4⟩ := bind_eq_ok h3
      obtain ⟨v1, hv1, h5⟩ := bind_eq_ok h4
      obtain ⟨i3, hi3, h6⟩ := bind_eq_ok h5
      obtain ⟨eb, _⟩ := rem_ok hb
      obtain ⟨hbl, rfl, hback⟩ := index_mut_eq_ok hw
      have e1 := push_eq_ok hv1
      have e3 := add1_eq_ok hi3
      have hw' : bs.val[b.val]? = some bs.val[b.val] := List.getElem?_eq_getElem hbl
      obtain ⟨keep, new⟩ := inBucket_set hw' e1
      refine ih i3 (back v1) (by rw [hback]; simp [hl]) ?_ h6 (by omega)
      intro j hj hji
      rw [hback]
      rcases Nat.lt_or_ge j i.val with hj' | hj'
      · obtain ⟨h', e', hin⟩ := hinv j hj hj'
        exact ⟨h', e', keep _ _ hin⟩
      · have : j = i.val := by omega
        subst this
        refine ⟨hv, by rw [← ex]; exact hhv, new hv ?_⟩
        rw [eb, hl]
    · rename_i hi; rw [usize_lt_len] at hi; omega

theorem rebuild_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node} {nb : Usize}
    {r : alloc.vec.Vec (alloc.vec.Vec Usize)}
    (h : cedarc_kernel.schema_check.rebuild ns nb = ok r) :
    r.val.length = nb.val ∧ ∀ j (hj : j < ns.val.length), ∃ h,
      cedarc_kernel.schema_check.node_hash ns.val[j] = ok h ∧ InBucket r.val h j := by
  unfold cedarc_kernel.schema_check.rebuild at h
  obtain ⟨bs, hbs, h1⟩ := bind_eq_ok h
  have e := rebuild_loop0_rel nb 0#usize _ bs (by simp [alloc.vec.Vec.new]) (by simp) hbs
  exact rebuild_loop1_rel ns nb 0#usize bs r e (fun j _ hj => by simp at hj) h1

theorem grow_rel {t t1 : cedarc_kernel.schema_check.Tbl} (hi : IdxInv t)
    (h : cedarc_kernel.schema_check.grow t = ok t1) :
    t1.nodes = t.nodes ∧ IdxInv t1 ∧ 0 < t1.buckets.val.length := by
  unfold cedarc_kernel.schema_check.grow at h
  dsimp only at h
  split at h
  · obtain ⟨bs, hbs, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1
    obtain ⟨e1, e2⟩ := rebuild_rel hbs
    exact ⟨rfl, e2, by rw [e1]; decide⟩
  · rename_i h0
    have hpos : 0 < t.buckets.val.length := by
      rcases Nat.eq_zero_or_pos t.buckets.val.length with e | e
      · exact absurd (UScalar.eq_of_val_eq (by simp [alloc.vec.Vec.len, e])) h0
      · exact e
    split at h
    · simp only [Result.ok.injEq] at h; subst h; exact ⟨rfl, hi, hpos⟩
    · obtain ⟨i1, _, h1⟩ := bind_eq_ok h
      split at h1
      · simp only [Result.ok.injEq] at h1; subst h1; exact ⟨rfl, hi, hpos⟩
      · obtain ⟨i2, hi2, h2⟩ := bind_eq_ok h1
        obtain ⟨bs, hbs, h3⟩ := bind_eq_ok h2
        simp only [Result.ok.injEq] at h3; subst h3
        have := UScalar.mul_equiv 2#usize (alloc.vec.Vec.len t.buckets)
        rw [show (2#usize * alloc.vec.Vec.len t.buckets : Aeneas.Std.Result Usize) =
          UScalar.mul 2#usize (alloc.vec.Vec.len t.buckets) from rfl] at hi2
        rw [hi2] at this
        have e3 : i2.val = 2 * t.buckets.val.length := by simpa [alloc.vec.Vec.len] using this.2.1
        obtain ⟨e1, e2⟩ := rebuild_rel hbs
        exact ⟨rfl, e2, by rw [e1, e3]; omega⟩

/-- `best_in` scans the bucket `b` for the largest index of `n'` in `L`. -/
theorem best_in_loop_rel {ns : alloc.vec.Vec cedarc_kernel.schema_tables.Node}
    {L : List Node} (hL : List.Forall₂ RNode ns.val L) {n : cedarc_kernel.schema_tables.Node}
    {n' : Node} (hn : RNode n n') (b : alloc.vec.Vec Usize) :
    ∀ (k : Usize) (r : Option Usize) (o : Option Usize),
      IsMax (fun x => ∃ u ∈ b.val.take k.val, u.val = x ∧ L[x]? = some n') (r.map (·.val)) →
      cedarc_kernel.schema_check.best_in_loop ns b n r k = ok o →
      IsMax (fun x => ∃ u ∈ b.val, u.val = x ∧ L[x]? = some n') (o.map (·.val)) := by
  have hl := hL.length_eq
  intro k r o hr h
  induction hm : b.val.length - k.val generalizing k r with
  | zero =>
    rw [cedarc_kernel.schema_check.best_in_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp only [Result.ok.injEq] at h; subst h
      rwa [List.take_of_length_le (by omega)] at hr
  | succ m ih =>
    rw [cedarc_kernel.schema_check.best_in_loop.eq_1] at h
    split at h
    · rename_i hi; rw [usize_lt_len] at hi
      obtain ⟨e, he, h1⟩ := bind_eq_ok h
      obtain ⟨_, ee⟩ := index_eq_ok he
      obtain ⟨above, ha, h2⟩ := bind_eq_ok h1
      obtain ⟨r1, hr1, h3⟩ := bind_eq_ok h2
      obtain ⟨k1, hk1, h4⟩ := bind_eq_ok h3
      have e2 := add1_eq_ok hk1
      refine ih k1 r1 ?_ h4 (by omega)
      have hP : ∀ x, (∃ u ∈ b.val.take k1.val, u.val = x ∧ L[x]? = some n') ↔
          ((∃ u ∈ b.val.take k.val, u.val = x ∧ L[x]? = some n') ∨
            (x = e.val ∧ L[e.val]? = some n')) := by
        intro x
        rw [e2, List.take_succ_eq_append_getElem hi, ← ee]
        simp only [List.mem_append, List.mem_singleton]
        constructor
        · rintro ⟨u, hu | rfl, rfl, hx⟩
          · exact Or.inl ⟨u, hu, rfl, hx⟩
          · exact Or.inr ⟨rfl, hx⟩
        · rintro (⟨u, hu, rfl, hx⟩ | ⟨rfl, hx⟩)
          · exact ⟨u, Or.inl hu, rfl, hx⟩
          · exact ⟨e, Or.inr rfl, rfl, hx⟩
      refine isMax_congr (fun x => (hP x).symm) ?_
      have habove : above = true ↔ ∀ j, r.map (·.val) = some j → j < e.val := by
        cases r with
        | none => simp only [Result.ok.injEq] at ha; subst ha; simp
        | some x =>
          simp only [Result.ok.injEq] at ha; subst ha
          simp only [decide_eq_true_eq, Option.map_some, Option.some.injEq, forall_eq']
          exact UScalar.lt_equiv x e
      split at hr1
      · rename_i hab
        dsimp only at hr1
        split at hr1
        · rename_i hlt; rw [usize_lt_len] at hlt
          obtain ⟨x, hx, h5⟩ := bind_eq_ok hr1
          obtain ⟨_, ex⟩ := index_eq_ok hx
          obtain ⟨c, hc, h6⟩ := bind_eq_ok h5
          have hx' : RNode ns.val[e.val] L[e.val] := hL.get hlt (by omega)
          rw [← ex] at hx'
          have ec := node_eq_rel hx' hn hc
          have hQ : L[e.val]? = some n' ↔ c = true := by
            rw [ec, decide_eq_true_eq, List.getElem?_eq_getElem (by omega), Option.some.injEq]
          split at h6
          · rename_i hc'
            simp only [Result.ok.injEq] at h6; subst h6
            exact isMax_take hr (hQ.mpr hc') (habove.mp hab)
          · rename_i hc'
            simp only [Result.ok.injEq] at h6; subst h6
            exact isMax_skip hr (fun h' => hc' (hQ.mp h'))
        · rename_i hlt; rw [usize_lt_len] at hlt
          simp only [Result.ok.injEq] at hr1; subst hr1
          refine isMax_skip hr (fun h' => hlt ?_)
          have := (List.getElem?_eq_some_iff.mp h').1; omega
      · rename_i hab
        simp only [Result.ok.injEq] at hr1; subst hr1
        cases r with
        | none => exact absurd (habove.mpr (by simp)) hab
        | some j =>
          have : ¬ j.val < e.val := fun h' => hab (habove.mpr (by simpa using h'))
          exact isMax_keep hr (show e.val ≤ j.val by omega)
    · rename_i hi; rw [usize_lt_len] at hi; omega

/-- `lookup` answers the last index of `n'` in the nodes of the Lean table. -/
theorem lookup_rel {t : cedarc_kernel.schema_check.Tbl} {t' : Tbl} (ht : RTbl t t')
    {n : cedarc_kernel.schema_tables.Node} {n' : Node} (hn : RNode n n') {h : Usize}
    (hh : cedarc_kernel.schema_check.node_hash n = ok h) {o : Option Usize}
    (hl : cedarc_kernel.schema_check.lookup t n h = ok o) :
    o.map (·.val) = lastIndexOf t'.nodes.toList n' := by
  obtain ⟨hL, hI⟩ := ht
  generalize t'.nodes.toList = L at hL ⊢
  have hlen := hL.length_eq
  apply isMax_unique _ (lastIndexOf_isMax _ n')
  unfold cedarc_kernel.schema_check.lookup at hl
  dsimp only at hl
  split at hl
  · rename_i h0
    simp only [Result.ok.injEq] at hl; subst hl
    intro x hx
    have hx' := (List.getElem?_eq_some_iff.mp hx).1
    obtain ⟨h', _, v, hv, _⟩ := hI x (by omega)
    have e0 : t.buckets.val.length = 0 := by
      have := congrArg UScalar.val h0; simpa [alloc.vec.Vec.len] using this
    simp [e0] at hv
  · obtain ⟨i, hi, h1⟩ := bind_eq_ok hl
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    obtain ⟨ei, _⟩ := rem_ok hi
    obtain ⟨hil, ev⟩ := index_eq_ok hv
    have := best_in_loop_rel hL hn v 0#usize none o (by simp [IsMax]) h2
    refine isMax_congr (fun x => ⟨fun ⟨_, _, _, hx⟩ => hx, fun hx => ?_⟩) this
    obtain ⟨hxL, hxe⟩ := List.getElem?_eq_some_iff.mp hx
    have hx1 : x < t.nodes.val.length := by rw [hlen]; exact hxL
    obtain ⟨h', hh', w, hw, hmem⟩ := hI x hx1
    have hr : RNode t.nodes.val[x] L[x] := hL.get hx1 hxL
    have e1 : t.nodes.val[x] = n := rnode_inj (hxe ▸ hr) hn
    rw [e1, hh] at hh'
    simp only [Result.ok.injEq] at hh'
    subst hh'
    have ew : w = v := by
      rw [ev, ← Option.some.injEq, ← hw, ← List.getElem?_eq_getElem hil, ei]
      simp [alloc.vec.Vec.len]
    subst ew
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
    exact ⟨u, hu, rfl, hx⟩

/-! ### `last_index_of`, `push` and `intern` -/

theorem push_rel {t : cedarc_kernel.schema_check.Tbl} {t' : Tbl} (ht : RTbl t t')
    {n : cedarc_kernel.schema_tables.Node} {n' : Node} (hn : RNode n n') {h : Usize}
    (hh : cedarc_kernel.schema_check.node_hash n = ok h)
    {t2 : cedarc_kernel.schema_check.Tbl} {j : Usize}
    (hp : cedarc_kernel.schema_check.push t n h = ok (t2, j)) :
    RTbl t2 (push t' n').1 ∧ j.val = (push t' n').2 := by
  unfold cedarc_kernel.schema_check.push at hp
  obtain ⟨t1, hg, h1⟩ := bind_eq_ok hp
  obtain ⟨hn1, hI1, hpos⟩ := grow_rel ht.2 hg
  obtain ⟨nodes, hnodes, h2⟩ := bind_eq_ok h1
  obtain ⟨b, hb, h3⟩ := bind_eq_ok h2
  obtain ⟨⟨w, back⟩, hw, h4⟩ := bind_eq_ok h3
  obtain ⟨v1, hv1, h5⟩ := bind_eq_ok h4
  simp only [Result.ok.injEq, Prod.mk.injEq] at h5
  obtain ⟨rfl, rfl⟩ := h5
  obtain ⟨eb, _⟩ := rem_ok hb
  obtain ⟨hbl, rfl, hback⟩ := index_mut_eq_ok hw
  have en := push_eq_ok hnodes
  have ev := push_eq_ok hv1
  have hw' : t1.buckets.val[b.val]? = some t1.buckets.val[b.val] := List.getElem?_eq_getElem hbl
  obtain ⟨keep, new⟩ := inBucket_set hw' ev
  have hL := ht.1
  rw [← hn1] at hL
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [push, en, Array.toList_push]
    exact List.rel_append hL (List.Forall₂.cons hn List.Forall₂.nil)
  · intro k hk
    simp only [en, List.length_append, List.length_singleton] at hk
    simp only [hback]
    rcases Nat.lt_or_ge k t1.nodes.val.length with hk' | hk'
    · obtain ⟨h', e', hin⟩ := hI1 k hk'
      refine ⟨h', ?_, keep _ _ hin⟩
      simp only [en, List.getElem_append_left hk']; exact e'
    · have : k = t1.nodes.val.length := by omega
      subst this
      refine ⟨h, by simp only [en, List.getElem_append_right (Nat.le_refl _)]; simpa using hh,
        new h ?_⟩
      rw [eb]; simp [alloc.vec.Vec.len]
  · simp only [push, alloc.vec.Vec.len, Array.size]
    simp [hL.length_eq]

/-- `intern`: the Rust and the Lean table choose the same index, and the Lean table keeps
    `TblInv`. -/
theorem intern_rel {t : cedarc_kernel.schema_check.Tbl} {t' : Tbl} (ht : RTbl t t')
    (hi : TblInv t') {n : cedarc_kernel.schema_tables.Node} {n' : Node} (hn : RNode n n')
    {t2 : cedarc_kernel.schema_check.Tbl} {j : Usize}
    (h : cedarc_kernel.schema_check.intern t n = ok (t2, j)) :
    ∃ t2', intern t' n' = (t2', j.val) ∧ RTbl t2 t2' ∧ TblInv t2' := by
  have hinv := tblInv_intern hi n'
  rw [intern_eq hi] at hinv ⊢
  unfold cedarc_kernel.schema_check.intern at h
  obtain ⟨hv, hh, h0⟩ := bind_eq_ok h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h0
  have eo := lookup_rel ht hn hh ho
  rw [← eo] at hinv ⊢
  cases o with
  | none =>
    obtain ⟨r1, r2⟩ := push_rel ht hn hh h1
    exact ⟨_, by rw [r2]; rfl, r1, hinv⟩
  | some k =>
    obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
    have eb := node_below_rel hn hb
    simp only [Option.map_some] at hinv ⊢
    subst eb
    split at h2
    · rename_i hb'
      simp only [Result.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl⟩ := h2
      simp only [hb', ite_true] at hinv ⊢
      exact ⟨_, rfl, ht, hinv⟩
    · rename_i hb'
      obtain ⟨r1, r2⟩ := push_rel ht hn hh h2
      simp only [hb', ite_false, Bool.false_eq_true] at hinv ⊢
      exact ⟨_, by rw [r2], r1, hinv⟩

end KernelProofs
