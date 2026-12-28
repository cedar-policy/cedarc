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
import CedarcProofs.SchemaWrite

/-!
# Totality of the compilation of the schema tables

`schema_check.compile_tables` returns `ok (.Ok _)` on a schema related to a Lean schema on which
`compileTables` succeeds, when the node table fits in a `Vec` (`compile_tables_total`). With the
totality of the writers, it gives the converse of `tables_of_rel` (`SchemaWrite.lean`):
`tables_of_total` in `Total/Tables.lean`.

The lemmas are Aeneas specifications (`m ⦃ p ⦄`: `m` returns `ok x` with `p x`), proved with
`step*`. A loop is proved by induction on the number of iterations left. The functions that
push onto a vector carry a bound on its length; the node table carries `BktLe` (no bucket is
longer than the node vector) for the pushes onto a bucket. The functions that the Lean compiler
guides take the Lean result as hypothesis and use the refinement lemmas of `SchemaCompile.lean`
for the values they pass on.
-/
open Aeneas Aeneas.Std Result
namespace CedarcProofs
open cedarc_kernel

/-- `step*`, then `simp_all` and `omega` on what remains. -/
macro "tot" : tactic => `(tactic| (step* <;> (try simp_all) <;> (try omega)))

/-- `tot`, splitting the conditionals `step*` stops at. -/
macro "tot2" : tactic => `(tactic| ((repeat' (first | step | split)) <;> (try simp_all) <;> (try omega)))

@[step] theorem rc_deref_spec {T : Type} (A : Type) (x : alloc.rc.Rc T) :
    alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref A x ⦃ r => r = x ⦄ := by
  simp [alloc.rc.Rc.Insts.CoreOpsDerefDeref.deref]

@[step] theorem rc_new_spec {T : Type} (x : T) : alloc.rc.Rc.new x ⦃ r => r = x ⦄ := by
  simp [alloc.rc.Rc.new]

@[step] theorem rc_clone_spec {T A : Type} (i : core.alloc.AllocatorClone A) (x : alloc.rc.Rc T) :
    alloc.rc.Rc.Insts.CoreCloneClone.clone i x ⦃ r => r = x ⦄ := by
  simp [alloc.rc.Rc.Insts.CoreCloneClone.clone]

theorem spec_ok_exists {α} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ v, m = ok v ∧ p v := by
  induction m using Result.cases with
  | ret v => exact ⟨v, rfl, by simpa using h⟩
  | vis e k => simp at h
  | div => simp at h

theorem vec_len_le {α : Type} (v : alloc.vec.Vec α) : v.val.length ≤ Usize.max := by
  have := v.property; scalar_tac

@[simp] theorem vec_new_val {α : Type} : (alloc.vec.Vec.new α).val = [] := rfl

/-! ### Arena -/

@[step] theorem push_u8_spec (b : alloc.vec.Vec Std.U8) (v : Std.U8) (h : b.val.length < Usize.max) :
    arena.push_u8 b v ⦃ r => r.val.length = b.val.length + 1 ⦄ := by
  unfold arena.push_u8; tot

@[step] theorem push_u32_spec (b : alloc.vec.Vec Std.U8) (v : Std.U32) (h : b.val.length + 4 ≤ Usize.max) :
    arena.push_u32 b v ⦃ r => r.val.length = b.val.length + 4 ⦄ := by
  unfold arena.push_u32; tot

theorem push_bytes_loop_spec (b bs : alloc.vec.Vec Std.U8) (i : Usize) (hi : i.val ≤ bs.val.length)
    (h : b.val.length + (bs.val.length - i.val) ≤ Usize.max) :
    arena.push_bytes_loop b bs i ⦃ r => r.val.length = b.val.length + (bs.val.length - i.val) ⦄ := by
  induction hm : bs.val.length - i.val generalizing b i with
  | zero => rw [arena.push_bytes_loop.eq_1]; tot
  | succ k ih => rw [arena.push_bytes_loop.eq_1]; tot
attribute [step] push_bytes_loop_spec

@[step] theorem push_bytes_spec (b bs : alloc.vec.Vec Std.U8) (h : b.val.length + bs.val.length ≤ Usize.max) :
    arena.push_bytes b bs ⦃ r => r.val.length = b.val.length + bs.val.length ⦄ := by
  unfold arena.push_bytes; tot

/-! ### Equality -/

theorem bytes_eq_loop_spec (a b : alloc.vec.Vec Std.U8) (i : Usize) (hl : a.val.length = b.val.length) :
    eq.bytes_eq_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [eq.bytes_eq_loop.eq_1]; tot
  | succ k ih => rw [eq.bytes_eq_loop.eq_1]; tot
attribute [step] bytes_eq_loop_spec

@[step] theorem bytes_eq_spec (a b : alloc.vec.Vec Std.U8) : eq.bytes_eq a b ⦃ _ => True ⦄ := by
  unfold eq.bytes_eq; tot

theorem path_eq_loop_spec (a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize)
    (hl : a.val.length = b.val.length) : eq.path_eq_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [eq.path_eq_loop.eq_1]; tot
  | succ k ih => rw [eq.path_eq_loop.eq_1]; tot
attribute [step] path_eq_loop_spec

@[step] theorem path_eq_spec (a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)) : eq.path_eq a b ⦃ _ => True ⦄ := by
  unfold eq.path_eq; tot

@[step] theorem name_eq_spec (a b : types.Name) : eq.name_eq a b ⦃ _ => True ⦄ := by
  unfold eq.name_eq; tot

theorem bytes_lt_loop_spec (a b : alloc.vec.Vec Std.U8) (i : Usize) :
    canon.bytes_lt_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [canon.bytes_lt_loop.eq_1]; tot
  | succ k ih => rw [canon.bytes_lt_loop.eq_1]; tot
attribute [step] bytes_lt_loop_spec

/-! ### Clones -/

@[step] theorem clone_bytes_spec (a : alloc.vec.Vec Std.U8) : clone.clone_bytes a ⦃ r => r = a ⦄ := by
  have hl := vec_len_le a
  have : ∃ r, clone.clone_bytes a = ok r := by
    unfold clone.clone_bytes alloc.vec.Vec.extend_from_slice
    dsimp only
    rw [dite_eq_left (by simp [alloc.vec.Vec.with_capacity, alloc.vec.Vec.deref])]
    have hsp := List.clone_spec (clone := core.clone.CloneU8.clone) (l := (alloc.vec.Vec.deref a).val) (fun _ _ => rfl)
    obtain ⟨v, hv, -⟩ := spec_ok_exists hsp
    rw [hv]; exact ⟨_, Std.bind_ok _ _⟩
  obtain ⟨r, hr⟩ := this
  rw [hr, WP.spec_ok]; exact clone_bytes_ok _ _ hr

theorem clone_path_loop_spec (a out : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize)
    (ho : out.val.length = i.val) : clone.clone_path_loop a out i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  induction hm : a.val.length - i.val generalizing out i with
  | zero => rw [clone.clone_path_loop.eq_1]; tot
  | succ k ih => rw [clone.clone_path_loop.eq_1]; tot
attribute [step] clone_path_loop_spec

theorem spec_of_ok {α} {m : Result α} {p : α → Prop} (h : m ⦃ _ => True ⦄) (hp : ∀ r, m = ok r → p r) :
    m ⦃ p ⦄ := by
  obtain ⟨r, hr, -⟩ := spec_ok_exists h
  rw [hr, WP.spec_ok]; exact hp r hr

@[step] theorem clone_path_spec (a : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    clone.clone_path a ⦃ r => r = a ⦄ :=
  spec_of_ok (by unfold clone.clone_path; tot) (clone_path_ok a)

@[step] theorem clone_name_spec (a : types.Name) : clone.clone_name a ⦃ r => r = a ⦄ :=
  spec_of_ok (by unfold clone.clone_name; tot) (clone_name_ok a)

@[step] theorem clone_uid_spec (a : types.Uid) : clone.clone_uid a ⦃ r => r = a ⦄ :=
  spec_of_ok (by unfold clone.clone_uid; tot) (clone_uid_ok a)

theorem clone_uids_loop_spec (a out : alloc.vec.Vec types.Uid) (i : Usize)
    (ho : out.val.length = i.val) : clone.clone_uids_loop a out i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  induction hm : a.val.length - i.val generalizing out i with
  | zero => rw [clone.clone_uids_loop.eq_1]; tot
  | succ k ih => rw [clone.clone_uids_loop.eq_1]; tot
attribute [step] clone_uids_loop_spec

@[step] theorem clone_uids_spec (a : alloc.vec.Vec types.Uid) : clone.clone_uids a ⦃ r => r = a ⦄ :=
  spec_of_ok (by unfold clone.clone_uids; tot) (clone_uids_ok a)

/-! ### Orders -/

theorem path_lt_loop_spec (a b : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (i : Usize) :
    wellformed.path_lt_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [wellformed.path_lt_loop.eq_1]; tot
  | succ k ih => rw [wellformed.path_lt_loop.eq_1]; tot
attribute [step] path_lt_loop_spec

@[step] theorem name_lt_spec (a b : types.Name) : wellformed.name_lt a b ⦃ _ => True ⦄ := by
  unfold wellformed.name_lt; tot

@[step] theorem uid_lt_spec (a b : types.Uid) : wellformed.uid_lt a b ⦃ _ => True ⦄ := by
  unfold wellformed.uid_lt; tot

theorem uids_sorted_loop_spec (a : alloc.vec.Vec types.Uid) (i : Usize) (h0 : 0 < i.val) :
    wellformed.uids_sorted_loop a i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [wellformed.uids_sorted_loop.eq_1]; tot
  | succ k ih => rw [wellformed.uids_sorted_loop.eq_1]; tot
attribute [step] uids_sorted_loop_spec

@[step] theorem uids_sorted_spec (a : alloc.vec.Vec types.Uid) : wellformed.uids_sorted a ⦃ _ => True ⦄ := by
  unfold wellformed.uids_sorted; tot

theorem keys_sorted_loop_spec (a : alloc.vec.Vec types.Field) (i : Usize) (hi : i.val ≤ a.val.length) :
    schema_check.keys_sorted_loop a i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [schema_check.keys_sorted_loop.eq_1]; tot
  | succ k ih => rw [schema_check.keys_sorted_loop.eq_1]; tot
attribute [step] keys_sorted_loop_spec

/-! ### Hashes and nodes -/

@[step] theorem hash_word_spec (h x : Usize) : schema_check.hash_word h x ⦃ _ => True ⦄ := by
  unfold schema_check.hash_word; tot

theorem hash_bytes_loop_spec (b : alloc.vec.Vec Std.U8) (r i : Usize) :
    schema_check.hash_bytes_loop b r i ⦃ _ => True ⦄ := by
  induction hm : b.val.length - i.val generalizing r i with
  | zero => rw [schema_check.hash_bytes_loop.eq_1]; tot
  | succ k ih => rw [schema_check.hash_bytes_loop.eq_1]; tot
attribute [step] hash_bytes_loop_spec

@[step] theorem hash_bytes_spec (h : Usize) (b : alloc.vec.Vec Std.U8) :
    schema_check.hash_bytes h b ⦃ _ => True ⦄ := by
  unfold schema_check.hash_bytes; tot

theorem hash_path_loop_spec (b : alloc.vec.Vec (alloc.vec.Vec Std.U8)) (r i : Usize) :
    schema_check.hash_path_loop b r i ⦃ _ => True ⦄ := by
  induction hm : b.val.length - i.val generalizing r i with
  | zero => rw [schema_check.hash_path_loop.eq_1]; tot
  | succ k ih => rw [schema_check.hash_path_loop.eq_1]; tot
attribute [step] hash_path_loop_spec

@[step] theorem hash_path_spec (h : Usize) (b : alloc.vec.Vec (alloc.vec.Vec Std.U8)) :
    schema_check.hash_path h b ⦃ _ => True ⦄ := by
  unfold schema_check.hash_path; tot

theorem hash_fields_loop_spec (b : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Bool × Std.Usize))
    (r i : Usize) : schema_check.hash_fields_loop b r i ⦃ _ => True ⦄ := by
  induction hm : b.val.length - i.val generalizing r i with
  | zero => rw [schema_check.hash_fields_loop.eq_1]; tot
  | succ k ih => rw [schema_check.hash_fields_loop.eq_1]; tot
attribute [step] hash_fields_loop_spec

@[step] theorem hash_fields_spec (h : Usize) (b : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Bool × Std.Usize)) :
    schema_check.hash_fields h b ⦃ _ => True ⦄ := by
  unfold schema_check.hash_fields; tot

@[step] theorem node_hash_spec (n : schema_tables.Node) : schema_check.node_hash n ⦃ _ => True ⦄ := by
  unfold schema_check.node_hash
  cases n with
  | Entity t e => cases e <;> tot
  | _ => tot

theorem node_fields_eq_loop_spec (a b : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Bool × Std.Usize))
    (i : Usize) (hl : a.val.length = b.val.length) : schema_check.node_fields_eq_loop a b i ⦃ _ => True ⦄ := by
  induction hm : a.val.length - i.val generalizing i with
  | zero => rw [schema_check.node_fields_eq_loop.eq_1]; tot
  | succ k ih => rw [schema_check.node_fields_eq_loop.eq_1]; tot
attribute [step] node_fields_eq_loop_spec

@[step] theorem node_fields_eq_spec (a b : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Bool × Std.Usize)) :
    schema_check.node_fields_eq a b ⦃ _ => True ⦄ := by
  unfold schema_check.node_fields_eq; tot

@[step] theorem eids_eq_spec (a b : schema_tables.Eids) : schema_check.eids_eq a b ⦃ _ => True ⦄ := by
  unfold schema_check.eids_eq; cases a <;> cases b <;> tot

@[step] theorem node_eq_spec (a b : schema_tables.Node) : schema_check.node_eq a b ⦃ _ => True ⦄ := by
  unfold schema_check.node_eq; cases a <;> cases b <;> tot

theorem fields_below_loop_spec (i : Usize) (a : alloc.vec.Vec ((alloc.vec.Vec Std.U8) × Bool × Std.Usize))
    (k : Usize) : schema_check.fields_below_loop i a k ⦃ _ => True ⦄ := by
  induction hm : a.val.length - k.val generalizing k with
  | zero => rw [schema_check.fields_below_loop.eq_1]; tot
  | succ m ih => rw [schema_check.fields_below_loop.eq_1]; tot
attribute [step] fields_below_loop_spec

@[step] theorem node_below_spec (i : Usize) (n : schema_tables.Node) : schema_check.node_below i n ⦃ _ => True ⦄ := by
  unfold schema_check.node_below; cases n <;> tot

theorem best_in_loop_spec (ns : alloc.vec.Vec schema_tables.Node) (b : alloc.vec.Vec Usize)
    (n : schema_tables.Node) (r : Option Usize) (k : Usize) :
    schema_check.best_in_loop ns b n r k ⦃ _ => True ⦄ := by
  induction hm : b.val.length - k.val generalizing r k with
  | zero => rw [schema_check.best_in_loop.eq_1]; tot
  | succ m ih =>
    rw [schema_check.best_in_loop.eq_1]
    cases r <;> tot2
attribute [step] best_in_loop_spec

@[step] theorem lookup_spec (t : schema_check.Tbl) (n : schema_tables.Node) (h : Usize) :
    schema_check.lookup t n h ⦃ _ => True ⦄ := by
  unfold schema_check.lookup; tot

/-! ### The node table -/

/-- No bucket of `t` is longer than its node vector. -/
def BktLe (t : schema_check.Tbl) : Prop := ∀ v ∈ t.buckets.val, v.val.length ≤ t.nodes.val.length

theorem rebuild_loop0_spec (nb : Usize) (bs : alloc.vec.Vec (alloc.vec.Vec Usize)) (k : Usize)
    (hle : k.val ≤ nb.val) (h0 : bs.val = List.replicate k.val (alloc.vec.Vec.new Usize)) :
    schema_check.rebuild_loop0 nb bs k ⦃ r => r.val = List.replicate nb.val (alloc.vec.Vec.new Usize) ⦄ := by
  induction hm : nb.val - k.val generalizing bs k with
  | zero =>
    rw [schema_check.rebuild_loop0.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · tot
  | succ m ih =>
    rw [schema_check.rebuild_loop0.eq_1]; tot2
    simp [List.replicate_succ']
attribute [step] rebuild_loop0_spec

theorem forall_mem_set {α : Type} {l : List α} {P : α → Prop} {x : α} {j : Nat}
    (h : ∀ v ∈ l, P v) (hx : P x) : ∀ v ∈ l.set j x, P v := by
  intro v hv
  rcases List.mem_or_eq_of_mem_set hv with h' | rfl
  · exact h v h'
  · exact hx

theorem getElem_len_le {α : Type} {l : List (alloc.vec.Vec α)} {k : Nat}
    (hb : ∀ v ∈ l, v.val.length ≤ k) (j : Nat) (hj : j < l.length) : l[j].val.length ≤ k :=
  hb _ (List.getElem_mem hj)

theorem rebuild_loop1_spec (ns : alloc.vec.Vec schema_tables.Node) (nb : Usize)
    (bs : alloc.vec.Vec (alloc.vec.Vec Usize)) (i : Usize) (hl : bs.val.length = nb.val) (hnb : 0 < nb.val)
    (hi : i.val ≤ ns.val.length) (hb : ∀ v ∈ bs.val, v.val.length ≤ i.val) :
    schema_check.rebuild_loop1 ns nb bs i ⦃ r => r.val.length = nb.val ∧ ∀ v ∈ r.val, v.val.length ≤ ns.val.length ⦄ := by
  have hns := vec_len_le ns
  induction hm : ns.val.length - i.val generalizing bs i with
  | zero =>
    rw [schema_check.rebuild_loop1.eq_1]
    split
    · exfalso; simp_all; scalar_tac
    · simp only [WP.spec_ok]
      refine ⟨hl, fun v hv => ?_⟩
      have := hb v hv; omega
  | succ m ih =>
    rw [schema_check.rebuild_loop1.eq_1]
    tot2
    all_goals first
      | (exact Nat.lt_of_le_of_lt (getElem_len_le hb _ _) (by have := vec_len_le ns; omega))
      | (refine forall_mem_set (fun w hw => by have := hb w hw; omega) ?_
         rw [v1_post]; simp only [List.length_append, List.length_singleton]
         have := getElem_len_le hb (i2.val % nb.val) (by rw [hl]; exact Nat.mod_lt _ hnb); omega)

attribute [step] rebuild_loop1_spec

@[step] theorem rebuild_spec (ns : alloc.vec.Vec schema_tables.Node) (nb : Usize) (hnb : 0 < nb.val) :
    schema_check.rebuild ns nb ⦃ r => r.val.length = nb.val ∧ ∀ v ∈ r.val, v.val.length ≤ ns.val.length ⦄ := by
  unfold schema_check.rebuild; tot2

@[step] theorem grow_spec (t : schema_check.Tbl) (hb : BktLe t) :
    schema_check.grow t ⦃ t1 => t1.nodes = t.nodes ∧ 0 < t1.buckets.val.length ∧ BktLe t1 ⦄ := by
  unfold schema_check.grow
  dsimp only
  split <;> tot2 <;> simp_all [BktLe, List.length_pos_iff]

@[step] theorem push_spec (t : schema_check.Tbl) (n : schema_tables.Node) (h : Usize) (hb : BktLe t)
    (hn : t.nodes.val.length < Usize.max) :
    schema_check.push t n h ⦃ r => r.1.nodes.val = t.nodes.val ++ [n] ∧ BktLe r.1 ⦄ := by
  unfold schema_check.push; tot2
  · have := getElem_len_le t1_post2 (h.val % t1.buckets.val.length) (Nat.mod_lt _ t1_post1)
    rw [t1_post] at this; omega
  · intro w hw
    simp only [alloc.vec.Vec.set_val_eq] at hw
    simp only [nodes_post, List.length_append, List.length_singleton]
    refine forall_mem_set (P := fun w : alloc.vec.Vec Usize => w.val.length ≤ t.nodes.val.length + 1)
      (fun w hw => by have := t1_post2 w hw; rw [t1_post] at this; omega) ?_ w hw
    have := getElem_len_le t1_post2 (h.val % t1.buckets.val.length) (Nat.mod_lt _ t1_post1)
    rw [t1_post] at this
    simp only [v1_post, List.length_append, List.length_singleton]; omega

theorem push_size (t : Cedarc.Schema.Tbl) (n : Cedarc.Schema.Node) :
    (Cedarc.Schema.push t n).1.nodes.size = t.nodes.size + 1 := by
  simp [Cedarc.Schema.push]

/-- `intern` returns when the Lean table it builds fits in a `Vec`. -/
theorem intern_total {t : schema_check.Tbl} {t' : Cedarc.Schema.Tbl} (ht : RTbl t t')
    (hi : TblInv t') {n : schema_tables.Node} {n' : Cedarc.Schema.Node} (hn : RNode n n')
    (hb : BktLe t) (hs : (Cedarc.Schema.intern t' n').1.nodes.size ≤ Usize.max) :
    ∃ r, schema_check.intern t n = ok r ∧ BktLe r.1 := by
  have hlen : t.nodes.val.length = t'.nodes.size := by
    rw [ht.1.length_eq, Array.length_toList]
  rw [intern_eq hi] at hs
  unfold schema_check.intern
  obtain ⟨h, hh, -⟩ := spec_ok_exists (node_hash_spec n)
  obtain ⟨o, ho, -⟩ := spec_ok_exists (lookup_spec t n h)
  have eo := lookup_rel ht hn hh ho
  simp only [hh, ho, Std.bind_ok]
  rw [← eo] at hs
  cases o with
  | none =>
    simp only [Option.map_none, push_size] at hs
    obtain ⟨r, hr, -, hb2⟩ := spec_ok_exists (push_spec t n h hb (by omega))
    exact ⟨r, hr, hb2⟩
  | some j =>
    simp only [Option.map_some] at hs
    obtain ⟨b, hbe, -⟩ := spec_ok_exists (node_below_spec j n)
    have eb := node_below_rel hn hbe
    simp only [hbe, Std.bind_ok]
    cases b with
    | true => exact ⟨_, rfl, hb⟩
    | false =>
      rw [← eb] at hs
      simp only [Bool.false_eq_true, ↓reduceIte, push_size] at hs ⊢
      obtain ⟨r, hr, -, hb2⟩ := spec_ok_exists (push_spec t n h hb (by omega))
      exact ⟨r, hr, hb2⟩


end CedarcProofs

open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace CedarcProofs
open cedarc_kernel

theorem index_ok {α : Type} (v : alloc.vec.Vec α) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok v.val[i.val] := by
  rw [alloc.vec.Vec.index_slice_index]
  unfold alloc.vec.Vec.index_usize
  rw [alloc.vec.Vec.getElem?_Nat_eq]
  simp [List.getElem?_eq_getElem h]

theorem add1_ok (i : Usize) (h : i.val < Usize.max) : ∃ j, i + 1#usize = ok j ∧ j.val = i.val + 1 := by
  obtain ⟨j, hj, e⟩ := spec_ok_exists (UScalar.add_spec (x := i) (y := 1#usize) (by scalar_tac))
  exact ⟨j, hj, by simpa using e⟩

theorem push_ok {α : Type} (v : alloc.vec.Vec α) (x : α) (h : v.val.length < Usize.max) :
    ∃ w, v.push x = ok w ∧ w.val = v.val ++ [x] :=
  spec_ok_exists (alloc.vec.Vec.push_spec v x h)

theorem actEids_cons (ety : EntityType) (p : EntityUID × ActionSchemaEntry)
    (l : List (EntityUID × ActionSchemaEntry)) :
    actEids ety (p :: l) = (if p.1.ty = ety then [p.1.eid] else []) ++ actEids ety l := by
  obtain ⟨u, a⟩ := p
  by_cases h : u.ty = ety <;> simp [actEids, h]

theorem action_eids_loop_total {acts : alloc.vec.Vec types.ActsEntry} {acts' : ActionSchema}
    (ha : RActs acts acts') {ety : types.Name} {ety' : EntityType} (hn : RName ety ety') :
    ∀ (i : Usize) (out : alloc.vec.Vec (alloc.vec.Vec Std.U8)),
      out.val.length + (actEids ety' (acts'.toList.drop i.val)).length ≤ Usize.max →
      schema_check.action_eids_loop acts ety out i ⦃ _ => True ⦄ := by
  intro i out hb
  have hl := ha.length_eq
  have hal := vec_len_le acts
  induction hm : acts.val.length - i.val generalizing i out with
  | zero =>
    rw [schema_check.action_eids_loop.eq_1]
    split
    · rename_i hi; rw [usize_lt_len] at hi; omega
    · simp
  | succ m ih =>
    rw [schema_check.action_eids_loop.eq_1]
    split
    · rename_i hi; rw [usize_lt_len] at hi
      have hil : i.val < acts'.toList.length := by omega
      rw [index_ok _ _ hi, Std.bind_ok]
      obtain ⟨b, hb', -⟩ := spec_ok_exists (name_eq_spec acts.val[i.val].uid.ty ety)
      have ec := ha.get hi hil
      simp only [List.get_eq_getElem] at ec
      have eb := name_eq_rel ec.1.1 hn hb'
      rw [hb', Std.bind_ok]
      rw [List.drop_eq_getElem_cons hil, actEids_cons] at hb
      obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by omega)
      rw [← ei1] at hb
      cases b with
      | true =>
        have ht : acts'.toList[i.val].1.ty = ety' := by simpa using eb.symm
        simp only [ht, ↓reduceIte, List.singleton_append, List.length_cons] at hb
        obtain ⟨w, hw, ew⟩ := push_ok out acts.val[i.val].uid.eid (by omega)
        obtain ⟨c, hc, -⟩ := spec_ok_exists (clone_bytes_spec acts.val[i.val].uid.eid)
        rw [clone_bytes_ok _ _ hc] at hc
        simp only [↓reduceIte, deref_bind, hc, Std.bind_ok, hw, hi1]
        exact ih i1 w (by rw [ew]; simp only [List.length_append, List.length_singleton]; omega) (by omega)
      | false =>
        have ht : ¬ acts'.toList[i.val].1.ty = ety' := by simpa using eb.symm
        simp only [ht, ↓reduceIte, List.nil_append] at hb
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hi1]
        exact ih i1 out hb (by omega)
    · simp
theorem find_ets_loop_spec (ets : alloc.vec.Vec types.EtsEntry) (ety : types.Name) (i : Usize) :
    lookup.find_ets_loop ets ety i ⦃ _ => True ⦄ := by
  induction hm : ets.val.length - i.val generalizing i with
  | zero => rw [lookup.find_ets_loop.eq_1]; tot
  | succ k ih => rw [lookup.find_ets_loop.eq_1]; tot

/-- The eids of an entity node fit in a `Vec`. -/
def NodeFits : Cedarc.Schema.Node → Prop
  | .entity _ (.oneOf l) => l.length ≤ Usize.max
  | _ => True

theorem eids_of_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : types.Name} {ety' : EntityType} (hn : RName ety ety')
    (hf : NodeFits (.entity ety' (Cedarc.Schema.eidsOf s' ety'))) :
    schema_check.eids_of s ety ⦃ _ => True ⦄ := by
  unfold schema_check.eids_of
  obtain ⟨o, ho, -⟩ := spec_ok_exists (find_ets_loop_spec s.ets ety 0#usize)
  have hacts := action_eids_loop_total hs.2 hn
  unfold Cedarc.Schema.eidsOf at hf
  rw [map_find?_eq] at hf
  simp only [ho, Std.bind_ok]
  rcases find_ets_rel hs.1 hn ho with ⟨rfl, hfe⟩ | ⟨k, rfl, hk, hfe⟩
  · rw [hfe] at hf
    simp only [Option.map_none, NodeFits, List.nil_append] at hf
    obtain ⟨v, hv, -⟩ := spec_ok_exists (hacts 0#usize (alloc.vec.Vec.new _) (by simpa [actEids] using hf))
    simp [schema_check.action_eids, hv]
  · rw [hfe] at hf
    have hk' : k.val < s.ets.val.length := by rw [hs.1.length_eq]; exact hk
    simp only; rw [index_ok _ _ hk', Std.bind_ok]
    have ec := hs.1.get hk' hk
    simp only [List.get_eq_getElem] at ec
    obtain ⟨_, er⟩ := ec
    revert er hf
    generalize s.ets.val[k.val].entry = re
    generalize s'.ets.toList[k.val] = p
    obtain ⟨pt, pe⟩ := p
    intro hf er
    cases re <;> cases pe <;> simp only [REntry] at er
    · simp
    · rename_i es eids
      simp only [Option.map_some, NodeFits] at hf
      obtain ⟨v, hv, -⟩ := spec_ok_exists (clone_path_spec es)
      rw [clone_path_ok _ _ hv] at hv
      have := er.length_eq
      obtain ⟨v1, hv1, -⟩ := spec_ok_exists (hacts 0#usize es (by
        simp only [List.length_append, Set.toList, beq_iff_eq] at hf; simp [actEids]; omega))
      simp [hv, schema_check.action_eids, hv1]

/-! ### The Lean node table grows -/

open Cedarc.Schema in
/-- The Lean table fits in a `Vec`: its node count, and the eids of each entity node. -/
def Fits (t : Tbl) : Prop := t.nodes.size ≤ Usize.max ∧ ∀ n ∈ t.nodes.toList, NodeFits n

open Cedarc.Schema in
theorem fits_of_prefix {t1 t2 : Tbl} (hp : t1.nodes.toList <+: t2.nodes.toList) (h : Fits t2) : Fits t1 := by
  refine ⟨?_, fun n hn => h.2 n (hp.subset hn)⟩
  have := hp.length_le
  simp only [Array.length_toList] at this
  exact Nat.le_trans this h.1

open Cedarc.Schema in
theorem intern_prefix (t : Tbl) (n : Node) : t.nodes.toList <+: (intern t n).1.nodes.toList := by
  unfold intern
  split
  · split
    · exact List.prefix_refl _
    · simp [push]
  · simp [push]

open Cedarc.Schema in
theorem intern_mem {t : Tbl} (hi : TblInv t) (n : Node) : n ∈ (intern t n).1.nodes.toList := by
  rw [intern_eq hi]
  split
  · rename_i j hj
    split
    · exact List.mem_of_getElem? (lastIndexOf_some hj)
    · simp [push]
  · simp [push]

open Cedarc.Schema in
theorem prefix_of_intern_eq {ns ns2 : Tbl} {n : Node} {i : Nat} (h : intern ns n = (ns2, i)) :
    ns.nodes.toList <+: ns2.nodes.toList := by
  have := intern_prefix ns n; rw [h] at this; exact this

open Cedarc.Schema in
theorem compileType_prefix (s : Schema) :
    ∀ d (ns : Tbl) (t : CedarType) (ns2 : Tbl) (i : Nat), compileType s ns d t = .ok (ns2, i) →
      ns.nodes.toList <+: ns2.nodes.toList := by
  intro d
  induction d with
  | zero => intro ns t ns2 i h; simp [compileType] at h
  | succ d ih =>
    have hf : ∀ (l : List (Attr × QualifiedType)) (ns ns2 : Tbl) fs, compileFields s ns d l = .ok (ns2, fs) →
        ns.nodes.toList <+: ns2.nodes.toList := by
      intro l
      induction l with
      | nil => intro ns ns2 fs h; simp only [compileFields, Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]
      | cons p l ihl =>
        intro ns ns2 fs h
        obtain ⟨k, q⟩ := p
        simp only [compileFields, Bind.bind, Except.bind] at h
        split at h
        · simp at h
        · rename_i v hv
          split at h
          · simp at h
          · rename_i w hw
            simp only [Except.ok.injEq] at h
            obtain ⟨ns1, i1⟩ := v
            obtain ⟨ns3, fs3⟩ := w
            simp only [Prod.mk.injEq] at h
            rw [← h.1]
            exact (ih ns _ ns1 i1 hv).trans (ihl ns1 ns3 fs3 hw)
    intro ns t ns2 i h
    cases t with
    | set t1 =>
      simp only [compileType, Bind.bind, Except.bind] at h
      split at h
      · simp at h
      · rename_i v hv
        obtain ⟨ns1, i1⟩ := v
        simp only [Except.ok.injEq] at h
        exact (ih ns t1 ns1 i1 hv).trans (prefix_of_intern_eq h)
    | record m =>
      simp only [compileType] at h
      split at h
      · simp only [Bind.bind, Except.bind] at h
        split at h
        · simp at h
        · rename_i v hv
          obtain ⟨ns1, fs1⟩ := v
          simp only [Except.ok.injEq] at h
          exact (hf _ ns ns1 fs1 hv).trans (prefix_of_intern_eq h)
      · simp at h
    | bool b => cases b <;> simp only [compileType, Except.ok.injEq] at h <;> exact prefix_of_intern_eq h
    | ext e => cases e <;> simp only [compileType, Except.ok.injEq] at h <;> exact prefix_of_intern_eq h
    | _ => simp only [compileType, Except.ok.injEq] at h; exact prefix_of_intern_eq h

open Cedarc.Schema in
theorem compileFields_prefix (s : Schema) (d : Nat) :
    ∀ (l : List (Attr × QualifiedType)) (ns ns2 : Tbl) fs, compileFields s ns d l = .ok (ns2, fs) →
      ns.nodes.toList <+: ns2.nodes.toList := by
  intro l
  induction l with
  | nil => intro ns ns2 fs h; simp only [compileFields, Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]
  | cons p l ihl =>
    intro ns ns2 fs h
    obtain ⟨k, q⟩ := p
    simp only [compileFields, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      split at h
      · simp at h
      · rename_i w hw
        simp only [Except.ok.injEq] at h
        obtain ⟨ns1, i1⟩ := v
        obtain ⟨ns3, fs3⟩ := w
        simp only [Prod.mk.injEq] at h
        rw [← h.1]
        exact (compileType_prefix s d ns _ ns1 i1 hv).trans (ihl ns1 ns3 fs3 hw)

/-! ### Compilation of types -/

/-- One `intern` and an `Ok`, as the leaves of `compile_type` return. -/
theorem intern_ok_total {t : schema_check.Tbl} {t' : Cedarc.Schema.Tbl} (ht : RTbl t t')
    (hi : TblInv t') {n : schema_tables.Node} {n' : Cedarc.Schema.Node} (hn : RNode n n')
    (hb : BktLe t) (hF : Fits (Cedarc.Schema.intern t' n').1) :
    ∃ r, (do let p ← schema_check.intern t n; ok (core.result.Result.Ok p) :
      Aeneas.Std.Result (core.result.Result (schema_check.Tbl × Usize) err.SchemaErr)) = ok (.Ok r) ∧
      BktLe r.1 := by
  obtain ⟨r, hr, hb2⟩ := intern_total ht hi hn hb hF.1
  exact ⟨r, by rw [hr, Std.bind_ok], hb2⟩

/-- `compile_type` at a depth whose value is `d` returns when `compileType` at `d` returns a table
    that fits. -/
def TypeTot (s : types.Schema) (s' : Schema) (d : Nat) : Prop :=
  ∀ (dU : Usize), dU.val = d → ∀ (ns : schema_check.Tbl) (ns' : Cedarc.Schema.Tbl)
    (t : types.CedarType) (t' : CedarType) (ns2' : Cedarc.Schema.Tbl) (i' : Nat),
    RTbl ns ns' → TblInv ns' → BktLe ns → RTy t t' →
    Cedarc.Schema.compileType s' ns' d t' = .ok (ns2', i') → Fits ns2' →
    ∃ r, schema_check.compile_type s ns dU t = ok (.Ok r) ∧ BktLe r.1

theorem compile_fields_loop_total {s : types.Schema} {s' : Schema} {d : Nat}
    (hP : TypeTot s s' d) (hR : TypeRel s s' d) {dU : Usize} (hd : dU.val = d)
    {fs : alloc.vec.Vec types.Field} {L : List (Attr × QualifiedType)}
    (hf : List.Forall₂ RFieldP fs.val L) :
    ∀ (k : Usize) (t : schema_check.Tbl) (t' : Cedarc.Schema.Tbl)
      (out : alloc.vec.Vec (alloc.vec.Vec Std.U8 × Bool × Usize)) (t2' : Cedarc.Schema.Tbl) fs',
      RTbl t t' → TblInv t' → BktLe t → out.val.length = k.val →
      Cedarc.Schema.compileFields s' t' d (L.drop k.val) = .ok (t2', fs') → Fits t2' →
      ∃ r, schema_check.compile_fields_loop s dU fs t out k = ok (.Ok r) ∧ BktLe r.1 := by
  intro k t t' out t2' fs' ht hi hb hout hc hF
  have hl := hf.length_eq
  have hfl := vec_len_le fs
  induction hm : fs.val.length - k.val generalizing k t t' out t2' fs' with
  | zero =>
    rw [schema_check.compile_fields_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · exact ⟨_, rfl, hb⟩
  | succ m ih =>
    rw [schema_check.compile_fields_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      rw [index_ok _ _ hk, Std.bind_ok]
      have ef := hf.get hk hkl
      simp only [List.get_eq_getElem] at ef
      rw [List.drop_eq_getElem_cons hkl] at hc
      rcases hp : L[k.val] with ⟨a, q⟩
      rw [hp] at ef hc
      obtain ⟨ea, eq⟩ := ef
      have eq' := (RQual_iff.mp eq).1
      simp only [Cedarc.Schema.compileFields, Bind.bind, Except.bind] at hc
      split at hc
      · simp at hc
      · rename_i v hv
        obtain ⟨t1', i1'⟩ := v
        split at hc
        · simp at hc
        · rename_i w hw
          obtain ⟨t3', fs3'⟩ := w
          simp only [Except.ok.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          rw [getType_eq] at hv
          have hF1 := fits_of_prefix (compileFields_prefix s' d _ _ _ _ hw) hF
          obtain ⟨r1, hr1, hb1⟩ := hP dU hd t t' _ _ _ _ ht hi hb eq' hv hF1
          obtain ⟨t1'', x', hc1, ht1, hi1, hx⟩ := hR dU hd t t' _ _ _ ht hi eq' hr1
          rw [hv] at hc1
          simp only [Except.ok.injEq, Prod.mk.injEq] at hc1
          obtain ⟨rfl, rfl⟩ := hc1
          rw [hr1, Std.bind_ok]
          obtain ⟨r1t, r1i⟩ := r1
          obtain ⟨c, hc', -⟩ := spec_ok_exists (clone_bytes_spec fs.val[k.val].attr)
          rw [clone_bytes_ok _ _ hc'] at hc'
          obtain ⟨out1, ho1, eo1⟩ := push_ok out (fs.val[k.val].attr, fs.val[k.val].required, r1i) (by omega)
          obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
          obtain ⟨r, hr, hbr⟩ := ih k1 r1t _ out1 _ fs3' ht1 hi1 hb1 (by rw [eo1]; simp [hout, ek1])
            (by rw [ek1]; exact hw) hF (by omega)
          refine ⟨r, ?_, hbr⟩
          simp only [hc', Std.bind_ok, hk1]
          simpa [ho1] using hr
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem compile_record_total {s : types.Schema} {s' : Schema} {d : Nat}
    (hP : TypeTot s s' d) (hR : TypeRel s s' d) {dU : Usize} (hd : dU.val = d)
    {fs : alloc.vec.Vec types.Field} {m : RecordType} (hf : RFields fs.val m.toList)
    {ns : schema_check.Tbl} {ns' : Cedarc.Schema.Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    (hb : BktLe ns) {ns2' : Cedarc.Schema.Tbl} {i' : Nat}
    (hc : Cedarc.Schema.compileType s' ns' (d + 1) (.record m) = .ok (ns2', i')) (hF : Fits ns2') :
    ∃ r, schema_check.compile_record s ns dU fs = ok (.Ok r) ∧ BktLe r.1 := by
  rw [RFields_iff] at hf
  unfold schema_check.compile_record
  obtain ⟨b, hbk, -⟩ := spec_ok_exists (keys_sorted_loop_spec fs 0#usize (by simp))
  have eb := keys_sorted_rel hf hbk
  simp only [schema_check.keys_sorted, hbk, Std.bind_ok]
  simp only [Cedarc.Schema.compileType] at hc
  rw [← eb] at hc
  cases b with
  | false => simp at hc
  | true =>
    simp only [↓reduceIte, Bind.bind, Except.bind] at hc ⊢
    split at hc
    · simp at hc
    · rename_i v hv
      obtain ⟨t1', fs1'⟩ := v
      simp only [Except.ok.injEq] at hc
      have hF1 := fits_of_prefix (prefix_of_intern_eq hc) hF
      obtain ⟨r1, hr1, hb1⟩ := compile_fields_loop_total hP hR hd hf 0#usize ns ns' (alloc.vec.Vec.new _) t1' fs1' ht hi hb
        (by simp) (by simpa using hv) hF1
      obtain ⟨t1'', fs'', hc1, ht1, hi1, hrf⟩ :=
        compile_fields_loop_rel hR hd hf 0#usize ns ns' _ [] _ ht hi (by simp) hr1
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero, hv, Except.ok.injEq,
        Prod.mk.injEq] at hc1
      obtain ⟨rfl, rfl⟩ := hc1
      unfold schema_check.compile_fields
      simp only [hr1, Std.bind_ok]
      obtain ⟨r1t, r1f⟩ := r1
      have hn : RNode (schema_tables.Node.Record r1f) (.record fs1') := by simpa [RNode] using hrf
      obtain ⟨r, hr, hb2⟩ := intern_total ht1 hi1 hn hb1 (by rw [hc]; exact hF.1)
      exact ⟨r, by simp [hr], hb2⟩

/-- `compile_type` returns at every depth when `compileType` returns a table that fits. -/
theorem compile_type_total {s : types.Schema} {s' : Schema} (hs : RSchema s s') :
    ∀ d, TypeTot s s' d := by
  intro d
  induction d with
  | zero =>
    intro dU hd ns ns' t t' ns2' i' ht hi hb hT hc hF
    simp [Cedarc.Schema.compileType] at hc
  | succ d ih =>
    intro dU hd ns ns' t t' ns2' i' ht hi hb hT hc hF
    unfold schema_check.compile_type
    have h0 : dU ≠ 0#usize := by intro e; subst e; simp at hd
    simp only [h0, ↓reduceIte]
    obtain ⟨i, hi1, ei⟩ : ∃ i, dU - 1#usize = ok i ∧ i.val = d := by
      obtain ⟨i, hi1, e⟩ := spec_ok_exists (UScalar.sub_spec (x := dU) (y := 1#usize) (by simp; omega))
      exact ⟨i, hi1, by simp at e; omega⟩
    have leaf : ∀ (n : schema_tables.Node) (n' : Cedarc.Schema.Node), RNode n n' →
        Cedarc.Schema.intern ns' n' = (ns2', i') →
        ∃ r, (do let p ← schema_check.intern ns n; ok (core.result.Result.Ok p) :
          Aeneas.Std.Result (core.result.Result (schema_check.Tbl × Usize) err.SchemaErr)) =
          ok (.Ok r) ∧ BktLe r.1 := by
      intro n n' hn e
      exact intern_ok_total ht hi hn hb (by rw [e]; exact hF)
    cases t with
    | Bool b =>
      cases t' <;> simp only [RTy] at hT
      subst hT
      cases b <;> simp only [Cedarc.Schema.compileType, absBT, Except.ok.injEq] at hc <;>
        exact leaf _ _ (by simp [RNode]) hc
    | Int => cases t' <;> simp only [RTy] at hT; simp only [Cedarc.Schema.compileType, Except.ok.injEq] at hc; exact leaf _ _ (by simp [RNode]) hc
    | Str => cases t' <;> simp only [RTy] at hT; simp only [Cedarc.Schema.compileType, Except.ok.injEq] at hc; exact leaf _ _ (by simp [RNode]) hc
    | Ext e =>
      cases t' <;> simp only [RTy] at hT
      subst hT
      cases e <;> simp only [Cedarc.Schema.compileType, absExt, Except.ok.injEq] at hc <;>
        exact leaf _ _ (by simp [RNode]) hc
    | Entity n =>
      cases t' <;> simp only [RTy] at hT
      rename_i n'
      simp only [Cedarc.Schema.compileType, Except.ok.injEq] at hc
      have hmem := intern_mem hi (.entity n' (Cedarc.Schema.eidsOf s' n'))
      rw [hc] at hmem
      obtain ⟨c, hc', -⟩ := spec_ok_exists (clone_name_spec n)
      rw [clone_name_ok _ _ hc'] at hc'
      obtain ⟨e, he, -⟩ := spec_ok_exists (eids_of_total hs hT (hF.2 _ hmem))
      simp only [hc', he, Std.bind_ok]
      exact leaf _ _ (by simp only [RNode]; exact ⟨hT, eids_of_rel hs hT he⟩) hc
    | Set t1 =>
      cases t' <;> simp only [RTy] at hT
      rename_i t1'
      simp only [Cedarc.Schema.compileType, Bind.bind, Except.bind] at hc
      split at hc
      · simp at hc
      · rename_i v hv
        obtain ⟨t2', j'⟩ := v
        simp only [Except.ok.injEq] at hc
        have hF1 := fits_of_prefix (prefix_of_intern_eq hc) hF
        obtain ⟨r1, hr1, hb1⟩ := ih i ei ns ns' t1 t1' _ _ ht hi hb hT hv hF1
        obtain ⟨t3', j'', hc1, ht1, hi2, hj⟩ := compile_type_rel hs d i ei ns ns' t1 t1' _ ht hi hT hr1
        rw [hv] at hc1
        simp only [Except.ok.injEq, Prod.mk.injEq] at hc1
        obtain ⟨rfl, rfl⟩ := hc1
        simp only [hi1, hr1, Std.bind_ok]
        obtain ⟨r1t, r1i⟩ := r1
        obtain ⟨r, hr, hb2⟩ := intern_total ht1 hi2 (n := .Set r1i) (n' := .set j') (by simpa [RNode, RNat] using hj) hb1
          (by rw [hc]; exact hF.1)
        exact ⟨r, by simp [hr], hb2⟩
    | Record fs =>
      cases t' <;> simp only [RTy] at hT
      simp only [hi1, Std.bind_ok, deref_bind]
      exact compile_record_total ih (compile_type_rel hs d) ei hT ht hi hb hc hF


open Cedarc.Schema in
theorem entityNodes_prefix (s : Schema) :
    ∀ (l : List EntityType) (ns : Tbl), ns.nodes.toList <+: (entityNodes s ns l).1.nodes.toList
  | [], ns => List.prefix_refl _
  | t :: ts, ns => by
    simp only [entityNodes]
    exact (intern_prefix ns _).trans (entityNodes_prefix s ts _)

open Cedarc.Schema in
theorem compileTags_prefix (s : Schema) {ns ns2 : Tbl} {t : Option CedarType} {x : Option Nat}
    (h : compileTags s ns t = .ok (ns2, x)) : ns.nodes.toList <+: ns2.nodes.toList := by
  cases t with
  | none => simp only [compileTags, pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]
  | some t =>
    simp only [compileTags, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      obtain ⟨ns1, i1⟩ := v
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]; exact compileType_prefix s _ ns t ns1 i1 hv

open Cedarc.Schema in
theorem compileEntry_prefix (s : Schema) {ns ns2 : Tbl} {ety : EntityType} {e : EntitySchemaEntry}
    {x : EntityEntry} (h : compileEntry s ns ety e = .ok (ns2, x)) :
    ns.nodes.toList <+: ns2.nodes.toList := by
  simp only [compileEntry, Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v hv
    obtain ⟨ns1, a1⟩ := v
    dsimp only at h
    split at h
    · simp at h
    · rename_i w hw
      obtain ⟨ns3, t3⟩ := w
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact (compileType_prefix s _ ns _ ns1 a1 hv).trans
        ((entityNodes_prefix s _ ns1).trans (compileTags_prefix s hw))

open Cedarc.Schema in
theorem compileAction_prefix (s : Schema) {ns ns2 : Tbl} {u : EntityUID} {a : ActionSchemaEntry}
    {x : ActionEntry} (h : compileAction s ns u a = .ok (ns2, x)) :
    ns.nodes.toList <+: ns2.nodes.toList := by
  simp only [compileAction, Bind.bind, Except.bind] at h
  split at h
  · simp at h
  · rename_i v hv
    obtain ⟨ns1, c1⟩ := v
    dsimp only at h
    split at h
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rw [← h.1]
      exact ((entityNodes_prefix s _ ns).trans (entityNodes_prefix s _ _)).trans
        (compileType_prefix s _ _ _ ns1 c1 hv)
    · simp at h

open Cedarc.Schema in
theorem compileEntries_prefix (s : Schema) :
    ∀ (l : List (EntityType × EntitySchemaEntry)) (ns ns2 : Tbl) xs,
      compileEntries s ns l = .ok (ns2, xs) → ns.nodes.toList <+: ns2.nodes.toList
  | [], ns, ns2, xs, h => by
    simp only [compileEntries, Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]
  | (ety, e) :: rest, ns, ns2, xs, h => by
    simp only [compileEntries, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      obtain ⟨ns1, x1⟩ := v
      split at h
      · simp at h
      · rename_i w hw
        obtain ⟨ns3, xs3⟩ := w
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact (compileEntry_prefix s hv).trans (compileEntries_prefix s rest ns1 ns3 xs3 hw)

open Cedarc.Schema in
theorem compileActions_prefix (s : Schema) :
    ∀ (l : List (EntityUID × ActionSchemaEntry)) (ns ns2 : Tbl) xs,
      compileActions s ns l = .ok (ns2, xs) → ns.nodes.toList <+: ns2.nodes.toList
  | [], ns, ns2, xs, h => by
    simp only [compileActions, Except.ok.injEq, Prod.mk.injEq] at h; rw [h.1]
  | (u, a) :: rest, ns, ns2, xs, h => by
    simp only [compileActions, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      obtain ⟨ns1, x1⟩ := v
      split at h
      · simp at h
      · rename_i w hw
        obtain ⟨ns3, xs3⟩ := w
        simp only [Except.ok.injEq, Prod.mk.injEq] at h
        rw [← h.1]
        exact (compileAction_prefix s hv).trans (compileActions_prefix s rest ns1 ns3 xs3 hw)

/-! ### Entity nodes, entries and actions -/

theorem entity_nodes_loop_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {tys : alloc.vec.Vec types.Name} {L : List EntityType} (hL : List.Forall₂ RName tys.val L) :
    ∀ (k : Usize) (t : schema_check.Tbl) (t' : Cedarc.Schema.Tbl) (out : alloc.vec.Vec Usize),
      RTbl t t' → TblInv t' → BktLe t → out.val.length = k.val →
      Fits (Cedarc.Schema.entityNodes s' t' (L.drop k.val)).1 →
      ∃ r, schema_check.entity_nodes_loop s tys t out k = ok r ∧ BktLe r.1 := by
  intro k t t' out ht hi hb hout hF
  have hl := hL.length_eq
  have htl := vec_len_le tys
  induction hm : tys.val.length - k.val generalizing k t t' out with
  | zero =>
    rw [schema_check.entity_nodes_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · exact ⟨_, rfl, hb⟩
  | succ m ih =>
    rw [schema_check.entity_nodes_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      rw [index_ok _ _ hk, Std.bind_ok]
      have en := hL.get hk hkl
      simp only [List.get_eq_getElem] at en
      rw [List.drop_eq_getElem_cons hkl] at hF
      simp only [Cedarc.Schema.entityNodes] at hF
      have hF1 := fits_of_prefix (entityNodes_prefix s' _ _) hF
      have hmem := intern_mem hi (.entity L[k.val] (Cedarc.Schema.eidsOf s' L[k.val]))
      obtain ⟨c, hc, -⟩ := spec_ok_exists (clone_name_spec tys.val[k.val])
      rw [clone_name_ok _ _ hc] at hc
      obtain ⟨e, he, -⟩ := spec_ok_exists (eids_of_total hs en (hF1.2 _ hmem))
      have hn : RNode (schema_tables.Node.Entity tys.val[k.val] e)
          (.entity L[k.val] (Cedarc.Schema.eidsOf s' L[k.val])) := ⟨en, eids_of_rel hs en he⟩
      obtain ⟨⟨t1, j⟩, hr, hb1⟩ := intern_total ht hi hn hb hF1.1
      obtain ⟨t1', ei, ht1, hi1⟩ := intern_rel ht hi hn hr
      obtain ⟨out1, ho1, eo1⟩ := push_ok out j (by omega)
      obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
      rw [ei] at hF
      obtain ⟨r, hr', hbr⟩ := ih k1 t1 t1' out1 ht1 hi1 hb1 (by rw [eo1]; simp [hout, ek1])
        (by rw [ek1]; exact hF) (by omega)
      exact ⟨r, by simp [hc, he, hr, ho1, hk1, hr'], hbr⟩
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem entity_nodes_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {tys : alloc.vec.Vec types.Name} {L : List EntityType} (hL : List.Forall₂ RName tys.val L)
    {t : schema_check.Tbl} {t' : Cedarc.Schema.Tbl} (ht : RTbl t t') (hi : TblInv t') (hb : BktLe t)
    (hF : Fits (Cedarc.Schema.entityNodes s' t' L).1) :
    ∃ r, schema_check.entity_nodes s t tys = ok r ∧ BktLe r.1 :=
  entity_nodes_loop_total hs hL 0#usize t t' (alloc.vec.Vec.new _) ht hi hb (by simp) (by simpa using hF)

theorem max_depth_ok : ∃ i, schema_check.MAX_DEPTH - 1#usize = ok i ∧ i.val = 999 := by
  obtain ⟨i, hi, e⟩ := spec_ok_exists (UScalar.sub_spec (x := schema_check.MAX_DEPTH) (y := 1#usize)
    (by simp [schema_check.MAX_DEPTH]))
  exact ⟨i, hi, by simp [schema_check.MAX_DEPTH] at e; omega⟩

theorem compile_tags_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {t : Option types.CedarType} {t' : Option CedarType} (hT : ROptTy t t')
    {ns : schema_check.Tbl} {ns' : Cedarc.Schema.Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    (hb : BktLe ns) {ns2' : Cedarc.Schema.Tbl} {x' : Option Nat}
    (hc : Cedarc.Schema.compileTags s' ns' t' = .ok (ns2', x')) (hF : Fits ns2') :
    ∃ r, schema_check.compile_tags s ns t = ok (.Ok r) ∧ BktLe r.1 := by
  unfold schema_check.compile_tags
  cases t <;> cases t' <;> simp only [ROptTy] at hT
  · exact ⟨_, rfl, hb⟩
  · rename_i ty ty'
    simp only [Cedarc.Schema.compileTags, Bind.bind, Except.bind] at hc
    split at hc
    · simp at hc
    · rename_i v hv
      obtain ⟨ns1, i1⟩ := v
      simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      have hd : schema_check.MAX_DEPTH.val = Cedarc.Schema.maxDepth := by
        simp [schema_check.MAX_DEPTH, Cedarc.Schema.maxDepth]
      obtain ⟨⟨r1, r2⟩, hr, hbr⟩ := compile_type_total hs _ _ hd ns ns' ty ty' _ _ ht hi hb hT hv hF
      exact ⟨(r1, some r2), by simp [hr], hbr⟩

theorem compile_std_entry_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : types.Name} {ety' : EntityType} {e : types.StdEntry} {e' : StandardSchemaEntry} (he : RStdEntry e e')
    {ns : schema_check.Tbl} {ns' : Cedarc.Schema.Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    (hb : BktLe ns) {ns2' : Cedarc.Schema.Tbl} {x' : Cedarc.Schema.EntityEntry}
    (hc : Cedarc.Schema.compileEntry s' ns' ety' (.standard e') = .ok (ns2', x')) (hF : Fits ns2') :
    ∃ r, schema_check.compile_std_entry s ns ety e = ok (.Ok r) ∧ BktLe r.1 := by
  unfold schema_check.compile_std_entry
  obtain ⟨i, hi0, ei⟩ := max_depth_ok
  simp only [Cedarc.Schema.compileEntry, Bind.bind, Except.bind, EntitySchemaEntry.attrs,
    EntitySchemaEntry.ancestors, EntitySchemaEntry.tags?] at hc
  split at hc
  · simp at hc
  · rename_i v hv
    obtain ⟨ns1', a1'⟩ := v
    dsimp only at hc
    split at hc
    · simp at hc
    · rename_i w hw
      obtain ⟨ns3', t3'⟩ := w
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      have hF1 := fits_of_prefix ((entityNodes_prefix s' _ _).trans (compileTags_prefix s' hw)) hF
      obtain ⟨r1, hr1, hb1⟩ := compile_record_total (compile_type_total hs 999) (compile_type_rel hs 999)
        ei he.2.1 ht hi hb hv hF1
      obtain ⟨ns1, a1⟩ := r1
      obtain ⟨ns1'', a1'', hc1, ht1, hi1, ha⟩ :=
        compile_record_rel (compile_type_rel hs 999) ei he.2.1 ht hi hr1
      rw [show (999 + 1 : Nat) = Cedarc.Schema.maxDepth from rfl, hv] at hc1
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc1
      obtain ⟨rfl, rfl⟩ := hc1
      have hF2 := fits_of_prefix (compileTags_prefix s' hw) hF
      obtain ⟨⟨ns2, anc⟩, hr2, hb2⟩ := entity_nodes_total hs he.1 ht1 hi1 hb1 hF2
      obtain ⟨ht2, hi2, -⟩ := entity_nodes_rel hs he.1 ht1 hi1 hr2
      obtain ⟨r3, hr3, hb3⟩ := compile_tags_total hs he.2.2 ht2 hi2 hb2 hw hF
      obtain ⟨c, hc', -⟩ := spec_ok_exists (clone_name_spec ety)
      obtain ⟨ns3, tg⟩ := r3
      rw [clone_name_ok _ _ hc'] at hc'
      exact ⟨(ns3, { ety := ety, eids := .Any, attrs := a1, ancestors := anc, tags := tg }),
        by simp [hi0, hr1, hr2, hr3, hc'], hb3⟩

theorem compile_enum_entry_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : types.Name} {ety' : EntityType} {es : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {es' : Cedar.Data.Set String}
    {ns : schema_check.Tbl} {ns' : Cedarc.Schema.Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    (hb : BktLe ns) {ns2' : Cedarc.Schema.Tbl} {x' : Cedarc.Schema.EntityEntry}
    (hc : Cedarc.Schema.compileEntry s' ns' ety' (.enum es') = .ok (ns2', x')) (hF : Fits ns2') :
    ∃ r, schema_check.compile_enum_entry s ns ety es = ok (.Ok r) ∧ BktLe r.1 := by
  unfold schema_check.compile_enum_entry
  obtain ⟨i, hi0, ei⟩ := max_depth_ok
  simp only [Cedarc.Schema.compileEntry, Bind.bind, Except.bind, EntitySchemaEntry.attrs,
    EntitySchemaEntry.ancestors, EntitySchemaEntry.tags?] at hc
  split at hc
  · simp at hc
  · rename_i v hv
    obtain ⟨ns1', a1'⟩ := v
    simp only [Cedarc.Schema.compileTags, pure, Except.pure, Cedarc.Schema.entityNodes, Set.toList,
      Set.empty, Except.ok.injEq, Prod.mk.injEq] at hc
    obtain ⟨rfl, -⟩ := hc
    have hfe : RFields (alloc.vec.Vec.new types.Field).val (Map.empty : RecordType).toList := by
      simp [RFields, Map.empty, Map.toList]
    obtain ⟨r1, hr1, hb1⟩ := compile_record_total (compile_type_total hs 999)
      (compile_type_rel hs 999) ei hfe ht hi hb hv hF
    obtain ⟨ns1, a1⟩ := r1
    obtain ⟨t1', _, hc1, ht1, hi1, -⟩ := compile_record_rel (compile_type_rel hs 999) ei hfe ht hi hr1
    rw [show (999 + 1 : Nat) = Cedarc.Schema.maxDepth from rfl, hv] at hc1
    simp only [Except.ok.injEq, Prod.mk.injEq] at hc1
    obtain ⟨rfl, -⟩ := hc1
    obtain ⟨⟨ns2, anc⟩, hr2, hb2⟩ := entity_nodes_loop_total hs (L := []) (tys := alloc.vec.Vec.new _)
      (by simp) 0#usize ns1 _ (alloc.vec.Vec.new _) ht1 hi1 hb1 (by simp)
      (by simpa [Cedarc.Schema.entityNodes] using hF)
    obtain ⟨c, hc', -⟩ := spec_ok_exists (clone_name_spec ety)
    rw [clone_name_ok _ _ hc'] at hc'
    obtain ⟨v, hv', -⟩ := spec_ok_exists (clone_path_spec es)
    rw [clone_path_ok _ _ hv'] at hv'
    exact ⟨(ns2, { ety := ety, eids := .OneOf es, attrs := a1, ancestors := anc, tags := none }),
      by simp [hi0, hr1, schema_check.entity_nodes, hr2, hc', hv'], hb2⟩

theorem compile_entry_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {ety : types.Name} {ety' : EntityType} {e : types.Entry} {e' : EntitySchemaEntry} (he : REntry e e')
    {ns : schema_check.Tbl} {ns' : Cedarc.Schema.Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    (hb : BktLe ns) {ns2' : Cedarc.Schema.Tbl} {x' : Cedarc.Schema.EntityEntry}
    (hc : Cedarc.Schema.compileEntry s' ns' ety' e' = .ok (ns2', x')) (hF : Fits ns2') :
    ∃ r, schema_check.compile_entry s ns ety e = ok (.Ok r) ∧ BktLe r.1 := by
  unfold schema_check.compile_entry
  cases e <;> cases e' <;> simp only [REntry] at he
  · exact compile_std_entry_total hs he ht hi hb hc hF
  · exact compile_enum_entry_total hs ht hi hb hc hF

theorem compile_action_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {uid : types.Uid} {uid' : EntityUID} {a : types.ActEntry} {a' : ActionSchemaEntry}
    (ha : RActEntry a a')
    {ns : schema_check.Tbl} {ns' : Cedarc.Schema.Tbl} (ht : RTbl ns ns') (hi : TblInv ns')
    (hb : BktLe ns) {ns2' : Cedarc.Schema.Tbl} {x' : Cedarc.Schema.ActionEntry}
    (hc : Cedarc.Schema.compileAction s' ns' uid' a' = .ok (ns2', x')) (hF : Fits ns2') :
    ∃ r, schema_check.compile_action s ns uid a = ok (.Ok r) ∧ BktLe r.1 := by
  unfold schema_check.compile_action
  obtain ⟨i, hi0, ei⟩ := max_depth_ok
  simp only [Cedarc.Schema.compileAction, Bind.bind, Except.bind] at hc
  split at hc
  · simp at hc
  · rename_i v hv
    obtain ⟨ns3', c'⟩ := v
    dsimp only at hc
    split at hc
    · rename_i hwf
      simp only [Except.ok.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      have hpre := compileType_prefix s' _ _ _ _ _ hv
      obtain ⟨⟨ns1, pr⟩, hr1, hb1⟩ := entity_nodes_total hs ha.1 ht hi hb
        (fits_of_prefix ((entityNodes_prefix s' _ _).trans hpre) hF)
      obtain ⟨ht1, hi1, -⟩ := entity_nodes_rel hs ha.1 ht hi hr1
      obtain ⟨⟨ns2, rs⟩, hr2, hb2⟩ := entity_nodes_total hs ha.2.1 ht1 hi1 hb1 (fits_of_prefix hpre hF)
      obtain ⟨ht2, hi2, -⟩ := entity_nodes_rel hs ha.2.1 ht1 hi1 hr2
      obtain ⟨⟨ns3, c⟩, hr3, hb3⟩ := compile_record_total (compile_type_total hs 999)
        (compile_type_rel hs 999) ei ha.2.2.2 ht2 hi2 hb2 hv hF
      obtain ⟨bs, hbs, -⟩ := spec_ok_exists (uids_sorted_spec a.ancestors)
      have eb := uids_sorted_rel ha.2.2.1 hbs
      obtain ⟨u, hu, -⟩ := spec_ok_exists (clone_uid_spec uid)
      rw [clone_uid_ok _ _ hu] at hu
      obtain ⟨w, hw, -⟩ := spec_ok_exists (clone_uids_spec a.ancestors)
      rw [clone_uids_ok _ _ hw] at hw
      have hbt : bs = true := by rw [eb]; exact hwf
      subst hbt
      exact ⟨(ns3, schema_tables.ActionEntry.mk uid a.ancestors pr rs c), by simp [schema_check.entity_nodes, hr1, hr2, hi0, hr3, hbs, hu, hw], hb3⟩
    · simp at hc

theorem compile_entries_loop_total {s : types.Schema} {s' : Schema}
    (hs : RSchema s s') {ets : alloc.vec.Vec types.EtsEntry}
    {L : List (EntityType × EntitySchemaEntry)}
    (hL : List.Forall₂ (fun (e : types.EtsEntry) (p : EntityType × EntitySchemaEntry) =>
      RName e.ty p.1 ∧ REntry e.entry p.2) ets.val L) :
    ∀ (k : Usize) (t : schema_check.Tbl) (t' : Cedarc.Schema.Tbl)
      (out : alloc.vec.Vec schema_tables.EntityEntry) (t2' : Cedarc.Schema.Tbl) xs',
      RTbl t t' → TblInv t' → BktLe t → out.val.length = k.val →
      Cedarc.Schema.compileEntries s' t' (L.drop k.val) = .ok (t2', xs') → Fits t2' →
      ∃ r, schema_check.compile_entries_loop s ets t out k = ok (.Ok r) ∧ BktLe r.1 := by
  intro k t t' out t2' xs' ht hi hb hout hc hF
  have hl := hL.length_eq
  have hel := vec_len_le ets
  induction hm : ets.val.length - k.val generalizing k t t' out t2' xs' with
  | zero =>
    rw [schema_check.compile_entries_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · exact ⟨_, rfl, hb⟩
  | succ m ih =>
    rw [schema_check.compile_entries_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      rw [index_ok _ _ hk, Std.bind_ok]
      have ec := hL.get hk hkl
      simp only [List.get_eq_getElem] at ec
      rw [List.drop_eq_getElem_cons hkl] at hc
      rcases hp : L[k.val] with ⟨ety', e'⟩
      rw [hp] at ec hc
      simp only [Cedarc.Schema.compileEntries, Bind.bind, Except.bind] at hc
      split at hc
      · simp at hc
      · rename_i v hv
        obtain ⟨t1', x1'⟩ := v
        split at hc
        · simp at hc
        · rename_i w hw
          obtain ⟨t3', xs3'⟩ := w
          simp only [Except.ok.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          have hF1 := fits_of_prefix (compileEntries_prefix s' _ _ _ _ hw) hF
          obtain ⟨⟨t1, x1⟩, hr1, hb1⟩ := compile_entry_total hs ec.2 ht hi hb hv hF1
          obtain ⟨t1'', x1'', hc1, ht1, hi1, -⟩ := compile_entry_rel hs ec.1 ec.2 ht hi hr1
          rw [hv] at hc1
          simp only [Except.ok.injEq, Prod.mk.injEq] at hc1
          obtain ⟨rfl, rfl⟩ := hc1
          obtain ⟨out1, ho1, eo1⟩ := push_ok out x1 (by omega)
          obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
          obtain ⟨r, hr, hbr⟩ := ih k1 t1 _ out1 _ xs3' ht1 hi1 hb1 (by rw [eo1]; simp [hout, ek1])
            (by rw [ek1]; exact hw) hF (by omega)
          exact ⟨r, by simp [hr1, ho1, hk1, hr], hbr⟩
    · rename_i hk; rw [usize_lt_len] at hk; omega

theorem compile_actions_loop_total {s : types.Schema} {s' : Schema}
    (hs : RSchema s s') {acts : alloc.vec.Vec types.ActsEntry}
    {L : List (EntityUID × ActionSchemaEntry)}
    (hL : List.Forall₂ (fun (e : types.ActsEntry) (p : EntityUID × ActionSchemaEntry) =>
      RUid e.uid p.1 ∧ RActEntry e.entry p.2) acts.val L) :
    ∀ (k : Usize) (t : schema_check.Tbl) (t' : Cedarc.Schema.Tbl)
      (out : alloc.vec.Vec schema_tables.ActionEntry) (t2' : Cedarc.Schema.Tbl) xs',
      RTbl t t' → TblInv t' → BktLe t → out.val.length = k.val →
      Cedarc.Schema.compileActions s' t' (L.drop k.val) = .ok (t2', xs') → Fits t2' →
      ∃ r, schema_check.compile_actions_loop s acts t out k = ok (.Ok r) ∧ BktLe r.1 := by
  intro k t t' out t2' xs' ht hi hb hout hc hF
  have hl := hL.length_eq
  have hel := vec_len_le acts
  induction hm : acts.val.length - k.val generalizing k t t' out t2' xs' with
  | zero =>
    rw [schema_check.compile_actions_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk; omega
    · exact ⟨_, rfl, hb⟩
  | succ m ih =>
    rw [schema_check.compile_actions_loop.eq_1]
    split
    · rename_i hk; rw [usize_lt_len] at hk
      have hkl : k.val < L.length := by omega
      rw [index_ok _ _ hk, Std.bind_ok]
      have ec := hL.get hk hkl
      simp only [List.get_eq_getElem] at ec
      rw [List.drop_eq_getElem_cons hkl] at hc
      rcases hp : L[k.val] with ⟨u', a'⟩
      rw [hp] at ec hc
      simp only [Cedarc.Schema.compileActions, Bind.bind, Except.bind] at hc
      split at hc
      · simp at hc
      · rename_i v hv
        obtain ⟨t1', x1'⟩ := v
        split at hc
        · simp at hc
        · rename_i w hw
          obtain ⟨t3', xs3'⟩ := w
          simp only [Except.ok.injEq, Prod.mk.injEq] at hc
          obtain ⟨rfl, -⟩ := hc
          have hF1 := fits_of_prefix (compileActions_prefix s' _ _ _ _ hw) hF
          obtain ⟨⟨t1, x1⟩, hr1, hb1⟩ := compile_action_total hs ec.2 ht hi hb hv hF1
          obtain ⟨t1'', x1'', hc1, ht1, hi1, -⟩ := compile_action_rel hs ec.1 ec.2 ht hi hr1
          rw [hv] at hc1
          simp only [Except.ok.injEq, Prod.mk.injEq] at hc1
          obtain ⟨rfl, rfl⟩ := hc1
          obtain ⟨out1, ho1, eo1⟩ := push_ok out x1 (by omega)
          obtain ⟨k1, hk1, ek1⟩ := add1_ok k (by omega)
          obtain ⟨r, hr, hbr⟩ := ih k1 t1 _ out1 _ xs3' ht1 hi1 hb1 (by rw [eo1]; simp [hout, ek1])
            (by rw [ek1]; exact hw) hF (by omega)
          exact ⟨r, by simp [hr1, ho1, hk1, hr], hbr⟩
    · rename_i hk; rw [usize_lt_len] at hk; omega

/-- `compile_tables` returns when `compileTables` returns tables whose nodes fit. -/
theorem compile_tables_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    {cs' : Cedarc.Schema.CompiledSchema} (hc : Cedarc.Schema.compileTables s' = .ok cs')
    (hF : cs'.nodes.size ≤ Usize.max ∧ ∀ n ∈ cs'.nodes.toList, NodeFits n) :
    ∃ cs, schema_check.compile_tables s = ok (.Ok cs) := by
  unfold schema_check.compile_tables
  simp only [schema_check.empty_tbl, Std.bind_ok]
  simp only [Cedarc.Schema.compileTables, Bind.bind, Except.bind] at hc
  split at hc
  · simp at hc
  · rename_i v hv
    obtain ⟨ns1', ets'⟩ := v
    split at hc
    · simp at hc
    · rename_i w hw
      obtain ⟨ns2', acts'⟩ := w
      simp only [Except.ok.injEq] at hc
      subst hc
      have hF2 : Fits ns2' := hF
      have hF1 := fits_of_prefix (compileActions_prefix s' _ _ _ _ hw) hF2
      have hb0 : BktLe ⟨alloc.vec.Vec.new _, alloc.vec.Vec.new _⟩ := by simp [BktLe]
      obtain ⟨⟨t1, e1⟩, hr1, hb1⟩ := compile_entries_loop_total hs hs.1 0#usize _ {} (alloc.vec.Vec.new _)
        ns1' ets' rtbl_empty tblInv_empty hb0 (by simp) (by simpa using hv) hF1
      obtain ⟨t1'', _, hc1, ht1, hi1, -⟩ := compile_entries_loop_rel hs hs.1 0#usize _ {} _ []
        _ rtbl_empty tblInv_empty (by simp) hr1
      simp only [show (0#usize).val = 0 from rfl, List.drop_zero, hv, Except.ok.injEq,
        Prod.mk.injEq] at hc1
      obtain ⟨rfl, -⟩ := hc1
      obtain ⟨⟨t2, a2⟩, hr2, -⟩ := compile_actions_loop_total hs hs.2 0#usize t1 _ (alloc.vec.Vec.new _)
        ns2' acts' ht1 hi1 hb1 (by simp) (by simpa using hw) hF2
      exact ⟨⟨t2.nodes, e1, a2⟩, by simp [schema_check.compile_entries, hr1, schema_check.compile_actions, hr2]⟩

end CedarcProofs
