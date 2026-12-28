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
import CedarcProofs.Complete.Full.Norm
import CedarcSpec.Exec.Rewrite
import CedarcSpec.Thm.Authorization.NormalizeTyped

/-!
# Sizes of the policies rewritten by `dedupPolicy` and `rassocPolicy`

We prove that the two Lean rewrites of the conditions of a policy that the full path applies
before compilation do not make the expression of the policy larger, in the size `exprMeas`:
`dedupPolicy p` deletes conjuncts of the `when` bodies (`dedupPolicy_size`), and
`rassocPolicy p` re-associates the `&&`-spine of each body, which keeps its conjuncts and the
number of `&&` nodes (`rassocPolicy_size`). The bounds of `dedup_conj` and `norm_merged` on the
size of the rewritten policy then follow from the bounds on the size of `p`.
-/

open Cedar.Spec
open Cedarc Cedarc.Normalize

namespace CedarcProofs.CF

/-- The sum, over the conjuncts in `L`, of the size of the conjunct plus one. For a non-empty `L`
    it is the size of the conjunction of `L` plus one. -/
def conjSz (L : List Expr) : Nat := (L.map fun x => exprMeas x + 1).sum

theorem conjSz_cons (x : Expr) (L : List Expr) : conjSz (x :: L) = exprMeas x + 1 + conjSz L := by
  simp [conjSz]

theorem conjSz_append (L L' : List Expr) : conjSz (L ++ L') = conjSz L + conjSz L' := by
  simp [conjSz]

theorem foldAnd_size : ∀ (h : Expr) (t : List Expr), exprMeas (foldAnd h t) + 1 = conjSz (h :: t)
  | h, [] => by simp [foldAnd, conjSz]
  | h, r :: R => by
    have := foldAnd_size (.and h r) R
    simp only [foldAnd, conjSz_cons, exprMeas] at this ⊢
    omega

theorem conjAny_size : ∀ (y : Expr) (zs : List Expr), exprMeas (conjAny y zs) + 1 = conjSz (y :: zs)
  | y, [] => by simp [conjAny, conjSz]
  | y, z :: zs => by
    have := conjAny_size z zs
    simp only [conjAny, conjSz_cons, exprMeas] at this ⊢
    omega

theorem spine_size (b : Expr) : conjSz ((spineE b).1 :: (spineE b).2) = exprMeas b + 1 := by
  rw [← foldAnd_size, Proof.foldAnd_spineE]

theorem conjSz_sublist {L L' : List Expr} (h : L'.Sublist L) : conjSz L' ≤ conjSz L := by
  induction h with
  | slnil => simp
  | cons a _ ih => rw [conjSz_cons]; omega
  | cons_cons a _ ih => rw [conjSz_cons, conjSz_cons]; omega

theorem dedupList_sublist : ∀ (seen L : List Expr), (Rewrite.dedupList seen L).Sublist L
  | _, [] => by simp [Rewrite.dedupList]
  | seen, x :: xs => by
    unfold Rewrite.dedupList
    split
    · exact (dedupList_sublist seen xs).cons x
    · exact (dedupList_sublist (x :: seen) xs).cons_cons x

/-- Deleting conjuncts from a body does not make it larger. -/
theorem dedupBody_size (seen : List Expr) (b : Expr) :
    exprMeas (Rewrite.dedupBody seen b) ≤ exprMeas b := by
  have hs := conjSz_sublist (dedupList_sublist seen (Rewrite.spineList b))
  have hb : conjSz (Rewrite.spineList b) = exprMeas b + 1 := spine_size b
  unfold Rewrite.dedupBody
  generalize Rewrite.dedupList seen (Rewrite.spineList b) = L at hs ⊢
  cases L with
  | nil => simp [Rewrite.foldL, exprMeas]
  | cons h t =>
    have := foldAnd_size h t
    simp only [Rewrite.foldL]
    omega

/-- The relation between a rewritten condition `c` and the input condition `d`: the expression
    of `c` is not larger than that of `d`. -/
def CondLe (c d : Condition) : Prop := exprMeas c.toExpr ≤ exprMeas d.toExpr

theorem condsFoldl_le : ∀ {xs ys : List Condition}, List.Forall₂ CondLe xs ys → ∀ a b : Expr,
    exprMeas a ≤ exprMeas b →
    exprMeas (xs.foldl (fun e c => .and c.toExpr e) a) ≤
      exprMeas (ys.foldl (fun e c => .and c.toExpr e) b)
  | _, _, .nil, _, _, h => h
  | _, _, .cons hxy hr, a, b, h => by
    apply condsFoldl_le hr
    unfold CondLe at hxy
    simp only [exprMeas]; omega

theorem conds_size {cs ds : List Condition} (h : List.Forall₂ CondLe cs ds) :
    exprMeas (Conditions.toExpr cs) ≤ exprMeas (Conditions.toExpr ds) := by
  have hr := List.forall₂_reverse_iff.2 h
  unfold Conditions.toExpr
  generalize cs.reverse = rs at hr
  generalize ds.reverse = qs at hr
  cases hr with
  | nil => exact Nat.le_refl _
  | cons hxy hr => exact condsFoldl_le hr _ _ hxy

theorem policy_size {p q : Policy} (hpr : q.principalScope = p.principalScope)
    (ha : q.actionScope = p.actionScope) (hre : q.resourceScope = p.resourceScope)
    (h : List.Forall₂ CondLe q.condition p.condition) :
    exprMeas q.toExpr ≤ exprMeas p.toExpr := by
  have := conds_size h
  simp only [Policy.toExpr, exprMeas, hpr, ha, hre]
  omega

theorem dedupCond_le (seen : List Expr) (c : Condition) : CondLe (Rewrite.dedupCond seen c) c := by
  obtain ⟨k, b⟩ := c
  unfold CondLe Rewrite.dedupCond
  cases k
  · simp only [Condition.toExpr]; exact dedupBody_size seen b
  · exact Nat.le_refl _

theorem dedupConds_le : ∀ (seen : List Expr) (cs : Conditions),
    List.Forall₂ CondLe (Rewrite.dedupConds seen cs) cs
  | _, [] => .nil
  | seen, c :: cs => .cons (dedupCond_le seen c) (dedupConds_le _ cs)

/-- The expression of `dedupPolicy p` is not larger than that of `p`. -/
theorem dedupPolicy_size (p : Policy) : exprMeas (Rewrite.dedupPolicy p).toExpr ≤ exprMeas p.toExpr :=
  policy_size rfl rfl rfl (dedupConds_le _ p.condition)

/-- Re-associating the `&&`-spine of a body keeps its size. -/
theorem rassocBody_size (b : Expr) : exprMeas (rassocBody b) ≤ exprMeas b := by
  have hb := spine_size b
  unfold rassocBody
  split
  · exact Nat.le_refl _
  · rename_i i _
    unfold rassocAt
    simp only
    have hti := List.take_append_drop i ((spineE b).1 :: (spineE b).2)
    split
    · exact Nat.le_refl _
    · rename_i s S hd
      rw [hd] at hti
      split
      · rename_i htk
        rw [htk] at hti
        have := conjAny_size s S
        simp only [List.nil_append] at hti
        rw [← hti] at hb
        omega
      · rename_i h t htk
        rw [htk] at hti
        have h1 := conjAny_size s S
        have h2 := foldAnd_size h t
        rw [← hti, conjSz_append] at hb
        simp only [exprMeas]
        omega

theorem rassocCond_le (c : Condition) : CondLe { c with body := rassocBody c.body } c := by
  obtain ⟨k, b⟩ := c
  have := rassocBody_size b
  unfold CondLe
  cases k <;> simp only [Condition.toExpr, exprMeas] <;> omega

theorem rassocConds_le : ∀ (cs : Conditions),
    List.Forall₂ CondLe (cs.map fun c => { c with body := rassocBody c.body }) cs
  | [] => .nil
  | c :: cs => .cons (rassocCond_le c) (rassocConds_le cs)

/-- The expression of `rassocPolicy p` is not larger than that of `p`. -/
theorem rassocPolicy_size (p : Policy) : exprMeas (rassocPolicy p).toExpr ≤ exprMeas p.toExpr :=
  policy_size rfl rfl rfl (rassocConds_le p.condition)

end CedarcProofs.CF
