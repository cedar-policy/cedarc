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
  CedarcSpec.Thm.Pass.Merge — the merge of the typings of two actions of a class
  (`docs/COMPILER_PASSES.md` §2.5, `docs/COMPILER_DESIGN.md` Definitions 30 and 31).

  The decision program compiles a class of actions once, over the environments of all its
  actions, from the typing of each policy restricted to those environments
  (`DecisionPath.classItems`). Two actions are in one class when their items are those of the
  same policies (by position), have the same safety, and have typings of the same
  profile (`DecisionPath.classKey`). The profile of a typing (`DecisionPath.profile`) is, for each of
  its nodes, whether every annotation is dead, typed `true` by a safe typing, typed `false`
  by a safe typing: what `compileAt` reads of a typing besides the expression and the
  attribute hints (`Exec/Compiler.lean`, `foldB`, `deadEverywhere`).

  `profile_restrict_union`: if a typing restricted to the environments of one action has the
  profile of the same typing restricted to those of another, the typing restricted to the
  environments of both has that profile. `safeItem_restrict_union`: the same for the
  safety of an item (`DecisionPath.safeItem`). With the position, which fixes the policy and so
  the expression, these are the two things the code of an item depends on besides the
  hints, so the item over the union has the code of the item of either action.

  What is proved is this statement about the profile and the safety of the merged typing.
  That the code `compileAt` and `DecisionPath.block` give depends on the typing only through its
  profile, the safety and the hints is not proved; `Tests/DecisionClasses.lean` and the
  byte comparison of the compiled policy sets check it on examples (`docs/COMPILER_PASSES.md` §2.5).

  Not a `module`, like the other files of `Thm/Pass`.
-/
import CedarcSpec.Exec.DecisionPath
import CedarcSpec.Thm.MergedTyping.Agree

namespace Cedarc.DecisionPath
open Cedar.Spec Cedar.Validation
open Cedarc.Merged Cedarc.Proof.Merged

/-- What the profile reads of the annotations of a node. -/
def annProfile (a : List Merged.Ann) : Bool × Bool × Bool :=
  (a.all Option.isNone, a.all (Compiler.annIs true), a.all (Compiler.annIs false))

mutual
/-- The annotations of every node of `m`, in the order of `profile`. -/
def annLists : MTypedExpr → List (List Merged.Ann)
  | .lit _ a => [a]
  | .var _ a => [a]
  | .ite x y z a => a :: (annLists x ++ annLists y ++ annLists z)
  | .and x y a => a :: (annLists x ++ annLists y)
  | .or x y a => a :: (annLists x ++ annLists y)
  | .binaryApp _ x y a => a :: (annLists x ++ annLists y)
  | .unaryApp _ x a => a :: annLists x
  | .getAttr x _ a => a :: annLists x
  | .hasAttr x _ a => a :: annLists x
  | .extHasAttr x _ _ a => a :: annLists x
  | .set xs a => a :: annListsL xs
  | .call _ xs a => a :: annListsL xs
  | .record axs a => a :: annListsR axs

def annListsL : List MTypedExpr → List (List Merged.Ann)
  | [] => []
  | x :: xs => annLists x ++ annListsL xs

def annListsR : List (Attr × MTypedExpr) → List (List Merged.Ann)
  | [] => []
  | (_, x) :: axs => annLists x ++ annListsR axs
end

mutual
theorem profile_eq : ∀ m : MTypedExpr, profile m = (annLists m).map annProfile
  | .lit _ _ => by simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile]
  | .var _ _ => by simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile]
  | .ite x y z a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile,
      profile_eq x, profile_eq y, profile_eq z]
  | .and x y a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile,
      profile_eq x, profile_eq y]
  | .or x y a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile,
      profile_eq x, profile_eq y]
  | .binaryApp _ x y a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile,
      profile_eq x, profile_eq y]
  | .unaryApp _ x a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile, profile_eq x]
  | .getAttr x _ a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile, profile_eq x]
  | .hasAttr x _ a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile, profile_eq x]
  | .extHasAttr x _ _ a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile, profile_eq x]
  | .set xs a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile,
      profileList_eq xs]
  | .call _ xs a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile,
      profileList_eq xs]
  | .record axs a => by
    simp [profile, nodeProfile, MTypedExpr.anns, MTypedExpr.deadEverywhere, annLists, annProfile,
      profileRec_eq axs]

theorem profileList_eq : ∀ xs : List MTypedExpr, profileList xs = (annListsL xs).map annProfile
  | [] => by simp [profileList, annListsL]
  | x :: xs => by simp [profileList, annListsL, profile_eq x, profileList_eq xs]

theorem profileRec_eq : ∀ axs : List (Attr × MTypedExpr), profileRec axs = (annListsR axs).map annProfile
  | [] => by simp [profileRec, annListsR]
  | (_, x) :: axs => by simp [profileRec, annListsR, profile_eq x, profileRec_eq axs]
end

mutual
theorem annLists_restrict (k : List Bool) :
    ∀ m : MTypedExpr, annLists (restrict k m) = (annLists m).map (pick k)
  | .lit _ _ => by simp [restrict, annLists]
  | .var _ _ => by simp [restrict, annLists]
  | .ite x y z a => by
    simp [restrict, annLists, annLists_restrict k x, annLists_restrict k y, annLists_restrict k z]
  | .and x y a => by simp [restrict, annLists, annLists_restrict k x, annLists_restrict k y]
  | .or x y a => by simp [restrict, annLists, annLists_restrict k x, annLists_restrict k y]
  | .binaryApp _ x y a => by simp [restrict, annLists, annLists_restrict k x, annLists_restrict k y]
  | .unaryApp _ x a => by simp [restrict, annLists, annLists_restrict k x]
  | .getAttr x _ a => by simp [restrict, annLists, annLists_restrict k x]
  | .hasAttr x _ a => by simp [restrict, annLists, annLists_restrict k x]
  | .extHasAttr x _ _ a => by simp [restrict, annLists, annLists_restrict k x]
  | .set xs a => by simp [restrict, annLists, annListsL_restrict k xs]
  | .call _ xs a => by simp [restrict, annLists, annListsL_restrict k xs]
  | .record axs a => by simp [restrict, annLists, annListsR_restrict k axs]

theorem annListsL_restrict (k : List Bool) :
    ∀ xs : List MTypedExpr, annListsL (restrictList k xs) = (annListsL xs).map (pick k)
  | [] => by simp [restrictList, annListsL]
  | x :: xs => by
    simp [restrictList, annListsL, annLists_restrict k x, annListsL_restrict k xs]

theorem annListsR_restrict (k : List Bool) :
    ∀ axs : List (Attr × MTypedExpr), annListsR (restrictRec k axs) = (annListsR axs).map (pick k)
  | [] => by simp [restrictRec, annListsR]
  | (_, x) :: axs => by
    simp [restrictRec, annListsR, annLists_restrict k x, annListsR_restrict k axs]
end

-- Every annotation list of the merged typing of `x` over `ts` has one entry per tree.
mutual
theorem annLists_merge : ∀ (x : Expr) (ts : List ATree), ∀ a ∈ annLists (merge x ts), a.length = ts.length
  | .lit _, ts => by simp [merge, annLists]
  | .var _, ts => by simp [merge, annLists]
  | .ite x y z, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | (ha | ha) | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
    · exact by simpa using annLists_merge y _ a ha
    · exact by simpa using annLists_merge z _ a ha
  | .and x y, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
    · exact by simpa using annLists_merge y _ a ha
  | .or x y, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
    · exact by simpa using annLists_merge y _ a ha
  | .binaryApp _ x y, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons, List.mem_append] at ha
    rcases ha with rfl | ha | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
    · exact by simpa using annLists_merge y _ a ha
  | .unaryApp _ x, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
  | .getAttr x _, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
  | .hasAttr x _, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
  | .extHasAttr x _ _, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact by simpa using annLists_merge x _ a ha
  | .set xs, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact annListsL_merge xs ts 0 a ha
  | .call _ xs, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact annListsL_merge xs ts 0 a ha
  | .record axs, ts => by
    intro a ha
    simp only [merge, annLists, List.mem_cons] at ha
    rcases ha with rfl | ha
    · simp
    · exact annListsR_merge axs ts 0 a ha

theorem annListsL_merge : ∀ (xs : List Expr) (ts : List ATree) (i : Nat),
    ∀ a ∈ annListsL (mergeList xs ts i), a.length = ts.length
  | [], ts, i => by simp [mergeList, annListsL]
  | x :: xs, ts, i => by
    intro a ha
    simp only [mergeList, annListsL, List.mem_append] at ha
    rcases ha with ha | ha
    · exact by simpa using annLists_merge x _ a ha
    · exact annListsL_merge xs ts (i + 1) a ha

theorem annListsR_merge : ∀ (axs : List (Attr × Expr)) (ts : List ATree) (i : Nat),
    ∀ a ∈ annListsR (mergeRec axs ts i), a.length = ts.length
  | [], ts, i => by simp [mergeRec, annListsR]
  | (_, x) :: axs, ts, i => by
    intro a ha
    simp only [mergeRec, annListsR, List.mem_append] at ha
    rcases ha with ha | ha
    · exact by simpa using annLists_merge x _ a ha
    · exact annListsR_merge axs ts (i + 1) a ha
end

/-- `pick` of the union of two masks keeps the elements either mask keeps. -/
theorem all_pick_union {α : Type} (P : α → Bool) :
    ∀ (a : List α) (k1 k2 : List Bool), k1.length = a.length → k2.length = a.length →
      (pick (List.zipWith (· || ·) k1 k2) a).all P = ((pick k1 a).all P && (pick k2 a).all P)
  | [], k1, k2, h1, h2 => by
    cases k1 <;> cases k2 <;> simp_all [pick]
  | x :: a, [], k2, h1, h2 => by simp at h1
  | x :: a, b1 :: k1, [], h1, h2 => by simp at h2
  | x :: a, b1 :: k1, b2 :: k2, h1, h2 => by
    have ih := all_pick_union P a k1 k2 (by simpa using h1) (by simpa using h2)
    cases b1 <;> cases b2 <;> simp [pick_true, pick_false, ih] <;> cases P x <;> simp

/-- The profile of the union is the conjunction of the profiles. -/
theorem annProfile_pick_union (a : List Merged.Ann) (k1 k2 : List Bool)
    (h1 : k1.length = a.length) (h2 : k2.length = a.length) :
    annProfile (pick (List.zipWith (· || ·) k1 k2) a) =
      ((annProfile (pick k1 a)).1 && (annProfile (pick k2 a)).1,
       (annProfile (pick k1 a)).2.1 && (annProfile (pick k2 a)).2.1,
       (annProfile (pick k1 a)).2.2 && (annProfile (pick k2 a)).2.2) := by
  simp only [annProfile, all_pick_union _ a k1 k2 h1 h2]

/-- If the typing of a policy over the environments of one action has the same profile as
    over the environments of another, over the environments of both it has that profile. -/
theorem profile_restrict_union {x : Expr} {ts : List ATree} {k1 k2 : List Bool}
    (h1 : k1.length = ts.length) (h2 : k2.length = ts.length)
    (h : profile (restrict k1 (merge x ts)) = profile (restrict k2 (merge x ts))) :
    profile (restrict (List.zipWith (· || ·) k1 k2) (merge x ts)) =
      profile (restrict k1 (merge x ts)) := by
  have e : ∀ k, profile (restrict k (merge x ts)) =
      (annLists (merge x ts)).map (annProfile ∘ pick k) := by
    intro k; rw [profile_eq, annLists_restrict, List.map_map]
  rw [e k1, e k2] at h
  rw [e (List.zipWith (· || ·) k1 k2), e k1]
  apply List.map_congr_left
  intro a ha
  have hl := annLists_merge x ts a ha
  have heq : annProfile (pick k1 a) = annProfile (pick k2 a) := by
    have := List.map_inj_left.1 h a ha
    exact this
  simp only [Function.comp_apply]
  rw [annProfile_pick_union a k1 k2 (by omega) (by omega), ← heq]
  simp

/-- The item over the environments of both actions is safe if and only if it is over those
    of each, when it is over both. -/
theorem safeItem_restrict_union {x : Expr} {ts : List ATree} {k1 k2 : List Bool}
    (h1 : k1.length = ts.length) (h2 : k2.length = ts.length)
    (hs : (restrict k1 (merge x ts)).anns.all annSafe = (restrict k2 (merge x ts)).anns.all annSafe) :
    (restrict (List.zipWith (· || ·) k1 k2) (merge x ts)).anns.all annSafe =
      (restrict k1 (merge x ts)).anns.all annSafe := by
  have hann : ∀ k : List Bool, (restrict k (merge x ts)).anns = pick k (ts.map ATree.sann) := by
    intro k
    cases x <;> simp [restrict, merge, MTypedExpr.anns]
  rw [hann, hann] at hs
  rw [hann, hann]
  rw [all_pick_union _ _ k1 k2 (by simpa using h1) (by simpa using h2)]
  rw [← hs]
  cases (pick k1 (ts.map ATree.sann)).all annSafe <;> simp

end Cedarc.DecisionPath
