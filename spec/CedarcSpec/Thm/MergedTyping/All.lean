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
  CedarcSpec.Thm.MergedTyping.All — one walk for all environments.

  `atypeAll x sts` is `merge x` of the per-environment trees `atype env x c` (dead where the
  input is `none`), and its results are those trees' root annotations (`atypeAll_merge`). The
  hypothesis is that every live input holds `subst env x`. The proof follows the mutual
  structural recursion of `atypeAll`; at each node, every list is a `map` over `sts`, and the
  per-environment step unfolds one case of `atype`.

  The compiler's typing pass runs `atypeAll` (`typeAllIn`); `mergedIn_eq` and `rootTypes_eq`
  restate `mergedIn` and `rootTypes` with the per-environment `atype` and `merge`, the form the
  other proofs use.
-/
module

public import CedarcSpec.Exec.MergedTyping
public import CedarcSpec.Thm.MergedTyping.Subst
import all CedarcSpec.Exec.MergedTyping
import all CedarcSpec.Exec.Policy

namespace Cedarc.Proof.Merged
open Cedar.Spec Cedar.Validation
open Cedarc.Merged

/-! ### The per-environment trees -/

/-- The tree of `x` for one input: dead, or `atype` under the input's capabilities. -/
public def tr (x : Expr) : AIn Expr → ATree
  | (_, none) => .dead
  | (env, some (_, c)) => atype env x c

/-- The children of the trees of a list of expressions (a node whose kids are `atypeList`). -/
public def trL (xs : List Expr) : AIn (List Expr) → ATree
  | (_, none) => .dead
  | (env, some (_, c)) => .node none (atypeList env xs c)

public def resL (xs : List Expr) : AIn (List Expr) → Option (List ResultType)
  | (_, none) => none
  | (env, some (_, c)) => some ((atypeList env xs c).map ATree.res)

public def trR (axs : List (Attr × Expr)) : AIn (List (Attr × Expr)) → ATree
  | (_, none) => .dead
  | (env, some (_, c)) => .node none ((atypeRec env axs c).map Prod.snd)

public def resR (axs : List (Attr × Expr)) : AIn (List (Attr × Expr)) →
    Option (List (Attr × ResultType))
  | (_, none) => none
  | (env, some (_, c)) => some ((atypeRec env axs c).map fun (a, t) => (a, t.res))

/-- A live input holds `sub env`: the node's expression (or elements, or fields) with the
    environment's action substituted. -/
public def Inv {α : Type} (sub : TypeEnv → α) (s : AIn α) : Prop :=
  ∀ y c, s.2 = some (y, c) → y = sub s.1

/-! ### Lists -/

theorem zipWith_map_self {α β γ : Type} (f : α → β → γ) (h : α → β) :
    ∀ l : List α, List.zipWith f l (l.map h) = l.map fun a => f a (h a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_self f h l]

theorem zipWith_map_map {α β γ δ : Type} (f : β → γ → δ) (g : α → β) (h : α → γ) :
    ∀ l : List α, List.zipWith f (l.map g) (l.map h) = l.map fun a => f (g a) (h a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zipWith_cons_cons, zipWith_map_map f g h l]

theorem zip_map_self {α β : Type} (h : α → β) :
    ∀ l : List α, l.zip (l.map h) = l.map fun a => (a, h a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_self h l]

theorem zip_map_map {α β γ : Type} (g : α → β) (h : α → γ) :
    ∀ l : List α, (l.map g).zip (l.map h) = l.map fun a => (g a, h a)
  | [] => rfl
  | a :: l => by simp only [List.map_cons, List.zip_cons_cons, zip_map_map g h l]

/-- One environment's input of a child. -/
def d0 {α β : Type} (f : α → β) (s : AIn α) : AIn β := (s.1, s.2.map fun x => (f x.1, x.2))

theorem downE_eq {α β : Type} (f : α → β) (sts : List (AIn α)) : downE f sts = sts.map (d0 f) := by
  simp only [downE]
  congr 1

/-- Both sides of a match on a type agree once the type is a constructor. -/
macro "cases_ty " T:term : tactic =>
  `(tactic| (dsimp only; generalize $T = T; rcases T with ⟨_ | _ | _⟩ | _ | _ | _ | _ | _ | _ <;> rfl))

theorem mem_downE {α β : Type} {f : α → β} {sts : List (AIn α)} {s : AIn β}
    (h : s ∈ downE f sts) : ∃ s₀ ∈ sts, s = d0 f s₀ := by
  rw [downE_eq] at h
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp h
  exact ⟨s₀, hs₀, rfl⟩

/-! ### Trees -/

theorem dead_kid (i : Nat) : ATree.dead.kid i = .dead := by
  simp [ATree.kid, ATree.dead, ATree.kids]

theorem resOf_ann (t : ATree) : resOf t.ann = t.res := by
  cases t with
  | node a ks => cases a <;> rfl

theorem kid_node (a : Option ResultType) (ks : List ATree) (i : Nat) :
    (ATree.node a ks).kid i = ks.getD i .dead := rfl

/-- `mergeList` reads the trees only through their children from position `i` on. -/
theorem mergeList_congr : ∀ (xs : List Expr) (ts ts' : List ATree) (i i' : Nat),
    (∀ j, ts.map (·.kid (i + j)) = ts'.map (·.kid (i' + j))) →
    mergeList xs ts i = mergeList xs ts' i'
  | [], _, _, _, _, _ => by simp only [mergeList]
  | x :: xs, ts, ts', i, i', h => by
    simp only [mergeList]
    have h0 := h 0
    simp only [Nat.add_zero] at h0
    rw [h0, mergeList_congr xs ts ts' (i + 1) (i' + 1) (fun j => by
      have := h (j + 1)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this)]

theorem mergeRec_congr : ∀ (axs : List (Attr × Expr)) (ts ts' : List ATree) (i i' : Nat),
    (∀ j, ts.map (·.kid (i + j)) = ts'.map (·.kid (i' + j))) →
    mergeRec axs ts i = mergeRec axs ts' i'
  | [], _, _, _, _, _ => by simp only [mergeRec]
  | (a, x) :: axs, ts, ts', i, i', h => by
    simp only [mergeRec]
    have h0 := h 0
    simp only [Nat.add_zero] at h0
    rw [h0, mergeRec_congr axs ts ts' (i + 1) (i' + 1) (fun j => by
      have := h (j + 1)
      simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this)]

/-! ### The invariant for the children -/

theorem inv_d0 {α β : Type} {sub : TypeEnv → α} {sub' : TypeEnv → β} (f : α → β)
    (hk : ∀ env, f (sub env) = sub' env) {s : AIn α} (h : Inv sub s) : Inv sub' (d0 f s) := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · intro y c hy; simp [d0] at hy
  · intro y' c' hy
    simp only [d0, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hy
    obtain ⟨rfl, rfl⟩ := hy
    rw [h y c rfl]
    exact hk env

theorem inv_ffIn {sub sub' : TypeEnv → Expr} (f : Expr → Expr) (hk : ∀ env, f (sub env) = sub' env)
    {s : AIn Expr} (h : Inv sub s) (r : Option ResultType) : Inv sub' (ffIn f s r) := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · intro y c hy; simp [ffIn] at hy
  · intro y' c' hy
    simp only [ffIn] at hy
    split at hy
    · simp at hy
    · split at hy
      · simp at hy
      · simp only [Option.some.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        rw [h y c rfl]
        exact hk env

theorem inv_ttIn {sub sub' : TypeEnv → Expr} (f : Expr → Expr) (hk : ∀ env, f (sub env) = sub' env)
    {s : AIn Expr} (h : Inv sub s) (r : Option ResultType) : Inv sub' (ttIn f s r) := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · intro y c hy; simp [ttIn] at hy
  · intro y' c' hy
    simp only [ttIn] at hy
    split at hy
    · simp at hy
    · split at hy
      · simp at hy
      · simp only [Option.some.injEq, Prod.mk.injEq] at hy
        obtain ⟨rfl, rfl⟩ := hy
        rw [h y c rfl]
        exact hk env

theorem inv_downE {α β : Type} {sub : TypeEnv → α} {sub' : TypeEnv → β} (f : α → β)
    (hk : ∀ env, f (sub env) = sub' env) {sts : List (AIn α)} (h : ∀ s ∈ sts, Inv sub s) :
    ∀ s ∈ downE f sts, Inv sub' s := by
  intro s hs
  obtain ⟨s₀, hs₀, rfl⟩ := mem_downE hs
  exact inv_d0 f hk (h s₀ hs₀)

theorem inv_map {α β : Type} {sub : TypeEnv → α} {sub' : TypeEnv → β} {g : AIn α → AIn β}
    (hg : ∀ s, Inv sub s → Inv sub' (g s)) {sts : List (AIn α)} (h : ∀ s ∈ sts, Inv sub s) :
    ∀ s ∈ sts.map g, Inv sub' s := by
  intro s hs
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
  exact hg s₀ (h s₀ hs₀)

theorem live_eq {X : Expr} {env : TypeEnv} {y : Expr} {c : Capabilities}
    (h : Inv (subst · X) (env, some (y, c))) : y = subst env X := h y c rfl

/-! ### One node in one environment -/

theorem and_kid0 (x₁ x₂ : Expr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.and x₁ x₂) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · simp only [d0, tr, Option.map_some, atype]
    cases (atype env x₁ c).res <;> rfl

theorem and_kid1 (x₁ x₂ : Expr) (s : AIn Expr) :
    tr x₂ (ffIn kid1E s (tr x₁ (d0 kid0E s)).ann) = (tr (.and x₁ x₂) s).kid 1 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, ffIn, dead_kid]
  · simp only [d0, tr, Option.map_some, atype, ffIn, resOf_ann]
    cases (atype env x₁ c).res with
    | error => rfl
    | ok p => obtain ⟨ty₁, c₁⟩ := p; cases_ty ty₁.typeOf

theorem and_ann (x₁ x₂ : Expr) (s : AIn Expr) :
    andOut s (tr x₁ (d0 kid0E s)).ann (tr x₂ (ffIn kid1E s (tr x₁ (d0 kid0E s)).ann)).ann =
      (tr (.and x₁ x₂) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, andOut, ATree.dead, ATree.ann]
  · simp only [d0, tr, Option.map_some, atype, ffIn, andOut, resOf_ann]
    cases (atype env x₁ c).res with
    | error => rfl
    | ok p => obtain ⟨ty₁, c₁⟩ := p; cases_ty ty₁.typeOf

theorem or_kid0 (x₁ x₂ : Expr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.or x₁ x₂) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · simp only [d0, tr, Option.map_some, atype]
    cases (atype env x₁ c).res <;> rfl

theorem or_kid1 (x₁ x₂ : Expr) (s : AIn Expr) :
    tr x₂ (ttIn kid1E s (tr x₁ (d0 kid0E s)).ann) = (tr (.or x₁ x₂) s).kid 1 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, ttIn, dead_kid]
  · simp only [d0, tr, Option.map_some, atype, ttIn, resOf_ann]
    cases (atype env x₁ c).res with
    | error => rfl
    | ok p => obtain ⟨ty₁, c₁⟩ := p; cases_ty ty₁.typeOf

theorem or_ann (x₁ x₂ : Expr) (s : AIn Expr) :
    orOut s (tr x₁ (d0 kid0E s)).ann (tr x₂ (ttIn kid1E s (tr x₁ (d0 kid0E s)).ann)).ann =
      (tr (.or x₁ x₂) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, orOut, ATree.dead, ATree.ann]
  · simp only [d0, tr, Option.map_some, atype, ttIn, orOut, resOf_ann]
    cases (atype env x₁ c).res with
    | error => rfl
    | ok p => obtain ⟨ty₁, c₁⟩ := p; cases_ty ty₁.typeOf

theorem ite_kid0 (x₁ x₂ x₃ : Expr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.ite x₁ x₂ x₃) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · simp only [d0, tr, Option.map_some, atype]
    cases (atype env x₁ c).res <;> rfl

theorem ite_kid1 (x₁ x₂ x₃ : Expr) (s : AIn Expr) :
    tr x₂ (ffIn kid1E s (tr x₁ (d0 kid0E s)).ann) = (tr (.ite x₁ x₂ x₃) s).kid 1 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, ffIn, dead_kid]
  · simp only [d0, tr, Option.map_some, atype, ffIn, resOf_ann]
    cases (atype env x₁ c).res with
    | error => rfl
    | ok p => obtain ⟨ty₁, c₁⟩ := p; cases_ty ty₁.typeOf

theorem ite_kid2 (x₁ x₂ x₃ : Expr) (s : AIn Expr) :
    tr x₃ (ttIn kid2E s (tr x₁ (d0 kid0E s)).ann) = (tr (.ite x₁ x₂ x₃) s).kid 2 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, ttIn, dead_kid]
  · simp only [d0, tr, Option.map_some, atype, ttIn, resOf_ann]
    cases (atype env x₁ c).res with
    | error => rfl
    | ok p => obtain ⟨ty₁, c₁⟩ := p; cases_ty ty₁.typeOf

theorem ite_ann (x₁ x₂ x₃ : Expr) (s : AIn Expr) :
    iteOut s (tr x₁ (d0 kid0E s)).ann (tr x₂ (ffIn kid1E s (tr x₁ (d0 kid0E s)).ann)).ann
      (tr x₃ (ttIn kid2E s (tr x₁ (d0 kid0E s)).ann)).ann = (tr (.ite x₁ x₂ x₃) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, iteOut, ATree.dead, ATree.ann]
  · simp only [d0, tr, Option.map_some, atype, ffIn, ttIn, iteOut, resOf_ann]
    cases (atype env x₁ c).res with
    | error => rfl
    | ok p => obtain ⟨ty₁, c₁⟩ := p; cases_ty ty₁.typeOf

theorem unary_kid0 (op : UnaryOp) (x₁ : Expr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.unaryApp op x₁) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · rfl

theorem unary_ann (op : UnaryOp) (x₁ : Expr) (s : AIn Expr) :
    unaryOut op s (tr x₁ (d0 kid0E s)).ann = (tr (.unaryApp op x₁) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, unaryOut, ATree.dead, ATree.ann]
  · simp only [d0, tr, Option.map_some, atype, unaryOut, resOf_ann]
    all_goals rfl

theorem binary_kid0 (op : BinaryOp) (x₁ x₂ : Expr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.binaryApp op x₁ x₂) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · rfl

theorem binary_kid1 (op : BinaryOp) (x₁ x₂ : Expr) (s : AIn Expr) :
    tr x₂ (d0 kid1E s) = (tr (.binaryApp op x₁ x₂) s).kid 1 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · rfl

theorem binary_ann (op : BinaryOp) (x₁ x₂ : Expr) (s : AIn Expr)
    (h : Inv (subst · (.binaryApp op x₁ x₂)) s) :
    binaryOut op s (tr x₁ (d0 kid0E s)).ann (tr x₂ (d0 kid1E s)).ann =
      (tr (.binaryApp op x₁ x₂) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, binaryOut, ATree.dead, ATree.ann]
  · obtain rfl := live_eq h
    simp only [d0, tr, Option.map_some, atype, binaryOut, resOf_ann, subst_binaryApp,
      kid0E, kid1E]
    all_goals rfl

theorem hasAttr_kid0 (x₁ : Expr) (a : Attr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.hasAttr x₁ a) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · rfl

theorem hasAttr_ann (x₁ : Expr) (a : Attr) (s : AIn Expr) (h : Inv (subst · (.hasAttr x₁ a)) s) :
    hasAttrOut a s (tr x₁ (d0 kid0E s)).ann = (tr (.hasAttr x₁ a) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, hasAttrOut, ATree.dead, ATree.ann]
  · obtain rfl := live_eq h
    simp only [d0, tr, Option.map_some, atype, hasAttrOut, resOf_ann, subst_hasAttr,
      kid0E]
    all_goals rfl

theorem extHasAttr_kid0 (x₁ : Expr) (a : Attr) (as : List Attr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.extHasAttr x₁ a as) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · rfl

theorem extHasAttr_ann (x₁ : Expr) (a : Attr) (as : List Attr) (s : AIn Expr)
    (h : Inv (subst · (.extHasAttr x₁ a as)) s) :
    extHasAttrOut a as s (tr x₁ (d0 kid0E s)).ann = (tr (.extHasAttr x₁ a as) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, extHasAttrOut, ATree.dead, ATree.ann]
  · obtain rfl := live_eq h
    simp only [d0, tr, Option.map_some, atype, extHasAttrOut, resOf_ann,
      subst_extHasAttr, kid0E]
    all_goals rfl

theorem getAttr_kid0 (x₁ : Expr) (a : Attr) (s : AIn Expr) :
    tr x₁ (d0 kid0E s) = (tr (.getAttr x₁ a) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, dead_kid]
  · rfl

theorem getAttr_ann (x₁ : Expr) (a : Attr) (s : AIn Expr) (h : Inv (subst · (.getAttr x₁ a)) s) :
    getAttrOut a s (tr x₁ (d0 kid0E s)).ann = (tr (.getAttr x₁ a) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, getAttrOut, ATree.dead, ATree.ann]
  · obtain rfl := live_eq h
    simp only [d0, tr, Option.map_some, atype, getAttrOut, resOf_ann, subst_getAttr,
      kid0E]
    all_goals rfl

theorem set_kid (xs : List Expr) (j : Nat) (s : AIn Expr) :
    (trL xs (d0 elemsE s)).kid j = (tr (.set xs) s).kid j := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, trL, dead_kid]
  · rfl

theorem set_ann (xs : List Expr) (s : AIn Expr) :
    setOut (resL xs (d0 elemsE s)) = (tr (.set xs) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, resL, setOut, ATree.dead, ATree.ann]
  · simp only [d0, tr, resL, Option.map_some, atype, setOut, ATree.ann, List.mapM_map,
      Function.comp_def]

theorem call_kid (xfn : ExtFun) (xs : List Expr) (j : Nat) (s : AIn Expr) :
    (trL xs (d0 elemsE s)).kid j = (tr (.call xfn xs) s).kid j := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, trL, dead_kid]
  · rfl

theorem call_ann (xfn : ExtFun) (xs : List Expr) (s : AIn Expr) (h : Inv (subst · (.call xfn xs)) s) :
    callOut xfn s (resL xs (d0 elemsE s)) = (tr (.call xfn xs) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [tr, callOut, ATree.dead, ATree.ann]
  · obtain rfl := live_eq h
    simp only [d0, tr, resL, Option.map_some, atype, callOut, ATree.ann, List.mapM_map,
      Function.comp_def, subst_call, elemsE]

theorem record_kid (axs : List (Attr × Expr)) (j : Nat) (s : AIn Expr) :
    (trR axs (d0 fieldsE s)).kid j = (tr (.record axs) s).kid j := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, trR, dead_kid]
  · rfl

theorem record_ann (axs : List (Attr × Expr)) (s : AIn Expr) :
    recordOut (resR axs (d0 fieldsE s)) = (tr (.record axs) s).ann := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, resR, recordOut, ATree.dead, ATree.ann]
  · simp only [d0, tr, resR, Option.map_some, atype, recordOut, ATree.ann, List.mapM_map,
      Function.comp_def]

theorem list_kid0 (x : Expr) (xs : List Expr) (s : AIn (List Expr)) :
    tr x (d0 headE s) = (trL (x :: xs) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, trL, dead_kid]
  · rfl

theorem list_kid_tail (x : Expr) (xs : List Expr) (j : Nat) (s : AIn (List Expr)) :
    (trL xs (d0 List.tail s)).kid (0 + j) = (trL (x :: xs) s).kid (1 + j) := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, trL, dead_kid]
  · simp only [d0, trL, Option.map_some, atypeList, kid_node, Nat.zero_add, Nat.add_comm 1 j,
      List.getD_cons_succ]

theorem list_res (x : Expr) (xs : List Expr) (s : AIn (List Expr)) :
    (resL xs (d0 List.tail s)).map (resOf (tr x (d0 headE s)).ann :: ·) = resL (x :: xs) s := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, resL]
  · simp only [d0, tr, resL, Option.map_some, atypeList, resOf_ann, List.map_cons]

theorem rec_kid0 (a : Attr) (x : Expr) (axs : List (Attr × Expr)) (s : AIn (List (Attr × Expr))) :
    tr x (d0 headRE s) = (trR ((a, x) :: axs) s).kid 0 := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, tr, trR, dead_kid]
  · rfl

theorem rec_kid_tail (a : Attr) (x : Expr) (axs : List (Attr × Expr)) (j : Nat)
    (s : AIn (List (Attr × Expr))) :
    (trR axs (d0 List.tail s)).kid (0 + j) = (trR ((a, x) :: axs) s).kid (1 + j) := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, trR, dead_kid]
  · simp only [d0, trR, Option.map_some, atypeRec, List.map_cons, kid_node, Nat.zero_add,
      Nat.add_comm 1 j, List.getD_cons_succ]

theorem rec_res (a : Attr) (x : Expr) (axs : List (Attr × Expr)) (s : AIn (List (Attr × Expr))) :
    (resR axs (d0 List.tail s)).map ((a, resOf (tr x (d0 headRE s)).ann) :: ·) =
      resR ((a, x) :: axs) s := by
  rcases s with ⟨env, _ | ⟨y, c⟩⟩
  · simp [d0, resR]
  · simp only [d0, tr, resR, Option.map_some, atypeRec, resOf_ann, List.map_cons]

/-! ### The walk -/

mutual

/-- One walk over all environments is `merge` of the per-environment walks `atype`, with
    dead trees where the input is `none`, and its results are their root annotations. -/
public theorem atypeAll_merge : ∀ (x : Expr) (sts : List (AIn Expr)),
    (∀ s ∈ sts, Inv (subst · x) s) →
    atypeAll x sts = (merge x (sts.map (tr x)), sts.map fun s => (tr x s).ann)
  | .lit p, sts, _ => by
    simp only [atypeAll, merge, List.map_map]
    refine Prod.ext ?_ ?_ <;> simp only <;> [congr 1; skip] <;>
      (apply List.map_congr_left; rintro ⟨env, _ | ⟨y, c⟩⟩ _ <;>
        simp [tr, atype, leafOut, ATree.sann, ATree.ann, ATree.dead])
  | .var .action, sts, _ => by
    simp only [atypeAll, merge, List.map_map]
    refine Prod.ext ?_ ?_ <;> simp only <;> [congr 1; skip] <;>
      (apply List.map_congr_left; rintro ⟨env, _ | ⟨y, c⟩⟩ _ <;>
        simp [tr, atype, leafOut, ATree.sann, ATree.ann, ATree.dead])
  | .var .principal, sts, _ => by
    simp only [atypeAll, merge, List.map_map]
    refine Prod.ext ?_ ?_ <;> simp only <;> [congr 1; skip] <;>
      (apply List.map_congr_left; rintro ⟨env, _ | ⟨y, c⟩⟩ _ <;>
        simp [tr, atype, leafOut, ATree.sann, ATree.ann, ATree.dead])
  | .var .resource, sts, _ => by
    simp only [atypeAll, merge, List.map_map]
    refine Prod.ext ?_ ?_ <;> simp only <;> [congr 1; skip] <;>
      (apply List.map_congr_left; rintro ⟨env, _ | ⟨y, c⟩⟩ _ <;>
        simp [tr, atype, leafOut, ATree.sann, ATree.ann, ATree.dead])
  | .var .context, sts, _ => by
    simp only [atypeAll, merge, List.map_map]
    refine Prod.ext ?_ ?_ <;> simp only <;> [congr 1; skip] <;>
      (apply List.map_congr_left; rintro ⟨env, _ | ⟨y, c⟩⟩ _ <;>
        simp [tr, atype, leafOut, ATree.sann, ATree.ann, ATree.dead])
  | .ite x₁ x₂ x₃, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_ite, kid0E]) h)]
    dsimp only
    simp only [downE_eq, List.map_map, zipWith_map_self, Function.comp_def]
    rw [atypeAll_merge x₂ _ (inv_map (fun s hs => inv_ffIn kid1E (by simp [subst_ite, kid1E]) hs _) h),
      atypeAll_merge x₃ _ (inv_map (fun s hs => inv_ttIn kid2E (by simp [subst_ite, kid2E]) hs _) h)]
    dsimp only
    simp only [merge, ATree.sann, List.map_map, Function.comp_def, zip_map_self, zip_map_map,
      zipWith_map_map, ← ite_kid0, ← ite_kid1, ← ite_kid2, ← ite_ann]
  | .and x₁ x₂, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_and, kid0E]) h)]
    dsimp only
    simp only [downE_eq, List.map_map, zipWith_map_self, Function.comp_def]
    rw [atypeAll_merge x₂ _ (inv_map (fun s hs => inv_ffIn kid1E (by simp [subst_and, kid1E]) hs _) h)]
    dsimp only
    simp only [merge, ATree.sann, List.map_map, Function.comp_def, zip_map_self, zipWith_map_map,
      ← and_kid0, ← and_kid1, ← and_ann]
  | .or x₁ x₂, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_or, kid0E]) h)]
    dsimp only
    simp only [downE_eq, List.map_map, zipWith_map_self, Function.comp_def]
    rw [atypeAll_merge x₂ _ (inv_map (fun s hs => inv_ttIn kid1E (by simp [subst_or, kid1E]) hs _) h)]
    dsimp only
    simp only [merge, ATree.sann, List.map_map, Function.comp_def, zip_map_self, zipWith_map_map,
      ← or_kid0, ← or_kid1, ← or_ann]
  | .unaryApp op x₁, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_unaryApp, kid0E]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, zipWith_map_self,
      ← unary_kid0, ← unary_ann]
  | .binaryApp op x₁ x₂, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_binaryApp, kid0E]) h),
      atypeAll_merge x₂ _ (inv_downE kid1E (by simp [subst_binaryApp, kid1E]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, zip_map_self,
      zipWith_map_map, ← binary_kid0, ← binary_kid1]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · congr 1
      exact List.map_congr_left fun s hs => by rw [binary_ann op x₁ x₂ s (h s hs)]
    · exact List.map_congr_left fun s hs => binary_ann op x₁ x₂ s (h s hs)
  | .hasAttr x₁ a, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_hasAttr, kid0E]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, zipWith_map_self,
      ← hasAttr_kid0]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · congr 1
      exact List.map_congr_left fun s hs => by rw [hasAttr_ann x₁ a s (h s hs)]
    · exact List.map_congr_left fun s hs => hasAttr_ann x₁ a s (h s hs)
  | .extHasAttr x₁ a as, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_extHasAttr, kid0E]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, zipWith_map_self,
      ← extHasAttr_kid0]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · congr 1
      exact List.map_congr_left fun s hs => by rw [extHasAttr_ann x₁ a as s (h s hs)]
    · exact List.map_congr_left fun s hs => extHasAttr_ann x₁ a as s (h s hs)
  | .getAttr x₁ a, sts, h => by
    simp only [atypeAll]
    rw [atypeAll_merge x₁ _ (inv_downE kid0E (by simp [subst_getAttr, kid0E]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, zipWith_map_self,
      ← getAttr_kid0]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · congr 1
      exact List.map_congr_left fun s hs => by rw [getAttr_ann x₁ a s (h s hs)]
    · exact List.map_congr_left fun s hs => getAttr_ann x₁ a s (h s hs)
  | .set xs, sts, h => by
    simp only [atypeAll]
    rw [atypeAllList_merge xs _ (inv_downE elemsE (by simp [subst_set, elemsE]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, ← set_ann]
    refine Prod.ext ?_ rfl
    dsimp only
    congr 1
    apply mergeList_congr
    intro j
    simp only [List.map_map, Function.comp_def, set_kid]
  | .call xfn xs, sts, h => by
    simp only [atypeAll]
    rw [atypeAllList_merge xs _ (inv_downE elemsE (by simp [subst_call, elemsE]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, zipWith_map_self]
    refine Prod.ext ?_ ?_ <;> dsimp only
    · congr 1
      · apply mergeList_congr
        intro j
        simp only [List.map_map, Function.comp_def, call_kid xfn]
      · exact List.map_congr_left fun s hs => by rw [call_ann xfn xs s (h s hs)]
    · exact List.map_congr_left fun s hs => call_ann xfn xs s (h s hs)
  | .record axs, sts, h => by
    simp only [atypeAll]
    rw [atypeAllRec_merge axs _ (inv_downE fieldsE (by simp [subst_record, fieldsE]) h)]
    dsimp only
    simp only [downE_eq, merge, ATree.sann, List.map_map, Function.comp_def, ← record_ann]
    refine Prod.ext ?_ rfl
    dsimp only
    congr 1
    apply mergeRec_congr
    intro j
    simp only [List.map_map, Function.comp_def, record_kid]

public theorem atypeAllList_merge : ∀ (xs : List Expr) (sts : List (AIn (List Expr))),
    (∀ s ∈ sts, Inv (fun env => xs.map (subst env)) s) →
    atypeAllList xs sts = (mergeList xs (sts.map (trL xs)) 0, sts.map (resL xs))
  | [], sts, _ => by
    simp only [atypeAllList, mergeList]
    refine Prod.ext rfl ?_
    exact List.map_congr_left fun s _ => by rcases s with ⟨env, _ | ⟨y, c⟩⟩ <;> simp [resL, atypeList]
  | x :: xs, sts, h => by
    simp only [atypeAllList]
    rw [atypeAll_merge x _ (inv_downE headE (by simp [headE]) h),
      atypeAllList_merge xs _ (inv_downE List.tail (by simp) h)]
    dsimp only
    simp only [downE_eq, mergeList, List.map_map, Function.comp_def, zipWith_map_map, list_res,
      ← list_kid0]
    refine Prod.ext ?_ rfl
    dsimp only
    congr 1
    apply mergeList_congr
    intro j
    simp only [List.map_map, Function.comp_def, list_kid_tail x]

public theorem atypeAllRec_merge : ∀ (axs : List (Attr × Expr)) (sts : List (AIn (List (Attr × Expr)))),
    (∀ s ∈ sts, Inv (fun env => axs.map fun (a, x) => (a, subst env x)) s) →
    atypeAllRec axs sts = (mergeRec axs (sts.map (trR axs)) 0, sts.map (resR axs))
  | [], sts, _ => by
    simp only [atypeAllRec, mergeRec]
    refine Prod.ext rfl ?_
    exact List.map_congr_left fun s _ => by rcases s with ⟨env, _ | ⟨y, c⟩⟩ <;> simp [resR, atypeRec]
  | (a, x) :: axs, sts, h => by
    simp only [atypeAllRec]
    rw [atypeAll_merge x _ (inv_downE headRE (by simp [headRE]) h),
      atypeAllRec_merge axs _ (inv_downE List.tail (by simp) h)]
    dsimp only
    simp only [downE_eq, mergeRec, List.map_map, Function.comp_def, zipWith_map_map, rec_res,
      ← rec_kid0 a x axs]
    refine Prod.ext ?_ rfl
    dsimp only
    congr 1
    apply mergeRec_congr
    intro j
    simp only [List.map_map, Function.comp_def, rec_kid_tail a x]

end

/-- The root call: every environment live, with `x` substituted and the capabilities `c`. -/
public theorem atypeAll_root (envs : List TypeEnv) (x : Expr) (c : Capabilities) :
    atypeAll x (envs.map fun env => (env, some (subst env x, c))) =
      (merge x (envs.map fun env => atype env x c), envs.map fun env => (atype env x c).ann) := by
  rw [atypeAll_merge x _ (fun s hs y c' hy => by
    obtain ⟨env, _, rfl⟩ := List.mem_map.mp hs
    simp only [Option.some.injEq, Prod.mk.injEq] at hy
    exact hy.1.symm)]
  simp only [List.map_map, Function.comp_def, tr]

end Cedarc.Proof.Merged

namespace Cedarc.Proof
open Cedar.Spec Cedar.Validation
open Cedarc.Merged Cedarc.Proof.Merged

theorem resOf_ann (t : ATree) : resOf t.ann = t.res := by
  unfold ATree.res; cases t.ann <;> rfl

theorem forM_zip_map {α β γ : Type} (envs : List α) (f : α → β) (g : α → γ)
    (F : α × β → Except String Unit) (G : α × γ → Except String Unit)
    (h : ∀ e, F (e, f e) = G (e, g e)) :
    (envs.zip (envs.map f)).forM F = (envs.zip (envs.map g)).forM G := by
  induction envs with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.zip_cons_cons]
    show (F (e, f e) >>= fun _ => _) = (G (e, g e) >>= fun _ => _)
    rw [h, ih]

/-- `mergedIn`, which runs one walk over all environments, is the check of each
    environment's `atype` tree followed by `merge` of the trees. -/
public theorem mergedIn_eq (p : Policy) (envs : List TypeEnv) :
    mergedIn p envs = (do
      let ts := envs.map fun env => atype env p.toExpr ∅
      (envs.zip ts).forM fun (env, t) => checkTyping p env t
      .ok (merge p.toExpr ts)) := by
  simp only [mergedIn, typeAllIn, atypeAll_root, List.map_map]
  rw [forM_zip_map envs _ (fun env => atype env p.toExpr ∅) _ (fun (env, t) => checkTyping p env t)
    (fun e => by simp only [Function.comp_def, resOf_ann]; rfl)]

/-- The root results of `rootTypes` are those of the per-environment `atype` trees. -/
public theorem rootTypes_eq (p : Policy) (envs : List TypeEnv) :
    rootTypes p envs = envs.map fun env => (atype env p.toExpr ∅).res := by
  simp only [rootTypes, typeAllIn, atypeAll_root, List.map_map, Function.comp_def, resOf_ann]

end Cedarc.Proof
