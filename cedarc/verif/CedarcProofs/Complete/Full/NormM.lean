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
import CedarcProofs.Complete.Full.Size

/-!
# Totality of the typing side of `normalize::norm_merged`

`and_m a b` builds the annotation of `a && b` in each environment with `comb::and_slim`, which
concatenates the reads and the guards of the two annotations and needs the sum of their lengths
to fit in a `usize`. The re-association (`rot_r`, `rot_n`, `not_r`, `cond_m`, `conds_m`,
`policy_m`) calls `and_m` on typings that the Lean functions of `CedarcSpec/Exec/Normalize.lean`
also compute. We define, for each of these Lean functions, a measure on its Lean arguments: the
largest sum, over the calls of `andM` it makes and the environments, of the lengths of the two
annotations (`andMeas`). The Rust function returns when the measure of the related Lean
arguments fits in a `usize`. All these measures are at most `andW m` or `andN m + 1`, where `m`
is the typing given to `norm_merged`, so `normMergedBound` is stated on `m` only.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarc Cedarc.Normalize

namespace CedarcProofs.CF
open CedarcProofs cedarc_kernel

/-! ### Measures on the Lean typings -/

/-- The length of the reads and the guards of a slim annotation, as `slimSz` on the Rust side. -/
def slimW (s : Merged.Slim) : Nat :=
  max (match s.reads with | some l => l.length | none => 0) s.guards.length

/-- `slimW` of a typed annotation, `0` for a dead node or an error. -/
def annW : Merged.Ann → Nat
  | some (.ok s) => slimW s
  | _ => 0

/-- The largest sum of the lengths of the annotations of `a` and `b` in one environment: the
    bound that `andM a b` needs. -/
def andMeas (a b : Merged.MTypedExpr) : Nat :=
  (List.zipWith (fun x y => annW x + annW y) a.anns b.anns).foldr max 0

/-- `andMeas` at the two calls of `andM` of `rotR`. -/
def rotRMeas : Merged.MTypedExpr → Nat
  | .and (.and a b _) c _ => max (andMeas b c) (andMeas a (andM b c))
  | _ => 0

/-- `rotRMeas` at each of `n` rotations, in the order of the Rust loop. -/
def rotNMeas : Nat → Merged.MTypedExpr → Nat
  | 0, _ => 0
  | n + 1, m => max (rotRMeas m) (rotNMeas n (rotR m))

/-- The measure `fM` at the operand of a `!` node. -/
def notRMeas (fM : Merged.MTypedExpr → Nat) : Merged.MTypedExpr → Nat
  | .unaryApp .not a _ => fM a
  | _ => 0

/-- The measures `fM`, `gM` at the operands of an `&&` node, and `andMeas` of their images. -/
def andRMeas (f g : Merged.MTypedExpr → Merged.MTypedExpr) (fM gM : Merged.MTypedExpr → Nat) :
    Merged.MTypedExpr → Nat
  | .and a b _ => max (fM a) (max (gM b) (andMeas (f a) (g b)))
  | _ => 0

/-- The measure of the typing of a condition whose body is rotated at most `K` times, for
    either kind of condition. -/
def condG (K : Nat) (m : Merged.MTypedExpr) : Nat := max (rotNMeas K m) (notRMeas (rotNMeas K) m)

/-- The measure of `condsM fs`, with `G` the measure of each function of `fs`. -/
def condsMeas (G : Merged.MTypedExpr → Nat) :
    List (Merged.MTypedExpr → Merged.MTypedExpr) → Merged.MTypedExpr → Nat
  | [] => fun _ => 0
  | [_] => G
  | f :: g :: gs => andRMeas f (condsM (g :: gs)) G (condsMeas G (g :: gs))

/-- The measure of `policyD d f`, with `fM` the measure of `f`. -/
def policyDMeas : Nat → (Merged.MTypedExpr → Merged.MTypedExpr) → (Merged.MTypedExpr → Nat) →
    Merged.MTypedExpr → Nat
  | 0, _, fM => fM
  | d + 1, f, fM => andRMeas id (policyD d f) (fun _ => 0) (policyDMeas d f fM)

theorem rotNMeas_mono : ∀ (n j : Nat) (m : Merged.MTypedExpr), rotNMeas n m ≤ rotNMeas (n + j) m
  | 0, _, _ => Nat.zero_le _
  | n + 1, j, m => by
    rw [show n + 1 + j = (n + j) + 1 by omega]
    simp only [rotNMeas]
    have := rotNMeas_mono n j (rotR m)
    omega

theorem foldr_max_ge : ∀ (l : List Nat) (i : Nat) (h : i < l.length), l[i] ≤ l.foldr max 0
  | x :: l, 0, _ => by simp
  | x :: l, i + 1, h => by
    have := foldr_max_ge l i (by simpa using h)
    simp only [List.getElem_cons_succ, List.foldr_cons]; omega

/-! ### Rust side -/

@[step] theorem clone_slim_spec' (s : types.Slim) : clone.clone_slim s ⦃ r => r = s ⦄ := by
  rw [clone_slim_total]; simp

theorem slimSz_eq {s : types.Slim} {s' : Merged.Slim} (h : RSlim s s') : slimSz s = slimW s' := by
  obtain ⟨-, -, hr, hg⟩ := h
  unfold slimSz slimW
  rw [List.Forall₂.length_eq hg]
  cases hs : s.reads <;> cases hs' : s'.reads <;> rw [hs, hs'] at hr <;> simp only [ROptReads] at hr
  · rfl
  · simp only [rlen, RReads] at hr ⊢; rw [hr.length_eq]

/-- The annotations `x`, `y` of one environment are typed only if the sum of the lengths of
    their slim annotations fits in a `usize`. -/
def AnnPairOk (x y : types.Ann) : Prop :=
  ∀ s1 s2, x = .Typed s1 → y = .Typed s2 → slimSz s1 + slimSz s2 ≤ Usize.max

theorem merged_and_slim_ok (s1 : types.Slim) (r2 : Option types.Slim)
    (h : ∀ s2, r2 = some s2 → slimSz s1 + slimSz s2 ≤ Usize.max) :
    normalize.merged_and_slim s1 r2 ⦃ _ => True ⦄ := by
  unfold normalize.merged_and_slim
  repeat' split

  all_goals tot4

theorem and_ann_ok (x y : types.Ann) (h : AnnPairOk x y) : normalize.and_ann x y ⦃ _ => True ⦄ := by
  unfold normalize.and_ann
  cases x with
  | Typed s =>
    simp only [rc_deref_eq, Std.bind_ok]
    have hm : ∀ o, (∀ s2, o = some s2 → slimSz s + slimSz s2 ≤ Usize.max) →
        normalize.merged_and_slim s o ⦃ _ => True ⦄ := fun o ho => merged_and_slim_ok s o ho
    cases y with
    | Typed s2 =>
      simp only [normalize.ann_res, rc_deref_eq, Std.bind_ok]
      have := hm (some s2) (fun s3 h3 => by
        simp only [Option.some.injEq] at h3; subst h3; exact h s s2 rfl rfl)
      tot4
    | _ =>
      simp only [normalize.ann_res, Std.bind_ok]
      have := hm none (fun s3 h3 => by simp at h3)
      tot4
  | _ => simp

theorem and_anns_loop_ok (a b : alloc.vec.Vec types.Ann)
    (h : ∀ i (h1 : i < a.val.length) (h2 : i < b.val.length), AnnPairOk a.val[i] b.val[i])
    (out : alloc.vec.Vec types.Ann) (i : Usize) (ho : out.val.length ≤ i.val) (hi : i.val ≤ a.val.length) :
    normalize.and_anns_loop a b out i ⦃ _ => True ⦄ := by
  have := vec_len_le a
  induction hm : a.val.length - i.val generalizing out i with
  | zero =>
    rw [normalize.and_anns_loop.eq_1]
    have : ¬ i < alloc.vec.Vec.len a := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih =>
    rw [normalize.and_anns_loop.eq_1]
    have hlt : i < alloc.vec.Vec.len a := by scalar_tac
    have hlt' : i.val < a.val.length := by scalar_tac
    simp only [hlt, ↓reduceIte]
    split
    · have hlb : i.val < b.val.length := by scalar_tac
      rw [index_ok _ _ hlt', Std.bind_ok, index_ok _ _ hlb, Std.bind_ok]
      obtain ⟨x, hx, -⟩ := spec_ok_exists (and_ann_ok _ _ (h i.val hlt' hlb))
      rw [hx, Std.bind_ok]
      obtain ⟨o1, ho1, eo1⟩ := push_ok out x (by scalar_tac)
      rw [ho1, Std.bind_ok]
      obtain ⟨i3, hi3, ei3⟩ := add1_ok i (by scalar_tac)
      rw [hi3, Std.bind_ok]
      exact ih o1 i3 (by rw [eo1]; simp; omega) (by omega) (by omega)
    · simp

theorem and_m_ok {a b : types.MTypedExpr} {a' b' : Merged.MTypedExpr} (ha : RMExpr a a')
    (hb : RMExpr b b') (h : andMeas a' b' ≤ Usize.max) : normalize.and_m a b ⦃ _ => True ⦄ := by
  unfold normalize.and_m
  obtain ⟨v, hv, -⟩ := spec_ok_exists (CF.compiler_anns_spec a)
  obtain ⟨w, hw, -⟩ := spec_ok_exists (CF.compiler_anns_spec b)
  rw [hv, Std.bind_ok, hw, Std.bind_ok]
  have ev := anns_rel ha hv
  have ew := anns_rel hb hw
  have hp : ∀ i (h1 : i < v.val.length) (h2 : i < w.val.length), AnnPairOk v.val[i] w.val[i] := by
    intro i h1 h2 s1 s2 e1 e2
    have hl1 := ev.length_eq
    have hl2 := ew.length_eq
    have x1 := ev.get h1 (by omega)
    have x2 := ew.get h2 (by omega)
    simp only [List.get_eq_getElem, e1, e2] at x1 x2
    have hle : annW a'.anns[i] + annW b'.anns[i] ≤ andMeas a' b' := by
      have := foldr_max_ge (List.zipWith (fun x y => annW x + annW y) a'.anns b'.anns) i
        (by simp; omega)
      simp only [List.getElem_zipWith] at this
      exact this
    cases hx : a'.anns[i] <;> rw [hx] at x1 hle <;> simp only [RAnn] at x1
    rename_i r1; cases r1 <;> simp only at x1
    cases hy : b'.anns[i] <;> rw [hy] at x2 hle <;> simp only [RAnn] at x2
    rename_i r2; cases r2 <;> simp only at x2
    simp only [annW] at hle
    rw [slimSz_eq x1, slimSz_eq x2]; omega
  have : normalize.and_anns v w ⦃ _ => True ⦄ := by
    unfold normalize.and_anns
    simp only [alloc.vec.Vec.with_capacity]
    exact and_anns_loop_ok v w hp _ _ (by simp) (by simp)
  tot4

theorem rot_r_ok {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (h : rotRMeas m' ≤ Usize.max) : normalize.rot_r m ⦃ _ => True ⦄ := by
  unfold normalize.rot_r
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp
  rename_i x c an x' c' an'
  obtain ⟨hx, hc, -⟩ := hm
  cases x <;> cases x' <;> simp only [RMExpr] at hx <;> simp
  rename_i a b _ a' b' _
  obtain ⟨ha, hb, -⟩ := hx
  simp only [rotRMeas] at h
  obtain ⟨m1, hm1, -⟩ := spec_ok_exists (and_m_ok hb hc (by omega))
  rw [hm1, Std.bind_ok]
  exact and_m_ok ha (and_m_rel hb hc hm1) (by omega)

theorem rot_n_loop_ok (n : Usize) : ∀ (k : Nat) (m : types.MTypedExpr) (m' : Merged.MTypedExpr)
    (i : Usize), n.val - i.val = k → RMExpr m m' → rotNMeas k m' ≤ Usize.max →
    normalize.rot_n_loop n m i ⦃ _ => True ⦄ := by
  intro k
  induction k with
  | zero =>
    intro m m' i hk hm h
    rw [normalize.rot_n_loop.eq_1]
    have : ¬ i < n := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih =>
    intro m m' i hk hm h
    rw [normalize.rot_n_loop.eq_1]
    have : i < n := by scalar_tac
    simp only [this, ↓reduceIte]
    simp only [rotNMeas] at h
    obtain ⟨m1, hm1, -⟩ := spec_ok_exists (rot_r_ok hm (by omega))
    rw [hm1, Std.bind_ok]
    obtain ⟨i1, hi1, ei1⟩ := add1_ok i (by scalar_tac)
    rw [hi1, Std.bind_ok]
    exact ih m1 _ i1 (by omega) (rot_r_rel hm hm1) (by omega)

theorem rot_n_ok (n : Usize) {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (K : Nat) (hK : n.val ≤ K) (h : rotNMeas K m' ≤ Usize.max) : normalize.rot_n n m ⦃ _ => True ⦄ := by
  unfold normalize.rot_n
  have := rotNMeas_mono n.val (K - n.val) m'
  rw [show n.val + (K - n.val) = K by omega] at this
  exact rot_n_loop_ok n n.val m m' 0#usize (by simp) hm (by omega)

theorem not_r_ok (n : Usize) {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (K : Nat) (hK : n.val ≤ K) (h : notRMeas (rotNMeas K) m' ≤ Usize.max) :
    normalize.not_r n m ⦃ _ => True ⦄ := by
  unfold normalize.not_r
  cases m <;> cases m' <;> simp only [RMExpr] at hm <;> simp
  rename_i o x an o' x' an'
  obtain ⟨ho, hx, -⟩ := hm
  cases o <;> cases o' <;> simp only [RUnaryOp] at ho <;> simp
  simp only [notRMeas] at h
  obtain ⟨m1, hm1, -⟩ := spec_ok_exists (rot_n_ok n hx K hK h)
  rw [hm1, Std.bind_ok]
  exact normalize_not_m_spec m1

theorem cond_m_ok (f : normalize.CondF) {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (K : Nat) (hK : f.n.val ≤ K) (h : condG K m' ≤ Usize.max) : normalize.cond_m f m ⦃ _ => True ⦄ := by
  unfold normalize.cond_m condG at *
  split
  · exact not_r_ok f.n hm K hK (by omega)
  · exact rot_n_ok f.n hm K hK (by omega)

theorem conds_m_ok (fs : alloc.vec.Vec normalize.CondF) (K : Nat) (hK : ∀ f ∈ fs.val, f.n.val ≤ K) :
    ∀ (k : Nat) (i : Usize) (m : types.MTypedExpr) (m' : Merged.MTypedExpr), fs.val.length - i.val = k →
      RMExpr m m' → condsMeas (condG K) ((fs.val.drop i.val).map condFn) m' ≤ Usize.max →
      normalize.conds_m fs i m ⦃ _ => True ⦄ := by
  have := vec_len_le fs
  intro k
  induction k with
  | zero =>
    intro i m m' hk hm h
    rw [normalize.conds_m.eq_1]
    have : i >= alloc.vec.Vec.len fs := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
  | succ k ih =>
    intro i m m' hk hm h
    rw [normalize.conds_m.eq_1]
    have hge : ¬ i >= alloc.vec.Vec.len fs := by scalar_tac
    have hlt' : i.val < fs.val.length := by scalar_tac
    simp only [hge, ↓reduceIte]
    obtain ⟨i2, hi2, ei2⟩ := add1_ok i (by scalar_tac)
    rw [hi2, Std.bind_ok]
    rw [List.drop_eq_getElem_cons hlt', List.map_cons] at h
    have hfK := hK _ (List.getElem_mem hlt')
    split
    · rename_i heq
      have hk0 : fs.val.length = i.val + 1 := by
        have := congrArg UScalar.val heq; simp at this; omega
      rw [List.drop_eq_nil_of_le (by omega)] at h
      simp only [List.map_nil, condsMeas] at h
      rw [index_ok _ _ hlt', Std.bind_ok]
      exact cond_m_ok _ hm K hfK h
    · rename_i hne
      have hk1 : i.val + 1 < fs.val.length := by
        have : fs.val.length ≠ i.val + 1 := fun h' => hne (by scalar_tac)
        omega
      rw [List.drop_eq_getElem_cons hk1, List.map_cons] at h
      cases m <;> (try (simp; done))
      cases m' <;> simp only [RMExpr] at hm
      rename_i a b an a' b' an'
      obtain ⟨ha, hb, -⟩ := hm
      simp only [condsMeas, andRMeas] at h
      dsimp only
      rw [index_ok _ _ hlt', Std.bind_ok]
      obtain ⟨me, hme, -⟩ := spec_ok_exists (cond_m_ok _ ha K hfK (by omega))
      rw [hme, Std.bind_ok]
      have hrest : condsMeas (condG K) ((fs.val.drop i2.val).map condFn) b' ≤ Usize.max := by
        rw [ei2, List.drop_eq_getElem_cons hk1, List.map_cons]; omega
      obtain ⟨me1, hme1, -⟩ := spec_ok_exists (ih i2 b b' (by omega) hb hrest)
      rw [hme1, Std.bind_ok]
      have e1 := cond_m_rel _ ha hme
      have e2 := conds_m_rel fs _ i2 b b' rfl hb hme1
      rw [ei2, List.drop_eq_getElem_cons hk1, List.map_cons] at e2
      exact and_m_ok e1 e2 (by omega)

/-- The measure of `condsFn cf` when each function of `cf` rotates at most `K` times. -/
def condsFnMeas (K : Nat) : normalize.CondsF → Merged.MTypedExpr → Nat
  | .Conds fs => condsMeas (condG K) (fs.val.map condFn)
  | .Head f => andRMeas (condFn f) id (condG K) (fun _ => 0)

/-- Every function of `cf` rotates at most `K` times. -/
def CondsK (K : Nat) : normalize.CondsF → Prop
  | .Conds fs => ∀ f ∈ fs.val, f.n.val ≤ K
  | .Head f => f.n.val ≤ K

theorem apply_conds_ok (cf : normalize.CondsF) (K : Nat) (hK : CondsK K cf)
    {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (h : condsFnMeas K cf m' ≤ Usize.max) : normalize.apply_conds cf m ⦃ _ => True ⦄ := by
  unfold normalize.apply_conds
  cases cf with
  | Conds fs =>
    simp only [CondsK, condsFnMeas] at hK h
    exact conds_m_ok fs K hK _ 0#usize m m' rfl hm (by simpa using h)
  | Head f =>
    simp only [CondsK, condsFnMeas] at hK h
    dsimp only
    cases m <;> (try (simp; done))
    cases m' <;> simp only [RMExpr] at hm
    rename_i a b an a' b' an'
    obtain ⟨ha, hb, -⟩ := hm
    simp only [andRMeas, id] at h
    dsimp only
    obtain ⟨me, hme, -⟩ := spec_ok_exists (cond_m_ok f ha K hK (by omega))
    rw [hme, Std.bind_ok]
    exact and_m_ok (cond_m_rel f ha hme) hb (by omega)

theorem policy_m_ok (cf : normalize.CondsF) (K : Nat) (hK : CondsK K cf) :
    ∀ (k : Nat) (d : Usize), d.val = k → ∀ {m : types.MTypedExpr} {m' : Merged.MTypedExpr},
      RMExpr m m' → policyDMeas k (condsFn cf) (condsFnMeas K cf) m' ≤ Usize.max →
      normalize.policy_m d cf m ⦃ _ => True ⦄ := by
  intro k
  induction k with
  | zero =>
    intro d hd m m' hm h
    rw [normalize.policy_m.eq_def]
    have : d = 0#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    exact apply_conds_ok cf K hK hm h
  | succ k ih =>
    intro d hd m m' hm h
    rw [normalize.policy_m.eq_def]
    have : ¬ d = 0#usize := by scalar_tac
    simp only [this, ↓reduceIte]
    cases m <;> (try (simp; done))
    cases m' <;> simp only [RMExpr] at hm
    rename_i a b an a' b' an'
    obtain ⟨ha, hb, -⟩ := hm
    simp only [policyDMeas, andRMeas, id] at h
    dsimp only
    obtain ⟨d1, hd1, ed1⟩ := spec_ok_exists (UScalar.sub_spec (x := d) (y := 1#usize) (by scalar_tac))
    rw [hd1, Std.bind_ok]
    have ed1' : d1.val = k := by simp at ed1; omega
    obtain ⟨me, hme, -⟩ := spec_ok_exists (ih d1 ed1' hb (by omega))
    rw [hme, Std.bind_ok]
    exact and_m_ok ha (policy_m_rel cf k d1 ed1' hb hme) (by omega)

/-- The bound on the typings of `rassoc_policy_m` from the Lean policy `p` and typing `m`, with
    every body rotated at most `K` times. -/
def rassocMMeas (K : Nat) (p : Policy) (m : Merged.MTypedExpr) : Nat :=
  policyDMeas 3 (condsM (p.condition.map fun c => condM c.kind (rassocBodyM c.body)))
    (condsMeas (condG K) (p.condition.map fun c => condM c.kind (rassocBodyM c.body))) m

theorem rassoc_policy_m_ok (B : Nat) (hB : 12 * B + 4 ≤ Usize.max) {p : types.Policy} {p' : Policy}
    (hp : RPolicy p p') (hc : ∀ c ∈ p.condition.val, xsz c.body ≤ B)
    {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (h : rassocMMeas (B + 1) p' m' ≤ Usize.max) :
    normalize.rassoc_policy_m p m ⦃ r => OkP (fun _ => True) r ⦄ := by
  unfold normalize.rassoc_policy_m
  obtain ⟨fs, hfs, hfsK⟩ := okP_exists (rassoc_cond_fs_ok B hB p.condition hc)
  rw [hfs, Std.bind_ok]
  dsimp only
  have ef := rassoc_cond_fs_rel hp.2.2.2.2.2 hfs
  have hm1 := policy_m_ok (.Conds fs) (B + 1) hfsK 3 3#usize rfl hm (by
    unfold rassocMMeas at h
    simp only [condsFn, condsFnMeas, ef]; exact h)
  obtain ⟨m1, hm1', -⟩ := spec_ok_exists hm1
  rw [hm1', Std.bind_ok]; simp

/-- The bound on the typing of `split_policy_m k q`, from the Lean `q` and its typing `m`. -/
def splitMMeas (K k : Nat) (q : Policy) (m : Merged.MTypedExpr) : Nat :=
  match q.condition with
  | [c] => policyDMeas 3 (condsM [condM c.kind (rassocAtM k c.body)])
      (condsMeas (condG K) [condM c.kind (rassocAtM k c.body)]) m
  | c :: _ :: _ => policyDMeas 3 (andR (condM c.kind (rassocAtM k c.body)) id)
      (andRMeas (condM c.kind (rassocAtM k c.body)) id (condG K) (fun _ => 0)) m
  | [] => 0

theorem split_policy_m_ok (K : Nat) (k : Usize) {q : types.Policy} {q' : Policy} (hq : RPolicy q q')
    (hc : ∀ c ∈ q.condition.val, xsz c.body + 1 ≤ K) (hK : K ≤ Usize.max)
    {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (h : splitMMeas K k.val q' m' ≤ Usize.max) :
    normalize.split_policy_m k q m ⦃ _ => True ⦄ := by
  have hcr := hq.2.2.2.2.2
  have hlen := hcr.length_eq
  unfold normalize.split_policy_m
  dsimp only
  split
  · simp
  · rename_i h0
    have h0' : 0 < q.condition.val.length := by
      have : q.condition.val.length ≠ 0 := fun h' => h0 (by scalar_tac)
      omega
    rw [index_ok _ 0#usize (by simpa using h0'), Std.bind_ok]
    have hc0 := hc _ (List.getElem_mem h0')
    obtain ⟨b, hb, -⟩ := spec_ok_exists (normalize_is_unless_spec q.condition.val[0].kind)
    have e0 : ((0#usize : Usize).val) = 0 := rfl
    simp only [e0]
    rw [hb, Std.bind_ok]
    obtain ⟨i, hi, hib⟩ := spec_ok_exists (normalize_rassoc_count_spec k q.condition.val[0].body (by omega))
    rw [hi, Std.bind_ok]
    obtain ⟨c', cs', hcs⟩ : ∃ c' cs', q'.condition = c' :: cs' := by
      cases hq' : q'.condition with
      | nil => rw [hq', List.length_nil] at hlen; omega
      | cons c' cs' => exact ⟨c', cs', rfl⟩
    have ec := hcr.get (i := 0) (by omega) (by rw [hcs]; simp)
    simp only [List.get_eq_getElem, hcs, List.getElem_cons_zero] at ec
    have ef : condFn { «unless» := b, n := i } = condM c'.kind (rassocAtM k.val c'.body) := by
      simp only [condFn, rassocAtM]
      rw [is_unless_ok _ hb, ec.1, rassoc_count_rel ec.2 k hi]
    have hiK : i.val ≤ K := by omega
    unfold splitMMeas at h
    rw [hcs] at h
    split
    · rename_i h1
      have hl1 : q.condition.val.length = 1 := by have := congrArg UScalar.val h1; simpa using this
      have hcs' : cs' = [] := by rw [hcs] at hlen; simp at hlen; exact List.eq_nil_of_length_eq_zero (by omega)
      subst hcs'
      obtain ⟨fs, hfs, efs⟩ := push_ok (alloc.vec.Vec.new normalize.CondF) ({ «unless» := b, n := i } : normalize.CondF) (by simp; scalar_tac)
      rw [hfs, Std.bind_ok]
      have hfs' : fs.val = [{ «unless» := b, n := i }] := by rw [efs]; simp
      refine policy_m_ok (.Conds fs) K (by simp only [CondsK, hfs']; simpa using hiK) 3 3#usize rfl hm ?_
      simpa [condsFn, condsFnMeas, hfs', condsMeas, condsM, ef] using h
    · rename_i h1
      have hl1 : q.condition.val.length ≠ 1 := fun h' => h1 (by scalar_tac)
      obtain ⟨c2, cs2, hcs2⟩ : ∃ c2 cs2, cs' = c2 :: cs2 := by
        cases hq2 : cs' with
        | nil => rw [hcs, hq2] at hlen; simp at hlen; omega
        | cons c2 cs2 => exact ⟨c2, cs2, rfl⟩
      subst hcs2
      refine policy_m_ok (.Head { «unless» := b, n := i }) K (by simpa [CondsK] using hiK) 3 3#usize rfl hm ?_
      simpa [condsFn, condsFnMeas, ef] using h

/-! ### Bounds of the measures by the typing given to `norm_merged`

The measures `rassocMMeas`, `splitMMeas` and `cutMeas` are stated on the typings that the
re-association builds. We bound them by two measures of the typing `m` given to `norm_merged`:
`andW m`, which bounds the width of every annotation that `andM` builds from the annotations of
`m` (`annW (andAnn x y) ≤ annW x + annW y`), and `andN m`, the number of `&&` nodes that the
re-association moves. Neither measure is increased by `rotR`, `andR`, `notR`, `condM`,
`condsM` or `policyD`.
-/

/-- The largest `annW` of a list of annotations. -/
def annsW (l : List Merged.Ann) : Nat := (l.map annW).foldr max 0

/-- The width of a typing: at an `&&` node, the larger of the width of its annotations and the
    sum of the widths of its operands; at a `!` node, the larger of the width of its
    annotations and the width of its operand; elsewhere the width of its annotations. -/
def andW : Merged.MTypedExpr → Nat
  | .and a b anns => max (annsW anns) (andW a + andW b)
  | .unaryApp .not a anns => max (annsW anns) (andW a)
  | m => annsW m.anns

/-- The number of `&&` nodes of a typing that are reached from its root through `&&` and `!`
    nodes only. -/
def andN : Merged.MTypedExpr → Nat
  | .and a b _ => andN a + andN b + 1
  | .unaryApp .not a _ => andN a
  | _ => 0

theorem annsW_le_andW (m : Merged.MTypedExpr) : annsW m.anns ≤ andW m := by
  cases m with
  | and a b anns => simp only [andW, Merged.MTypedExpr.anns]; omega
  | unaryApp op a anns => cases op <;> simp [andW, Merged.MTypedExpr.anns]
  | _ => simp [andW]

theorem andW_and (a b : Merged.MTypedExpr) (anns) : andW a + andW b ≤ andW (.and a b anns) := by
  simp only [andW]; omega

theorem andW_not (a : Merged.MTypedExpr) (anns) : andW a ≤ andW (.unaryApp .not a anns) := by
  simp only [andW]; omega

theorem slimW_mk (s₁ s₂ : Merged.Slim) (ty : CedarType) (sf : Bool) :
    slimW { ty := ty, safe := sf, reads := andReads s₁.reads s₂.reads s₁.guards,
            guards := s₁.guards ++ s₂.guards } ≤ slimW s₁ + slimW s₂ := by
  unfold slimW andReads catReads unguarded
  cases s₁.reads <;> cases s₂.reads <;> simp
  rename_i l₁ l₂
  have := List.length_filter_le (fun p => !decide (p ∈ s₁.guards)) l₂
  omega

/-- `slimW` of a result, `0` for an error. -/
def resW : Except Unit Merged.Slim → Nat
  | .ok s => slimW s
  | .error _ => 0

theorem resW_andSlim (s₁ : Merged.Slim) (r : Except Unit Merged.Slim) :
    resW (Merged.andSlim s₁ r) ≤ slimW s₁ + resW r := by
  unfold Merged.andSlim
  split
  · simp [resW]
  · rcases r with ⟨⟩ | s₂
    · simp [resW]
    · simp only
      have := slimW_mk s₁ s₂
      split <;> simp only [resW] <;> first | exact this _ _ | omega
  · simp [resW]

theorem annW_andAnn (x y : Merged.Ann) : annW (andAnn x y) ≤ annW x + annW y := by
  rcases x with _ | (⟨⟩ | s₁)
  · simp [andAnn, annW]
  · simp [andAnn, annW]
  · have e : ∀ r, annW (some r) = resW r := by intro r; rcases r with ⟨⟩ | _ <;> rfl
    have ey : resW (annRes y) = annW y := by rcases y with _ | (⟨⟩ | _) <;> rfl
    simp only [andAnn]
    rw [e, ← ey]
    exact resW_andSlim s₁ (annRes y)

theorem annW_notAnn (x : Merged.Ann) : annW (notAnn x) ≤ annW x := by
  rcases x with _ | (⟨⟩ | s)
  · simp [notAnn, annW]
  · simp [notAnn, annW, Merged.notSlim]
  · simp only [notAnn, Merged.notSlim]
    split <;> simp [annW, slimW]

theorem annsW_cons (x : Merged.Ann) (l) : annsW (x :: l) = max (annW x) (annsW l) := rfl

theorem annsW_zipWith : ∀ (xs ys : List Merged.Ann),
    annsW (List.zipWith andAnn xs ys) ≤ annsW xs + annsW ys
  | [], _ => by simp [annsW]
  | _ :: _, [] => by simp [annsW]
  | x :: xs, y :: ys => by
    simp only [List.zipWith_cons_cons, annsW_cons]
    have := annW_andAnn x y
    have := annsW_zipWith xs ys
    omega

theorem annsW_map_not : ∀ (xs : List Merged.Ann), annsW (xs.map notAnn) ≤ annsW xs
  | [] => by simp [annsW]
  | x :: xs => by
    simp only [List.map_cons, annsW_cons]
    have := annW_notAnn x
    have := annsW_map_not xs
    omega

theorem andMeas_le (a b : Merged.MTypedExpr) : andMeas a b ≤ andW a + andW b := by
  have ha := annsW_le_andW a
  have hb := annsW_le_andW b
  suffices h : ∀ (xs ys : List Merged.Ann),
      (List.zipWith (fun x y => annW x + annW y) xs ys).foldr max 0 ≤ annsW xs + annsW ys by
    have := h a.anns b.anns; unfold andMeas; omega
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro ys
    cases ys with
    | nil => simp
    | cons y ys =>
      simp only [List.zipWith_cons_cons, List.foldr_cons, annsW_cons]
      have := ih ys; omega

theorem andW_andM (a b : Merged.MTypedExpr) : andW (andM a b) ≤ andW a + andW b := by
  have := annsW_zipWith a.anns b.anns
  have := annsW_le_andW a
  have := annsW_le_andW b
  simp only [Normalize.andM, andW]; omega

theorem andW_notM (a : Merged.MTypedExpr) : andW (notM a) ≤ andW a := by
  have := annsW_map_not a.anns
  have := annsW_le_andW a
  simp only [Normalize.notM, andW]; omega

theorem andW_rotR (m : Merged.MTypedExpr) : andW (rotR m) ≤ andW m := by
  match m with
  | .and (.and a b n₁) c n₂ =>
    simp only [rotR]
    have h1 := andW_andM a (Normalize.andM b c)
    have h2 := andW_andM b c
    have h3 := andW_and (.and a b n₁) c n₂
    have h4 := andW_and a b n₁
    omega
  | .lit .. | .var .. | .ite .. | .or .. | .unaryApp .. | .binaryApp .. | .getAttr .. | .hasAttr ..
  | .extHasAttr .. | .set .. | .record .. | .call .. => simp [rotR]
  | .and (.lit ..) .. | .and (.var ..) .. | .and (.ite ..) .. | .and (.or ..) .. | .and (.unaryApp ..) ..
  | .and (.binaryApp ..) .. | .and (.getAttr ..) .. | .and (.hasAttr ..) .. | .and (.extHasAttr ..) ..
  | .and (.set ..) .. | .and (.record ..) .. | .and (.call ..) .. => simp [rotR]

/-- `f` does not increase `andW`. -/
def WC (f : Merged.MTypedExpr → Merged.MTypedExpr) : Prop := ∀ m, andW (f m) ≤ andW m

/-- The measure `G` is at most `andW`. -/
def WB (G : Merged.MTypedExpr → Nat) : Prop := ∀ m, G m ≤ andW m

theorem wc_id : WC id := fun _ => Nat.le_refl _

theorem wc_rotN : ∀ n, WC (rotN n)
  | 0 => fun _ => Nat.le_refl _
  | n + 1 => fun m => Nat.le_trans (andW_rotR _) (wc_rotN n m)

theorem wc_rassocBodyM (b : Expr) : WC (rassocBodyM b) := by
  unfold rassocBodyM
  split
  · exact wc_id
  · exact wc_rotN _

theorem wc_notR {f} (hf : WC f) : WC (notR f) := by
  intro m
  match m with
  | .unaryApp .not a n =>
    simp only [notR]
    have := andW_notM (f a); have := hf a; have := andW_not a n; omega
  | .lit .. | .var .. | .ite .. | .or .. | .and .. | .binaryApp .. | .getAttr .. | .hasAttr ..
  | .extHasAttr .. | .set .. | .record .. | .call .. => simp [notR]
  | .unaryApp .neg .. | .unaryApp .isEmpty .. | .unaryApp (.like _) .. | .unaryApp (.is _) .. => simp [notR]

theorem wc_andR {f g} (hf : WC f) (hg : WC g) : WC (andR f g) := by
  intro m
  cases m with
  | and a b n =>
    simp only [andR]
    have := andW_andM (f a) (g b); have := hf a; have := hg b; have := andW_and a b n; omega
  | _ => simp [andR]

theorem wc_condM (k : ConditionKind) {f} (hf : WC f) : WC (condM k f) := by
  cases k
  · exact hf
  · exact wc_notR hf

theorem wc_condsM : ∀ (fs : List (Merged.MTypedExpr → Merged.MTypedExpr)), (∀ f ∈ fs, WC f) → WC (condsM fs)
  | [], _ => wc_id
  | [f], h => h f (by simp)
  | f :: g :: gs, h => wc_andR (h f (by simp)) (wc_condsM (g :: gs) (fun x hx => h x (by simp_all)))

theorem wc_policyD : ∀ (d : Nat) {f}, WC f → WC (policyD d f)
  | 0, _, hf => hf
  | d + 1, _, hf => wc_andR wc_id (wc_policyD d hf)

theorem wb_rotRMeas : WB rotRMeas := by
  intro m
  match m with
  | .and (.and a b n₁) c n₂ =>
    simp only [rotRMeas]
    have h1 := andMeas_le b c
    have h2 := andMeas_le a (Normalize.andM b c)
    have h3 := andW_andM b c
    have h4 := andW_and (.and a b n₁) c n₂
    have h5 := andW_and a b n₁
    omega
  | .lit .. | .var .. | .ite .. | .or .. | .unaryApp .. | .binaryApp .. | .getAttr .. | .hasAttr ..
  | .extHasAttr .. | .set .. | .record .. | .call .. => simp [rotRMeas]
  | .and (.lit ..) .. | .and (.var ..) .. | .and (.ite ..) .. | .and (.or ..) .. | .and (.unaryApp ..) ..
  | .and (.binaryApp ..) .. | .and (.getAttr ..) .. | .and (.hasAttr ..) .. | .and (.extHasAttr ..) ..
  | .and (.set ..) .. | .and (.record ..) .. | .and (.call ..) .. => simp [rotRMeas]

theorem wb_rotNMeas : ∀ n, WB (rotNMeas n)
  | 0 => fun _ => Nat.zero_le _
  | n + 1 => fun m => by
    simp only [rotNMeas]
    have := wb_rotRMeas m; have := wb_rotNMeas n (rotR m); have := andW_rotR m; omega

theorem wb_notRMeas {fM} (hf : WB fM) : WB (notRMeas fM) := by
  intro m
  match m with
  | .unaryApp .not a n => simp only [notRMeas]; have := hf a; have := andW_not a n; omega
  | .lit .. | .var .. | .ite .. | .or .. | .and .. | .binaryApp .. | .getAttr .. | .hasAttr ..
  | .extHasAttr .. | .set .. | .record .. | .call .. => simp [notRMeas]
  | .unaryApp .neg .. | .unaryApp .isEmpty .. | .unaryApp (.like _) .. | .unaryApp (.is _) .. => simp [notRMeas]

theorem wb_condG (K : Nat) : WB (condG K) := by
  intro m
  have := wb_rotNMeas K m; have := wb_notRMeas (wb_rotNMeas K) m
  simp only [condG]; omega

theorem wb_zero : WB (fun _ => 0) := fun _ => Nat.zero_le _

theorem wb_andRMeas {f g fM gM} (hf : WC f) (hg : WC g) (hfM : WB fM) (hgM : WB gM) :
    WB (andRMeas f g fM gM) := by
  intro m
  cases m with
  | and a b n =>
    simp only [andRMeas]
    have := andMeas_le (f a) (g b); have := hf a; have := hg b; have := hfM a; have := hgM b
    have := andW_and a b n; omega
  | _ => simp [andRMeas]

theorem wb_condsMeas {G} (hG : WB G) : ∀ (fs : List (Merged.MTypedExpr → Merged.MTypedExpr)),
    (∀ f ∈ fs, WC f) → WB (condsMeas G fs)
  | [], _ => wb_zero
  | [_], _ => hG
  | f :: g :: gs, h =>
    wb_andRMeas (h f (by simp)) (wc_condsM (g :: gs) (fun x hx => h x (by simp_all))) hG
      (wb_condsMeas hG (g :: gs) (fun x hx => h x (by simp_all)))

theorem wb_policyDMeas : ∀ (d : Nat) {f fM}, WC f → WB fM → WB (policyDMeas d f fM)
  | 0, _, _, _, hfM => hfM
  | d + 1, _, _, hf, hfM => wb_andRMeas wc_id (wc_policyD d hf) wb_zero (wb_policyDMeas d hf hfM)

theorem wc_conds (p : Policy) : ∀ f ∈ p.condition.map (fun c => condM c.kind (rassocBodyM c.body)), WC f := by
  intro f hf
  obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
  exact wc_condM _ (wc_rassocBodyM _)

theorem rassocMMeas_le (K : Nat) (p : Policy) (m : Merged.MTypedExpr) : rassocMMeas K p m ≤ andW m :=
  wb_policyDMeas 3 (wc_condsM _ (wc_conds p)) (wb_condsMeas (wb_condG K) _ (wc_conds p)) m

theorem wc_rassocPolicyM (p : Policy) : WC (rassocPolicyM p) := by
  intro m
  rw [rassocPolicyM, policyM_eq]
  exact wc_policyD 3 (wc_condsM _ (wc_conds p)) m

theorem splitMMeas_le (K k : Nat) (q : Policy) (m : Merged.MTypedExpr) : splitMMeas K k q m ≤ andW m := by
  unfold splitMMeas
  split
  · rename_i c _
    have h1 : ∀ f ∈ [condM c.kind (rassocAtM k c.body)], WC f := fun f hf => by
      rw [List.mem_singleton.1 hf]; exact wc_condM _ (wc_rotN _)
    exact wb_policyDMeas 3 (wc_condsM _ h1) (wb_condsMeas (wb_condG K) _ h1) m
  · exact wb_policyDMeas 3 (wc_andR (wc_condM _ (wc_rotN _)) wc_id)
      (wb_andRMeas (wc_condM _ (wc_rotN _)) wc_id (wb_condG K) wb_zero) m
  · exact Nat.zero_le _

/-! ### The number of `&&` nodes -/

theorem spineSafe_fst : ∀ (m : Merged.MTypedExpr), (spineSafe m).1 ≤ andN m + 1
  | .and a b n => by
    have := spineSafe_fst a
    simp only [spineSafe, andN]; split <;> simp only <;> omega
  | .lit .. | .var .. | .ite .. | .or .. | .unaryApp .. | .binaryApp .. | .getAttr .. | .hasAttr ..
  | .extHasAttr .. | .set .. | .record .. | .call .. => by simp [spineSafe]

/-- `f` does not increase `andN`. -/
def NC (f : Merged.MTypedExpr → Merged.MTypedExpr) : Prop := ∀ m, andN (f m) ≤ andN m

theorem andN_rotR (m : Merged.MTypedExpr) : andN (rotR m) ≤ andN m := by
  match m with
  | .and (.and a b n₁) c n₂ => simp only [rotR, Normalize.andM, andN]; omega
  | .lit .. | .var .. | .ite .. | .or .. | .unaryApp .. | .binaryApp .. | .getAttr .. | .hasAttr ..
  | .extHasAttr .. | .set .. | .record .. | .call .. => simp [rotR]
  | .and (.lit ..) .. | .and (.var ..) .. | .and (.ite ..) .. | .and (.or ..) .. | .and (.unaryApp ..) ..
  | .and (.binaryApp ..) .. | .and (.getAttr ..) .. | .and (.hasAttr ..) .. | .and (.extHasAttr ..) ..
  | .and (.set ..) .. | .and (.record ..) .. | .and (.call ..) .. => simp [rotR]

theorem nc_rotN : ∀ n, NC (rotN n)
  | 0 => fun _ => Nat.le_refl _
  | n + 1 => fun m => Nat.le_trans (andN_rotR _) (nc_rotN n m)

theorem nc_notR {f} (hf : NC f) : NC (notR f) := by
  intro m
  match m with
  | .unaryApp .not a n => simp only [notR, Normalize.notM, andN]; exact hf a
  | .lit .. | .var .. | .ite .. | .or .. | .and .. | .binaryApp .. | .getAttr .. | .hasAttr ..
  | .extHasAttr .. | .set .. | .record .. | .call .. => simp [notR]
  | .unaryApp .neg .. | .unaryApp .isEmpty .. | .unaryApp (.like _) .. | .unaryApp (.is _) .. => simp [notR]

theorem nc_andR {f g} (hf : NC f) (hg : NC g) : NC (andR f g) := by
  intro m
  cases m with
  | and a b n => simp only [andR, Normalize.andM, andN]; have := hf a; have := hg b; omega
  | _ => simp [andR]

theorem nc_condM (k : ConditionKind) {f} (hf : NC f) : NC (condM k f) := by
  cases k
  · exact hf
  · exact nc_notR hf

theorem nc_condsM : ∀ (fs : List (Merged.MTypedExpr → Merged.MTypedExpr)), (∀ f ∈ fs, NC f) → NC (condsM fs)
  | [], _ => fun _ => Nat.le_refl _
  | [f], h => h f (by simp)
  | f :: g :: gs, h => nc_andR (h f (by simp)) (nc_condsM (g :: gs) (fun x hx => h x (by simp_all)))

theorem nc_rassocPolicyM (p : Policy) : NC (rassocPolicyM p) := by
  have hc : ∀ f ∈ p.condition.map (fun c => condM c.kind (rassocBodyM c.body)), NC f := by
    intro f hf
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hf
    refine nc_condM _ ?_
    unfold rassocBodyM; split
    · exact fun _ => Nat.le_refl _
    · exact nc_rotN _
  exact nc_andR (fun _ => Nat.le_refl _) (nc_andR (fun _ => Nat.le_refl _)
    (nc_andR (fun _ => Nat.le_refl _) (nc_condsM _ hc)))

theorem andN_firstBodyM {p : Policy} {m b : Merged.MTypedExpr} (h : firstBodyM p m = some b) :
    andN b ≤ andN m := by
  unfold firstBodyM at h
  split at h
  · rename_i mc _ _ _ _
    split at h
    · simp only [Option.some.injEq] at h; subst h; simp only [andN]; omega
    · split at h
      · simp only [Option.some.injEq] at h; subst h; simp only [andN]; omega
      · simp at h
    · simp at h
  · simp at h

theorem cutMeas_le (p : Policy) (m : Merged.MTypedExpr) : cutMeas p m ≤ andN m + 1 := by
  unfold cutMeas
  split
  · rename_i b hb
    have := spineSafe_fst b; have := andN_firstBodyM hb; omega
  · omega

/-! ### `norm_merged` -/

theorem polMeas_eq {p : types.Policy} {p' : Policy} (h : RPolicy p p') :
    polMeas p = exprMeas p'.toExpr := by
  obtain ⟨e, he, hx⟩ := spec_ok_exists (policy_to_expr_size p)
  rw [← hx]; exact xsz_rel (policy_to_expr_rel h he)

theorem csum_ge : ∀ (cs : List types.Condition), ∀ c ∈ cs, xsz c.body + 1 ≤ csum cs
  | [], _, h => by simp at h
  | c :: cs, d, h => by
    have hc : xsz c.body ≤ condSz c := by unfold condSz; split <;> omega
    rcases List.mem_cons.1 h with rfl | h
    · simp only [csum]; omega
    · have := csum_ge cs d h; simp only [csum]; omega

theorem cond_le_polMeas (p : types.Policy) : ∀ c ∈ p.condition.val, xsz c.body ≤ polMeas p := by
  intro c hc
  have := csum_ge _ c hc
  unfold polMeas condsSz; omega

/-- The bounds of `norm_merged` on the Lean policy `p` and its typing `m`, stated on the typings
    that the re-association and the cut build: the costs and the occurrence counts of the
    sub-expressions of the bodies of `p` (`12 * xsz + 4`, which also bounds the vectors of
    conjuncts of the bodies of the re-associated policy, by `rassocPolicy_size`), the typings
    built by the re-association and by the cut (`rassocMMeas`, `splitMMeas`) and the counter of
    the safe prefix (`cutMeas`). `normMergedBound` bounds it. -/
def normMergedRotBound (p : Policy) (m : Merged.MTypedExpr) : Nat :=
  max (12 * exprMeas p.toExpr + 4)
    (max (rassocMMeas (exprMeas p.toExpr + 1) p m)
      (max (cutMeas (normMergedShare p m).1 (normMergedShare p m).2)
        (match policyCut (normMergedShare p m).1 (normMergedShare p m).2 with
          | some k => splitMMeas (exprMeas (normMergedShare p m).1.toExpr + 1) k
              (normMergedShare p m).1 (normMergedShare p m).2
          | none => 0)))

/-- The bounds of `norm_merged` on the Lean policy `p` and its typing `m`: the costs and the
    occurrence counts of the sub-expressions of the bodies of `p` (`12 * xsz + 4`), the width of
    the annotations of `m` (`andW`), and the number of `&&` nodes of `m` above its leaves
    (`andN`), plus one. -/
def normMergedBound (p : Policy) (m : Merged.MTypedExpr) : Nat :=
  max (12 * exprMeas p.toExpr + 4) (max (andW m) (andN m + 1))

theorem normMergedRotBound_le (p : Policy) (m : Merged.MTypedExpr) :
    normMergedRotBound p m ≤ normMergedBound p m := by
  unfold normMergedRotBound normMergedBound
  have h1 := rassocMMeas_le (exprMeas p.toExpr + 1) p m
  have h2 := cutMeas_le (normMergedShare p m).1 (normMergedShare p m).2
  have h3 : andN (normMergedShare p m).2 ≤ andN m := nc_rassocPolicyM p m
  have h4 : andW (normMergedShare p m).2 ≤ andW m := wc_rassocPolicyM p m
  have h5 : (match policyCut (normMergedShare p m).1 (normMergedShare p m).2 with
      | some k => splitMMeas (exprMeas (normMergedShare p m).1.toExpr + 1) k
          (normMergedShare p m).1 (normMergedShare p m).2
      | none => 0) ≤ andW m := by
    split
    · exact Nat.le_trans (splitMMeas_le _ _ _ _) h4
    · exact Nat.zero_le _
  omega

theorem norm_merged_ok {p : types.Policy} {p' : Policy} (hp : RPolicy p p')
    {m : types.MTypedExpr} {m' : Merged.MTypedExpr} (hm : RMExpr m m')
    (h : normMergedBound p' m' ≤ Usize.max) :
    normalize.norm_merged p m ⦃ r => OkP (fun _ => True) r ⦄ := by
  replace h := Nat.le_trans (normMergedRotBound_le p' m') h
  unfold normMergedRotBound at h
  have hsz : exprMeas (normMergedShare p' m').1.toExpr ≤ exprMeas p'.toExpr := rassocPolicy_size p'
  generalize hB : exprMeas p'.toExpr = B at h hsz
  have hc := cond_le_polMeas p
  rw [polMeas_eq hp, hB] at hc
  unfold normalize.norm_merged
  obtain ⟨q, hq, -⟩ := okP_exists (rassoc_policy_ok B (by omega) p hc)
  obtain ⟨m1, hm1, -⟩ := okP_exists (rassoc_policy_m_ok B (by omega) hp hc hm (by omega))
  have hs : normalize.norm_merged_share p m = ok (.Ok (q, m1)) := by
    unfold normalize.norm_merged_share
    rw [hq, Std.bind_ok]; dsimp only; rw [hm1, Std.bind_ok]
  rw [hs, Std.bind_ok]
  dsimp only
  simp only [Std.uncurry_apply_pair]
  obtain ⟨eq, em⟩ := norm_merged_share_rel hp hm hs
  simp only at eq em
  generalize hq' : (normMergedShare p' m').1 = q' at h eq hsz
  generalize hm1' : (normMergedShare p' m').2 = m1' at h em
  obtain ⟨o, ho, -⟩ := okP_exists (policy_cut_ok eq em (by omega))
  rw [ho, Std.bind_ok]
  dsimp only
  have ec := policy_cut_rel eq em ho
  cases o with
  | none => simp
  | some k =>
    dsimp only
    have hqB := cond_le_polMeas q
    rw [polMeas_eq eq] at hqB
    obtain ⟨q2, hq2, -⟩ := spec_ok_exists (normalize_split_policy_spec k q (fun c hc => by
      have := hqB c hc; omega))
    rw [hq2, Std.bind_ok]
    simp only [Option.map_some] at ec
    rw [← ec] at h
    simp only at h
    obtain ⟨m2, hm2, -⟩ := spec_ok_exists (split_policy_m_ok (exprMeas q'.toExpr + 1) k eq
      (fun c hc => by have := hqB c hc; omega) (by omega) em (by omega))
    rw [hm2, Std.bind_ok]; simp

end CedarcProofs.CF
