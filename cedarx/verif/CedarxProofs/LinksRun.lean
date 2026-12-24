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

import CedarxProofs.Authz
import CedarxProofs.Store
import CedarxProofs.Pack
import CedarcSpec.Thm.Template.Blocks
import CedarcSpec.Thm.Authorization.TemplateCorrect
import CedarxProofs.LinksIndex

/-!
# The links of a policy set at run time

`links.rs` evaluates the slot tests of each link on the request (`test_holds`, `link_holds`),
runs the block of each template that some link of which holds (`link_statuses`), and gives each
link the status of its template's block if it holds and `0` otherwise. `authz.is_authorized`
appends those statuses to the ones of the static policies. `authz.decide` combines the decision
of the static policies with searches of the links of one effect (`any_link_sat`), which stop at
the first satisfied link, and the forbids program.

* `test_holds_spec`, `link_holds_spec`: on a request packed in `rq` and a store related to the
  entities `es` (`StoreR`), `link_holds` is `linkHoldsE`: the slot tests `principal == u`,
  `principal in u` (Cedar's `inₑ`) and the same for the resource, on the UIDs of the link.
  `linkHoldsE_iff`: for the row of a link, that is `Cedarc.linkTests` of the linked template
  (the Lean `linkHolds_iff` on the entities, without the Lean store).
* `link_statuses_spec`: `link_statuses` appends, for each link `k`, `B (tpl k)` if the link
  holds and `0` otherwise, where `B t` is what the block of template `t` computes; it needs `B t`
  only for the templates some link of which holds.
* `any_link_sat_spec`: `any_link_sat` returns whether a link of the effect searched for holds
  and has a block that returns `1`; it runs a block only for a link that holds.
* `is_authorized_run_t`, `decide_correct_t`: `is_authorized` and `decide` on a set with
  templates.
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx Cedarc
open Cedarx.Packed
open Cedar.Spec Cedar.Data

namespace CedarxProofs.Links

open CedarxProofs CedarxProofs.Pack

/-! ### Slot tests on the entities -/

/-- The byte of a slot test (`Wire.slotTestCode`, `links::TEST_*`). -/
def testNat : SlotTest → Nat
  | .none => 0
  | .eq => 1
  | .mem => 2

/-- A slot test on the UID `v` of a request variable, on the entities `es`: `==` is equality of
    UIDs and `in` is Cedar's `inₑ`. A test without its UID does not hold (the rows of a compiled
    set have one). -/
def holdsE (es : Entities) (v : EntityUID) : SlotTest → Option EntityUID → Bool
  | .none, _ => true
  | .eq, some u => v == u
  | .mem, some u => inₑ v u es
  | _, none => false

/-- The UID of the principal's slot test of the row `l` of the template `t`, as `linkHolds`
    reads it. -/
def puOf (t : PTemplate) (l : PLink) : Option EntityUID :=
  match t.ptest with
  | .none => none
  | _ => l.uids.head?

/-- The UID of the resource's slot test. -/
def ruOf (t : PTemplate) (l : PLink) : Option EntityUID :=
  (match t.ptest with
   | .none => l.uids
   | _ => l.uids.drop 1).head?

/-- `linkHolds` on the entities: the slot tests of the template `t` hold for the row `l`. -/
def linkHoldsE (es : Entities) (req : Request) (t : PTemplate) (l : PLink) : Bool :=
  holdsE es req.principal t.ptest (puOf t l) && holdsE es req.resource t.rtest (ruOf t l)

/-- A runtime slot test with the slot's UID is the slot test of the template. -/
theorem holdsE_eq (es : Entities) (req : Request) {v : Var} {w : EntityUID}
    (hw : evaluate (.var v) req es = .ok (.prim (.entityUID w)))
    (σ : SlotEnv) (st : ScopeTemplate) (o : Option EntityUID)
    (ho : o = (scopeSlot st).bind σ.find?) (hb : ∀ s, scopeSlot st = some s → (σ.find? s).isSome) :
    holdsE es w (slotTestOf st) o = slotTestHolds req es (slotTest v σ st) := by
  rcases Proof.scope_cases σ st with ⟨hs₁, hs₂, hs₃⟩ | ⟨s, hs₁, ⟨hs₂, hs₃⟩ | ⟨hs₂, hs₃⟩⟩
  · rw [hs₂, hs₃]; rfl
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hb s hs₁)
    rw [hs₂, hs₃, ho, hs₁, Option.bind_some, hu]
    simp only [holdsE, Option.map_some, slotTestHolds, Var.eqEntityUID, evaluate, hw,
      Bind.bind, Except.bind, apply₂]
    cases h : (w == u) <;> simp_all
  · obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hb s hs₁)
    rw [hs₂, hs₃, ho, hs₁, Option.bind_some, hu]
    simp only [holdsE, Option.map_some, slotTestHolds, Var.inEntityUID, evaluate, hw,
      Bind.bind, Except.bind, apply₂]
    cases h : inₑ w u es <;> simp_all

set_option linter.unusedSimpArgs false in
/-- The runtime test of the row of a link is `linkTests` (`Proof.linkHolds_iff` with the
    entities in place of the Lean store). -/
theorem linkHoldsE_iff (es : Entities) (req : Request) {t : Template} {σ : SlotEnv}
    {ct : PTemplate} {row : PLink} {ps rs : ScopeTemplate}
    (htp : t.principalScope = .principalScope ps) (htr : t.resourceScope = .resourceScope rs)
    (hpt : ct.ptest = slotTestOf ps) (hrt : ct.rtest = slotTestOf rs)
    (huids : row.uids = ((scopeSlot ps).bind σ.find?).toList ++ ((scopeSlot rs).bind σ.find?).toList)
    (hbp : ∀ s, scopeSlot ps = some s → (σ.find? s).isSome)
    (hbr : ∀ s, scopeSlot rs = some s → (σ.find? s).isSome) :
    linkHoldsE es req ct row = linkTests t σ req es := by
  unfold linkHoldsE puOf ruOf linkTests
  simp only [htp, htr]
  have hp := holdsE_eq es req (v := .principal) (w := req.principal) (by simp [evaluate]) σ ps
  have hr := holdsE_eq es req (v := .resource) (w := req.resource) (by simp [evaluate]) σ rs
  rw [hpt, hrt, huids]
  generalize hor : (scopeSlot rs).bind σ.find? = orr
  have hr' := hr orr hor.symm hbr
  rcases Proof.scope_cases σ ps with ⟨hs₁, hs₂, -⟩ | ⟨s, hs₁, ⟨hs₂, -⟩ | ⟨hs₂, -⟩⟩
  · rw [← hp none (by simp [hs₁]) hbp, hs₂, hs₁]
    cases orr <;> simp only [Option.bind_none, Option.toList_none, List.nil_append, List.head?_cons,
      List.head?_nil, Option.toList_some, Option.toList_none, List.drop_succ_cons, List.drop_zero,
      List.nil_append] <;> rw [hr']
  all_goals
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 (hbp s hs₁)
    rw [← hp (some u) (by simp [hs₁, hu]) hbp, hs₂, hs₁]
    simp only [Option.bind_some, hu, Option.toList_some, List.cons_append, List.nil_append,
      List.head?_cons, List.drop_succ_cons, List.drop_zero]
    cases orr <;> simp only [Option.bind_none, Option.toList_none, List.nil_append, List.head?_cons,
      List.head?_nil, Option.toList_some, Option.toList_none, List.drop_succ_cons, List.drop_zero,
      List.nil_append] <;> rw [hr']

/-! ### The UIDs of a link -/

/-- The address of offset `o` of the UIDs of a link, read as an address of segment 2. -/
def uidAddr (o : Nat) : Std.U32 := ⟨BitVec.ofNat 32 (2 * 2^30 + o)⟩

theorem uidAddr_val {o : Nat} (ho : o < 2^30) : (uidAddr o).val = 2 * 2^30 + o := by
  show (BitVec.ofNat 32 (2 * 2^30 + o)).toNat = _
  rw [BitVec.toNat_ofNat]; omega

/-- The UID `u` is at offset `o` of `uids`, in the layout of the arena (`mem.rs`): it is held
    at the address `uidAddr o` of every memory whose segment 2 is `uids`. -/
def UidAt (uids : alloc.vec.Vec Std.U8) (o : Nat) (u : EntityUID) : Prop :=
  o < 2^30 ∧ Holds 2 (toBytes uids) (.prim (.entityUID u)) (toU32 (uidAddr o))

theorem segIs_li (st rq li wk : alloc.vec.Vec Std.U8) :
    SegIs (Mem.ofVecs st rq li wk) 2 (toBytes li) := by
  intro x hx
  simp only [Mem.seg, Mem.ofVecs]
  split_ifs <;> first | rfl | omega

theorem segOf_uidAddr (st rq li wk : alloc.vec.Vec Std.U8) {o : Nat} (ho : o < 2^30) :
    segOf st rq li wk (uidAddr o) = li := by
  simp only [segOf, uidAddr_val ho]
  split_ifs <;> first | rfl | omega

theorem UidAt.mcorr {uids : alloc.vec.Vec Std.U8} {o : Nat} {u : EntityUID} (h : UidAt uids o u)
    (st rq wk : alloc.vec.Vec Std.U8) :
    MCorr (Mem.ofVecs st rq uids wk) (.prim (.entityUID u)) (toU32 (uidAddr o)) :=
  h.2 _ (segIs_li st rq uids wk)

/-- A request variable holding a UID in a memory with empty literal and work segments is in the
    store or the request segment. -/
theorem uid_seg_lt {st rq : alloc.vec.Vec Std.U8} {a : Std.U32} {w : EntityUID}
    (h : MCorr (Mem.ofVecs st rq (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8))
      (.prim (.entityUID w)) (toU32 a)) : a.val / 2^30 < 2 := by
  simp only [MCorr, MUidAt, size_ofVecs] at h
  obtain ⟨-, hs, -⟩ := h
  by_contra hc
  have hseg : segOf st rq (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) a =
      alloc.vec.Vec.new Std.U8 := by
    simp only [segOf]; split_ifs <;> first | rfl | omega
  rw [hseg] at hs
  simp [alloc.vec.Vec.length, alloc.vec.Vec.new] at hs

theorem segOf_low {st rq li wk li' wk' : alloc.vec.Vec Std.U8} {a : Std.U32}
    (h : a.val / 2^30 < 2) : segOf st rq li wk a = segOf st rq li' wk' a := by
  simp only [segOf]; split_ifs <;> first | rfl | omega

/-! ### `test_holds` and `link_holds` -/

theorem test_none_iff {test : Std.U8} {T : SlotTest} (ht : test.val = testNat T) :
    test = links.TEST_NONE ↔ T = .none := by
  have h0 : links.TEST_NONE.val = 0 := by unfold links.TEST_NONE; rfl
  constructor
  · intro e; have := congrArg UScalar.val e; rw [ht, h0] at this
    cases T <;> simp_all [testNat]
  · rintro rfl; apply UScalar.eq_of_val_eq; rw [ht, h0]; rfl

theorem test_eq_iff {test : Std.U8} {T : SlotTest} (ht : test.val = testNat T) :
    test = links.TEST_EQ ↔ T = .eq := by
  have h1 : links.TEST_EQ.val = 1 := by unfold links.TEST_EQ; rfl
  constructor
  · intro e; have := congrArg UScalar.val e; rw [ht, h1] at this
    cases T <;> simp_all [testNat]
  · rintro rfl; apply UScalar.eq_of_val_eq; rw [ht, h1]; rfl

/-- **One slot test.** On the request variable at `a`, holding the UID `w` (in every memory whose
    store and request segments are `st` and `rq`), and the store of `es`, `test_holds` is
    `holdsE`, given the UID of the test at offset `o` of `uids`. -/
theorem test_holds_spec (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    (ents : E) (es : Entities) (st rq : alloc.vec.Vec Std.U8)
    (hS : ∀ li wk, StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (a : Std.U32) (w : EntityUID)
    (hw : ∀ li wk, MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID w)) (toU32 a))
    (tl el : Std.U32) (hk : LinksIndex.VarKeyAt st rq a tl el)
    (T : SlotTest) (test : Std.U8) (ht : test.val = testNat T)
    (uids : alloc.vec.Vec Std.U8) (o : Std.Usize) (U : Option EntityUID)
    (hU : T ≠ .none → ∃ u, U = some u ∧ UidAt uids o.val u) :
    links.test_holds EI st rq ents a tl el test uids o ⦃ b => b = holdsE es w T U ⦄ := by
  unfold links.test_holds
  by_cases hn : T = .none
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((test_none_iff ht).2 hn))]
    subst hn; simp [holdsE]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => hn ((test_none_iff ht).1 e)))]
  obtain ⟨u, rfl, hu⟩ := hU hn
  have ho : o.val < 2^30 := hu.1
  rw [seg_max_eq, Std.bind_ok]
  have hno : ¬ (o ≥ 1073741824#usize) := by scalar_tac
  simp only [hno, ↓reduceIte]
  have hlow := uid_seg_lt (hw _ _)
  step with seg_spec as ⟨s, hs⟩
  subst hs
  obtain ⟨oa, k1, i3, n1, hoff, hoa, hk1', hi3, hn1, hk1⟩ := LinksIndex.lens_key hplat hk
  rw [hoff, Std.bind_ok, hk1', Std.bind_ok]
  simp only [lift, Std.bind_ok]
  rw [hi3, Std.bind_ok, hn1, Std.bind_ok]
  have hseg : segOf st rq (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U8) a =
      segOf st rq uids (alloc.vec.Vec.new Std.U8) a := segOf_low hlow
  have hua : segOf st rq uids (alloc.vec.Vec.new Std.U8) (uidAddr o.val) = uids :=
    segOf_uidAddr _ _ _ _ ho
  have hou : o.val = (uidAddr o.val).val % 2^30 := by rw [uidAddr_val ho]; omega
  have hkb := uid_key_at st rq uids (alloc.vec.Vec.new Std.U8) hplat (uidAddr o.val) o u hou
    (hu.mcorr _ _ _)
  rw [hua] at hkb
  obtain ⟨⟨k2, n2⟩, hk2, hK2⟩ := of_spec hkb
  simp only [WP.uncurry'] at hK2
  rw [hk2, Std.bind_ok]
  simp only [uncurry_apply_pair]
  rw [LinksIndex.key_eq_uid_eq hk1 hk2]
  have heq := uid_eq_mcorr hplat st rq uids (alloc.vec.Vec.new Std.U8) a (uidAddr o.val) oa o w u
    hoa hou (hw _ _) (hu.mcorr _ _ _)
  rw [hua, ← hseg] at heq
  step with heq as ⟨b, hb⟩
  split
  · rename_i hbt
    have : w = u := by simpa using hb.mp hbt
    subst this
    simp only [WP.spec_ok]
    cases T with
    | none => exact absurd rfl hn
    | eq => simp [holdsE]
    | mem => simp [holdsE, inₑ]
  rename_i hbf
  have hne : w ≠ u := fun e => hbf (hb.mpr (by rw [e]))
  by_cases he : T = .eq
  · rw [ite_eq_left_of_eq_true _ _ (eq_true ((test_eq_iff ht).2 he))]
    subst he
    rw [WP.spec_ok]
    simp only [holdsE]
    exact (Bool.eq_false_iff.2 (fun h => hne (beq_iff_eq.1 h))).symm
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun e => he ((test_eq_iff ht).1 e)))]
  have hm : T = .mem := by
    cases T with
    | none => exact absurd rfl hn
    | eq => exact absurd rfl he
    | mem => rfl
  subst hm
  have hka := uid_key_at st rq uids (alloc.vec.Vec.new Std.U8) hplat a oa w hoa (hw _ _)
  rw [← hseg, hk1, WP.spec_ok] at hka
  simp only [WP.uncurry'] at hka
  rw [hseg] at hka
  obtain ⟨r, hent, hr⟩ := hS uids (alloc.vec.Vec.new Std.U8) a w _ k1 n1 (hw _ _) hka
  rw [← hseg] at hent
  rw [hent, Std.bind_ok]
  cases r with
  | none =>
    simp only [EntOpt] at hr
    rw [WP.spec_ok]
    simp only [holdsE]
    rw [inₑ_false_none hne hr]
  | some id =>
    obtain ⟨d, hd, hed⟩ := hr
    dsimp only
    have hK2' : KeyAt (segOf st rq uids (alloc.vec.Vec.new Std.U8) (uidAddr o.val)) k2 n2 u := by
      rw [hua]; exact hK2
    obtain ⟨b1, hanc, hb1⟩ := hed.ancestor u _ k2 n2 hK2'
    rw [hua] at hanc
    rw [hanc, WP.spec_ok]
    simp only [holdsE, inₑ_some hne hd]
    apply Bool.eq_iff_iff.mpr
    rw [Set.contains_prop_bool_equiv, hb1]

/-- The template `kt` of the links section is the compiled template `ct`: its slot test bytes. -/
def KTestR (kt : links.KTemplate) (ct : PTemplate) : Prop :=
  kt.ptest.val = testNat ct.ptest ∧ kt.rtest.val = testNat ct.rtest

/-- The link `kl` of the links section holds the UIDs of the row `l` of the template `t`: the
    UID of each slot test at its offset. -/
def KLinkR (kl : links.KLink) (t : PTemplate) (l : PLink) : Prop :=
  (t.ptest ≠ .none → ∃ u, puOf t l = some u ∧ UidAt kl.uids kl.principal.val u) ∧
  (t.rtest ≠ .none → ∃ u, ruOf t l = some u ∧ UidAt kl.uids kl.resource.val u)

/-- **The slot tests of a link.** `link_holds_key` on the key spans `vk` of the request's
    variables, the template `kt` and the link `kl` of the row `l` of `ct` is `linkHoldsE`. -/
theorem link_holds_key_spec (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E)
    (ents : E) (es : Entities) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (req : Request)
    (hS : ∀ li wk, StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (hp : ∀ li wk, MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.principal))
      (toU32 vars.principal))
    (hr : ∀ li wk, MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.resource))
      (toU32 vars.resource))
    (vk : links.VarKeys) (hvk : LinksIndex.VarKeysR st rq vars vk)
    {kt : links.KTemplate} {kl : links.KLink} {ct : PTemplate} {l : PLink}
    (ht : KTestR kt ct) (hl : KLinkR kl ct l) :
    links.link_holds_key EI st rq vars ents vk kt kl ⦃ b => b = linkHoldsE es req ct l ⦄ := by
  unfold links.link_holds_key
  apply WP.spec_bind (test_holds_spec hplat EI ents es st rq hS vars.principal req.principal hp
    vk.ptl vk.pel hvk.1 ct.ptest kt.ptest ht.1 kl.uids kl.principal (puOf ct l) hl.1)
  intro b hb
  subst hb
  unfold linkHoldsE
  split
  · rename_i h; rw [h, Bool.true_and]
    exact test_holds_spec hplat EI ents es st rq hS vars.resource req.resource hr
      vk.rtl vk.rel hvk.2 ct.rtest kt.rtest ht.2 kl.uids kl.resource (ruOf ct l) hl.2
  · rename_i h; simp only [Bool.not_eq_true] at h; simp [h]

/-- **The slot tests of a link.** `link_holds` on the template `kt` and the link `kl` of the
    row `l` of `ct` is `linkHoldsE`. -/
theorem link_holds_spec (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    (ents : E) (es : Entities) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars) (req : Request)
    (hS : ∀ li wk, StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (hp : ∀ li wk, MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.principal))
      (toU32 vars.principal))
    (hr : ∀ li wk, MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.resource))
      (toU32 vars.resource))
    {kt : links.KTemplate} {kl : links.KLink} {ct : PTemplate} {l : PLink}
    (ht : KTestR kt ct) (hl : KLinkR kl ct l) :
    links.link_holds EI st rq vars ents kt kl ⦃ b => b = linkHoldsE es req ct l ⦄ := by
  unfold links.link_holds
  apply WP.spec_bind (LinksIndex.var_keys_spec hplat st rq vars)
  intro vk hvk
  exact link_holds_key_spec hplat EI ents es st rq vars req hS hp hr vk hvk ht hl

/-- `link_holds_at` on the link `k` of `lk` and its template. -/
theorem link_holds_at_spec (hplat : System.Platform.numBits = 64) {E : Type}
    (EI : exec.Entities E) (ents : E) (es : Entities) (st rq : alloc.vec.Vec Std.U8)
    (vars : exec.Vars) (req : Request)
    (hS : ∀ li wk, StoreR (Mem.ofVecs st rq li wk) EI ents es)
    (hp : ∀ li wk, MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.principal))
      (toU32 vars.principal))
    (hr : ∀ li wk, MCorr (Mem.ofVecs st rq li wk) (.prim (.entityUID req.resource))
      (toU32 vars.resource))
    (vk : links.VarKeys) (hvk : LinksIndex.VarKeysR st rq vars vk)
    (lk : links.KLinks) (k : Std.Usize) (hk : k.val < lk.links.val.length)
    (ht : (lk.links.val[k.val]).tpl.val < lk.templates.val.length)
    {ct : PTemplate} {l : PLink}
    (hkt : KTestR (lk.templates.val[(lk.links.val[k.val]).tpl.val]) ct)
    (hkl : KLinkR (lk.links.val[k.val]) ct l) :
    links.link_holds_at EI st rq vars ents vk lk k ⦃ b => b = linkHoldsE es req ct l ⦄ := by
  unfold links.link_holds_at
  step as ⟨kl, hkl'⟩
  step as ⟨i, hi⟩
  have hi' : i.val = (lk.links.val[k.val]).tpl.val := by rw [hi, hkl', U32.cast_Usize_val_eq]
  step as ⟨kt, hkt'⟩
  subst hkl' hkt'
  simp only [hi'] at *
  exact link_holds_key_spec hplat EI ents es st rq vars req hS hp hr vk hvk hkt hkl

/-! ### `link_statuses` -/

/-- `1` if `b`, else `0`. -/
def flag (b : Bool) : Std.U8 := if b then 1#u8 else 0#u8

theorem flag_one (b : Bool) : flag b = 1#u8 ↔ b = true := by
  cases b <;> simp [flag]

/-- A link `i < k` of the template `t` holds (`tp i` is the template of the link `i`, `H i`
    whether it holds). -/
def anyHolds (H : Nat → Bool) (tp : Nat → Nat) (k t : Nat) : Bool :=
  (List.range k).any fun i => tp i == t && H i

theorem anyHolds_succ (H : Nat → Bool) (tp : Nat → Nat) (k t : Nat) :
    anyHolds H tp (k + 1) t = (anyHolds H tp k t || (tp k == t && H k)) := by
  simp [anyHolds, List.range_succ, List.any_append]

theorem anyHolds_of {H : Nat → Bool} {tp : Nat → Nat} {k i : Nat} (hi : i < k) (hh : H i = true) :
    anyHolds H tp k (tp i) = true := by
  simp only [anyHolds, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  exact ⟨i, hi, rfl, hh⟩

theorem index_mut_eq {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize) (h : i.val < v.val.length) :
    v.index_mut_usize i = ok (v.val[i.val], v.set i) := by
  simp [alloc.vec.Vec.index_mut_usize, alloc.vec.Vec.index_usize, h]

theorem resize_eq {α : Type} (l : List α) (n : Nat) (x : α) (h : l.length ≤ n) :
    l.resize n x = l ++ List.replicate (n - l.length) x := by
  simp [List.resize, List.take_of_length_le h]

theorem set_map_range {α : Type} (f : Nat → α) (N i : Nat) (v : α) :
    ((List.range N).map f).set i v = (List.range N).map (fun j => if j = i then v else f j) := by
  apply List.ext_getElem (by simp)
  intro j h1 h2
  simp only [List.getElem_set, List.getElem_map, List.getElem_range]
  by_cases h : i = j
  · subst h; simp
  · simp [h, Ne.symm h]

theorem getElem_map_range {α : Type} (f : Nat → α) (N i : Nat) (h : i < ((List.range N).map f).length) :
    ((List.range N).map f)[i] = f i := by
  simp

/-- The slots after the first pass over the links `0 .. k`: the slots `S` of the static
    policies, then whether each link holds, then whether each template is needed. -/
def F0 (S : List Std.U8) (H : Nat → Bool) (tp : Nat → Nat) (ns nl k j : Nat) : Std.U8 :=
  if j < ns then S[j]! else if j < ns + nl then flag (decide (j - ns < k) && H (j - ns))
  else flag (anyHolds H tp k (j - ns - nl))

/-- The value of the slot of the template `t` after the block runs: `B t` if it is needed. -/
def tval (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8) (nl t : Nat) : Std.U8 :=
  if anyHolds H tp nl t then B t else 0#u8

/-- The slots after the blocks of the templates `0 .. t` ran. -/
def F1 (S : List Std.U8) (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8) (ns nl t j : Nat) :
    Std.U8 :=
  if j < ns + nl then F0 S H tp ns nl nl j
  else if j - ns - nl < t then tval H tp B nl (j - ns - nl)
  else flag (anyHolds H tp nl (j - ns - nl))

/-- The slots after the third pass over the links `0 .. k`. -/
def F2 (S : List Std.U8) (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8) (ns nl k j : Nat) :
    Std.U8 :=
  if j < ns then S[j]!
  else if j < ns + nl then
    (if j - ns < k then (if H (j - ns) then tval H tp B nl (tp (j - ns)) else 0#u8)
     else flag (H (j - ns)))
  else tval H tp B nl (j - ns - nl)

section Loops
variable {E : Type} (EI : exec.Entities E) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
  (ents : E)

/-- The first pass: whether each link holds, and whether each template is needed. -/
theorem loop0_spec (dg : alloc.vec.Vec Std.U8) (ts : alloc.vec.Vec links.KTemplate)
    (ls : alloc.vec.Vec links.KLink) (fo : Option prog.Program) (vk : links.VarKeys)
    (ns nl base : Std.Usize) (nt : Nat) (hnl : nl.val = ls.val.length)
    (hbase : base.val = ns.val + nl.val) (hnt : nt = ts.val.length)
    (H : Nat → Bool) (tp : Nat → Nat)
    (htp : ∀ k (hk : k < ls.val.length), (ls.val[k]).tpl.val = tp k ∧ tp k < nt)
    (hH : ∀ k : Std.Usize, k.val < nl.val → links.link_holds_at EI st rq vars ents vk
      { digest := dg, templates := ts, links := ls, forbids := fo } k ⦃ b => b = H k.val ⦄)
    (S : List Std.U8) (hsz : ns.val + nl.val + nt ≤ Usize.max) :
    ∀ (m : Nat) (k : Std.Usize) (res : alloc.vec.Vec Std.U8), nl.val - k.val ≤ m → k.val ≤ nl.val →
      res.val = (List.range (ns.val + nl.val + nt)).map (F0 S H tp ns.val nl.val k.val) →
      links.link_statuses_loop EI dg ts ls fo st rq vars ents res ns nl base vk k ⦃ res' =>
        res'.val = (List.range (ns.val + nl.val + nt)).map (F0 S H tp ns.val nl.val nl.val) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k res hm hk hres
    have hkn : k.val = nl.val := by omega
    rw [links.link_statuses_loop]
    have : ¬ (k < nl) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [hres, hkn]
  | succ m ih =>
    intro k res hm hk hres
    rw [links.link_statuses_loop]
    by_cases hlt : k < nl
    swap
    · have hkn : k.val = nl.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [hres, hkn]
    simp only [hlt, ↓reduceIte]
    have hkl : k.val < ls.val.length := by scalar_tac
    obtain ⟨htk, htn⟩ := htp k.val hkl
    have hlen : res.val.length = ns.val + nl.val + nt := by rw [hres]; simp
    step as ⟨kl, hkl'⟩
    step as ⟨t, ht⟩
    have ht' : t.val = tp k.val := by rw [ht, hkl', U32.cast_Usize_val_eq, htk]
    step with hH k (by scalar_tac) as ⟨b, hb⟩
    subst hb
    have hnext : ∀ (res1 : alloc.vec.Vec Std.U8),
        res1.val = (List.range (ns.val + nl.val + nt)).map (F0 S H tp ns.val nl.val (k.val + 1)) →
        (do
          let k2 ← k + 1#usize
          links.link_statuses_loop EI dg ts ls fo st rq vars ents res1 ns nl base vk k2) ⦃ res' =>
        res'.val = (List.range (ns.val + nl.val + nt)).map (F0 S H tp ns.val nl.val nl.val) ⦄ := by
      intro res1 hres1
      step as ⟨k2, hk2⟩
      exact ih k2 res1 (by scalar_tac) (by scalar_tac) (by rw [hres1, hk2])
    split
    · rename_i hh
      step as ⟨i, hi⟩
      rw [index_mut_eq res i (by rw [hlen]; omega), Std.bind_ok]
      simp only [uncurry_apply_pair]
      step as ⟨i1, hi1⟩
      rw [index_mut_eq _ i1 (by simp [alloc.vec.Vec.set_val_eq, hlen]; omega), Std.bind_ok]
      simp only [uncurry_apply_pair, Std.bind_ok]
      apply hnext
      simp only [alloc.vec.Vec.set_val_eq, hres, set_map_range]
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      simp only [F0, anyHolds_succ, hi, hi1, hbase, ht', hh]
      by_cases h1 : j = ns.val + nl.val + tp k.val
      · subst h1
        have a1 : ¬ (ns.val + nl.val + tp k.val < ns.val) := by omega
        have a2 : ¬ (ns.val + nl.val + tp k.val < ns.val + nl.val) := by omega
        have a3 : ns.val + nl.val + tp k.val - ns.val - nl.val = tp k.val := by omega
        simp [a1, a2, a3, flag, hh]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : j = ns.val + k.val
        · subst h2
          have a1 : ¬ (ns.val + k.val < ns.val) := by omega
          have a2 : ns.val + k.val < ns.val + nl.val := by omega
          have a3 : ns.val + k.val - ns.val = k.val := by omega
          simp [a1, a2, a3, flag, hh]
        · simp only [h2, ↓reduceIte]
          split_ifs with a1 a2
          · rfl
          · have e : decide (j - ns.val < k.val + 1) = decide (j - ns.val < k.val) := by
              simp only [decide_eq_decide]; omega
            rw [e]
          · have e : (tp k.val == j - ns.val - nl.val) = false := by
              simp only [beq_eq_false_iff_ne]; omega
            rw [e]; simp
    · rename_i hh
      simp only [Bool.not_eq_true] at hh
      simp only [Std.bind_ok]
      apply hnext
      rw [hres]
      apply List.map_congr_left
      intro j hj
      simp only [F0, anyHolds_succ, hh, Bool.and_false, Bool.or_false]
      split_ifs with h1 h2
      · rfl
      · congr 1
        by_cases h3 : j - ns.val = k.val
        · rw [h3, hh]; simp
        · have e : decide (j - ns.val < k.val + 1) = decide (j - ns.val < k.val) := by
            simp only [decide_eq_decide]; omega
          rw [e]
      · rfl

/-- The third pass: each link that holds gets the value of its template's slot. -/
theorem loop2_spec (lk : links.KLinks) (ls : alloc.vec.Vec links.KLink) (hls : lk.links = ls)
    (ns nl base : Std.Usize) (nt : Nat)
    (hnl : nl.val = ls.val.length) (hbase : base.val = ns.val + nl.val)
    (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8)
    (htp : ∀ k (hk : k < ls.val.length), (ls.val[k]).tpl.val = tp k ∧ tp k < nt)
    (S : List Std.U8) (hsz : ns.val + nl.val + nt ≤ Usize.max) :
    ∀ (m : Nat) (k : Std.Usize) (res : alloc.vec.Vec Std.U8), nl.val - k.val ≤ m → k.val ≤ nl.val →
      res.val = (List.range (ns.val + nl.val + nt)).map (F2 S H tp B ns.val nl.val k.val) →
      links.statuses_end_loop0_loop0 lk res ns nl base k ⦃ res' =>
        res'.val = (List.range (ns.val + nl.val + nt)).map (F2 S H tp B ns.val nl.val nl.val) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro k res hm hk hres
    have hkn : k.val = nl.val := by omega
    rw [links.statuses_end_loop0_loop0]; simp only [hls]
    have : ¬ (k < nl) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [hres, hkn]
  | succ m ih =>
    intro k res hm hk hres
    rw [links.statuses_end_loop0_loop0]; simp only [hls]
    by_cases hlt : k < nl
    swap
    · have hkn : k.val = nl.val := by scalar_tac
      simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [hres, hkn]
    simp only [hlt, ↓reduceIte]
    have hkl : k.val < ls.val.length := by scalar_tac
    obtain ⟨htk, htn⟩ := htp k.val hkl
    have hlen : res.val.length = ns.val + nl.val + nt := by rw [hres]; simp
    have hnext : ∀ (res1 : alloc.vec.Vec Std.U8),
        res1.val = (List.range (ns.val + nl.val + nt)).map (F2 S H tp B ns.val nl.val (k.val + 1)) →
        (do
          let k1 ← k + 1#usize
          links.statuses_end_loop0_loop0 lk res1 ns nl base k1) ⦃ res' =>
        res'.val = (List.range (ns.val + nl.val + nt)).map (F2 S H tp B ns.val nl.val nl.val) ⦄ := by
      intro res1 hres1
      step as ⟨k2, hk2⟩
      exact ih k2 res1 (by scalar_tac) (by scalar_tac) (by rw [hres1, hk2])
    step as ⟨i, hi⟩
    step with Authz.zero8_spec res i base (by scalar_tac)
      (by simp only [alloc.vec.Vec.length]; omega) as ⟨b, hb⟩
    split
    · -- Eight links that do not hold: their slots stay 0, as the third pass leaves them.
      rename_i hbt
      obtain ⟨h8, hz⟩ := hb hbt
      step as ⟨k8, hk8⟩
      apply ih k8 res (by scalar_tac) (by scalar_tac)
      rw [hres]
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      by_cases hjr : ns.val + k.val ≤ j ∧ j < ns.val + k.val + 8
      · have hz' := hz (j - (ns.val + k.val)) (by omega)
        have e : i.val + (j - (ns.val + k.val)) = j := by omega
        rw [e, hres, getElem!_pos _ _ (by simp; omega)] at hz'
        simp only [List.getElem_map, List.getElem_range, F2] at hz'
        have a1 : ¬ (j < ns.val) := by omega
        have a2 : j < ns.val + nl.val := by omega
        have a3 : ¬ (j - ns.val < k.val) := by omega
        have a4 : j - ns.val < k8.val := by omega
        simp only [a1, a2, a3, ↓reduceIte] at hz'
        have hH : H (j - ns.val) = false := by
          cases h : H (j - ns.val)
          · rfl
          · simp [h, flag] at hz'
        simp [F2, a1, a2, a3, a4, hH, flag]
      · simp only [F2]
        split_ifs <;> first | rfl | omega
    step as ⟨i1, hi1⟩
    have hv : i1 = flag (H k.val) := by
      rw [hi1]; simp only [hres, getElem_map_range, F2, hi]
      have a1 : ¬ (ns.val + k.val < ns.val) := by omega
      have a2 : ns.val + k.val < ns.val + nl.val := by omega
      have a3 : ns.val + k.val - ns.val = k.val := by omega
      simp [a1, a2, a3]
    split
    · rename_i h1
      have hh : H k.val = true := (flag_one _).1 (hv ▸ h1)
      step as ⟨kl, hkl'⟩
      step as ⟨i2, hi2⟩
      have hi2' : i2.val = tp k.val := by rw [hi2, hkl', U32.cast_Usize_val_eq, htk]
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      rw [index_mut_eq res i (by rw [hlen]; omega), Std.bind_ok]
      simp only [uncurry_apply_pair, Std.bind_ok]
      apply hnext
      simp only [alloc.vec.Vec.set_val_eq, hres, set_map_range]
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      by_cases h2 : j = ns.val + k.val
      · subst h2
        simp only [hi, ↓reduceIte, hi4, hres, getElem_map_range, F2, hi3, hi2', hbase]
        have a1 : ¬ (ns.val + k.val < ns.val) := by omega
        have a2 : ns.val + k.val < ns.val + nl.val := by omega
        have a3 : ns.val + k.val - ns.val = k.val := by omega
        have a4 : ¬ (ns.val + nl.val + tp k.val < ns.val) := by omega
        have a5 : ¬ (ns.val + nl.val + tp k.val < ns.val + nl.val) := by omega
        have a6 : ns.val + nl.val + tp k.val - ns.val - nl.val = tp k.val := by omega
        simp [a1, a2, a3, a4, a5, a6, hh]
      · simp only [hi, h2, ↓reduceIte, F2]
        split_ifs with a1 a2 a3 a4 <;> first | rfl | omega
    · rename_i h1
      have hh : H k.val = false := by
        cases h : H k.val
        · rfl
        · exact absurd (hv.trans ((flag_one _).2 h)) h1
      simp only [Std.bind_ok]
      apply hnext
      rw [hres]
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      by_cases h2 : j = ns.val + k.val
      · subst h2
        have a1 : ¬ (ns.val + k.val < ns.val) := by omega
        have a2 : ns.val + k.val < ns.val + nl.val := by omega
        have a3 : ns.val + k.val - ns.val = k.val := by omega
        simp [F2, a1, a2, a3, hh, flag]
      · simp only [F2]
        split_ifs <;> first | rfl | omega

/-- The second pass: the block of each needed template runs, its slot gets its value. -/
theorem loop1_spec (lk : links.KLinks) (ts : alloc.vec.Vec links.KTemplate)
    (ls : alloc.vec.Vec links.KLink) (hts : lk.templates = ts) (hls : lk.links = ls)
    (ns nl nt base : Std.Usize) (hnl : nl.val = ls.val.length)
    (hbase : base.val = ns.val + nl.val) (hnt : nt.val = ts.val.length)
    (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8)
    (htp : ∀ k (hk : k < ls.val.length), (ls.val[k]).tpl.val = tp k ∧ tp k < nt.val)
    (hB : ∀ t (ht : t < ts.val.length), anyHolds H tp nl.val t = true →
      Authz.FullProgOK EI (ts.val[t]).prog st rq vars ents 1#usize #[toU8 (B t)])
    (S : List Std.U8) (hS : S.length = ns.val) (hsz : ns.val + nl.val + nt.val ≤ Usize.max) :
    ∀ (m : Nat) (t : Std.Usize) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8), nt.val - t.val ≤ m → t.val ≤ nt.val →
      res.val = (List.range (ns.val + nl.val + nt.val)).map (F1 S H tp B ns.val nl.val t.val) →
      links.statuses_end_loop0 EI lk st rq vars ents wk stack refs fields res tres ns nl nt base t
        ⦃ out => (out.1 = .Ok () ∧ out.2.2.2.2.2.1.val =
            S ++ (List.range nl.val).map (fun k => if H k then B (tp k) else 0#u8)) ∨
          out.1 = .Err .OutOfMemory ⦄ := by
  have hdone : ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8),
      res.val = (List.range (ns.val + nl.val + nt.val)).map (F1 S H tp B ns.val nl.val nt.val) →
      (do
        let res1 ← links.statuses_end_loop0_loop0 lk res ns nl base 0#usize
        let res2 ← alloc.vec.Vec.truncate alloc.alloc.Global res1 base
        ok ((core.result.Result.Ok () : core.result.Result Unit exec.VmFailure), wk, stack, refs,
          fields, res2, tres)) ⦃ out =>
        (out.1 = .Ok () ∧ out.2.2.2.2.2.1.val =
            S ++ (List.range nl.val).map (fun k => if H k then B (tp k) else 0#u8)) ∨
          out.1 = .Err .OutOfMemory ⦄ := by
    intro wk stack refs fields res tres hres
    apply WP.spec_bind (loop2_spec lk ls hls ns nl base nt.val hnl hbase H tp B htp S hsz _ 0#usize res
      (Nat.le_refl _) (by simp) (by
        rw [hres]
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_range] at hj
        have h0 : (0#usize : Std.Usize).val = 0 := rfl
        simp only [F1, F2, F0, h0]
        split_ifs <;> first | rfl | omega |
          (simp only [decide_eq_true (show j - ns.val < nl.val by omega), Bool.true_and])))
    intro res1 hres1
    step as ⟨res2, hres2⟩
    left
    rw [hres2, hres1, hbase]
    apply List.ext_getElem
    · simp [hS]
    intro j h1 h2
    simp only [List.length_take, List.length_map, List.length_range] at h1
    rw [List.getElem_take, getElem_map_range]
    simp only [F2]
    by_cases hj : j < ns.val
    · simp only [hj, ↓reduceIte]
      rw [List.getElem_append_left (by omega), getElem!_pos S j (by omega)]
    · simp only [hj, ↓reduceIte]
      have hj2 : j < ns.val + nl.val := by omega
      simp only [hj2, ↓reduceIte]
      have hj3 : j - ns.val < nl.val := by omega
      simp only [hj3, ↓reduceIte]
      rw [List.getElem_append_right (by omega)]
      simp only [List.getElem_map, List.getElem_range, hS]
      split
      · rename_i hh
        have hk : j - ns.val < ls.val.length := by omega
        simp only [tval, anyHolds_of (tp := tp) hj3 hh, ↓reduceIte]
      · rfl
  intro m
  induction m with
  | zero =>
    intro t wk stack refs fields res tres hm ht hres
    have htn : t.val = nt.val := by omega
    rw [links.statuses_end_loop0]; simp only [hts]
    have : ¬ (t < nt) := by scalar_tac
    simp only [this, ↓reduceIte]
    exact hdone wk stack refs fields res tres (by rw [hres, htn])
  | succ m ih =>
    intro t wk stack refs fields res tres hm ht hres
    rw [links.statuses_end_loop0]; simp only [hts]
    by_cases hlt : t < nt
    swap
    · have htn : t.val = nt.val := by scalar_tac
      simp only [hlt, ↓reduceIte]
      exact hdone wk stack refs fields res tres (by rw [hres, htn])
    simp only [hlt, ↓reduceIte]
    have hlen : res.val.length = ns.val + nl.val + nt.val := by rw [hres]; simp
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    have hv : i1 = flag (anyHolds H tp nl.val t.val) := by
      rw [hi1]; simp only [hres, getElem_map_range, F1, hi, hbase]
      have a1 : ¬ (ns.val + nl.val + t.val < ns.val + nl.val) := by omega
      have a2 : ns.val + nl.val + t.val - ns.val - nl.val = t.val := by omega
      simp [a1, a2]
    split
    · rename_i h1
      have hneed : anyHolds H tp nl.val t.val = true := (flag_one _).1 (hv ▸ h1)
      step as ⟨kt, hkt⟩
      subst hkt
      apply WP.spec_bind (hB t.val (by scalar_tac) hneed wk stack refs fields tres)
      rintro ⟨r, wk1, stack1, refs1, fields1, tres1⟩ h
      rcases h with ⟨hr, hst⟩ | hoom
      · simp only at hr; subst hr
        simp only [ProgRun.ResR] at hst
        have htres : tres1.val = [B t.val] := map_toU8_inj (by rw [hst]; rfl)
        simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
        have hidx : tres1.index_usize 0#usize = ok (B t.val) := by
          simp [alloc.vec.Vec.index_usize, htres]
        rw [hidx, Std.bind_ok, index_mut_eq res i (by rw [hlen]; scalar_tac), Std.bind_ok]
        simp only [uncurry_apply_pair]
        step as ⟨t1, ht1⟩
        apply ih t1 wk1 stack1 refs1 fields1 _ tres1 (by scalar_tac) (by scalar_tac)
        simp only [alloc.vec.Vec.set_val_eq, hres, set_map_range]
        apply List.map_congr_left
        intro j hj
        simp only [List.mem_range] at hj
        simp only [hi, hbase, ht1, F1]
        by_cases h2 : j = ns.val + nl.val + t.val
        · subst h2
          have a1 : ¬ (ns.val + nl.val + t.val < ns.val + nl.val) := by omega
          have a2 : ns.val + nl.val + t.val - ns.val - nl.val = t.val := by omega
          simp [a1, a2, tval, hneed]
        · simp only [h2, ↓reduceIte]
          split_ifs <;> first | rfl | omega
      · simp only at hoom; subst hoom
        simp [core.result.Result.Insts.CoreOpsTry.branch,
          core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
          core.convert.FromSame.from]
    · rename_i h1
      have hneed : anyHolds H tp nl.val t.val = false := by
        cases h : anyHolds H tp nl.val t.val
        · rfl
        · exact absurd (hv.trans ((flag_one _).2 h)) h1
      step as ⟨t1, ht1⟩
      apply ih t1 wk stack refs fields res tres (by scalar_tac) (by scalar_tac)
      rw [hres, ht1]
      apply List.map_congr_left
      intro j hj
      simp only [List.mem_range] at hj
      by_cases h2 : j = ns.val + nl.val + t.val
      · subst h2
        have a1 : ¬ (ns.val + nl.val + t.val < ns.val + nl.val) := by omega
        have a2 : ns.val + nl.val + t.val - ns.val - nl.val = t.val := by omega
        simp [F1, a1, a2, tval, hneed, flag]
      · simp only [F1]
        split_ifs <;> first | rfl | omega

/-- `anyHolds` reads `H` only on the links below `k` of the template `t`. -/
theorem anyHolds_congr {H1 H2 : Nat → Bool} {tp : Nat → Nat} {k t : Nat}
    (h : ∀ i, i < k → tp i = t → H1 i = H2 i) : anyHolds H1 tp k t = anyHolds H2 tp k t := by
  apply Bool.eq_iff_iff.2
  simp only [anyHolds, List.any_eq_true, List.mem_range, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, hi, h1, (h i hi h1) ▸ h2⟩
  · rintro ⟨i, hi, h1, h2⟩; exact ⟨i, hi, h1, (h i hi h1).symm ▸ h2⟩

/-- `F0` after the first pass reads `H` only on the links. -/
theorem F0_congr (S : List Std.U8) {H1 H2 : Nat → Bool} (tp : Nat → Nat) (ns nl N : Nat)
    (h : ∀ k, k < nl → H1 k = H2 k) :
    (List.range N).map (F0 S H1 tp ns nl nl) = (List.range N).map (F0 S H2 tp ns nl nl) := by
  apply List.map_congr_left
  intro j _
  simp only [F0]
  split_ifs with h1 h2
  · rfl
  · rw [h (j - ns) (by omega)]
  · rw [anyHolds_congr (fun i hi _ => h i hi)]

/-- Marking the link `x`, which holds, and its template: the slots of the first pass with the
    marked links `M` and `x`. -/
theorem F0_mark (S : List Std.U8) (H : Nat → Bool) (tp : Nat → Nat) (ns nl nt x : Nat)
    (hx : x < nl) (hhx : H x = true) (htx : tp x < nt) (M : Nat → Bool) :
    (((List.range (ns + nl + nt)).map (F0 S (fun k => M k && H k) tp ns nl nl)).set (ns + x)
      1#u8).set (ns + nl + tp x) 1#u8 =
    (List.range (ns + nl + nt)).map (F0 S (fun k => (M k || k == x) && H k) tp ns nl nl) := by
  rw [set_map_range, set_map_range]
  apply List.map_congr_left
  intro j hj
  simp only [List.mem_range] at hj
  by_cases h1 : j = ns + nl + tp x
  · subst h1
    have a1 : ¬ (ns + nl + tp x < ns) := by omega
    have a2 : ¬ (ns + nl + tp x < ns + nl) := by omega
    have a3 : ns + nl + tp x - ns - nl = tp x := by omega
    have e : anyHolds (fun k => (M k || k == x) && H k) tp nl (tp x) = true :=
      anyHolds_of (H := fun k => (M k || k == x) && H k) hx (by simp [hhx])
    simp [F0, a1, a2, a3, e, flag]
  · simp only [h1, ↓reduceIte]
    by_cases h2 : j = ns + x
    · subst h2
      have a1 : ¬ (ns + x < ns) := by omega
      have a2 : ns + x < ns + nl := by omega
      have a3 : ns + x - ns = x := by omega
      simp [F0, a1, a2, a3, hx, hhx, flag]
    · simp only [h2, ↓reduceIte, F0]
      split_ifs with b1 b2
      · rfl
      · have : (j - ns == x) = false := by simp only [beq_eq_false_iff_ne]; omega
        simp [this]
      · congr 1
        apply anyHolds_congr
        intro i hi hti
        have : (i == x) = false := by
          simp only [beq_eq_false_iff_ne]; intro e; subst e; omega
        simp [this]

/-- `k` is one of the entries of `list`. -/
def InL (list : alloc.vec.Vec Std.Usize) (k : Nat) : Prop := ∃ x ∈ list.val, x.val = k

/-- The entries of `list` from `i` hold the link `k`. -/
def sufL (list : alloc.vec.Vec Std.Usize) (i k : Nat) : Bool :=
  (list.val.drop i).any fun x => x.val == k

theorem sufL_cons (list : alloc.vec.Vec Std.Usize) (i k : Nat) (hi : i < list.val.length) :
    sufL list i k = ((list.val[i]).val == k || sufL list (i + 1) k) := by
  simp only [sufL]
  rw [List.drop_eq_getElem_cons hi, List.any_cons]

theorem sufL_end (list : alloc.vec.Vec Std.Usize) (i k : Nat) (hi : list.val.length ≤ i) :
    sufL list i k = false := by
  simp [sufL, List.drop_of_length_le hi]

theorem sufL_zero (list : alloc.vec.Vec Std.Usize) (k : Nat) :
    sufL list 0 k = true ↔ InL list k := by
  simp only [sufL, List.drop_zero, List.any_eq_true, beq_iff_eq, InL]

/-- The loop of `mark_list` from the entry `i` of `list`, after the links `M` were marked: it
    marks, in addition, the links of the entries from `i` that hold. -/
theorem mark_list_loop_spec (dg : alloc.vec.Vec Std.U8) (ts : alloc.vec.Vec links.KTemplate)
    (ls : alloc.vec.Vec links.KLink) (fo : Option prog.Program) (vk : links.VarKeys)
    (list : alloc.vec.Vec Std.Usize) (n nl ns base : Std.Usize) (nt : Nat)
    (hn : n.val = list.val.length) (hnl : nl.val = ls.val.length)
    (hbase : base.val = ns.val + nl.val) (hnt : nt = ts.val.length)
    (H : Nat → Bool) (tp : Nat → Nat)
    (htp : ∀ k (hk : k < ls.val.length), (ls.val[k]).tpl.val = tp k ∧ tp k < nt)
    (hH : ∀ k : Std.Usize, k.val < nl.val → links.link_holds_at EI st rq vars ents vk
      { digest := dg, templates := ts, links := ls, forbids := fo } k ⦃ b => b = H k.val ⦄)
    (S : List Std.U8) (hsz : ns.val + nl.val + nt ≤ Usize.max) :
    ∀ (m : Nat) (i : Std.Usize) (M : Nat → Bool) (res : alloc.vec.Vec Std.U8),
      n.val - i.val ≤ m → i.val ≤ n.val →
      res.val = (List.range (ns.val + nl.val + nt)).map
        (F0 S (fun k => M k && H k) tp ns.val nl.val nl.val) →
      links.mark_list_loop EI dg ts ls fo list st rq vars ents vk res ns base n nl i ⦃ res' =>
        res'.val = (List.range (ns.val + nl.val + nt)).map
          (F0 S (fun k => (M k || (decide (k < nl.val) && sufL list i.val k)) && H k) tp
            ns.val nl.val nl.val) ⦄ := by
  have hend : ∀ (i : Std.Usize) (M : Nat → Bool), n.val ≤ i.val →
      (fun k => (M k || (decide (k < nl.val) && sufL list i.val k)) && H k) =
        (fun k => M k && H k) := by
    intro i M hi
    funext k
    rw [sufL_end list i.val k (by omega)]
    simp
  intro m
  induction m with
  | zero =>
    intro i M res hm hi hres
    rw [links.mark_list_loop]
    have : ¬ (i < n) := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    rw [hend i M (by omega), hres]
  | succ m ih =>
    intro i M res hm hi hres
    rw [links.mark_list_loop]
    by_cases hlt : i < n
    swap
    · simp only [hlt, ↓reduceIte, WP.spec_ok]
      rw [hend i M (by scalar_tac), hres]
    simp only [hlt, ↓reduceIte]
    have hil : i.val < list.val.length := by scalar_tac
    have hlen : res.val.length = ns.val + nl.val + nt := by rw [hres]; simp
    step with alloc.vec.Vec.index_usize_spec list i hil as ⟨x, hx⟩
    -- the marks after the entry `i`, from the marks `M1` after it
    have hcont : ∀ (M1 : Nat → Bool) (res1 : alloc.vec.Vec Std.U8),
        res1.val = (List.range (ns.val + nl.val + nt)).map
          (F0 S (fun k => M1 k && H k) tp ns.val nl.val nl.val) →
        (fun k => (M1 k || (decide (k < nl.val) && sufL list (i.val + 1) k)) && H k) =
          (fun k => (M k || (decide (k < nl.val) && sufL list i.val k)) && H k) →
        (do
          let i1 ← i + 1#usize
          links.mark_list_loop EI dg ts ls fo list st rq vars ents vk res1 ns base n nl i1)
          ⦃ res' => res'.val = (List.range (ns.val + nl.val + nt)).map
            (F0 S (fun k => (M k || (decide (k < nl.val) && sufL list i.val k)) && H k) tp
              ns.val nl.val nl.val) ⦄ := by
      intro M1 res1 hres1 hfun
      step as ⟨i1, hi1⟩
      have := ih i1 M1 res1 (by scalar_tac) (by scalar_tac) hres1
      rw [hi1] at this
      rw [← hfun]
      exact this
    have hsuf : ∀ k, sufL list i.val k = (x.val == k || sufL list (i.val + 1) k) := by
      intro k; rw [sufL_cons list i.val k hil, hx]
    split
    · rename_i hxl
      have hxl' : x.val < ls.val.length := by scalar_tac
      obtain ⟨htk, htn⟩ := htp x.val hxl'
      step with alloc.vec.Vec.index_usize_spec ls x hxl' as ⟨kl, hkl⟩
      step as ⟨t, ht⟩
      have ht' : t.val = tp x.val := by rw [ht, hkl, U32.cast_Usize_val_eq, htk]
      step with hH x (by scalar_tac) as ⟨b, hb⟩
      subst hb
      have hfun : (fun k => ((M k || k == x.val) || (decide (k < nl.val) &&
            sufL list (i.val + 1) k)) && H k) =
          (fun k => (M k || (decide (k < nl.val) && sufL list i.val k)) && H k) := by
        funext k
        rw [hsuf k]
        by_cases hk : k = x.val
        · subst hk; simp [show x.val < nl.val by scalar_tac]
        · have e1 : (x.val == k) = false := by simp only [beq_eq_false_iff_ne]; omega
          have e2 : (k == x.val) = false := by simp only [beq_eq_false_iff_ne]; omega
          simp [e1, e2]
      split
      · rename_i hh
        step as ⟨i1, hi1⟩
        rw [index_mut_eq res i1 (by rw [hlen]; scalar_tac), Std.bind_ok]
        simp only [uncurry_apply_pair]
        step as ⟨i2, hi2⟩
        rw [index_mut_eq _ i2 (by simp [alloc.vec.Vec.set_val_eq, hlen]; scalar_tac), Std.bind_ok]
        simp only [uncurry_apply_pair, Std.bind_ok]
        apply hcont (fun k => M k || k == x.val) _ _ hfun
        simp only [alloc.vec.Vec.set_val_eq, hres]
        rw [hi1, hi2, hbase, ht']
        exact F0_mark S H tp ns.val nl.val nt x.val (by scalar_tac) hh htn M
      · rename_i hh
        simp only [Bool.not_eq_true] at hh
        simp only [Std.bind_ok]
        apply hcont (fun k => M k || k == x.val) _ _ hfun
        rw [hres]
        congr 2
        funext k
        by_cases hk : k = x.val
        · subst hk; simp [hh]
        · have : (k == x.val) = false := by simp only [beq_eq_false_iff_ne]; omega
          simp [this]
    · rename_i hxl
      simp only [Std.bind_ok]
      apply hcont M _ hres
      funext k
      rw [hsuf k]
      by_cases hk : x.val = k
      · subst hk
        have : ¬ (x.val < nl.val) := by scalar_tac
        simp [this]
      · have : (x.val == k) = false := by simp only [beq_eq_false_iff_ne]; omega
        simp [this]

/-- **`mark_list`**: the loop from the first entry of `list`. -/
theorem mark_list_spec (lk : links.KLinks) (vk : links.VarKeys) (list : alloc.vec.Vec Std.Usize)
    (ns base : Std.Usize) (hbase : base.val = ns.val + lk.links.val.length)
    (H : Nat → Bool) (tp : Nat → Nat)
    (htp : ∀ k (hk : k < lk.links.val.length),
      (lk.links.val[k]).tpl.val = tp k ∧ tp k < lk.templates.val.length)
    (hH : ∀ k : Std.Usize, k.val < lk.links.val.length →
      links.link_holds_at EI st rq vars ents vk lk k ⦃ b => b = H k.val ⦄)
    (S : List Std.U8)
    (hsz : ns.val + lk.links.val.length + lk.templates.val.length ≤ Usize.max)
    (M : Nat → Bool) (res : alloc.vec.Vec Std.U8)
    (hres : res.val = (List.range (ns.val + lk.links.val.length + lk.templates.val.length)).map
      (F0 S (fun k => M k && H k) tp ns.val lk.links.val.length lk.links.val.length)) :
    links.mark_list EI lk list st rq vars ents vk res ns base ⦃ res' =>
      res'.val = (List.range (ns.val + lk.links.val.length + lk.templates.val.length)).map
        (F0 S (fun k => (M k || (decide (k < lk.links.val.length) && sufL list 0 k)) && H k) tp
          ns.val lk.links.val.length lk.links.val.length) ⦄ := by
  obtain ⟨dg, ts, ls, fo⟩ := lk
  simp only at hbase htp hH hsz hres ⊢
  unfold links.mark_list
  simp only
  have hnl : (alloc.vec.Vec.len ls).val = ls.val.length := by simp
  have := mark_list_loop_spec EI st rq vars ents dg ts ls fo vk list (alloc.vec.Vec.len list)
    (alloc.vec.Vec.len ls) ns base ts.val.length (by simp) hnl (by rw [hnl]; exact hbase) rfl H tp
    htp (fun k hk => hH k (by rw [← hnl]; exact hk)) S (by rw [hnl]; exact hsz) _ 0#usize M res
    (Nat.le_refl _) (by simp) (by rw [hnl]; exact hres)
  apply WP.spec_mono this
  intro r hr
  rw [hnl] at hr
  have h0 : (0#usize : Std.Usize).val = 0 := rfl
  rw [h0] at hr
  exact hr

/-- **`mark_index`**: with the index `ix` of `lk` (`IndexOK`), the first pass on the lists of
    the request's buckets and `ix.rest` leaves the slots of the first pass over all links: every
    link that holds is in one of the lists (`LinksIndex.holds_in_index`). -/
theorem mark_index_spec (hplat : System.Platform.numBits = 64) (lk : links.KLinks)
    (ix : links.KLinkIndex) (hix : LinksIndex.IndexOK lk ix) (vk : links.VarKeys)
    (hvk : LinksIndex.VarKeysR st rq vars vk) (ns base : Std.Usize)
    (hbase : base.val = ns.val + lk.links.val.length)
    (H : Nat → Bool) (tp : Nat → Nat)
    (htp : ∀ k (hk : k < lk.links.val.length),
      (lk.links.val[k]).tpl.val = tp k ∧ tp k < lk.templates.val.length)
    (hH : ∀ k : Std.Usize, k.val < lk.links.val.length →
      links.link_holds_at EI st rq vars ents vk lk k ⦃ b => b = H k.val ⦄)
    (S : List Std.U8)
    (hsz : ns.val + lk.links.val.length + lk.templates.val.length ≤ Usize.max)
    (res : alloc.vec.Vec Std.U8)
    (hres : res.val = (List.range (ns.val + lk.links.val.length + lk.templates.val.length)).map
      (F0 S (fun k => false && H k) tp ns.val lk.links.val.length lk.links.val.length)) :
    links.mark_index EI lk ix st rq vars ents vk res ns base ⦃ out => out.1 = .Ok () ∧
      out.2.val = (List.range (ns.val + lk.links.val.length + lk.templates.val.length)).map
        (F0 S H tp ns.val lk.links.val.length lk.links.val.length) ⦄ := by
  have hm := usize_max_of hplat
  have hbd : ∀ k, k < lk.links.val.length → k < 2^UScalarTy.Usize.numBits := by
    intro k hk
    have h2 := lk.links.property
    have e : (2:Nat)^UScalarTy.Usize.numBits = 2^64 := by simp [UScalarTy.numBits, hplat]
    rw [e]
    have : lk.links.val.length ≤ Usize.max := h2
    omega
  have hhold : ∀ k (hk : k < lk.links.val.length), H k = true →
      links.link_holds_at EI st rq vars ents vk lk (UScalar.ofNatCore k (hbd k hk)) = ok true := by
    intro k hk hh
    obtain ⟨b, hb, hb2⟩ := of_spec (hH (UScalar.ofNatCore k (hbd k hk))
      (by rw [UScalar.ofNatCore_val_eq]; exact hk))
    rw [hb, hb2, UScalar.ofNatCore_val_eq, hh]
  obtain ⟨hne1, hne2, hne3, hplc⟩ := hix
  have hp1 : 0 < ix.bb.val.length := List.length_pos_of_ne_nil hne1
  have hp2 : 0 < ix.pb.val.length := List.length_pos_of_ne_nil hne2
  have hp3 : 0 < ix.rb.val.length := List.length_pos_of_ne_nil hne3
  have hlen : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)),
      (alloc.vec.Vec.len tbl).val = tbl.val.length := by simp
  have hnz : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)), 0 < tbl.val.length →
      ¬ (alloc.vec.Vec.len tbl = 0#usize) := by
    intro tbl hpos e
    have h0 : (alloc.vec.Vec.len tbl).val = 0 := by rw [e]; rfl
    rw [hlen] at h0; omega
  have hcast : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (h : Std.U64) (i2 i3 : Std.U64)
      (b : Std.Usize), 0 < tbl.val.length →
      i2 = UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len tbl) → i3.val = h.val % i2.val →
      b = UScalar.cast UScalarTy.Usize i3 → b.val = h.val % tbl.val.length := by
    intro tbl h i2 i3 b hpos hi2 hi3 hb
    have hi2' : i2.val = tbl.val.length := by
      rw [hi2, UScalar.cast_val_eq, hlen]
      exact Nat.mod_eq_of_lt (by have := tbl.property; simp only [UScalarTy.numBits]; omega)
    rw [hb, UScalar.cast_val_eq, hi3, hi2']
    have := Nat.mod_lt h.val hpos
    have := tbl.property
    have e : (2:Nat)^UScalarTy.Usize.numBits = 2^64 := by simp [UScalarTy.numBits, hplat]
    rw [e]
    exact Nat.mod_eq_of_lt (by omega)
  have hi2ne : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i2 : Std.U64), 0 < tbl.val.length →
      i2 = UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len tbl) → i2.val ≠ 0 := by
    intro tbl i2 hpos hi2
    rw [hi2, UScalar.cast_val_eq, hlen,
      Nat.mod_eq_of_lt (by have := tbl.property; simp only [UScalarTy.numBits]; omega)]
    omega
  obtain ⟨hp, hhp, -⟩ := of_spec (LinksIndex.var_hash_lt hplat st rq vars.principal)
  obtain ⟨hr, hhr, -⟩ := of_spec (LinksIndex.var_hash_lt hplat st rq vars.resource)
  obtain ⟨h2, hh2, -⟩ := of_spec (LinksIndex.pair_hash_ok hp hr)
  have hcov : ∀ k (hk : k < lk.links.val.length), H k = true →
      LinksIndex.InBucket ix.bb h2.val k ∨ LinksIndex.InBucket ix.pb hp.val k ∨
        LinksIndex.InBucket ix.rb hr.val k ∨ LinksIndex.InList ix.rest k := by
    intro k hk hh
    have h := LinksIndex.holds_in_index hplat EI st rq vars ents vk hvk lk ix
      ⟨hne1, hne2, hne3, hplc⟩ hp hr h2 hhp hhr hh2 _
      (by simp only [UScalar.ofNatCore_val_eq]; exact hk)
      (by simp only [UScalar.ofNatCore_val_eq]; rw [(htp k hk).1]; exact (htp k hk).2) (hhold k hk hh)
    simpa only [UScalar.ofNatCore_val_eq] using h
  have hnl : (alloc.vec.Vec.len lk.links).val = lk.links.val.length := by simp
  unfold links.mark_index
  simp only [hnz ix.bb hp1, hnz ix.pb hp2, hnz ix.rb hp3, ↓reduceIte, hhp, hhr, hh2, Std.bind_ok]
  step as ⟨i2, hi2⟩
  step with U64.rem_spec h2 (y := i2) (hi2ne ix.bb i2 hp1 hi2) as ⟨i3, hi3⟩
  step as ⟨b2, hb2⟩
  have hb2' := hcast ix.bb h2 i2 i3 b2 hp1 hi2 hi3 hb2
  step as ⟨i4, hi4⟩
  step with U64.rem_spec hp (y := i4) (hi2ne ix.pb i4 hp2 hi4) as ⟨i5, hi5⟩
  step as ⟨bp, hbp⟩
  have hbp' := hcast ix.pb hp i4 i5 bp hp2 hi4 hi5 hbp
  step as ⟨i6, hi6⟩
  step with U64.rem_spec hr (y := i6) (hi2ne ix.rb i6 hp3 hi6) as ⟨i7, hi7⟩
  step as ⟨br, hbr⟩
  have hbr' := hcast ix.rb hr i6 i7 br hp3 hi6 hi7 hbr
  have hl1 : b2.val < ix.bb.val.length := by rw [hb2']; exact Nat.mod_lt _ hp1
  have hl2 : bp.val < ix.pb.val.length := by rw [hbp']; exact Nat.mod_lt _ hp2
  have hl3 : br.val < ix.rb.val.length := by rw [hbr']; exact Nat.mod_lt _ hp3
  have hin1 : ∀ k, LinksIndex.InBucket ix.bb h2.val k → InL (ix.bb.val[b2.val]) k := by
    rintro k ⟨v, hv, x, hx, rfl⟩
    rw [← hb2', List.getElem?_eq_getElem hl1] at hv
    cases hv; exact ⟨x, hx, rfl⟩
  have hin2 : ∀ k, LinksIndex.InBucket ix.pb hp.val k → InL (ix.pb.val[bp.val]) k := by
    rintro k ⟨v, hv, x, hx, rfl⟩
    rw [← hbp', List.getElem?_eq_getElem hl2] at hv
    cases hv; exact ⟨x, hx, rfl⟩
  have hin3 : ∀ k, LinksIndex.InBucket ix.rb hr.val k → InL (ix.rb.val[br.val]) k := by
    rintro k ⟨v, hv, x, hx, rfl⟩
    rw [← hbr', List.getElem?_eq_getElem hl3] at hv
    cases hv; exact ⟨x, hx, rfl⟩
  have hml := fun (list : alloc.vec.Vec Std.Usize) (M : Nat → Bool) (res : alloc.vec.Vec Std.U8) =>
    mark_list_spec EI st rq vars ents lk vk list ns base hbase H tp htp hH S hsz M res
  step with alloc.vec.Vec.index_usize_spec ix.bb b2 hl1 as ⟨v1, hv1⟩
  subst hv1
  apply WP.spec_bind (hml _ _ res hres)
  intro res1 hres1
  step with alloc.vec.Vec.index_usize_spec ix.pb bp hl2 as ⟨v2, hv2⟩
  subst hv2
  apply WP.spec_bind (hml _ _ res1 hres1)
  intro res2 hres2
  step with alloc.vec.Vec.index_usize_spec ix.rb br hl3 as ⟨v3, hv3⟩
  subst hv3
  apply WP.spec_bind (hml _ _ res2 hres2)
  intro res3 hres3
  apply WP.spec_bind (hml _ _ res3 hres3)
  intro res4 hres4
  rw [WP.spec_ok]
  refine ⟨rfl, ?_⟩
  rw [hres4]
  apply F0_congr
  intro k hk
  cases hh : H k
  · simp
  · rcases hcov k hk hh with h | h | h | h
    · simp [hk, (sufL_zero _ k).2 (hin1 k h)]
    · simp [hk, (sufL_zero _ k).2 (hin2 k h)]
    · simp [hk, (sufL_zero _ k).2 (hin3 k h)]
    · simp [hk, (sufL_zero _ k).2 h]

/-- **The statuses of the links.** `link_statuses` appends to `res`, for each link `k`, `B (tp k)`
    if the link holds (`H k`) and `0` otherwise, or runs out of memory. `B t` is what the block of
    the template `t` computes (`hB`), needed only for a template some link of which holds. The
    index `ix` has no bucket (the first pass tests every link) or is an index of `lk` (`hix`:
    the first pass tests the links of the request's buckets). -/
theorem link_statuses_spec (hplat : System.Platform.numBits = 64) (lk : links.KLinks)
    (ix : links.KLinkIndex) (hix : ix.bb.val ≠ [] → LinksIndex.IndexOK lk ix)
    (H : Nat → Bool) (tp : Nat → Nat)
    (B : Nat → Std.U8)
    (htp : ∀ k (hk : k < lk.links.val.length),
      (lk.links.val[k]).tpl.val = tp k ∧ tp k < lk.templates.val.length)
    (hH : ∀ vk, LinksIndex.VarKeysR st rq vars vk → ∀ k : Std.Usize,
      k.val < lk.links.val.length →
      links.link_holds_at EI st rq vars ents vk lk k ⦃ b => b = H k.val ⦄)
    (hB : ∀ t (ht : t < lk.templates.val.length), anyHolds H tp lk.links.val.length t = true →
      Authz.FullProgOK EI (lk.templates.val[t]).prog st rq vars ents 1#usize #[toU8 (B t)])
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (hsz : res.val.length + lk.links.val.length + lk.templates.val.length ≤ Usize.max) :
    links.link_statuses EI lk ix st rq vars ents wk stack refs fields res tres ⦃ out =>
      (out.1 = .Ok () ∧ out.2.2.2.2.2.1.val =
        res.val ++ (List.range lk.links.val.length).map (fun k => if H k then B (tp k) else 0#u8)) ∨
      out.1 = .Err .OutOfMemory ⦄ := by
  obtain ⟨dg, ts, ls, fo⟩ := lk
  simp only at htp hH hB hsz hix ⊢
  unfold links.link_statuses
  simp only
  step as ⟨i, hi⟩
  have hn1 : ¬ (alloc.vec.Vec.len ts > i) := by scalar_tac
  simp only [hn1, ↓reduceIte]
  step as ⟨i1, hi1⟩
  have hn2 : ¬ (alloc.vec.Vec.len ls > i1) := by scalar_tac
  simp only [hn2, ↓reduceIte]
  step as ⟨base, hbase⟩
  step as ⟨i2, hi2⟩
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 res i2 0#u8 rfl as ⟨res1, hres1⟩
  step with LinksIndex.var_keys_spec hplat st rq vars as ⟨vk, hvk⟩
  have hns : (alloc.vec.Vec.len res).val = res.val.length := by simp
  have hnl : (alloc.vec.Vec.len ls).val = ls.val.length := by simp
  have hnt : (alloc.vec.Vec.len ts).val = ts.val.length := by simp
  -- the passes after the first, from the slots of the first pass over all links
  have hend : ∀ res2 : alloc.vec.Vec Std.U8,
      res2.val = (List.range (res.val.length + ls.val.length + ts.val.length)).map
        (F0 res.val H tp res.val.length ls.val.length ls.val.length) →
      links.statuses_end EI { digest := dg, templates := ts, links := ls, forbids := fo } st rq
        vars ents wk stack refs fields res2 tres (alloc.vec.Vec.len res) (alloc.vec.Vec.len ls)
        (alloc.vec.Vec.len ts) base ⦃ out =>
        (out.1 = .Ok () ∧ out.2.2.2.2.2.1.val =
          res.val ++ (List.range ls.val.length).map (fun k => if H k then B (tp k) else 0#u8)) ∨
        out.1 = .Err .OutOfMemory ⦄ := by
    intro res2 hres2
    unfold links.statuses_end
    have := loop1_spec EI st rq vars ents { digest := dg, templates := ts, links := ls, forbids := fo }
      ts ls rfl rfl (alloc.vec.Vec.len res) (alloc.vec.Vec.len ls)
      (alloc.vec.Vec.len ts) base hnl (by rw [hbase]) hnt H tp B
      (fun k hk => by rw [hnt]; exact htp k hk) (fun t ht hn => hB t ht (by rw [← hnl]; exact hn))
      res.val hns.symm (by rw [hns, hnl, hnt]; exact hsz) _ 0#usize wk stack refs fields res2 tres
      (Nat.le_refl _) (by simp) (by
        rw [hres2, hnt, hns, hnl]
        apply List.map_congr_left
        intro j hj
        have h0 : (0#usize : Std.Usize).val = 0 := rfl
        simp only [F1, h0, Nat.not_lt_zero, ↓reduceIte]
        split_ifs with h1
        · rfl
        · simp only [F0]
          rw [ite_eq_right_of_eq_false _ _ (eq_false (by omega)),
            ite_eq_right_of_eq_false _ _ (eq_false (by omega))])
    simpa [hnl] using this
  have hz : ∀ (G : Nat → Bool), res1.val = (List.range (res.val.length + ls.val.length +
      ts.val.length)).map (F0 res.val G tp res.val.length ls.val.length 0) := by
    intro G
    rw [hres1, hi2, hbase, hns, hnl, resize_eq _ _ _ (by omega)]
    apply List.ext_getElem
    · simp; omega
    intro j h1 h2
    simp only [List.length_append, List.length_replicate] at h1
    rw [getElem_map_range]
    simp only [F0]
    by_cases hj : j < res.val.length
    · rw [List.getElem_append_left (by omega)]
      simp [hj]
    · rw [List.getElem_append_right (by omega)]
      simp [hj, flag, anyHolds]
  split
  · -- no bucket: every link
    apply WP.spec_bind (loop0_spec EI st rq vars ents dg ts ls fo vk (alloc.vec.Vec.len res)
      (alloc.vec.Vec.len ls) base ts.val.length hnl (by rw [hbase]) rfl H tp
      (fun k hk => htp k hk) (fun k hk => hH vk hvk k (by rw [← hnl]; exact hk)) res.val
      (by rw [hns, hnl]; exact hsz) _ 0#usize res1 (Nat.le_refl _) (by simp)
      (by rw [hz H, hns, hnl]; rfl))
    intro res2 hres2
    exact hend res2 (by rw [hres2, hns, hnl])
  · -- the lists of the index
    rename_i hnb
    have hne : ix.bb.val ≠ [] := by
      intro e; apply hnb; apply UScalar.eq_of_val_eq; simp [e]
    have hm := mark_index_spec EI st rq vars ents hplat
      { digest := dg, templates := ts, links := ls, forbids := fo } ix (hix hne) vk hvk
      (alloc.vec.Vec.len res) base (by rw [hbase, hnl]) H tp htp (hH vk hvk) res.val
      (by rw [hns]; exact hsz) res1 (by
        rw [hz (fun k => false && H k), hns]
        apply List.map_congr_left
        intro j _
        simp only [F0]
        split_ifs <;> simp [anyHolds, flag, List.any_eq_false])
    apply WP.spec_bind hm
    rintro ⟨r, res2⟩ ⟨hr, hres2⟩
    simp only at hr hres2
    subst hr
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
    exact hend res2 (by rw [hres2, hns])

end Loops

/-! ### `link_effects` -/

/-! ### `any_link_sat` -/

/-- The link `j` is satisfied and its template has the effect searched for (`W` of the
    template). -/
def SatW (W : Nat → Bool) (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8) (j : Nat) : Prop :=
  W (tp j) = true ∧ H j = true ∧ B (tp j) = 1#u8

section AnyLinkSat
variable {E : Type} (EI : exec.Entities E) (st rq : alloc.vec.Vec Std.U8) (vars : exec.Vars)
  (ents : E)

/-- The seen marks of a search: one per template, and a template marked has a block that does
    not return `1`. -/
def SeenOK (ts : alloc.vec.Vec links.KTemplate) (B : Nat → Std.U8) (seen : alloc.vec.Vec Std.U8) :
    Prop :=
  seen.val.length = ts.val.length ∧ ∀ t (ht : t < seen.val.length), seen.val[t] ≠ 0#u8 → B t ≠ 1#u8

/-- What a search over a list of links returns: whether one of the entries `j < n` of `list` is
    a link (below `nl`) that is satisfied with a wanted template, and the seen marks, or
    `OutOfMemory`. -/
def SatPost (ts : alloc.vec.Vec links.KTemplate) (list : alloc.vec.Vec Std.Usize) (nl : Nat)
    (W H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8)
    (out : core.result.Result Bool exec.VmFailure × alloc.vec.Vec Std.U8 ×
      alloc.vec.Vec prog.Cell × alloc.vec.Vec Std.U32 × alloc.vec.Vec (Std.U32 × Std.U32) ×
      alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8) : Prop :=
  (∃ b, out.1 = .Ok b ∧ SeenOK ts B out.2.2.2.2.2.1 ∧
    (b = true ↔ ∃ j, ∃ hj : j < list.val.length, (list.val[j]).val < nl ∧
      SatW W H tp B (list.val[j]).val)) ∨
  out.1 = .Err .OutOfMemory

/-- The loop of `sat_in` from the entry `i` of `list`: no entry before `i` is a satisfied link
    with a wanted template (`hpre`), and the seen marks are right (`hseen`). `H k` is whether the
    link `k` holds, `tp k` its template, `B t` what the block of `t` computes (`hB`, needed only
    for a template some link of which holds), and `W t` whether `t` has the effect searched
    for. -/
theorem sat_in_loop_spec (dg : alloc.vec.Vec Std.U8) (ts : alloc.vec.Vec links.KTemplate)
    (ls : alloc.vec.Vec links.KLink) (fo : Option prog.Program) (permit : Bool)
    (vk : links.VarKeys) (list : alloc.vec.Vec Std.Usize) (n nl : Std.Usize)
    (hn : n.val = list.val.length) (hnl : nl.val = ls.val.length)
    (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8)
    (htp : ∀ k (hk : k < ls.val.length), (ls.val[k]).tpl.val = tp k ∧ tp k < ts.val.length)
    (hH : ∀ k : Std.Usize, k.val < nl.val → links.link_holds_at EI st rq vars ents vk
      { digest := dg, templates := ts, links := ls, forbids := fo } k ⦃ b => b = H k.val ⦄)
    (hB : ∀ t (ht : t < ts.val.length), anyHolds H tp nl.val t = true →
      Authz.FullProgOK EI (ts.val[t]).prog st rq vars ents 1#usize #[toU8 (B t)])
    (W : Nat → Bool)
    (hW : ∀ t (ht : t < ts.val.length),
      W t = (decide ((ts.val[t]).effect = authz.PERMIT) == permit)) :
    ∀ (m : Nat) (i : Std.Usize) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (seen tres : alloc.vec.Vec Std.U8), n.val - i.val ≤ m → i.val ≤ n.val →
      SeenOK ts B seen →
      (∀ j (hj : j < list.val.length), j < i.val → (list.val[j]).val < nl.val →
        ¬ SatW W H tp B (list.val[j]).val) →
      authz.sat_in_loop EI dg ts ls fo permit list st rq vars ents vk wk stack refs fields seen tres
        n nl i ⦃ SatPost ts list nl.val W H tp B ⦄ := by
  have hend : ∀ (i : Std.Usize) (seen : alloc.vec.Vec Std.U8), n.val ≤ i.val → SeenOK ts B seen →
      (∀ j (hj : j < list.val.length), j < i.val → (list.val[j]).val < nl.val →
        ¬ SatW W H tp B (list.val[j]).val) →
      ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (tres : alloc.vec.Vec Std.U8),
      SatPost ts list nl.val W H tp B
        (core.result.Result.Ok false, wk, stack, refs, fields, seen, tres) := by
    intro i seen hi hs hpre wk stack refs fields tres
    refine Or.inl ⟨false, rfl, hs, ?_⟩
    simp only [Bool.false_eq_true, false_iff, not_exists, not_and]
    intro j hj hl; exact hpre j hj (by omega) hl
  intro m
  induction m with
  | zero =>
    intro i wk stack refs fields seen tres hm hi hs hpre
    rw [authz.sat_in_loop]
    have : i ≥ n := by scalar_tac
    simp only [this, ↓reduceIte, WP.spec_ok]
    exact hend i seen (by scalar_tac) hs hpre wk stack refs fields tres
  | succ m ih =>
    intro i wk stack refs fields seen tres hm hi hs hpre
    rw [authz.sat_in_loop]
    by_cases hge : i ≥ n
    · simp only [hge, ↓reduceIte, WP.spec_ok]
      exact hend i seen (by scalar_tac) hs hpre wk stack refs fields tres
    simp only [hge, ↓reduceIte]
    have hil : i.val < list.val.length := by scalar_tac
    have hnext : ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (seen' tres : alloc.vec.Vec Std.U8), SeenOK ts B seen' →
        ((list.val[i.val]).val < nl.val → ¬ SatW W H tp B (list.val[i.val]).val) →
        (do
          let i3 ← i + 1#usize
          authz.sat_in_loop EI dg ts ls fo permit list st rq vars ents vk wk stack refs fields seen'
            tres n nl i3) ⦃ SatPost ts list nl.val W H tp B ⦄ := by
      intro wk stack refs fields seen' tres hs' hnot
      step as ⟨i3, hi3⟩
      apply ih i3 wk stack refs fields seen' tres (by scalar_tac) (by scalar_tac) hs'
      intro j hj hji hjl
      by_cases hjk : j = i.val
      · subst hjk; exact hnot hjl
      · exact hpre j hj (by scalar_tac) hjl
    step as ⟨k, hk⟩
    split
    swap
    · rename_i hkn
      exact hnext wk stack refs fields seen tres hs (fun h => by subst hk; exact absurd (by scalar_tac) hkn)
    rename_i hkn
    have hkl : k.val < ls.val.length := by scalar_tac
    have hkv : (list.val[i.val]).val = k.val := by rw [hk]
    obtain ⟨htpk, htlt⟩ := htp k.val hkl
    step as ⟨kl, hkl'⟩
    subst hkl'
    step as ⟨t, ht⟩
    have ht' : t.val = tp k.val := by rw [ht, U32.cast_Usize_val_eq, htpk]
    have htl : t.val < seen.val.length := by rw [hs.1, ht']; exact htlt
    step as ⟨iv, hiv⟩
    have hW' := hW (tp k.val) htlt
    split
    · rename_i hi0
      step as ⟨kt, hkt⟩
      subst hkt
      have hkt' : ts.val[t.val] = ts.val[tp k.val] := by simp only [ht']
      split
      · rename_i heff
        have hWk : W (tp k.val) = true := by
          rw [hW']; simp only [beq_iff_eq]; rw [← hkt']; simp only [eq_iff_iff] at heff
          cases permit <;> simpa using heff
        apply WP.spec_bind (hH k (by scalar_tac))
        intro b hb
        subst hb
        split
        · rename_i hh
          have hany : anyHolds H tp nl.val t.val = true := by
            rw [ht']; exact anyHolds_of (by scalar_tac) hh
          apply WP.spec_bind (hB t.val (by rw [ht']; exact htlt) hany wk stack refs fields tres)
          rintro ⟨r, wk1, stack1, refs1, fields1, tres1⟩ h
          rcases h with ⟨hr, hst⟩ | hoom
          · simp only at hr; subst hr
            simp only [ProgRun.ResR] at hst
            have htres : tres1.val = [B t.val] := map_toU8_inj (by rw [hst]; rfl)
            simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
            have hidx : tres1.index_usize 0#usize = ok (B t.val) := by
              simp [alloc.vec.Vec.index_usize, htres]
            rw [hidx, Std.bind_ok]
            split
            · rename_i h1
              rw [WP.spec_ok]
              refine Or.inl ⟨true, rfl, hs, ?_⟩
              simp only [true_iff]
              exact ⟨i.val, hil, by rw [hkv]; scalar_tac, by
                rw [hkv]; exact ⟨hWk, hh, by rw [← ht']; exact h1⟩⟩
            · rename_i h1
              rw [index_mut_eq seen t htl, Std.bind_ok]
              simp only [uncurry_apply_pair]
              apply hnext wk1 stack1 refs1 fields1 _ tres1 ⟨by simp [hs.1], ?_⟩
              · intro _ hb1
                rw [hkv] at hb1
                exact h1 (by rw [ht']; exact hb1.2.2)
              · intro t2 ht2 hne
                simp only [alloc.vec.Vec.set_val_eq, List.getElem_set] at hne
                split at hne
                · rename_i he; subst he; exact h1
                · exact hs.2 t2 (by simpa using ht2) hne
          · simp only at hoom; subst hoom
            simp [core.result.Result.Insts.CoreOpsTry.branch,
              core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
              core.convert.FromSame.from, SatPost]
        · rename_i hh
          apply hnext wk stack refs fields seen tres hs
          intro _ hb1
          rw [hkv] at hb1
          exact hh (by simpa using hb1.2.1)
      · rename_i heff
        apply hnext wk stack refs fields seen tres hs
        intro _ hb1
        rw [hkv] at hb1
        apply heff
        have hw1 := hb1.1
        rw [hW', beq_iff_eq] at hw1
        rw [hkt', ← hw1]
        simp
    · rename_i hi0
      apply hnext wk stack refs fields seen tres hs
      intro _ hb1
      rw [hkv] at hb1
      apply hs.2 t.val htl (by rw [← hiv]; exact hi0)
      rw [ht']; exact hb1.2.2

/-- `sat_in` on the list `list`. -/
theorem sat_in_spec (lk : links.KLinks) (permit : Bool) (list : alloc.vec.Vec Std.Usize)
    (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8)
    (htp : ∀ k (hk : k < lk.links.val.length),
      (lk.links.val[k]).tpl.val = tp k ∧ tp k < lk.templates.val.length)
    (vk : links.VarKeys)
    (hH : ∀ k : Std.Usize, k.val < lk.links.val.length →
      links.link_holds_at EI st rq vars ents vk lk k ⦃ b => b = H k.val ⦄)
    (hB : ∀ t (ht : t < lk.templates.val.length), anyHolds H tp lk.links.val.length t = true →
      Authz.FullProgOK EI (lk.templates.val[t]).prog st rq vars ents 1#usize #[toU8 (B t)])
    (W : Nat → Bool)
    (hW : ∀ t (ht : t < lk.templates.val.length),
      W t = (decide ((lk.templates.val[t]).effect = authz.PERMIT) == permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (seen tres : alloc.vec.Vec Std.U8)
    (hs : SeenOK lk.templates B seen) :
    authz.sat_in EI lk permit list st rq vars ents vk wk stack refs fields seen tres
      ⦃ SatPost lk.templates list lk.links.val.length W H tp B ⦄ := by
  obtain ⟨dg, ts, ls, fo⟩ := lk
  simp only at htp hH hB hW hs ⊢
  unfold authz.sat_in
  have hnl : (alloc.vec.Vec.len ls).val = ls.val.length := by simp
  have hn : (alloc.vec.Vec.len list).val = list.val.length := by simp
  have := sat_in_loop_spec EI st rq vars ents dg ts ls fo permit vk list (alloc.vec.Vec.len list)
    (alloc.vec.Vec.len ls) hn hnl H tp B htp (fun k hk => hH k (by rw [← hnl]; exact hk))
    (fun t ht hn' => hB t ht (by rw [← hnl]; exact hn')) W hW _ 0#usize wk stack refs fields
    seen tres (Nat.le_refl _) (by simp) hs (fun j _ hj => absurd hj (Nat.not_lt_zero _))
  simpa [hnl] using this


theorem exists_entry_iff (list : alloc.vec.Vec Std.Usize) (P : Nat → Prop) :
    (∃ j, ∃ hj : j < list.val.length, P (list.val[j]).val) ↔ ∃ k, InL list k ∧ P k := by
  constructor
  · rintro ⟨j, hj, h⟩; exact ⟨_, ⟨_, List.getElem_mem hj, rfl⟩, h⟩
  · rintro ⟨k, ⟨x, hx, rfl⟩, h⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact ⟨j, hj, h⟩

/-- **`any_link_sat`**: whether a link with a template of the effect searched for (`W`) is
    satisfied, or `OutOfMemory`, when every link that holds is in one of the lists the search
    reads (`hC`): the bucket of `pair_hash hp hr` in `ix.bb`, that of `hp` in `ix.pb`, that of
    `hr` in `ix.rb`, or `ix.rest`. -/
theorem any_link_sat_spec (hplat : System.Platform.numBits = 64) (lk : links.KLinks)
    (ix : links.KLinkIndex) (permit : Bool)
    (hp hr h2 : Std.U64) (hph : links.pair_hash hp hr = ok h2)
    (hne : ix.bb.val ≠ [] ∧ ix.pb.val ≠ [] ∧ ix.rb.val ≠ [])
    (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8)
    (htp : ∀ k (hk : k < lk.links.val.length),
      (lk.links.val[k]).tpl.val = tp k ∧ tp k < lk.templates.val.length)
    (hH : ∀ vk, LinksIndex.VarKeysR st rq vars vk → ∀ k : Std.Usize,
      k.val < lk.links.val.length →
      links.link_holds_at EI st rq vars ents vk lk k ⦃ b => b = H k.val ⦄)
    (hB : ∀ t (ht : t < lk.templates.val.length), anyHolds H tp lk.links.val.length t = true →
      Authz.FullProgOK EI (lk.templates.val[t]).prog st rq vars ents 1#usize #[toU8 (B t)])
    (hC : ∀ k, k < lk.links.val.length → H k = true →
      LinksIndex.InBucket ix.bb h2.val k ∨ LinksIndex.InBucket ix.pb hp.val k ∨
      LinksIndex.InBucket ix.rb hr.val k ∨ LinksIndex.InList ix.rest k)
    (W : Nat → Bool)
    (hW : ∀ t (ht : t < lk.templates.val.length),
      W t = (decide ((lk.templates.val[t]).effect = authz.PERMIT) == permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (seen tres : alloc.vec.Vec Std.U8) :
    authz.any_link_sat EI lk ix permit hp hr st rq vars ents wk stack refs fields seen tres ⦃ out =>
      (∃ b, out.1 = .Ok b ∧ (b = true ↔ ∃ j, j < lk.links.val.length ∧ SatW W H tp B j)) ∨
      out.1 = .Err .OutOfMemory ⦄ := by
  have hm := usize_max_of hplat
  let Q : Nat → Prop := fun k => k < lk.links.val.length ∧ SatW W H tp B k
  have hconv : ∀ (list : alloc.vec.Vec Std.Usize) (b : Bool),
      (b = true ↔ ∃ j, ∃ hj : j < list.val.length, (list.val[j]).val < lk.links.val.length ∧
        SatW W H tp B (list.val[j]).val) → (b = true ↔ ∃ k, InL list k ∧ Q k) := by
    intro list b h
    rw [h]
    exact exists_entry_iff list (fun k => k < lk.links.val.length ∧ SatW W H tp B k)
  obtain ⟨hne1, hne2, hne3⟩ := hne
  have hp1 : 0 < ix.bb.val.length := List.length_pos_of_ne_nil hne1
  have hp2 : 0 < ix.pb.val.length := List.length_pos_of_ne_nil hne2
  have hp3 : 0 < ix.rb.val.length := List.length_pos_of_ne_nil hne3
  have hlen : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)),
      (alloc.vec.Vec.len tbl).val = tbl.val.length := by simp
  have hnz : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)), 0 < tbl.val.length →
      ¬ (alloc.vec.Vec.len tbl = 0#usize) := by
    intro tbl hpos e
    have h0 : (alloc.vec.Vec.len tbl).val = 0 := by rw [e]; rfl
    rw [hlen] at h0; omega
  -- the bucket index of a hash
  have hcast : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (h : Std.U64) (i2 i3 : Std.U64)
      (b : Std.Usize), 0 < tbl.val.length →
      i2 = UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len tbl) → i3.val = h.val % i2.val →
      b = UScalar.cast UScalarTy.Usize i3 → b.val = h.val % tbl.val.length := by
    intro tbl h i2 i3 b hpos hi2 hi3 hb
    have hi2' : i2.val = tbl.val.length := by
      rw [hi2, UScalar.cast_val_eq, hlen]
      exact Nat.mod_eq_of_lt (by have := tbl.property; simp only [UScalarTy.numBits]; omega)
    rw [hb, UScalar.cast_val_eq, hi3, hi2']
    have := Nat.mod_lt h.val hpos
    have := tbl.property
    have e : (2:Nat)^UScalarTy.Usize.numBits = 2^64 := by simp [UScalarTy.numBits, hplat]
    rw [e]
    exact Nat.mod_eq_of_lt (by omega)
  have hi2ne : ∀ (tbl : alloc.vec.Vec (alloc.vec.Vec Std.Usize)) (i2 : Std.U64), 0 < tbl.val.length →
      i2 = UScalar.cast UScalarTy.U64 (alloc.vec.Vec.len tbl) → i2.val ≠ 0 := by
    intro tbl i2 hpos hi2
    rw [hi2, UScalar.cast_val_eq, hlen,
      Nat.mod_eq_of_lt (by have := tbl.property; simp only [UScalarTy.numBits]; omega)]
    omega
  unfold authz.any_link_sat
  simp only [hnz ix.bb hp1, hnz ix.pb hp2, hnz ix.rb hp3, ↓reduceIte, Authz.clear_eq, Std.bind_ok]
  step with alloc.vec.Vec.resize_spec core.clone.CloneU8 _ (alloc.vec.Vec.len lk.templates) 0#u8 rfl
    as ⟨seen2, hseen2⟩
  have hz : seen2.val = List.replicate lk.templates.val.length 0#u8 := by
    rw [hseen2]; simp [List.resize]
  have hs2 : SeenOK lk.templates B seen2 :=
    ⟨by rw [hz]; simp, fun t ht h => absurd (by simp [hz]) h⟩
  rw [hph, Std.bind_ok]
  step as ⟨i2, hi2⟩
  step with U64.rem_spec h2 (y := i2) (hi2ne ix.bb i2 hp1 hi2) as ⟨i3, hi3⟩
  step as ⟨b2, hb2⟩
  have hb2' := hcast ix.bb h2 i2 i3 b2 hp1 hi2 hi3 hb2
  step as ⟨i4, hi4⟩
  step with U64.rem_spec hp (y := i4) (hi2ne ix.pb i4 hp2 hi4) as ⟨i5, hi5⟩
  step as ⟨bp, hbp⟩
  have hbp' := hcast ix.pb hp i4 i5 bp hp2 hi4 hi5 hbp
  step as ⟨i6, hi6⟩
  step with U64.rem_spec hr (y := i6) (hi2ne ix.rb i6 hp3 hi6) as ⟨i7, hi7⟩
  step as ⟨br, hbr⟩
  have hbr' := hcast ix.rb hr i6 i7 br hp3 hi6 hi7 hbr
  step with LinksIndex.var_keys_spec hplat st rq vars as ⟨vk, hvk⟩
  have hl1 : b2.val < ix.bb.val.length := by rw [hb2']; exact Nat.mod_lt _ hp1
  have hl2 : bp.val < ix.pb.val.length := by rw [hbp']; exact Nat.mod_lt _ hp2
  have hl3 : br.val < ix.rb.val.length := by rw [hbr']; exact Nat.mod_lt _ hp3
  -- the four lists
  have hin1 : ∀ k, LinksIndex.InBucket ix.bb h2.val k → InL (ix.bb.val[b2.val]) k := by
    rintro k ⟨v, hv, x, hx, rfl⟩
    rw [← hb2', List.getElem?_eq_getElem hl1] at hv
    cases hv; exact ⟨x, hx, rfl⟩
  have hin2 : ∀ k, LinksIndex.InBucket ix.pb hp.val k → InL (ix.pb.val[bp.val]) k := by
    rintro k ⟨v, hv, x, hx, rfl⟩
    rw [← hbp', List.getElem?_eq_getElem hl2] at hv
    cases hv; exact ⟨x, hx, rfl⟩
  have hin3 : ∀ k, LinksIndex.InBucket ix.rb hr.val k → InL (ix.rb.val[br.val]) k := by
    rintro k ⟨v, hv, x, hx, rfl⟩
    rw [← hbr', List.getElem?_eq_getElem hl3] at hv
    cases hv; exact ⟨x, hx, rfl⟩
  have hcover : ∀ k, Q k → InL (ix.bb.val[b2.val]) k ∨ InL (ix.pb.val[bp.val]) k ∨
      InL (ix.rb.val[br.val]) k ∨ InL ix.rest k := by
    intro k ⟨hk, hs⟩
    rcases hC k hk hs.2.1 with h | h | h | h
    · exact .inl (hin1 k h)
    · exact .inr (.inl (hin2 k h))
    · exact .inr (.inr (.inl (hin3 k h)))
    · exact .inr (.inr (.inr h))
  have hsat := fun (list : alloc.vec.Vec Std.Usize) wk stack refs fields seen tres
      (hs : SeenOK lk.templates B seen) =>
    sat_in_spec EI st rq vars ents lk permit list H tp B htp vk (hH vk hvk) hB W hW wk stack refs
      fields seen tres hs
  have hoom : ∀ {α : Type} (y : α), (do
      let r1 ← core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual Bool
        (core.convert.FromSame exec.VmFailure) (core.result.Result.Err exec.VmFailure.OutOfMemory)
      ok (r1, y)) = ok (core.result.Result.Err exec.VmFailure.OutOfMemory, y) := by
    intro α y
    simp [core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  step with alloc.vec.Vec.index_usize_spec ix.bb b2 hl1 as ⟨v1, hv1⟩
  subst hv1
  apply WP.spec_bind (hsat _ wk stack refs fields seen2 tres hs2)
  rintro ⟨r1, wk1, stack1, refs1, fields1, seen3, tres1⟩ h1
  rcases h1 with ⟨c1, hc1, hs3, hi1⟩ | hoom1
  swap
  · simp only at hoom1; subst hoom1
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only at hc1 hs3 hi1; subst hc1
  have hi1' := hconv _ c1 hi1
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  split
  · rename_i hc
    rw [WP.spec_ok]
    refine .inl ⟨true, rfl, ?_⟩
    simp only [true_iff]
    obtain ⟨k, -, hk⟩ := hi1'.1 hc
    exact ⟨k, hk⟩
  rename_i hc1
  step with alloc.vec.Vec.index_usize_spec ix.pb bp hl2 as ⟨v2, hv2⟩
  subst hv2
  apply WP.spec_bind (hsat _ wk1 stack1 refs1 fields1 seen3 tres1 hs3)
  rintro ⟨r2, wk2, stack2, refs2, fields2, seen4, tres2⟩ h2'
  rcases h2' with ⟨c2, hc2, hs4, hi2⟩ | hoom2
  swap
  · simp only at hoom2; subst hoom2
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only at hc2 hs4 hi2; subst hc2
  have hi2' := hconv _ c2 hi2
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  split
  · rename_i hc
    rw [WP.spec_ok]
    refine .inl ⟨true, rfl, ?_⟩
    simp only [true_iff]
    obtain ⟨k, -, hk⟩ := hi2'.1 hc
    exact ⟨k, hk⟩
  rename_i hc2
  step with alloc.vec.Vec.index_usize_spec ix.rb br hl3 as ⟨v3, hv3⟩
  subst hv3
  apply WP.spec_bind (hsat _ wk2 stack2 refs2 fields2 seen4 tres2 hs4)
  rintro ⟨r3, wk3, stack3, refs3, fields3, seen5, tres3⟩ h3
  rcases h3 with ⟨c3, hc3, hs5, hi3'⟩ | hoom3
  swap
  · simp only at hoom3; subst hoom3
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only at hc3 hs5 hi3'; subst hc3
  have hi3'' := hconv _ c3 hi3'
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
  split
  · rename_i hc
    rw [WP.spec_ok]
    refine .inl ⟨true, rfl, ?_⟩
    simp only [true_iff]
    obtain ⟨k, -, hk⟩ := hi3''.1 hc
    exact ⟨k, hk⟩
  rename_i hc3
  apply WP.spec_mono (hsat ix.rest wk3 stack3 refs3 fields3 seen5 tres3 hs5)
  rintro out (⟨c4, hc4, -, hi4'⟩ | hoom4)
  · refine .inl ⟨c4, hc4, ?_⟩
    have hi4'' := hconv _ c4 hi4'
    rw [hi4'']
    constructor
    · rintro ⟨k, -, hk⟩; exact ⟨k, hk⟩
    · rintro ⟨k, hk⟩
      rcases hcover k hk with h | h | h | h
      · exact absurd (hi1'.2 ⟨k, h, hk⟩) hc1
      · exact absurd (hi2'.2 ⟨k, h, hk⟩) hc2
      · exact absurd (hi3''.2 ⟨k, h, hk⟩) hc3
      · exact ⟨k, h, hk⟩
  · exact .inr hoom4

end AnyLinkSat

/-! ### `is_authorized` and `decide` with templates -/

/-- **`is_authorized` on a set with templates.** The links are the last `L.length` entries of the
    policy table `S ++ L`; the main program computes the statuses of `S` (`hexec`) and
    `link_statuses` appends those of `L` (`hlinks`), or the run runs out of memory. Then
    `is_authorized` satisfies `RunPost (S ++ L)`. -/
theorem is_authorized_run_t {E : Type} (EI : exec.Entities E) {p : prog.Program}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (S L : List Policy) (lk : links.KLinks) (lx : links.KLinkIndex) (hlt : lk.templates.val ≠ [])
    (hll : lk.links.val.length = L.length) (effects : alloc.vec.Vec Std.U8)
    (hexec : ∀ n : Std.Usize, n.val = S.length →
      Authz.FullProgOK EI p st rq vars ents n (S.map (fun q => IR.stat q.toExpr req es)).toArray)
    (hlinks : ∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8), Authz.StatAt S req es res →
      links.link_statuses EI lk lx st rq vars ents wk stack refs fields res tres ⦃ out =>
        (out.1 = .Ok () ∧ Authz.StatAt (S ++ L) req es out.2.2.2.2.2.1) ∨
        out.1 = .Err .OutOfMemory ⦄)
    (helen : effects.length = (S ++ L).length) (hmax : (S ++ L).length < 2^32)
    (heff : ∀ k (hk : k < (S ++ L).length),
      (effects.val[k]! = authz.PERMIT ↔ (S ++ L)[k].effect = .permit))
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8)
    (permits forbids : alloc.vec.Vec Std.U32) (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)) :
    authz.is_authorized EI p lk lx effects st rq vars ents wk stack refs fields res tres permits forbids
      erroring ⦃ Authz.RunPost (S ++ L) req es ⦄ := by
  have hn := Authz.len_cast_max effects (by rw [helen]; exact hmax)
  have hlen : (alloc.vec.Vec.len effects).val = S.length + L.length := by
    simp only [alloc.vec.Vec.len_val]; rw [helen, List.length_append]
  have hnl : ¬ (alloc.vec.Vec.len lk.links > alloc.vec.Vec.len effects) := by
    have : (alloc.vec.Vec.len lk.links).val = L.length := by simp [hll]
    scalar_tac
  have ht0 : alloc.vec.Vec.len lk.templates > 0#usize := by
    have : lk.templates.val.length ≠ 0 := fun h => hlt (List.eq_nil_of_length_eq_zero h)
    have : (alloc.vec.Vec.len lk.templates).val = lk.templates.val.length := by simp
    scalar_tac
  rw [Authz.is_authorized_eq_f]
  unfold authz.is_authorized_f
  simp only [Authz.clear_eq, Std.bind_ok, lift, hn, ↓reduceIte, hnl]
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = S.length := by
    have : (alloc.vec.Vec.len lk.links).val = L.length := by simp [hll]
    omega
  apply WP.spec_bind (((Authz.FullProgOK_iff_f ..).1 (hexec i1 hi1')) wk stack refs fields res)
  rintro ⟨r, wk1, stack1, refs1, fields1, res1⟩ h
  rcases h with ⟨hr, hst⟩ | hoom
  · simp only at hr; subst hr
    have hst' : Authz.StatAt S req es res1 := by
      simp only [ProgRun.ResR] at hst; simpa [Authz.StatAt] using hst
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, ht0, ↓reduceIte,
      Std.bind_ok]
    apply WP.spec_bind (hlinks wk1 stack1 refs1 fields1 res1 tres hst')
    rintro ⟨r2, wk2, stack2, refs2, fields2, res2, tres2⟩ h2
    rcases h2 with ⟨hr2, hst2⟩ | hoom2
    · simp only at hr2; subst hr2
      simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok]
      obtain ⟨x, hx, hpost⟩ := of_spec (Authz.scan_spec effects res2 hst2 helen hmax heff
        (Authz.empty _) (Authz.empty _) (Authz.empty _) rfl rfl rfl)
      obtain ⟨r', P, F, Er⟩ := x
      simp only [hx, Std.bind_ok, uncurry_apply_pair]
      rw [WP.spec_ok]
      exact Authz.runPost_of_scan hpost _ _ _ _ _ _
    · simp only at hoom2; subst hoom2
      simp [core.result.Result.Insts.CoreOpsTry.branch,
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from, Authz.RunPost]
  · simp only at hoom; subst hoom
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from, Authz.RunPost]

/-- The links of `L` with effect `eff` (`W` of their template says whether it is `eff`) that
    are satisfied: link `j` is satisfied iff it holds and its template's block returns `1`
    (`hsat`). -/
theorem satW_iff_hasSat {req : Request} {es : Entities} (L : List Policy) (ts : List links.KTemplate)
    (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8) (permit : Bool) (W : Nat → Bool)
    (htp : ∀ k, k < L.length → tp k < ts.length)
    (hW : ∀ t (ht : t < ts.length), W t = (decide ((ts[t]).effect = authz.PERMIT) == permit))
    (hpe : ∀ k (hk : k < L.length) (ht : tp k < ts.length),
      ((ts[tp k]).effect = authz.PERMIT ↔ L[k].effect = .permit))
    (hsat : ∀ k (hk : k < L.length), satisfied L[k] req es = true ↔ H k = true ∧ B (tp k) = 1#u8) :
    (∃ j, j < L.length ∧ SatW W H tp B j) ↔
      Proof.hasSat (if permit then .permit else .forbid) L req es = true := by
  simp only [Proof.hasSat, List.any_eq_true, Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨j, hj, hw, hh, hb⟩
    refine ⟨L[j], List.getElem_mem hj, ?_, (hsat j hj).2 ⟨hh, hb⟩⟩
    have ht := htp j hj
    rw [hW _ ht, beq_iff_eq] at hw
    have he := hpe j hj ht
    cases permit <;> cases hl : L[j].effect <;> simp_all
  · rintro ⟨q, hq, he, hs⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hq
    obtain ⟨hh, hb⟩ := (hsat j hj).1 hs
    refine ⟨j, hj, ?_, hh, hb⟩
    have ht := htp j hj
    rw [hW _ ht, beq_iff_eq]
    have he' := hpe j hj ht
    cases permit <;> cases hl : L[j].effect <;> simp_all

/-- **`decide` on a set with templates.** The main program decides on the static policies `S`
    (`hexec`); the link `k` of `L` holds iff `H k` (`hH`), its template is `tp k` (`htp`) and has
    the effect of `L[k]` (`hpe`), the block of the template `t` computes `B t` when some link of
    it holds (`hB`), and `L[k]` is satisfied iff the link holds and its block returns `1`
    (`hsat`); the forbids program says whether a forbid of `S` is satisfied (`hforbids`). Then
    `decide` returns, every VM failure is `OutOfMemory`, and on `Ok allow`, `allow` is Cedar's
    decision on `S ++ L`. -/
theorem decide_correct_t (hplat : System.Platform.numBits = 64) {E : Type} (EI : exec.Entities E)
    {p : prog.Program}
    {st rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} {ents : E} {req : Request} {es : Entities}
    (S L : List Policy) (lk : links.KLinks) (ix : links.KLinkIndex)
    (hix : LinksIndex.IndexOK lk ix) (hlt : lk.templates.val ≠ [])
    (hll : lk.links.val.length = L.length)
    (hexec : Authz.FullProgOK EI p st rq vars ents 1#usize
      #[if (isAuthorized req es S).decision = .allow then 1 else 0])
    (H : Nat → Bool) (tp : Nat → Nat) (B : Nat → Std.U8)
    (htp : ∀ k (hk : k < lk.links.val.length),
      (lk.links.val[k]).tpl.val = tp k ∧ tp k < lk.templates.val.length)
    (hH : ∀ vk, LinksIndex.VarKeysR st rq vars vk → ∀ k : Std.Usize,
      k.val < lk.links.val.length →
      links.link_holds_at EI st rq vars ents vk lk k ⦃ b => b = H k.val ⦄)
    (hB : ∀ t (ht : t < lk.templates.val.length), anyHolds H tp lk.links.val.length t = true →
      Authz.FullProgOK EI (lk.templates.val[t]).prog st rq vars ents 1#usize #[toU8 (B t)])
    (hsat : ∀ k (hk : k < L.length), satisfied L[k] req es = true ↔ H k = true ∧ B (tp k) = 1#u8)
    (hpe : ∀ k (hk : k < lk.links.val.length), ∃ ht : (lk.links.val[k]).tpl.val < lk.templates.val.length,
      ((lk.templates.val[(lk.links.val[k]).tpl.val]).effect = authz.PERMIT ↔
        (L[k]'(hll ▸ hk)).effect = .permit))
    (hforbids : ∃ f, lk.forbids = some f ∧ Authz.FullProgOK EI f st rq vars ents 1#usize
      #[if Proof.hasSat .forbid S req es then 1 else 0])
    (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell) (refs : alloc.vec.Vec Std.U32)
    (fields : alloc.vec.Vec (Std.U32 × Std.U32)) (res tres : alloc.vec.Vec Std.U8) :
    authz.decide EI p lk ix st rq vars ents wk stack refs fields res tres ⦃ r =>
      (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
      (∀ allow, r.1 = .Ok allow →
        (allow = true ↔ (isAuthorized req es (S ++ L)).decision = .allow)) ⦄ := by
  have hm := usize_max_of hplat
  -- the hashes of the request's principal and resource
  obtain ⟨hp, hhp, -⟩ := of_spec (LinksIndex.var_hash_lt hplat st rq vars.principal)
  obtain ⟨hr, hhr, -⟩ := of_spec (LinksIndex.var_hash_lt hplat st rq vars.resource)
  obtain ⟨h2, hh2, -⟩ := of_spec (LinksIndex.pair_hash_ok hp hr)
  have hC : ∀ k, k < lk.links.val.length → H k = true →
      LinksIndex.InBucket ix.bb h2.val k ∨ LinksIndex.InBucket ix.pb hp.val k ∨
      LinksIndex.InBucket ix.rb hr.val k ∨ LinksIndex.InList ix.rest k := by
    intro k hk hHk
    let kk : Std.Usize := ⟨BitVec.ofNat _ k⟩
    have hkk : kk.val = k := by
      have := lk.links.property
      simp only [kk, UScalar.val, BitVec.toNat_ofNat, UScalarTy.numBits, hplat]
      exact Nat.mod_eq_of_lt (by omega)
    obtain ⟨vk, -, hvk⟩ := of_spec (LinksIndex.var_keys_spec hplat st rq vars)
    obtain ⟨b, hb, hbH⟩ := of_spec (hH vk hvk kk (by rw [hkk]; exact hk))
    rw [hkk, hHk] at hbH
    subst hbH
    have hkl : kk.val < lk.links.val.length := by rw [hkk]; exact hk
    have := LinksIndex.holds_in_index hplat EI st rq vars ents vk hvk lk ix hix hp hr h2 hhp hhr hh2
      kk hkl
      (by have := (htp kk.val hkl); rw [this.1]; exact this.2) hb
    rw [hkk] at this
    exact this
  have ht0 : ¬ (alloc.vec.Vec.len lk.templates = 0#usize) := by
    intro h
    have : lk.templates.val.length = 0 := by
      have := congrArg UScalar.val h; simpa using this
    exact hlt (List.eq_nil_of_length_eq_zero this)
  obtain ⟨f, hf, hfok⟩ := hforbids
  -- the search of the links of one effect
  let W : Bool → Nat → Bool := fun permit t =>
    if h : t < lk.templates.val.length then
      decide ((lk.templates.val[t]).effect = authz.PERMIT) == permit
    else false
  have hW : ∀ permit t (ht : t < lk.templates.val.length),
      W permit t = (decide ((lk.templates.val[t]).effect = authz.PERMIT) == permit) := by
    intro permit t ht
    simp only [W, ht, ↓reduceDIte]
  have hiff : ∀ permit, (∃ j, j < lk.links.val.length ∧ SatW (W permit) H tp B j) ↔
      Proof.hasSat (if permit then .permit else .forbid) L req es = true := by
    intro permit
    rw [hll]
    apply satW_iff_hasSat L lk.templates.val H tp B permit (W permit)
      (fun k hk => (htp k (by omega)).2) (hW permit) _ hsat
    intro k hk ht
    obtain ⟨ht2, he⟩ := hpe k (by omega)
    have : (lk.links.val[k]'(by omega)).tpl.val = tp k := (htp k (by omega)).1
    have e : lk.templates.val[(lk.links.val[k]'(by omega)).tpl.val] = lk.templates.val[tp k] := by
      simp only [this]
    rw [e] at he
    exact he
  have hsearch : ∀ permit wk stack refs fields seen tres,
      authz.any_link_sat EI lk ix permit hp hr st rq vars ents wk stack refs fields seen tres ⦃ out =>
        (∃ b, out.1 = .Ok b ∧
          (b = true ↔ Proof.hasSat (if permit then .permit else .forbid) L req es = true)) ∨
        out.1 = .Err .OutOfMemory ⦄ := by
    intro permit wk stack refs fields seen tres
    apply WP.spec_mono (any_link_sat_spec EI st rq vars ents hplat lk ix permit hp hr h2 hh2
      ⟨hix.1, hix.2.1, hix.2.2.1⟩ H tp B htp hH hB hC (W permit) (hW permit) wk stack refs fields
      seen tres)
    intro out h
    rcases h with ⟨b, hb, hbi⟩ | h
    · exact .inl ⟨b, hb, hbi.trans (hiff permit)⟩
    · exact .inr h
  unfold authz.decide
  apply WP.spec_bind (hexec wk stack refs fields res)
  rintro ⟨r, wk1, stack1, refs1, fields1, res1⟩ h
  rcases h with ⟨hr, hst⟩ | hoom
  swap
  · simp only at hoom; subst hoom
    simp [core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only at hr; subst hr
  have hst' : ProgRun.ResR res1
      #[if decide ((isAuthorized req es S).decision = .allow) then 1 else 0] := by
    simpa using hst
  obtain ⟨x, hx, hxe⟩ := Authz.slot_decision hst'
  simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, hx, Std.bind_ok, ht0,
    ↓reduceIte]
  rw [hhp, Std.bind_ok, hhr, Std.bind_ok]
  have hdec := Proof.decision_eq req es (S ++ L)
  have hdS := Proof.decision_eq req es S
  rw [Proof.hasSat_append, Proof.hasSat_append] at hdec
  split
  · -- the static policies allow
    rename_i hx1
    have hSa : (isAuthorized req es S).decision = .allow := by simpa using hxe.1 hx1
    rw [hdS] at hSa
    apply WP.spec_bind (hsearch false wk1 stack1 refs1 fields1 res1 tres)
    rintro ⟨r1, wk2, stack2, refs2, fields2, res2, tres1⟩ h
    rcases h with ⟨b, hb, hbi⟩ | hoom
    · simp only at hb; subst hb
      simp only [uncurry_apply_pair, Std.bind_ok]
      rw [WP.spec_ok]
      refine ⟨fun f h => (by cases h), fun allow h => ?_⟩
      simp only [core.result.Result.Ok.injEq] at h
      subst h
      simp only [Bool.false_eq_true, ↓reduceIte] at hbi
      rw [hdec]
      cases hb : b <;> cases hfS : Proof.hasSat .forbid S req es <;>
        cases hpS : Proof.hasSat .permit S req es <;> simp_all
    · simp only at hoom; subst hoom
      simp [
        core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
        core.convert.FromSame.from]
  rename_i hx1
  have hSd : (isAuthorized req es S).decision ≠ .allow := fun e => hx1 (hxe.2 (by simpa using e))
  rw [hdS] at hSd
  apply WP.spec_bind (hsearch true wk1 stack1 refs1 fields1 res1 tres)
  rintro ⟨r1, wk2, stack2, refs2, fields2, res2, tres1⟩ h
  rcases h with ⟨b1, hb1, hbi1⟩ | hoom
  swap
  · simp only at hoom; subst hoom
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only at hb1; subst hb1
  simp only [uncurry_apply_pair, Std.bind_ok]
  simp only [↓reduceIte] at hbi1
  split
  swap
  · -- no permit link is satisfied
    rename_i hpl
    rw [WP.spec_ok]
    refine ⟨fun f h => (by cases h), fun allow h => ?_⟩
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    rw [hdec]
    cases hfS : Proof.hasSat .forbid S req es <;> cases hpS : Proof.hasSat .permit S req es <;>
      cases hfL : Proof.hasSat .forbid L req es <;> cases hpL : Proof.hasSat .permit L req es <;>
      simp_all
  rename_i hpl
  apply WP.spec_bind (hsearch false wk2 stack2 refs2 fields2 res2 tres1)
  rintro ⟨r2, wk3, stack3, refs3, fields3, res3, tres2⟩ h
  rcases h with ⟨b2, hb2, hbi2⟩ | hoom
  swap
  · simp only at hoom; subst hoom
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only at hb2; subst hb2
  simp only [uncurry_apply_pair, Std.bind_ok]
  simp only [Bool.false_eq_true, ↓reduceIte] at hbi2
  split
  · -- a forbid link is satisfied
    rename_i hfl
    rw [WP.spec_ok]
    refine ⟨fun f h => (by cases h), fun allow h => ?_⟩
    simp only [core.result.Result.Ok.injEq] at h
    subst h
    rw [hdec]
    simp_all
  rename_i hfl
  rw [hf]
  simp only
  apply WP.spec_bind (hfok wk3 stack3 refs3 fields3 tres2)
  rintro ⟨r3, wk4, stack4, refs4, fields4, tres3⟩ h3
  rcases h3 with ⟨hr3, hst3⟩ | hoom3
  swap
  · simp only at hoom3; subst hoom3
    simp [
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
      core.convert.FromSame.from]
  simp only at hr3; subst hr3
  obtain ⟨y, hy, hye⟩ := Authz.slot_decision hst3
  simp only [uncurry_apply_pair, Std.bind_ok, hy]
  rw [WP.spec_ok]
  refine ⟨fun f h => (by cases h), fun allow h => ?_⟩
  simp only [core.result.Result.Ok.injEq] at h
  subst h
  rw [hdec]
  have hpL : Proof.hasSat .permit L req es = true := hbi1.1 hpl
  have hfL : Proof.hasSat .forbid L req es = false := by
    cases h : Proof.hasSat .forbid L req es
    · rfl
    · exact absurd (hbi2.2 h) hfl
  rw [hpL, hfL]
  cases hfS : Proof.hasSat .forbid S req es
  · have : ¬ y = 1#u8 := fun e => by have := hye.1 e; rw [hfS] at this; cases this
    simp [this]
  · have : y = 1#u8 := hye.2 hfS
    simp [this]

end CedarxProofs.Links
