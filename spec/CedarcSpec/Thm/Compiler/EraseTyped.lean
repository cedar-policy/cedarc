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
  CedarcSpec.Thm.Compiler.EraseTyped — typed facts about `InstrSem.erase`.

  `erase` rebuilds sets with `Set.make`, so it is not injective in general (a
  set that is not sorted and the sorted one erase to the same value), but it
  is on canonical values of one Cedar type (`erase_inj`). This is what makes
  the comparison operators (`==`, `contains`, `containsAll`, `containsAny`)
  agree with Cedar's on erased well-typed operands. The other operators read
  only shapes and payloads that `erase` keeps, and the extension opcodes are
  Cedar's `call` on extension values, which `erase` keeps, so for these the
  erased and unerased operators return the same result, not just the same
  result up to `erase`.

  This file is not a `module`: it uses `InstanceOfType`, which lives in a
  non-module file of the Cedar spec.
-/
import CedarcSpec.Thm.ListLemmas
import CedarcSpec.Thm.Compiler.EraseOps
import Cedar.Thm.Validation.Typechecker.Types
import Cedar.Thm.WellTyped.Expr.Definition

namespace Cedarc.Compiler

open Cedarx Cedarx.InstrSem
open Cedar.Spec Cedar.Data Cedar.Validation Cedar.Thm
open Cedarx.Packed (Canonical CanonicalList CanonicalFields CanonicalList_iff
  CanonicalFields_iff)

/-! ### Injectivity on canonical values of one type -/

/-- `erase` is injective at `v` among canonical values of `v`'s type. -/
def EraseInj (v : Value) : Prop :=
  ∀ (env : TypeEnv) (w : Value) (τ : CedarType), InstanceOfType env v τ → InstanceOfType env w τ →
    Canonical v → Canonical w → erase v = erase w → v = w

/-- Two field lists whose erasures agree are equal, if `erase` is injective on
    values bound to the same key. -/
theorem fields_eq_of_erase :
    ∀ (kvs kws : List (Attr × Value)),
      (∀ k v w, (k, v) ∈ kvs → (k, w) ∈ kws → erase v = erase w → v = w) →
      eraseFields kvs = eraseFields kws → kvs = kws
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by rw [eraseFields, eraseFields] at h; cases h
  | (_, _) :: _, [], _, h => by rw [eraseFields, eraseFields] at h; cases h
  | (k, v) :: kvs, (k', w) :: kws, hi, h => by
    rw [eraseFields, eraseFields] at h
    simp only [List.cons.injEq, Prod.mk.injEq] at h
    obtain ⟨⟨rfl, hvw⟩, ht⟩ := h
    have hv : v = w := hi k v w (by simp) (by simp) hvw
    subst hv
    rw [fields_eq_of_erase kvs kws
      (fun k₁ v₁ w₁ h₁ h₂ => hi k₁ v₁ w₁ (List.mem_cons_of_mem _ h₁) (List.mem_cons_of_mem _ h₂)) ht]

mutual
theorem erase_inj_aux : ∀ (v : Value), EraseInj v
  | .prim p => by
    intro env w τ hv hw _ _ h
    rw [erase_prim] at h
    cases hv <;> cases hw <;> first | rfl | (rw [erase] at h; cases h; rfl)
  | .ext x => by
    intro env w τ hv hw _ _ h
    cases hv with
    | instance_of_ext _ _ _ =>
      cases hw with
      | instance_of_ext y _ _ =>
        rw [erase, erase] at h; exact h
  | .set (.mk vs) => by
    intro env w τ hv hw cv cw h
    have ih := erase_inj_list vs
    cases hv with
    | instance_of_set _ ty hvs =>
      cases hw with
      | instance_of_set s ty hws =>
        rcases s with ⟨ws⟩
        simp only [Canonical] at cv cw
        rw [erase_set_mk, erase_set_mk] at h
        simp only [Value.set.injEq] at h
        have hcv := CanonicalList_iff.mp cv.2
        have hcw := CanonicalList_iff.mp cw.2
        congr 1
        rw [Set.eq_means_eqv cv.1 cw.1]
        simp only [Set.elts]
        constructor
        · intro x hx
          have hm : erase x ∈ Set.make (eraseList ws) := by
            rw [← h, Set.mem_make, eraseList_eq_map]; exact List.mem_map_of_mem hx
          rw [Set.mem_make, eraseList_eq_map, List.mem_map] at hm
          obtain ⟨y, hy, hxy⟩ := hm
          have := ih x hx env y ty (hvs x ((Set.mem_set_iff_mem_mk x vs).mpr hx))
            (hws y ((Set.mem_set_iff_mem_mk y ws).mpr hy)) (hcv x hx) (hcw y hy) hxy.symm
          subst this; exact hy
        · intro y hy
          have hm : erase y ∈ Set.make (eraseList vs) := by
            rw [h, Set.mem_make, eraseList_eq_map]; exact List.mem_map_of_mem hy
          rw [Set.mem_make, eraseList_eq_map, List.mem_map] at hm
          obtain ⟨x, hx, hxy⟩ := hm
          have := ih x hx env y ty (hvs x ((Set.mem_set_iff_mem_mk x vs).mpr hx))
            (hws y ((Set.mem_set_iff_mem_mk y ws).mpr hy)) (hcv x hx) (hcw y hy) hxy
          subst this; exact hx
  | .record (.mk kvs) => by
    intro env w τ hv hw cv cw h
    have ih := erase_inj_fields kvs
    cases hv with
    | instance_of_record _ rty hc₁ hf₁ _ =>
      cases hw with
      | instance_of_record m rty hc₂ hf₂ _ =>
        rcases m with ⟨kws⟩
        simp only [Canonical] at cv cw
        rw [erase_record_mk, erase_record_mk] at h
        simp only [Value.record.injEq, Map.mk.injEq] at h
        congr 2
        refine fields_eq_of_erase kvs kws ?_ h
        intro k v w hv hw hvw
        have fv : (Map.mk kvs).find? k = some v :=
          (Map.in_list_iff_find?_some cv.1).mp (by simpa [Map.toList] using hv)
        have fw : (Map.mk kws).find? k = some w :=
          (Map.in_list_iff_find?_some cw.1).mp (by simpa [Map.toList] using hw)
        have hrc : rty.contains k := hc₁ k (Map.contains_iff_some_find?.mpr ⟨v, fv⟩)
        obtain ⟨qty, hq⟩ := Map.contains_iff_some_find?.mp hrc
        exact ih (k, v) hv env w qty.getType (hf₁ k v qty fv hq) (hf₂ k w qty fw hq)
          (CanonicalFields_iff.mp cv.2 (k, v) hv) (CanonicalFields_iff.mp cw.2 (k, w) hw) hvw

theorem erase_inj_list : ∀ (vs : List Value), ∀ x ∈ vs, EraseInj x
  | [], _, hx => by cases hx
  | v :: vs, x, hx => by
    cases hx with
    | head => exact erase_inj_aux v
    | tail _ hx => exact erase_inj_list vs x hx

theorem erase_inj_fields : ∀ (kvs : List (Attr × Value)), ∀ kv ∈ kvs, EraseInj kv.2
  | [], _, hx => by cases hx
  | (k, v) :: kvs, kv, hx => by
    cases hx with
    | head => exact erase_inj_aux v
    | tail _ hx => exact erase_inj_fields kvs kv hx
end

/-- `erase` is injective on canonical values of one type. -/
theorem erase_inj {env : TypeEnv} {v w : Value} {τ : CedarType}
    (hv : InstanceOfType env v τ) (hw : InstanceOfType env w τ)
    (cv : Canonical v) (cw : Canonical w) (h : erase v = erase w) : v = w :=
  erase_inj_aux v env w τ hv hw cv cw h

/-- Membership in an erased set, for canonical elements of one type. -/
theorem erase_mem_iff {env : TypeEnv} {τ : CedarType} {vs : List Value} {y : Value}
    (hvs : ∀ x ∈ vs, InstanceOfType env x τ ∧ Canonical x)
    (hy : InstanceOfType env y τ) (cy : Canonical y) :
    erase y ∈ Set.make (eraseList vs) ↔ y ∈ vs := by
  rw [Set.mem_make, eraseList_eq_map, List.mem_map]
  constructor
  · rintro ⟨x, hx, hxy⟩
    have := erase_inj (hvs x hx).1 hy (hvs x hx).2 cy hxy
    subst this; exact hx
  · intro h; exact ⟨y, h, rfl⟩

/-- A canonical set of elements of one type, unpacked. -/
theorem set_elems {env : TypeEnv} {v : Value} {τ : CedarType}
    (hv : InstanceOfType env v (.set τ)) (cv : Canonical v) :
    ∃ vs, v = .set (Set.mk vs) ∧ (∀ x ∈ vs, InstanceOfType env x τ ∧ Canonical x) := by
  cases hv with
  | instance_of_set s _ h₁ =>
    rcases s with ⟨vs⟩
    simp only [Canonical] at cv
    exact ⟨vs, rfl, fun x hx =>
      ⟨h₁ x ((Set.mem_set_iff_mem_mk x vs).mpr hx), CanonicalList_iff.mp cv.2 x hx⟩⟩

/-- A canonical set of primitive values erases to itself. -/
theorem erase_set_prims {vs : List Value} (hp : ∀ x ∈ vs, ∃ p, x = .prim p)
    (hwf : (Set.mk vs).WellFormed) : erase (.set (Set.mk vs)) = .set (Set.mk vs) := by
  rw [erase_set_mk, eraseList_eq_map]
  have hm : vs.map erase = vs := by
    conv => rhs; rw [← List.map_id vs]
    apply List.map_congr_left
    intro x hx
    obtain ⟨p, rfl⟩ := hp x hx
    exact erase_prim p
  rw [hm, Set.make_sorted ((Set.wf_iff_sorted _).mp hwf)]

/-! ### Operators -/

/-- On well-typed operands, the erased unary operator returns what Cedar's
    does. -/
theorem apply₁_erase_eq {env : TypeEnv} {op : UnaryOp} {x : TypedExpr} {ty : CedarType}
    {v : Value} (hwt : UnaryOp.WellTyped op x ty) (hv : InstanceOfType env v x.typeOf) :
    apply₁ op (erase v) = apply₁ op v := by
  cases hwt with
  | isEmpty h₁ =>
    rw [h₁] at hv
    cases hv with
    | instance_of_set s _ _ =>
      rcases s with ⟨vs⟩
      rw [erase_set_mk]
      simp only [apply₁]
      congr 3
      rw [Bool.eq_iff_iff, Set.isEmpty_make, Set.isEmpty_iff_eq_empty, Set.empty,
        eraseList_eq_map, List.map_eq_nil_iff, Set.mk.injEq]
  | not h₁ | neg h₁ | like h₁ | is h₁ =>
    rw [h₁] at hv
    cases hv
    rw [erase_prim]

theorem apply₁_erase {env : TypeEnv} {op : UnaryOp} {x : TypedExpr} {ty : CedarType}
    {v : Value} (hwt : UnaryOp.WellTyped op x ty) (hv : InstanceOfType env v x.typeOf) :
    (apply₁ op (erase v)).map erase = (apply₁ op v).map erase := by
  rw [apply₁_erase_eq hwt hv]

/-- On well-typed canonical operands, the erased binary operator returns what
    Cedar's does. The literal hypotheses cover `eq_lit`, whose operand types may
    differ. -/
theorem apply₂_erase_eq {env : TypeEnv} {op : BinaryOp} {x₁ x₂ : TypedExpr} {ty : CedarType}
    {v₁ v₂ : Value} {es : Entities}
    (hwt : BinaryOp.WellTyped env op x₁ x₂ ty)
    (hv₁ : InstanceOfType env v₁ x₁.typeOf) (hv₂ : InstanceOfType env v₂ x₂.typeOf)
    (hl₁ : ∀ p t, x₁ = .lit p t → v₁ = .prim p) (hl₂ : ∀ p t, x₂ = .lit p t → v₂ = .prim p)
    (cv₁ : Canonical v₁) (cv₂ : Canonical v₂) :
    apply₂ op (erase v₁) (erase v₂) es = apply₂ op v₁ v₂ es := by
  cases hwt with
  | eq_lit =>
    rw [hl₁ _ _ rfl, hl₂ _ _ rfl, erase_prim, erase_prim]
  | eq_entity h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    cases hv₁; cases hv₂
    rw [erase_prim, erase_prim]
  | eq h =>
    rw [h] at hv₁
    simp only [apply₂]
    congr 3
    rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq]
    constructor
    · exact erase_inj hv₁ hv₂ cv₁ cv₂
    · intro h; rw [h]
  | memₑ h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    cases hv₁; cases hv₂
    rw [erase_prim, erase_prim]
  | memₛ h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    cases hv₁
    obtain ⟨vs, rfl, hvs⟩ := set_elems hv₂ cv₂
    have hwf : (Set.mk vs).WellFormed := by simp only [Canonical] at cv₂; exact cv₂.1
    rw [erase_prim, erase_set_prims _ hwf]
    intro x hx
    have := (hvs x hx).1
    cases this
    exact ⟨_, rfl⟩
  | less_int h₁ h₂ | lessEq_int h₁ h₂ | add h₁ h₂ | sub h₁ h₂ | mul h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    cases hv₁; cases hv₂
    rw [erase_prim, erase_prim]
  | less_datetime h₁ h₂ | lessEq_datetime h₁ h₂ | less_duration h₁ h₂ | lessEq_duration h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    cases hv₁ with
    | instance_of_ext a _ ha =>
      cases hv₂ with
      | instance_of_ext b _ hb =>
        rw [erase, erase]
  | contains h₁ =>
    rw [h₁] at hv₁
    obtain ⟨vs, rfl, hvs⟩ := set_elems hv₁ cv₁
    rw [erase_set_mk]
    simp only [apply₂]
    congr 3
    rw [Bool.eq_iff_iff, Set.contains_prop_bool_equiv, Set.contains_prop_bool_equiv,
      erase_mem_iff hvs hv₂ cv₂, Set.mem_set_iff_mem_mk]
  | containsAll h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    obtain ⟨vs, rfl, hvs⟩ := set_elems hv₁ cv₁
    obtain ⟨ws, rfl, hws⟩ := set_elems hv₂ cv₂
    rw [erase_set_mk, erase_set_mk]
    simp only [apply₂]
    congr 3
    have hs : ∀ {s₁ s₂ : Set Value}, s₁.subset s₂ = true ↔ ∀ a, a ∈ s₁ → a ∈ s₂ :=
      Set.subset_def
    rw [Bool.eq_iff_iff, hs, hs]
    constructor
    · intro h y hy
      rw [← Set.mem_set_iff_mem_mk] at hy ⊢
      have hw := hws y hy
      have := h (erase y) ((erase_mem_iff hws hw.1 hw.2).mpr hy)
      exact (erase_mem_iff hvs hw.1 hw.2).mp this
    · intro h a ha
      rw [Set.mem_make, eraseList_eq_map, List.mem_map] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      have hw := hws y hy
      exact (erase_mem_iff hvs hw.1 hw.2).mpr
        ((Set.mem_set_iff_mem_mk y vs).mp (h y ((Set.mem_set_iff_mem_mk y ws).mpr hy)))
  | containsAny h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    obtain ⟨vs, rfl, hvs⟩ := set_elems hv₁ cv₁
    obtain ⟨ws, rfl, hws⟩ := set_elems hv₂ cv₂
    rw [erase_set_mk, erase_set_mk]
    simp only [apply₂]
    congr 3
    rw [Bool.eq_iff_iff, Set.intersects_iff_exists, Set.intersects_iff_exists]
    constructor
    · rintro ⟨a, ha₁, ha₂⟩
      rw [Set.mem_make, eraseList_eq_map, List.mem_map] at ha₁
      obtain ⟨x, hx, rfl⟩ := ha₁
      have hx' := hvs x hx
      refine ⟨x, (Set.mem_set_iff_mem_mk x vs).mpr hx, (Set.mem_set_iff_mem_mk x ws).mpr ?_⟩
      exact (erase_mem_iff hws hx'.1 hx'.2).mp ha₂
    · rintro ⟨a, ha₁, ha₂⟩
      rw [← Set.mem_set_iff_mem_mk] at ha₁ ha₂
      have hx' := hvs a ha₁
      exact ⟨erase a, (erase_mem_iff hvs hx'.1 hx'.2).mpr ha₁,
        (erase_mem_iff hws hx'.1 hx'.2).mpr ha₂⟩
  | hasTag h₁ h₂ | getTag h₁ h₂ =>
    rw [h₁] at hv₁; rw [h₂] at hv₂
    cases hv₁; cases hv₂
    rw [erase_prim, erase_prim]

theorem apply₂_erase {env : TypeEnv} {op : BinaryOp} {x₁ x₂ : TypedExpr} {ty : CedarType}
    {v₁ v₂ : Value} {es : Entities}
    (hwt : BinaryOp.WellTyped env op x₁ x₂ ty)
    (hv₁ : InstanceOfType env v₁ x₁.typeOf) (hv₂ : InstanceOfType env v₂ x₂.typeOf)
    (hl₁ : ∀ p t, x₁ = .lit p t → v₁ = .prim p) (hl₂ : ∀ p t, x₂ = .lit p t → v₂ = .prim p)
    (cv₁ : Canonical v₁) (cv₂ : Canonical v₂) :
    (apply₂ op (erase v₁) (erase v₂) es).map erase = (apply₂ op v₁ v₂ es).map erase := by
  rw [apply₂_erase_eq hwt hv₁ hv₂ hl₁ hl₂ cv₁ cv₂]

/-! ### Extension calls -/

/-- IP addresses are their own erasure. -/
theorem eraseList_ip {env : TypeEnv} : ∀ {vs : List Value} {args : List TypedExpr},
    List.Forall₂ (fun v x => InstanceOfType env v x.typeOf) vs args →
    (∀ x ∈ args, x.typeOf = .ext .ipAddr) → eraseList vs = vs
  | [], [], .nil, _ => by rw [eraseList]
  | _ :: _, x :: _, .cons hv hr, ha => by
    rw [ha x List.mem_cons_self] at hv
    cases hv with
    | instance_of_ext a _ hi =>
      cases a <;> simp only [InstanceOfExtType] at hi
      rw [eraseList, erase, eraseList_ip hr (fun y hy => ha y (List.mem_cons_of_mem _ hy))]

/-- On well-typed arguments, an erased extension opcode returns what Cedar's
    `call` does. -/
theorem extCall_erase_eq {env : TypeEnv} {xfn : ExtFun} {args : List TypedExpr}
    {ty : CedarType} {vs : List Value} {op : ExtOp}
    (hwt : ExtFun.WellTyped xfn args ty)
    (hvs : List.Forall₂ (fun v x => InstanceOfType env v x.typeOf) vs args)
    (hop : extOpsOf xfn args.length = some [.ext op]) :
    extArity op = vs.length ∧ extCall op (eraseList vs) = call xfn vs := by
  cases hwt <;> simp only [extOpsOf, Option.some.injEq, List.cons.injEq, Instr.ext.injEq,
    reduceCtorEq, and_true] at hop <;> subst hop
  case isInRange x₁ xs h₁ _ h₃ =>
    refine ⟨by rw [extArity]; exact (forall₂_length hvs).symm, ?_⟩
    have hip : ∀ x ∈ x₁ :: xs, x.typeOf = .ext .ipAddr := by
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h₁
      · exact h₃ x hx
    rw [extCall, eraseList_ip hvs hip]
    rfl
  all_goals first
    | (rename_i x₁ h₁
       cases hvs with
       | cons hx₁ hr =>
         cases hr with
         | nil =>
           rw [h₁] at hx₁
           cases hx₁ with
           | instance_of_ext a _ ha =>
             cases a <;> simp only [InstanceOfExtType] at ha
             refine ⟨rfl, ?_⟩
             rw [eraseList, eraseList, erase, extCall]
             all_goals rfl)
    | (rename_i x₁ x₂ h₁ h₂
       cases hvs with
       | cons hx₁ hr =>
         cases hr with
         | cons hx₂ hr =>
           cases hr with
           | nil =>
             rw [h₁] at hx₁; rw [h₂] at hx₂
             cases hx₁ with
             | instance_of_ext a _ ha =>
               cases hx₂ with
               | instance_of_ext b _ hb =>
                 cases a <;> simp only [InstanceOfExtType] at ha
                 cases b <;> simp only [InstanceOfExtType] at hb
                 refine ⟨rfl, ?_⟩
                 rw [eraseList, eraseList, eraseList, erase, erase, extCall]
                 all_goals rfl)

theorem call_erase_op {env : TypeEnv} {xfn : ExtFun} {args : List TypedExpr}
    {ty : CedarType} {vs : List Value} {op : ExtOp}
    (hwt : ExtFun.WellTyped xfn args ty)
    (hvs : List.Forall₂ (fun v x => InstanceOfType env v x.typeOf) vs args)
    (hop : extOpsOf xfn args.length = some [.ext op]) :
    extArity op = vs.length ∧ (extCall op (eraseList vs)).map erase = (call xfn vs).map erase := by
  obtain ⟨h₁, h₂⟩ := extCall_erase_eq hwt hvs hop
  exact ⟨h₁, by rw [h₂]⟩

/-- No extension function compiles to no instruction. -/
theorem call_erase_nil {env : TypeEnv} {xfn : ExtFun} {args : List TypedExpr}
    {ty : CedarType} {vs : List Value}
    (hwt : ExtFun.WellTyped xfn args ty)
    (_hvs : List.Forall₂ (fun v x => InstanceOfType env v x.typeOf) vs args)
    (hop : extOpsOf xfn args.length = some []) :
    ∃ v, vs = [v] ∧ (call xfn vs).map erase = .ok (erase v) := by
  cases hwt <;> simp only [extOpsOf, Option.some.injEq, reduceCtorEq] at hop

end Cedarc.Compiler