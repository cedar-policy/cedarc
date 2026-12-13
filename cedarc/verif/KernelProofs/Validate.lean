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

import KernelProofs.CombBinary

/-!
# Request environments and entity names

`request_types_rel`, `environments_rel` and `check_entities_rel`: the kernel's
`request_types`, `environments` and `check_entities` (`cedarc/kernel/src/validate.rs`) refine
`ActionSchemaEntry.requestTypes`, `Schema.environments` and `checkEntities`
(`Cedar/Validation/Validator.lean:36,46,118`). The first two give the Lean lists element by
element, in order (`List.Forall₂ RReqTy`, `List.Forall₂ REnv`). `check_entities_rel` relates
`Ok ()` to `.ok ()` and `Err n` to `.error (.unknownEntity n')` with `RName n n'` (`RChk`).
The clone lemmas of the schema types (`clone_ets_ok` … `clone_env_ok`) are here, not in
`Clone.lean`, so that the files importing `Clone.lean` are not rebuilt.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

section Clones
open cedarc_kernel.clone

theorem clone_names_ok (a : alloc.vec.Vec cedarc_kernel.types.Name) (r) (h : clone_names a = ok r) : r = a :=
  clone_loop a clone_name (fun _ _ y h => clone_name_ok _ y h) (clone_names_loop a)
    (fun out i => by rw [clone_names_loop.eq_1]) r h

theorem clone_uids_ok (a : alloc.vec.Vec cedarc_kernel.types.Uid) (r) (h : clone_uids a = ok r) : r = a :=
  clone_loop a clone_uid (fun _ _ y h => clone_uid_ok _ y h) (clone_uids_loop a)
    (fun out i => by rw [clone_uids_loop.eq_1]) r h

theorem clone_cty_opt_ok (t : Option cedarc_kernel.types.CedarType) (r) (h : clone_cty_opt t = ok r) : r = t := by
  unfold clone_cty_opt at h
  cases t with
  | none => simpa using h.symm
  | some t =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_cty_ok' _ _ hv]

theorem clone_entry_ok (e : cedarc_kernel.types.Entry) (r) (h : clone_entry e = ok r) : r = e := by
  unfold clone_entry at h
  cases e with
  | Standard s =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
    obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
    simp only [Result.ok.injEq] at h3; subst h3
    rw [clone_names_ok _ _ hv, clone_fields_ok _ _ hv1, clone_cty_opt_ok _ _ hv2]
  | Enum es =>
    obtain ⟨v, hv, h1⟩ := bind_eq_ok h
    simp only [Result.ok.injEq] at h1; subst h1; rw [clone_path_ok _ _ hv]

theorem clone_ets_ok (a : alloc.vec.Vec cedarc_kernel.types.EtsEntry) (r) (h : clone_ets a = ok r) : r = a :=
  clone_loop a (fun e => do
      let n ← clone_name e.ty
      let e1 ← clone_entry e.entry
      ok ({ ty := n, entry := e1 } : cedarc_kernel.types.EtsEntry))
    (fun _ _ y h => by
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_name_ok _ _ hv, clone_entry_ok _ _ hv1])
    (clone_ets_loop a) (fun out i => by rw [clone_ets_loop.eq_1]; split <;> simp) r h

theorem clone_act_entry_ok (e : cedarc_kernel.types.ActEntry) (r) (h : clone_act_entry e = ok r) : r = e := by
  unfold clone_act_entry at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
  obtain ⟨v3, hv3, h4⟩ := bind_eq_ok h3
  simp only [Result.ok.injEq] at h4; subst h4
  rw [clone_names_ok _ _ hv, clone_names_ok _ _ hv1, clone_uids_ok _ _ hv2, clone_fields_ok _ _ hv3]

theorem clone_acts_ok (a : alloc.vec.Vec cedarc_kernel.types.ActsEntry) (r) (h : clone_acts a = ok r) : r = a :=
  clone_loop a (fun e => do
      let u ← clone_uid e.uid
      let ae ← clone_act_entry e.entry
      ok ({ uid := u, entry := ae } : cedarc_kernel.types.ActsEntry))
    (fun _ _ y h => by
      obtain ⟨v, hv, h1⟩ := bind_eq_ok h
      obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
      simp only [Result.ok.injEq] at h2; subst h2
      rw [clone_uid_ok _ _ hv, clone_act_entry_ok _ _ hv1])
    (clone_acts_loop a) (fun out i => by rw [clone_acts_loop.eq_1]; split <;> simp) r h

theorem clone_request_type_ok (t : cedarc_kernel.types.RequestType) (r) (h : clone_request_type t = ok r) : r = t := by
  unfold clone_request_type at h
  simp only [rc_clone_bind] at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h2⟩ := bind_eq_ok h1
  obtain ⟨v2, hv2, h3⟩ := bind_eq_ok h2
  simp only [Result.ok.injEq] at h3; subst h3
  rw [clone_name_ok _ _ hv, clone_uid_ok _ _ hv1, clone_name_ok _ _ hv2]

theorem clone_env_ok (e : cedarc_kernel.types.Env) (r) (h : clone_env e = ok r) : r = e := by
  unfold clone_env at h
  simp only [rc_clone_bind, Result.ok.injEq] at h; subst h; rfl

end Clones

/-- A loop that appends, at index `i`, a list related to `F xs[i]`. -/
theorem concat_loop {α β γ : Type} (xs : List α) (R : β → γ → Prop) (F : α → List γ)
    (L : alloc.vec.Vec β → Usize → Aeneas.Std.Result (alloc.vec.Vec β))
    (step : ∀ out i r, L out i = ok r →
      (∃ h : i.val < xs.length, ∃ ys out1 i1, List.Forall₂ R ys (F xs[i.val]) ∧
         out1.val = out.val ++ ys ∧ i1.val = i.val + 1 ∧ L out1 i1 = ok r) ∨
      (xs.length ≤ i.val ∧ r = out)) :
    ∀ out i r, L out i = ok r →
      ∃ ys, r.val = out.val ++ ys ∧ List.Forall₂ R ys ((xs.drop i.val).flatMap F) := by
  intro out i r h
  induction hm : xs.length - i.val generalizing out i with
  | zero =>
    rcases step out i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · exact ⟨[], by simp, by simp [List.drop_eq_nil_of_le hi]⟩
  | succ m ih =>
    rcases step out i r h with ⟨hi, ys, out1, i1, hf, ho, hi1, h1⟩ | ⟨hi, rfl⟩
    · obtain ⟨zs, hr, hz⟩ := ih out1 i1 h1 (by omega)
      refine ⟨ys ++ zs, by rw [hr, ho, List.append_assoc], ?_⟩
      rw [List.drop_eq_getElem_cons hi, List.flatMap_cons, ← hi1]
      exact List.rel_append hf hz
    · omega

theorem flatMap_single {α γ : Type} (xs : List α) (g : α → γ) :
    xs.flatMap (fun x => [g x]) = xs.map g := by
  induction xs <;> simp_all

/-- The request type of principal `p` and resource `r` of action `a` (`requestTypes`). -/
def rtOf (a : EntityUID) (e : ActionSchemaEntry) (p r : EntityType) : RequestType :=
  { principal := p, action := a, resource := r, context := e.context }

/-- A copy of `ActionSchemaEntry.requestTypes` (`Validator.lean:36`), which is not `public` in
    its module and cannot be named here; `environments_eq` checks the copy by `rfl`. -/
def requestTypesC (action : EntityUID) (entry : ActionSchemaEntry) : List RequestType :=
  entry.appliesToPrincipal.toList.product entry.appliesToResource.toList |>.map
    (λ (principal, resource) => {
      principal,
      action,
      resource,
      context := entry.context
    })

theorem requestTypes_eq (a : EntityUID) (e : ActionSchemaEntry) :
    requestTypesC a e =
      e.appliesToPrincipal.elts.flatMap (fun p => e.appliesToResource.elts.map (rtOf a e p)) := by
  unfold requestTypesC List.product Set.toList
  simp only [List.map_flatMap, List.map_map]
  rfl

theorem request_types_inner_rel {a : cedarc_kernel.types.Uid} {a' : EntityUID}
    {e : cedarc_kernel.types.ActEntry} {e' : ActionSchemaEntry} (ha : RUid a a') (he : RActEntry e e')
    {i : Usize} {p' : EntityType} (hp : ∃ h : i.val < e.applies_to_principal.val.length,
      RName e.applies_to_principal.val[i.val] p') :
    ∀ out j r, cedarc_kernel.validate.request_types_loop0_loop0 a e.context e.applies_to_principal
        e.applies_to_resource out i j = ok r →
      ∃ ys, r.val = out.val ++ ys ∧
        List.Forall₂ RReqTy ys ((e'.appliesToResource.elts.drop j.val).flatMap (fun r => [rtOf a' e' p' r])) := by
  have hrl := he.2.1.length_eq
  refine concat_loop e'.appliesToResource.elts RReqTy _ _ (fun out j r h => ?_)
  rw [cedarc_kernel.validate.request_types_loop0_loop0.eq_1] at h
  split at h
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [rc_new_bind] at h
    obtain ⟨n, hn, h1⟩ := bind_eq_ok h
    obtain ⟨n1, hn1, h2⟩ := bind_eq_ok h1
    obtain ⟨u, hu, h3⟩ := bind_eq_ok h2
    obtain ⟨n2, hn2, h4⟩ := bind_eq_ok h3
    obtain ⟨n3, hn3, h5⟩ := bind_eq_ok h4
    obtain ⟨v1, hv1, h6⟩ := bind_eq_ok h5
    obtain ⟨out1, ho, h7⟩ := bind_eq_ok h6
    obtain ⟨j1, hj1, h8⟩ := bind_eq_ok h7
    obtain ⟨_, rfl⟩ := index_eq_ok hn
    obtain ⟨_, rfl⟩ := index_eq_ok hn2
    rw [clone_name_ok _ _ hn1] at ho
    rw [clone_uid_ok _ _ hu, clone_name_ok _ _ hn3, clone_fields_ok _ _ hv1] at ho
    have hjl : j.val < e'.appliesToResource.elts.length := by omega
    have er := he.2.1.get hj hjl
    simp only [List.get_eq_getElem] at er
    obtain ⟨_, hp⟩ := hp
    refine Or.inl ⟨hjl, _, out1, j1, List.Forall₂.cons ?_ List.Forall₂.nil, push_eq_ok ho,
      add1_eq_ok hj1, h8⟩
    exact ⟨hp, ha, er, he.2.2.2⟩
  · rename_i hj; rw [usize_lt_len] at hj
    simp only [Result.ok.injEq] at h
    exact Or.inr ⟨by omega, h.symm⟩

theorem request_types_rel {a : cedarc_kernel.types.Uid} {a' : EntityUID}
    {e : cedarc_kernel.types.ActEntry} {e' : ActionSchemaEntry} (ha : RUid a a') (he : RActEntry e e')
    {r} (h : cedarc_kernel.validate.request_types a e = ok r) :
    List.Forall₂ RReqTy r.val (requestTypesC a' e') := by
  have hpl := he.1.length_eq
  obtain ⟨ys, hr, hf⟩ := concat_loop e'.appliesToPrincipal.elts RReqTy
    (fun p => e'.appliesToResource.elts.map (rtOf a' e' p)) _ (fun out i r h => by
      rw [cedarc_kernel.validate.request_types_loop0.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨out1, ho, h1⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h2⟩ := bind_eq_ok h1
        have hil : i.val < e'.appliesToPrincipal.elts.length := by omega
        have ep := he.1.get hi hil
        simp only [List.get_eq_getElem] at ep
        obtain ⟨ys, hr, hf⟩ := request_types_inner_rel ha he ⟨hi, ep⟩ out 0#usize out1 ho
        rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, flatMap_single] at hf
        exact Or.inl ⟨hil, ys, out1, i1, hf, hr, add1_eq_ok hi1, h2⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, ← requestTypes_eq] at hf
  simpa [hr] using hf

/-- The environment of request type `rt` (`Schema.environments`). -/
def envOf (s : Schema) (rt : RequestType) : TypeEnv :=
  { ets := s.ets, acts := s.acts, reqty := rt }

theorem environments_eq (s : Schema) :
    s.environments = s.acts.toList.flatMap (fun p => (requestTypesC p.1 p.2).map (envOf s)) := by
  have : s.environments = (s.acts.toList.flatMap (fun (a, e) => requestTypesC a e)).map (envOf s) := by
    unfold Schema.environments; rfl
  rw [this, List.map_flatMap]

theorem environments_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {r} (h : cedarc_kernel.validate.environments s = ok r) :
    List.Forall₂ REnv r.val s'.environments := by
  have hal := hs.2.length_eq
  unfold cedarc_kernel.validate.environments at h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  rw [clone_ets_ok _ _ hv, rc_new_bind] at h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  rw [clone_acts_ok _ _ hv1, rc_new_bind] at h
  obtain ⟨ys, hr, hf⟩ := concat_loop s'.acts.toList REnv
    (fun p => (requestTypesC p.1 p.2).map (envOf s'))
    (fun out i => cedarc_kernel.validate.environments_loop0 s.acts s.ets s.acts out i)
    (fun out i r h => by
      rw [cedarc_kernel.validate.environments_loop0.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨ae, hae, h1⟩ := bind_eq_ok h
        obtain ⟨rts, hrts, h2⟩ := bind_eq_ok h1
        obtain ⟨out1, ho, h3⟩ := bind_eq_ok h2
        obtain ⟨i1, hi1, h4⟩ := bind_eq_ok h3
        obtain ⟨_, rfl⟩ := index_eq_ok hae
        have hil : i.val < s'.acts.toList.length := by omega
        have ea := hs.2.get hi hil
        simp only [List.get_eq_getElem] at ea
        have hrt := request_types_rel ea.1 ea.2 hrts
        have hrl := hrt.length_eq
        obtain ⟨ys, hr, hf⟩ := concat_loop (requestTypesC s'.acts.toList[i.val].1 s'.acts.toList[i.val].2)
          REnv (fun rt => [envOf s' rt])
          (fun out j => cedarc_kernel.validate.environments_loop0_loop0 s.ets s.acts out rts j)
          (fun out j r h => by
            rw [cedarc_kernel.validate.environments_loop0_loop0.eq_1] at h
            split at h
            · rename_i hj; rw [usize_lt_len] at hj
              obtain ⟨v1, hv1, h1⟩ := bind_eq_ok h
              obtain ⟨v2, hv2, h2⟩ := bind_eq_ok h1
              obtain ⟨rt, hrt', h3⟩ := bind_eq_ok h2
              obtain ⟨rt1, hrt1, h4⟩ := bind_eq_ok h3
              simp only [rc_new_bind] at h4
              obtain ⟨out1, ho, h5⟩ := bind_eq_ok h4
              obtain ⟨j1, hj1, h6⟩ := bind_eq_ok h5
              obtain ⟨_, rfl⟩ := index_eq_ok hrt'
              simp only [alloc.rc.Rc.Insts.CoreCloneClone.clone, Result.ok.injEq] at hv1 hv2
              subst hv1 hv2
              rw [clone_request_type_ok _ _ hrt1] at ho
              have hjl : j.val < (requestTypesC s'.acts.toList[i.val].1 s'.acts.toList[i.val].2).length := by
                omega
              have er := hrt.get hj hjl
              simp only [List.get_eq_getElem] at er
              exact Or.inl ⟨hjl, _, out1, j1, List.Forall₂.cons ⟨hs.1, hs.2, er⟩ List.Forall₂.nil,
                push_eq_ok ho, add1_eq_ok hj1, h6⟩
            · rename_i hj; rw [usize_lt_len] at hj
              simp only [Result.ok.injEq] at h
              exact Or.inr ⟨by omega, h.symm⟩) out 0#usize out1 ho
        rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, flatMap_single] at hf
        exact Or.inl ⟨hil, ys, out1, i1, hf, hr, add1_eq_ok hi1, h4⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  rw [show (0#usize : Usize).val = 0 from rfl, List.drop_zero, ← environments_eq] at hf
  simp only [alloc.vec.Vec.new] at hr
  rw [hr]; exact hf

/-! ### `checkEntities` -/

/-- The kernel's answer of `check_entities` against Lean's: `Ok` to `.ok`, `Err n` to
    `.error (.unknownEntity n')` with `RName n n'`. -/
def RChk : core.result.Result Unit cedarc_kernel.types.Name → Except TypeError Unit → Prop
  | .Ok _, .ok _ => True
  | .Err n, .error (.unknownEntity n') => RName n n'
  | _, _ => False

theorem chk_ok {u : Unit} {e1 : Except TypeError Unit} (h : RChk (.Ok u) e1)
    (g : Unit → Except TypeError Unit) : (e1 >>= g) = g () := by
  cases e1 with
  | error e => simp [RChk] at h
  | ok _ => rfl

theorem chk_err {n : cedarc_kernel.types.Name} {e1 : Except TypeError Unit} (h : RChk (.Err n) e1)
    (g : Unit → Except TypeError Unit) : RChk (.Err n) (e1 >>= g) := by
  cases e1 with
  | ok _ => simp [RChk] at h
  | error e => exact h

/-- A loop over `l` that stops at the first `Err`, as `l.forM f`. -/
theorem chk_loop {γ : Type} (l : List γ) (f : γ → Except TypeError Unit)
    (L : Usize → Aeneas.Std.Result (core.result.Result Unit cedarc_kernel.types.Name))
    (step : ∀ i r, L i = ok r →
      (∃ h : i.val < l.length, ∃ r0, RChk r0 (f l[i.val]) ∧
        ((∃ n, r0 = .Err n ∧ r = r0) ∨
         (∃ u, r0 = .Ok u ∧ ∃ i1 : Usize, i1.val = i.val + 1 ∧ L i1 = ok r))) ∨
      (l.length ≤ i.val ∧ r = .Ok ())) :
    ∀ i r, L i = ok r → RChk r ((l.drop i.val).forM f) := by
  intro i r h
  induction hm : l.length - i.val generalizing i with
  | zero =>
    rcases step i r h with ⟨hi, _⟩ | ⟨hi, rfl⟩
    · omega
    · rw [List.drop_eq_nil_of_le hi]; simp [RChk, pure, Except.pure]
  | succ m ih =>
    rcases step i r h with ⟨hi, r0, hr0, ⟨n, rfl, rfl⟩ | ⟨u, rfl, i1, hi1, h1⟩⟩ | ⟨hi, rfl⟩
    · rw [List.drop_eq_getElem_cons hi]; simp only [List.forM]
      exact chk_err hr0 _
    · rw [List.drop_eq_getElem_cons hi]; simp only [List.forM]; rw [chk_ok hr0, ← hi1]
      exact ih i1 h1 (by omega)
    · omega

theorem ets_contain_rel {ets : alloc.vec.Vec cedarc_kernel.types.EtsEntry} {ets' : EntitySchema}
    (he : REts ets ets') {n : cedarc_kernel.types.Name} {n' : Name} (hn : RName n n')
    {r : Bool} (h : cedarc_kernel.validate.ets_contain ets n = ok r) : r = ets'.contains n' := by
  unfold cedarc_kernel.validate.ets_contain at h
  obtain ⟨o, ho, h1⟩ := bind_eq_ok h
  unfold EntitySchema.contains
  rw [map_find?_eq]
  rcases find_ets_rel he hn ho with ⟨rfl, hs⟩ | ⟨i, rfl, _, hs⟩ <;>
    simp only [Result.ok.injEq] at h1 <;> subst h1 <;> simp [hs]

theorem check_entities_rel_n : ∀ (n : Nat) (x : cedarc_kernel.types.Expr), esz x < n →
    ∀ (x' : Expr) {s : cedarc_kernel.types.Schema} {s' : Schema}, RSchema s s' → RExpr x x' →
    ∀ r, cedarc_kernel.validate.check_entities s x = ok r → RChk r (checkEntities s' x')
  | 0, _, h, _, _, _, _, _, _, _ => by omega
  | n + 1, x, hn, x', s, s', hs, hx, r, h => by
    have ih2 : ∀ (a b : cedarc_kernel.types.Expr) (a' b' : Expr), esz a < n → esz b < n →
        RExpr a a' → RExpr b b' → cedarc_kernel.validate.check_entities2 s a b = ok r →
        RChk r (checkEntities s' a' >>= fun _ => checkEntities s' b') := by
      intro a b a' b' ha hb hra hrb h
      unfold cedarc_kernel.validate.check_entities2 at h
      obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
      have e1 := check_entities_rel_n n a ha a' hs hra r1 hr1
      rcases r1 with u | m
      · rw [chk_ok e1]; exact check_entities_rel_n n b hb b' hs hrb r h1
      · simp only [Result.ok.injEq] at h1; subst h1; exact chk_err e1 _
    have hlist : ∀ (xs : alloc.vec.Vec cedarc_kernel.types.Expr) (xs' : List Expr), evsz xs < n →
        List.Forall₂ RExpr xs.val xs' → ∀ r, cedarc_kernel.validate.check_entities_list s xs = ok r →
        RChk r (xs'.attach.forM (fun x => checkEntities s' x.val)) := by
      intro xs xs' hn hx r h
      unfold cedarc_kernel.validate.check_entities_list at h
      have hl := hx.length_eq
      have := chk_loop xs'.attach (fun x => checkEntities s' x.val)
        (cedarc_kernel.validate.check_entities_list_loop s xs) (fun i r h => by
          rw [cedarc_kernel.validate.check_entities_list_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨e, he, h1⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok he
            obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
            have hil : i.val < xs'.length := by omega
            have ea := hx.get hi hil
            simp only [List.get_eq_getElem] at ea
            have e0 := check_entities_rel_n n _ (by have := evsz_get xs i.val hi; omega) _ hs ea r0 hr0
            refine Or.inl ⟨by simp; omega, r0, by simpa using e0, ?_⟩
            rcases r0 with u | m
            · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
              exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
            · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨m, rfl, h2.symm⟩
          · rename_i hi; rw [usize_lt_len] at hi
            simp only [Result.ok.injEq] at h
            exact Or.inr ⟨by simp; omega, h.symm⟩) 0#usize r h
      simpa using this
    rw [cedarc_kernel.validate.check_entities.eq_def] at h
    cases x with
    | Lit p =>
      cases x' <;> simp only [RExpr] at hx
      rename_i p'
      cases p <;> cases p' <;> simp only [RPrim] at hx <;> dsimp only at h
      · simp only [Result.ok.injEq] at h; subst h; simp [checkEntities, RChk]
      · simp only [Result.ok.injEq] at h; subst h; simp [checkEntities, RChk]
      · simp only [Result.ok.injEq] at h; subst h; simp [checkEntities, RChk]
      · rename_i u u'
        obtain ⟨b, hb, h1⟩ := bind_eq_ok h
        rw [valid_uid_rel hs.1 hx hb] at h1
        simp only [checkEntities]
        split at h1
        · rename_i hv
          simp only [Result.ok.injEq] at h1; subst h1; simp [hv, RChk]
        · rename_i hv
          obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
          rw [acts_contain_rel hs.2 hx hb1] at h2
          split at h2
          · rename_i hc
            simp only [Result.ok.injEq] at h2; subst h2; simp [hc, RChk]
          · rename_i hc
            obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
            simp only [Result.ok.injEq] at h3; subst h3
            rw [clone_name_ok _ _ hm]
            simp [hv, hc, RChk, hx.1]
    | Var v =>
      cases x' <;> simp only [RExpr] at hx
      simp only [Result.ok.injEq] at h; subst h; simp [checkEntities, RChk]
    | Ite a b c =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      rename_i a' b' c'
      simp only [esz] at hn
      try dsimp only at h
      obtain ⟨r1, hr1, h1⟩ := bind_eq_ok h
      have e1 := check_entities_rel_n n a (by omega) a' hs hx.1 r1 hr1
      simp only [checkEntities]
      rcases r1 with u | m
      · rw [chk_ok e1]
        dsimp only at h1
        obtain ⟨r2, hr2, h2⟩ := bind_eq_ok h1
        have e2 := check_entities_rel_n n b (by omega) b' hs hx.2.1 r2 hr2
        rcases r2 with u2 | m2
        · rw [chk_ok e2]; exact check_entities_rel_n n c (by omega) c' hs hx.2.2 r h2
        · simp only [Result.ok.injEq] at h2; subst h2; exact chk_err e2 _
      · simp only [Result.ok.injEq] at h1; subst h1; exact chk_err e1 _
    | And a b =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      simp only [checkEntities]
      exact ih2 a b _ _ (by omega) (by omega) hx.1 hx.2 h
    | Or a b =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      simp only [checkEntities]
      exact ih2 a b _ _ (by omega) (by omega) hx.1 hx.2 h
    | BinaryApp o a b =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      simp only [checkEntities]
      exact ih2 a b _ _ (by omega) (by omega) hx.2.1 hx.2.2 h
    | UnaryApp o a =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      rename_i o' a'
      simp only [esz] at hn
      obtain ⟨ho, ha⟩ := hx
      cases o <;> cases o' <;> simp only [RUnaryOp] at ho <;> dsimp only at h
      all_goals try (simp only [checkEntities]; exact check_entities_rel_n n a (by omega) a' hs ha r h)
      rename_i e e'
      obtain ⟨b, hb, h1⟩ := bind_eq_ok h
      rw [ets_contain_rel hs.1 ho hb] at h1
      simp only [checkEntities]
      split at h1
      · rename_i hv
        simp only [hv, Bool.true_or, ite_true]
        exact check_entities_rel_n n a (by omega) a' hs ha r h1
      · rename_i hv
        obtain ⟨b1, hb1, h2⟩ := bind_eq_ok h1
        rw [action_type_rel hs.2 ho hb1] at h2
        split at h2
        · rename_i hc
          simp only [hc, Bool.or_true, ite_true]
          exact check_entities_rel_n n a (by omega) a' hs ha r h2
        · rename_i hc
          obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
          simp only [Result.ok.injEq] at h3; subst h3
          rw [clone_name_ok _ _ hm]
          simp [hv, hc, RChk, ho]
    | GetAttr a t =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      simp only [checkEntities]
      exact check_entities_rel_n n a (by omega) _ hs hx.1 r h
    | HasAttr a t =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      simp only [checkEntities]
      exact check_entities_rel_n n a (by omega) _ hs hx.1 r h
    | ExtHasAttr a t l =>
      cases x' <;> simp only [RExpr] at hx
      try simp only [deref_bind] at h
      simp only [esz] at hn
      simp only [checkEntities]
      exact check_entities_rel_n n a (by omega) _ hs hx.1 r h
    | Set xs =>
      cases x' <;> simp only [RExpr] at hx
      rename_i xs'
      rw [RExprs_iff] at hx
      simp only [esz] at hn
      simp only [checkEntities]
      exact hlist xs xs' (by omega) hx r h
    | Call f xs =>
      cases x' <;> simp only [RExpr] at hx
      rename_i f' xs'
      have hx2 := (RExprs_iff _ _).mp hx.2
      simp only [esz] at hn
      simp only [checkEntities]
      exact hlist xs xs' (by omega) hx2 r h
    | Record axs =>
      cases x' <;> simp only [RExpr] at hx
      rename_i axs'
      rw [RAttrExprs_iff] at hx
      simp only [esz] at hn
      simp only [checkEntities]
      dsimp only at h
      unfold cedarc_kernel.validate.check_entities_rec at h
      have hl := hx.length_eq
      have := chk_loop axs'.attach₂ (fun x => checkEntities s' x.val.snd)
        (cedarc_kernel.validate.check_entities_rec_loop s axs) (fun i r h => by
          rw [cedarc_kernel.validate.check_entities_rec_loop.eq_1] at h
          split at h
          · rename_i hi; rw [usize_lt_len] at hi
            obtain ⟨p, hp, h1⟩ := bind_eq_ok h
            obtain ⟨_, rfl⟩ := index_eq_ok hp
            obtain ⟨r0, hr0, h2⟩ := bind_eq_ok h1
            have hil : i.val < axs'.length := by omega
            have ea := hx.get hi hil
            simp only [List.get_eq_getElem] at ea
            have e0 := check_entities_rel_n n _ (by have := avsz_get axs i.val hi; omega) _ hs ea.2 r0 hr0
            refine Or.inl ⟨by simp [List.attach₂]; omega, r0, by simpa [List.attach₂] using e0, ?_⟩
            rcases r0 with u | m
            · obtain ⟨i1, hi1, h3⟩ := bind_eq_ok h2
              exact Or.inr ⟨u, rfl, i1, add1_eq_ok hi1, h3⟩
            · simp only [Result.ok.injEq] at h2; exact Or.inl ⟨m, rfl, h2.symm⟩
          · rename_i hi; rw [usize_lt_len] at hi
            simp only [Result.ok.injEq] at h
            exact Or.inr ⟨by simp [List.attach₂]; omega, h.symm⟩) 0#usize r h
      simpa using this

theorem check_entities_rel {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    {x : cedarc_kernel.types.Expr} {x' : Expr} (hx : RExpr x x') {r}
    (h : cedarc_kernel.validate.check_entities s x = ok r) : RChk r (checkEntities s' x') :=
  check_entities_rel_n (esz x + 1) x (by omega) x' hs hx r h

end KernelProofs
