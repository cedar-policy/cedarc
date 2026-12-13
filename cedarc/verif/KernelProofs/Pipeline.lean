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

import KernelProofs.Typing
import KernelProofs.NormalizeM
import KernelProofs.Steps
import KernelProofs.Authorizer
import KernelProofs.Wire
import KernelProofs.DecisionPath

/-!
# The pipeline without templates

Refinement of `kernel/src/authorizer.rs` against `CedarcSpec/Exec/Authorizer.lean:94-141`:
`decision_prog`, `full_prog`, `policy_heads`, `kind_prog`, `compile_typed`,
`compile_policy_set` and `compile_artifact` against `decisionProg`, `fullProg`,
`ps.map fun p => (p.id, p.effect)`, the `match kind` of `compileTyped`, `compileTyped`,
`compilePolicySet` and `compileArtifact`. They compose `type_policies_rel` (`Typing.lean`),
`full_code_rel_steps` and `decision_code_rel_steps` (`Steps.lean`: the fixed sequences of steps,
proved against the `Step` lists of `OptPasses.lean`), `environments_rel` (`Validate.lean`),
`compile_prog_rel` (`Authorizer.lean`) and `encode_policy_set_rel` (`Wire.lean`).

`compile_artifact_rel`: on related policies, schema and metadata, if the Rust
`compile_artifact` returns bytes, `compileArtifact` returns `.ok` of the same bytes.
-/

open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err

namespace KernelProofs

open Cedarx Cedarx.Packed Cedarc

/-- `decision_prog` is `decisionProg` (`Authorizer.lean:96`). -/
theorem decision_prog_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s') {r}
    (h : cedarc_kernel.authorizer.decision_prog ps ms s = ok (.Ok r)) :
    ∃ q, decisionProg ps' ms' s' = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.decision_prog at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
  cases r1 with
  | Err _ => simp at h2
  | Ok c =>
    dsimp only at h2
    have hc := decision_code_rel_steps (environments_rel hs hv) hp hm hr1
    exact compile_prog_rel hs.1 hc 1#usize h2

/-- `full_prog` is `fullProg` (`Authorizer.lean:112`). -/
theorem full_prog_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.full_prog ps ms s mode = ok (.Ok r)) :
    ∃ q, fullProg ps' ms' s' (absMode mode) = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.full_prog at h
  obtain ⟨v, hv, h1⟩ := bind_eq_ok h
  obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
  cases r1 with
  | Err _ => simp at h2
  | Ok c =>
    dsimp only at h2
    have hsa : SharedActs (some s.acts) s'.environments := fun A hA => by
      simp only [Option.some.injEq] at hA; subst hA
      exact ⟨s'.acts, hs.2, fun e he => (environments_schema s' he).2⟩
    have hc := full_code_rel_steps (environments_rel hs hv) hsa mode hp hm hr1
    have e := compile_prog_rel hs.1 hc _ h2
    simp only [alloc.vec.Vec.len, Usize.ofNatCore_val_eq, hp.length_eq] at e
    exact e

/-- `policy_heads` is `ps.map fun p => (p.id, p.effect)` (`Authorizer.lean:125`). -/
theorem policy_heads_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {r}
    (h : cedarc_kernel.authorizer.policy_heads ps = ok r) :
    List.Forall₂ RHeader r.val (ps'.map fun p => (p.id, p.effect)) := by
  have hlen := hp.length_eq
  generalize hL : ps'.map (fun p => (p.id, p.effect)) = L
  have hLl : L.length = ps'.length := by rw [← hL]; simp
  obtain ⟨ys, hys, hq⟩ := map_loop ps.val.length
    (fun j y => ∃ h : j < L.length, RHeader y L[j])
    (fun o i => cedarc_kernel.authorizer.policy_heads_loop ps o i) (by
      intro out i r h
      rw [cedarc_kernel.authorizer.policy_heads_loop.eq_1] at h
      split at h
      · rename_i hi; rw [usize_lt_len] at hi
        obtain ⟨x, hx, h1⟩ := bind_eq_ok h
        obtain ⟨_, rfl⟩ := index_eq_ok hx
        obtain ⟨b, hb, h2⟩ := bind_eq_ok h1
        obtain ⟨e, he, h3⟩ := bind_eq_ok h2
        obtain ⟨out1, ho, h4⟩ := bind_eq_ok h3
        obtain ⟨i1, hi1, h5⟩ := bind_eq_ok h4
        have hx := hp.get hi (by omega)
        simp only [List.get_eq_getElem] at hx
        refine Or.inl ⟨hi, _, out1, i1, ⟨by omega, ?_⟩, push_eq_ok ho, add1_eq_ok hi1, h5⟩
        subst hL
        rw [clone_bytes_ok _ _ hb, clone_effect_ok _ _ he]
        simp only [List.getElem_map]
        exact ⟨hx.1, hx.2.1⟩
      · rename_i hi; rw [usize_lt_len] at hi
        simp only [Result.ok.injEq] at h
        exact Or.inr ⟨by omega, h.symm⟩) _ 0#usize r h
  simp only [alloc.vec.Vec.new] at hys
  rw [hys]
  rw [show ps.val.length = L.length by omega] at hq
  exact map_loop_forall₂ (by simpa using hq) (fun j hj y hy => by obtain ⟨_, hy⟩ := hy; exact hy)

/-- `kind_prog` is the `match kind` of `compileTyped` (`Authorizer.lean:122-124`). -/
theorem kind_prog_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.kind_prog ps ms s kind mode = ok (.Ok r)) :
    ∃ q, (match absProgKind kind with
          | .full => fullProg ps' ms' s' (absMode mode)
          | .decision => decisionProg ps' ms' s') = .ok q ∧ RPProg r q := by
  unfold cedarc_kernel.authorizer.kind_prog at h
  cases kind with
  | Full => exact full_prog_rel hp hm hs mode h
  | Decision => exact decision_prog_rel hp hm hs h

/-- `compile_typed` is `compileTyped` (`Authorizer.lean:119`) on a set without templates. -/
theorem compile_typed_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {ms : alloc.vec.Vec cedarc_kernel.types.MTypedExpr}
    {ms' : List Merged.MTypedExpr} (hm : List.Forall₂ RMExpr ms.val ms')
    {s : cedarc_kernel.types.Schema} {s' : Schema} (hs : RSchema s s')
    (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode) {r}
    (h : cedarc_kernel.authorizer.compile_typed ps ms s kind mode = ok (.Ok r)) :
    ∃ q, compileTyped ps' ms' s' (absProgKind kind) (absMode mode) = .ok q ∧
      RPCompiledPolicySet r q := by
  unfold cedarc_kernel.authorizer.compile_typed at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => simp at h1
  | Ok prog =>
    dsimp only at h1
    obtain ⟨v, hv, h2⟩ := bind_eq_ok h1
    have := okOk_inj h2; subst this
    obtain ⟨q, hq, hrel⟩ := kind_prog_rel hp hm hs kind mode hr0
    refine ⟨{ kind := absProgKind kind, prog := q, policies := ps'.map fun p => (p.id, p.effect) },
      ?_, rfl, hrel, policy_heads_rel hp hv, List.Forall₂.nil, List.Forall₂.nil, trivial, ?_⟩
    · unfold compileTyped
      cases kind <;> simp only [absProgKind] at hq ⊢ <;> rw [hq] <;> rfl
    · rfl

/-- `compile_policy_set` is `compilePolicySet` (`Authorizer.lean:133`). -/
theorem compile_policy_set_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind) (mode : cedarc_kernel.full_path.Mode)
    {r} (h : cedarc_kernel.authorizer.compile_policy_set ps s kind mode = ok (.Ok r)) :
    ∃ q, compilePolicySet ps' s' (absProgKind kind) (absMode mode) = .ok q ∧
      RPCompiledPolicySet r q := by
  unfold cedarc_kernel.authorizer.compile_policy_set at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => simp at h1
  | Ok ms =>
    dsimp only at h1
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    cases r1 with
    | Err _ => simp at h2
    | Ok cps =>
      have := okOk_inj h2; subst this
      have et := type_policies_rel hp hs hr0
      unfold compilePolicySet
      generalize typePolicies ps' s' = t at et
      cases t with
      | error _ => simp [RExc] at et
      | ok ms' =>
        exact compile_typed_rel hp et hs kind mode hr1

/-- `compilePolicySet` returns a set without templates. -/
theorem compilePolicySet_templates {ps : List Policy} {s : Schema} {kind : Kind}
    {mode : FullPath.Mode} {q : PCompiledPolicySet} (h : compilePolicySet ps s kind mode = .ok q) :
    q.templates = [] := by
  unfold compilePolicySet compileTyped at h
  cases ht : typePolicies ps s with
  | error _ => rw [ht] at h; cases h
  | ok ms =>
    rw [ht] at h
    simp only [Bind.bind, Except.bind] at h
    split at h <;> split at h
    all_goals (cases h; try rfl)

/-- `compile_artifact` is `compileArtifact` (`Authorizer.lean:139`): the Rust bytes are the
    bytes of the Lean artifact. -/
theorem compile_artifact_rel {ps : alloc.vec.Vec cedarc_kernel.types.Policy} {ps' : List Policy}
    (hp : List.Forall₂ RPolicy ps.val ps') {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (kind : cedarc_kernel.bytecode.Kind)
    {md : cedarc_kernel.bytecode.Metadata} {md' : Wire.Metadata} (hmd : RMetadata md md')
    {r : alloc.vec.Vec Std.U8}
    (h : cedarc_kernel.authorizer.compile_artifact ps s kind md = ok (.Ok r)) :
    WRel r (compileArtifact ps' s' (absProgKind kind) md') := by
  unfold cedarc_kernel.authorizer.compile_artifact at h
  obtain ⟨r0, hr0, h1⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => simp at h1
  | Ok cps =>
    dsimp only at h1
    obtain ⟨r1, hr1, h2⟩ := bind_eq_ok h1
    cases r1 with
    | Err _ => simp at h2
    | Ok b =>
      have := okOk_inj h2; subst this
      obtain ⟨q, hq, hrel⟩ := compile_policy_set_rel hp hs kind .Dispatch hr0
      unfold compileArtifact
      simp only [absMode] at hq
      rw [hq]
      exact encode_policy_set_rel hmd hrel (compilePolicySet_templates hq) hr1

end KernelProofs
