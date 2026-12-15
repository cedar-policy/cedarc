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

import KernelProofs.TotalRelinkSchema

/-!
# `encName` inverts `decName` on the strings that `decName` accepts

`decName_encName` (`Thm/VM/NameEnc.lean`) is the other direction. The bound on the key of an
action in `compile_relink_total` needs the length of `encName n` for a name `n` read from a
string.
-/
open Aeneas Aeneas.Std Result
open Cedarx.Packed
open Cedarc Cedarc.Read Cedarc.Proof Cedarc.Schema

namespace KernelProofs

theorem escChars_append' : ∀ (a b : List Char), escChars (a ++ b) = escChars a ++ escChars b
  | [], b => by simp [escChars]
  | c :: cs, b => by
    by_cases hc : c = ':' <;> simp [escChars, hc, escChars_append' cs b]

theorem escChars_of_not_mem' : ∀ {l : List Char}, ':' ∉ l → escChars l = l
  | [], _ => rfl
  | c :: cs, h => by
    have hc : c ≠ ':' := fun e => h (e ▸ List.mem_cons_self)
    have hcs : ':' ∉ cs := fun m => h (List.mem_cons_of_mem _ m)
    simp [escChars, hc, escChars_of_not_mem' hcs]

def encL' : List (List Char) → List Char → List Char
  | [], i => escChars i
  | p :: ps, i => escChars p ++ ':' :: '/' :: encL' ps i

theorem escComp_toList' (s : String) : (escComp s).toList = escChars s.toList := by
  unfold escComp
  split
  · simp [String.toList_ofList]
  · next h =>
    have : ':' ∉ s.toList := by simpa using h
    rw [escChars_of_not_mem' this]

theorem encComps_toList' : ∀ (ps : List String) (i : String),
    (encComps ps i).toList = encL' (ps.map String.toList) i.toList
  | [], i => by simp [encComps, encL', escComp_toList']
  | p :: ps, i => by
    simp [encComps, encL', String.toList_append, escComp_toList', encComps_toList' ps i]

theorem go_enc : ∀ (n : Nat) (cs cur : List Char) (acc : List String) (m : Cedar.Spec.Name), cs.length < n →
    (go%) cs cur acc = some m →
    ∃ rest : List String, m.path = acc.reverse ++ rest ∧
      encL' (rest.map String.toList) m.id.toList = escChars cur.reverse ++ cs := by
  intro n
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro cs cur acc m hn h
    match cs with
    | [] =>
      have e : (go%) [] cur acc = some { id := String.ofList cur.reverse, path := acc.reverse } := by
        go_rw
      rw [e] at h
      cases h
      exact ⟨[], by simp, by simp [encL', String.toList_ofList]⟩
    | c :: rest =>
      by_cases hc : c = ':'
      · subst hc
        match rest with
        | [] =>
          exfalso
          have e : (go%) [':'] cur acc = none := by go_rw; rfl
          rw [e] at h; cases h
        | c2 :: rest2 =>
          by_cases h2 : c2 = ':'
          · subst h2
            have e : (go%) (':' :: ':' :: rest2) cur acc = (go%) rest2 (':' :: cur) acc := by
              go_rw; rfl
            rw [e] at h
            obtain ⟨r, hr1, hr2⟩ := ih rest2 _ acc m (by simp at hn; omega) h
            refine ⟨r, hr1, ?_⟩
            rw [hr2]
            simp [escChars_append', escChars]
          · by_cases h3 : c2 = '/'
            · subst h3
              have e : (go%) (':' :: '/' :: rest2) cur acc =
                  (go%) rest2 [] (String.ofList cur.reverse :: acc) := by
                go_rw; rfl
              rw [e] at h
              obtain ⟨r, hr1, hr2⟩ := ih rest2 _ _ m (by simp at hn; omega) h
              refine ⟨String.ofList cur.reverse :: r, by simpa using hr1, ?_⟩
              simp only [List.map_cons, encL', String.toList_ofList, hr2]
              simp [escChars]
            · exfalso
              have e : (go%) (':' :: c2 :: rest2) cur acc = none := by
                clear h ih hn; go_rw
                split <;> first | rfl | (exfalso; simp_all; done) | (rename_i hx heq; injection heq with h1; exact absurd h1.symm hx)
              rw [e] at h; cases h
      · have e : (go%) (c :: rest) cur acc = (go%) rest (c :: cur) acc := by
          go_rw; split <;> simp_all
        rw [e] at h
        obtain ⟨r, hr1, hr2⟩ := ih rest _ acc m (by simp at hn; omega) h
        refine ⟨r, hr1, ?_⟩
        rw [hr2]
        simp [escChars_append', escChars, hc]

theorem encName_of_decName {s : String} {n : Cedar.Spec.Name} (h : decName s = some n) : encName n = s := by
  have h0 : (go%) s.toList [] [] = some n := h
  obtain ⟨r, hr1, hr2⟩ := go_enc (s.toList.length + 1) s.toList [] [] n (by omega) h0
  apply String.toList_injective
  simp only [encName, encComps_toList']
  rw [hr1]
  simpa [List.map_map, escChars] using hr2

/-! ### Offsets of the readers -/

theorem u32_run {b : ByteArray} {p n q : Nat} (h : (u32 b).run p = .ok (n, q)) :
    q = p + 4 ∧ q ≤ b.size := by
  simp only [StateT.run, u32] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    omega
  · simp at h

theorem bytes_run {b : ByteArray} {k p : Nat} {x : ByteArray} {q : Nat}
    (h : (bytes b k).run p = .ok (x, q)) : q = p + k ∧ q ≤ b.size := by
  simp only [StateT.run, bytes] at h
  split at h
  · simp only [Except.ok.injEq, Prod.mk.injEq] at h
    omega
  · simp at h

theorem str_run {b : ByteArray} {p : Nat} {s : String} {q : Nat} (h : (str b).run p = .ok (s, q)) :
    q = p + 4 + s.utf8ByteSize ∧ q ≤ b.size := by
  simp only [str] at h
  obtain ⟨n, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨p0, q0, h0, hB⟩ := run_bind_ok_inv hA
  obtain ⟨bs, q2, h2, hC⟩ := run_bind_ok_inv hB
  obtain ⟨e1, l1⟩ := u32_run h1
  rw [run_get] at h0
  simp only [Except.ok.injEq, Prod.mk.injEq] at h0
  obtain ⟨-, rfl⟩ := h0
  obtain ⟨e2, l2⟩ := bytes_run h2
  have hbs : bs.size = n := by
    simp only [StateT.run, bytes] at h2
    split at h2
    · simp only [Except.ok.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, -⟩ := h2
      simp
      omega
    · simp at h2
  cases hs : String.fromUTF8? bs with
  | none => rw [hs] at hC; exact absurd hC (throw_run_ne _ _ _)
  | some s' =>
    rw [hs] at hC
    simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hC
    obtain ⟨rfl, rfl⟩ := hC
    have hsz : s'.utf8ByteSize = bs.size := by
      unfold String.fromUTF8? at hs
      split at hs
      · simp only [Option.some.injEq] at hs; subst hs
        rw [String.fromUTF8_eq_ofByteArray, String.utf8ByteSize_ofByteArray]
      · simp at hs
    omega

def Mono (b : ByteArray) {α : Type} (F : R α) : Prop :=
  ∀ p y q, p ≤ b.size → F.run p = .ok (y, q) → p ≤ q ∧ q ≤ b.size

/-- A reader that has read something before it returns: the offsets are in range without
a hypothesis on the start. -/
def SMono (b : ByteArray) {α : Type} (F : R α) : Prop :=
  ∀ p y q, F.run p = .ok (y, q) → p ≤ q ∧ q ≤ b.size

theorem SMono.mono {b : ByteArray} {α : Type} {F : R α} (h : SMono b F) : Mono b F :=
  fun p y q _ e => h p y q e

theorem smono_u32 (b : ByteArray) : SMono b (u32 b) := by
  intro p y q h
  have := u32_run h; omega

theorem smono_str (b : ByteArray) : SMono b (str b) := by
  intro p y q h
  have := str_run h; omega

theorem mono_items {α : Type} (b : ByteArray) (f : R α) (hf : Mono b f) :
    ∀ n, Mono b (items f n) := by
  intro n
  induction n with
  | zero =>
    intro p y q hp h
    simp only [items, run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    omega
  | succ n ih =>
    intro p y q hp h
    simp only [items] at h
    obtain ⟨x, q1, h1, hA⟩ := run_bind_ok_inv h
    obtain ⟨xs, q2, h2, hB⟩ := run_bind_ok_inv hA
    simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hB
    obtain ⟨-, rfl⟩ := hB
    have a1 := hf p x q1 hp h1
    have a2 := ih q1 xs q2 a1.2 h2
    omega

theorem mono_list {α : Type} (b : ByteArray) (f : R α) (hf : Mono b f) : Mono b (list b f) := by
  intro p y q hp h
  simp only [list] at h
  obtain ⟨n, q1, h1, hA⟩ := run_bind_ok_inv h
  have a1 := smono_u32 b p n q1 h1
  have a2 := mono_items b f hf n q1 y q a1.2 hA
  omega

theorem items_mem {α : Type} (b : ByteArray) (f : R α) (hf : SMono b f) :
    ∀ n p ys q, (items f n).run p = .ok (ys, q) →
      ∀ y ∈ ys, ∃ p1 q1, f.run p1 = .ok (y, q1) := by
  intro n
  induction n with
  | zero =>
    intro p ys q h y hy
    simp only [items, run_pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    cases hy
  | succ n ih =>
    intro p ys q h y hy
    simp only [items] at h
    obtain ⟨x, q1, h1, hA⟩ := run_bind_ok_inv h
    obtain ⟨xs, q2, h2, hB⟩ := run_bind_ok_inv hA
    simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, -⟩ := hB
    rcases List.mem_cons.mp hy with rfl | hm
    · exact ⟨p, q1, h1⟩
    · exact ih q1 xs q2 h2 y hm

theorem list_mem {α : Type} (b : ByteArray) (f : R α) (hf : SMono b f) {p : Nat} {ys : List α} {q : Nat}
    (h : (list b f).run p = .ok (ys, q)) :
    ∀ y ∈ ys, ∃ p1 q1, f.run p1 = .ok (y, q1) := by
  simp only [list] at h
  obtain ⟨n, q1, h1, hA⟩ := run_bind_ok_inv h
  exact items_mem b f hf n q1 ys q hA

theorem rdName_run {b : ByteArray} {p : Nat} {n : Cedar.Spec.Name} {q : Nat}
    (h : ((sd% rdName) b).run p = .ok (n, q)) :
    ∃ s, encName n = s ∧ q = p + 4 + s.utf8ByteSize ∧ q ≤ b.size := by
  sd_unfold_at rdName at h
  obtain ⟨p0, q0, h0, hA⟩ := run_bind_ok_inv h
  obtain ⟨s, q1, h1, hB⟩ := run_bind_ok_inv hA
  rw [run_get] at h0
  simp only [Except.ok.injEq, Prod.mk.injEq] at h0
  obtain ⟨-, rfl⟩ := h0
  obtain ⟨e, l⟩ := str_run h1
  cases hd : decName s with
  | none => rw [hd] at hB; exact absurd hB (throw_run_ne _ _ _)
  | some n' =>
    rw [hd] at hB
    simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hB
    obtain ⟨rfl, rfl⟩ := hB
    exact ⟨s, encName_of_decName hd, e, l⟩

theorem smono_rdName (b : ByteArray) : SMono b ((sd% rdName) b) := by
  intro p y q h
  obtain ⟨s, -, e, l⟩ := rdName_run h
  omega

theorem rdUid_run {b : ByteArray} {p : Nat} {u : Cedar.Spec.EntityUID} {q : Nat}
    (h : ((sd% rdUid) b).run p = .ok (u, q)) :
    p + 8 + (encName u.ty).utf8ByteSize + u.eid.utf8ByteSize ≤ q ∧ q ≤ b.size := by
  sd_unfold_at rdUid at h
  obtain ⟨ty, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨eid, q2, h2, hB⟩ := run_bind_ok_inv hA
  simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hB
  obtain ⟨rfl, rfl⟩ := hB
  obtain ⟨s, hs, e1, l1⟩ := rdName_run h1
  obtain ⟨e2, l2⟩ := str_run h2
  rw [hs]
  simp only
  omega

theorem smono_rdUid (b : ByteArray) : SMono b ((sd% rdUid) b) := by
  intro p y q h
  have := rdUid_run h; omega

theorem rdAction_run {b : ByteArray} {p : Nat} {a : Cedarc.Schema.ActionEntry} {q : Nat}
    (h : ((sd% rdAction) b).run p = .ok (a, q)) :
    p + 8 + (encName a.uid.ty).utf8ByteSize + a.uid.eid.utf8ByteSize ≤ q ∧ q ≤ b.size := by
  sd_unfold_at rdAction at h
  obtain ⟨uid, q1, h1, hA⟩ := run_bind_ok_inv h
  obtain ⟨anc, q2, h2, hB⟩ := run_bind_ok_inv hA
  obtain ⟨pr, q3, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨rs, q4, h4, hD⟩ := run_bind_ok_inv hC
  obtain ⟨cx, q5, h5, hE⟩ := run_bind_ok_inv hD
  simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hE
  obtain ⟨rfl, rfl⟩ := hE
  obtain ⟨e1, l1⟩ := rdUid_run h1
  have m2 := mono_list b _ (smono_rdUid b).mono q1 anc q2 l1 h2
  have m3 := mono_list b _ (smono_u32 b).mono q2 pr q3 m2.2 h3
  have m4 := mono_list b _ (smono_u32 b).mono q3 rs q4 m3.2 h4
  have m5 := smono_u32 b q4 cx q5 h5
  simp only
  omega

theorem smono_rdAction (b : ByteArray) : SMono b ((sd% rdAction) b) := by
  intro p y q h
  have := rdAction_run h; omega

theorem decodeSchema_acts_bound {b' : ByteArray} (hsz : b'.size ≤ Usize.max)
    {x : ByteArray × Cedarc.Schema.CompiledSchema} (h : decodeSchema b' = .ok x) :
    ∀ a ∈ x.2.acts, 8 + (encName a.uid.ty).toUTF8.size + a.uid.eid.toUTF8.size ≤ Usize.max := by
  have h' : ∃ q, ((sd% rdSchema) b').run 0 = .ok (x, q) := by
    unfold decodeSchema at h
    simp only [StateT.run'] at h
    show ∃ q, (sd% rdSchema) b' 0 = _
    cases hr : (sd% rdSchema) b' 0 with
    | error e => rw [hr] at h; simp [Functor.map, Except.map] at h
    | ok v =>
      obtain ⟨a, q0⟩ := v
      rw [hr] at h
      simp only [Functor.map, Except.map, Except.ok.injEq] at h
      subst h
      exact ⟨q0, rfl⟩
  obtain ⟨q, h⟩ := h'
  sd_unfold_at rdSchema at h
  obtain ⟨m, q1, h1, hA⟩ := run_bind_ok_inv h
  clear h
  by_cases hm : (m.data == "CESC".toUTF8.data) = true
  swap
  · exfalso
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hA
    exact throw_bind_run _ _ _ _ hA
  simp only [hm, ↓reduceIte] at hA
  obtain ⟨v, q2, h2, hB⟩ := run_bind_ok_inv hA
  clear hA
  by_cases hver : (v == version) = true
  swap
  · exfalso
    simp only [hver, Bool.false_eq_true, ↓reduceIte] at hB
    exact throw_bind_run _ _ _ _ hB
  simp only [hver, ↓reduceIte] at hB
  obtain ⟨id, q3, h3, hC⟩ := run_bind_ok_inv hB
  obtain ⟨nodes, q4, h4, hD⟩ := run_bind_ok_inv hC
  obtain ⟨ets, q5, h5, hE⟩ := run_bind_ok_inv hD
  obtain ⟨acts, q6, h6, hF⟩ := run_bind_ok_inv hE
  obtain ⟨order, q7, h7, hG⟩ := run_bind_ok_inv hF
  clear hB hC hD hE hF
  by_cases hord : (order == actionOrder acts) = true
  swap
  · exfalso
    simp only [hord, Bool.false_eq_true, ↓reduceIte] at hG
    exact throw_bind_run _ _ _ _ hG
  simp only [hord, ↓reduceIte] at hG
  obtain ⟨u, q8, h8, hH⟩ := run_bind_ok_inv hG
  simp only [run_pure, Except.ok.injEq, Prod.mk.injEq] at hH
  obtain ⟨rfl, rfl⟩ := hH
  intro a ha
  obtain ⟨p1, q1', hr⟩ := list_mem b' _ (smono_rdAction b') h6 a ha
  have := rdAction_run hr
  have e1 : (encName a.uid.ty).toUTF8.size = (encName a.uid.ty).utf8ByteSize := by simp
  have e2 : a.uid.eid.toUTF8.size = a.uid.eid.utf8ByteSize := by simp
  omega

/-- When `compileRelink` returns `b` with at most `Usize.max` bytes, `compile_relink_1` returns
the split artifact, the rows and the input `di` of `H`, and for every digest `d` that holds `H`
of the bytes of `di`, `compile_relink_2` returns the bytes `b`.

The only hypothesis besides the size of `b` is that the input of `H` fits in a `Vec`: it repeats
the id of a template once per row that uses it, so the size of `b` does not bound it. -/
theorem compile_relink_total {art cesc : alloc.vec.Vec Std.U8} {art' cesc' : ByteArray}
    (hart : RBytes art art') (hc : RBytes cesc cesc')
    {a : alloc.vec.Vec cedarc_kernel.tinput.TemplateLinkedPolicy} {A : Cedar.Spec.TemplateLinkedPolicies}
    (ha : List.Forall₂ RLink a.val A) {rm : alloc.vec.Vec (alloc.vec.Vec Std.U8)}
    {R : List String} (hR : List.Forall₂ RStr rm.val R) (H : ByteArray → ByteArray)
    {b : ByteArray} (hb : compileRelink H art' cesc' A R = .ok b) (hbsz : b.size ≤ Usize.max)
    (hdisz : ∀ x, relinkStage1 art' cesc' A R = .ok x → x.2.2.size ≤ Usize.max) :
    ∃ sp rows di, cedarc_kernel.relink.compile_relink_1 art cesc a rm = ok (.Ok (sp, rows, di)) ∧
      ∀ d : alloc.vec.Vec Std.U8, (∀ y, RBytes di y → RBytes d (H y)) →
        ∃ r, cedarc_kernel.relink.compile_relink_2 sp rows d = ok (.Ok r) ∧ RBytes r b := by
  have hsz : cesc'.size ≤ Usize.max := by
    rw [rbytes_size hc]; exact vec_len_le cesc
  exact compile_relink_total_of_bound hart hc ha hR H hb hbsz
    (fun x hx => decodeSchema_acts_bound hsz hx) hdisz

end KernelProofs
