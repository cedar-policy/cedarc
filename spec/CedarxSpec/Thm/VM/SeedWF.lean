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
  CedarxSpec.Thm.VM.SeedWF — the literal-seeding step establishes
  `ValidAt`. Proof-only; the executable `seedLits` lives in `Exec/Load.lean`.
-/
module

public import CedarxSpec.Exec.Load
public import CedarxSpec.Thm.VM.ArenaWF
import all CedarxSpec.Exec.Load

namespace Cedarx.Packed

open Cedarx

/-! ### `seedLits` establishes `ValidAt`

Seeding the literal table into a fresh arena produces, for every recorded `Ref`,
a `ValidAt` proof at the seed arena — provided that arena fits in a `UInt32`
offset (so each `pushStr`/`pushUid` size bound holds; every intermediate arena
is a prefix of the final one). This mirrors `Store.ofEntitiesList_wf`: each ref
is `ValidAt` at the step arena that produced it (`pushStr_validAt`/
`pushUid_validAt`), lifted to the final arena by `ValidAt.extend` across the
`Extends` chain. -/

/-- Seeding a literal list only extends the arena, unconditionally. -/
public theorem seedLitsList_extends (a : Arena) (refs : Array Ref) (ls : List Lit)
    {a' : Arena} {refs' : Array Ref}
    (he : seedLitsList a refs ls = (a', refs')) : Extends a a' := by
  induction ls generalizing a refs with
  | nil =>
    simp only [seedLitsList] at he
    rw [Prod.mk.injEq] at he
    obtain ⟨ha, _⟩ := he
    rw [ha]; exact Extends.refl a'
  | cons l ls ih =>
    cases l with
    | str s =>
      simp only [seedLitsList] at he
      exact Extends.trans (pushStr_extends a s) (ih (a.pushStr s).1 _ he)
    | uid u =>
      simp only [seedLitsList] at he
      exact Extends.trans (pushUid_extends a (encName u.ty) u.eid) (ih (a.pushUid (encName u.ty) u.eid).1 _ he)
    | ip net =>
      simp only [seedLitsList] at he
      exact Extends.trans (pushIpNet_extends a net) (ih (a.pushIpNet net).1 _ he)

/-- Seeding a literal list extends the arena and makes every ref in the result
    array — both the ones carried in `refs` (lifted) and the ones produced by the
    pushes — `ValidAt` the result arena. -/
public theorem seedLitsList_validAt (a : Arena) (refs : Array Ref) (ls : List Lit)
    {a' : Arena} {refs' : Array Ref}
    (he : seedLitsList a refs ls = (a', refs'))
    (hsz : a'.data.size < UInt32.size)
    (hrefs : ∀ r ∈ refs, ValidAt a r) :
    Extends a a' ∧ ∀ r ∈ refs', ValidAt a' r := by
  induction ls generalizing a refs with
  | nil =>
    simp only [seedLitsList] at he
    rw [Prod.mk.injEq] at he
    obtain ⟨ha, hr⟩ := he
    subst ha; subst hr
    exact ⟨Extends.refl a, hrefs⟩
  | cons l ls ih =>
    cases l with
    | str s =>
      simp only [seedLitsList] at he
      -- the tail extends (a.pushStr s).1 to a', giving its size bound
      have hextTail : Extends (a.pushStr s).1 a' :=
        seedLitsList_extends (a.pushStr s).1 (refs.push (a.pushStr s).2) ls he
      have hbound1 : (a.pushStr s).1.data.size < UInt32.size :=
        Nat.lt_of_le_of_lt (Extends.size_le hextTail) hsz
      -- step size bound for pushStr_validAt
      have hstepsz : a.data.size + 5 + s.toUTF8.size < UInt32.size := by
        rw [← pushStr_size a s]; exact hbound1
      have hvalid_r : ValidAt (a.pushStr s).1 (a.pushStr s).2 := pushStr_validAt a s hstepsz
      have hextStep : Extends a (a.pushStr s).1 := pushStr_extends a s
      -- every ref in refs.push (a.pushStr s).2 is ValidAt (a.pushStr s).1
      have hrefs1 : ∀ r' ∈ refs.push (a.pushStr s).2, ValidAt (a.pushStr s).1 r' := by
        intro r' hr'
        rw [Array.mem_push] at hr'
        cases hr' with
        | inl hold => exact ValidAt.extend hextStep r' (hrefs r' hold)
        | inr hnew => subst hnew; exact hvalid_r
      have hrec := ih (a.pushStr s).1 (refs.push (a.pushStr s).2) he hrefs1
      exact ⟨Extends.trans hextStep hrec.1, hrec.2⟩
    | uid u =>
      simp only [seedLitsList] at he
      have hextTail : Extends (a.pushUid (encName u.ty) u.eid).1 a' :=
        seedLitsList_extends (a.pushUid (encName u.ty) u.eid).1 (refs.push (a.pushUid (encName u.ty) u.eid).2) ls he
      have hbound1 : (a.pushUid (encName u.ty) u.eid).1.data.size < UInt32.size :=
        Nat.lt_of_le_of_lt (Extends.size_le hextTail) hsz
      have hstepsz : a.data.size + 9 + (encName u.ty).toUTF8.size + u.eid.toUTF8.size < UInt32.size := by
        rw [← pushUid_size a (encName u.ty) u.eid]; exact hbound1
      have hvalid_r : ValidAt (a.pushUid (encName u.ty) u.eid).1 (a.pushUid (encName u.ty) u.eid).2 :=
        pushUid_validAt a (encName u.ty) u.eid hstepsz
      have hextStep : Extends a (a.pushUid (encName u.ty) u.eid).1 := pushUid_extends a (encName u.ty) u.eid
      have hrefs1 : ∀ r' ∈ refs.push (a.pushUid (encName u.ty) u.eid).2, ValidAt (a.pushUid (encName u.ty) u.eid).1 r' := by
        intro r' hr'
        rw [Array.mem_push] at hr'
        cases hr' with
        | inl hold => exact ValidAt.extend hextStep r' (hrefs r' hold)
        | inr hnew => subst hnew; exact hvalid_r
      have hrec := ih (a.pushUid (encName u.ty) u.eid).1 (refs.push (a.pushUid (encName u.ty) u.eid).2) he hrefs1
      exact ⟨Extends.trans hextStep hrec.1, hrec.2⟩
    | ip net =>
      simp only [seedLitsList] at he
      have hextTail : Extends (a.pushIpNet net).1 a' :=
        seedLitsList_extends (a.pushIpNet net).1 (refs.push (a.pushIpNet net).2) ls he
      have hbound1 : (a.pushIpNet net).1.data.size < UInt32.size :=
        Nat.lt_of_le_of_lt (Extends.size_le hextTail) hsz
      have hstepsz : a.data.size + 19 < UInt32.size := by
        rw [← pushIpNet_size a net]; exact hbound1
      have hvalid_r : ValidAt (a.pushIpNet net).1 (a.pushIpNet net).2 :=
        pushIpNet_validAt a net hstepsz
      have hextStep : Extends a (a.pushIpNet net).1 := pushIpNet_extends a net
      have hrefs1 : ∀ r' ∈ refs.push (a.pushIpNet net).2, ValidAt (a.pushIpNet net).1 r' := by
        intro r' hr'
        rw [Array.mem_push] at hr'
        cases hr' with
        | inl hold => exact ValidAt.extend hextStep r' (hrefs r' hold)
        | inr hnew => subst hnew; exact hvalid_r
      have hrec := ih (a.pushIpNet net).1 (refs.push (a.pushIpNet net).2) he hrefs1
      exact ⟨Extends.trans hextStep hrec.1, hrec.2⟩

/-- Every ref in the seeded literal table is a valid value start in the seed
    arena, provided the seed arena fits in a `UInt32` offset. -/
public theorem seedLits_validAt (lits : Array Lit) {a : Arena} {refs : Array Ref}
    (h : seedLits lits = (a, refs)) (hsz : a.data.size < UInt32.size) :
    ∀ r ∈ refs, ValidAt a r := by
  unfold seedLits at h
  exact (seedLitsList_validAt {} #[] lits.toList h hsz (by intro r hr; simp at hr)).2

end Cedarx.Packed
