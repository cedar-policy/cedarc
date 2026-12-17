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

end Cedarx.Packed
