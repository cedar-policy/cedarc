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
  CedarxSpec.Thm.VM.SimFrame — the relations under which the packed VM
  simulates the reference semantics (`Semantics/InstrSem.lean`), and the per-opcode
  proof obligation `SimOK`.

  * `StackRel a tags pays vs`: cell `d` (from the bottom) of the stack arrays
    holds the `d`-th value of `vs` (`CellCorr`: inline for bool/int, an arena
    ref holding the value otherwise), and every value is `Canonical`.
  * `LitsRel a lits refs`: literal `l` of the compiled program is held by the
    seeded arena at `refs[l]!`.
  * `Rel cap lits refs s cfg`: same `pc`, `sp` is the stack height, stack
    arrays of size `cap`, `StackRel` and `LitsRel` in the current arena.
  * `EnvRel env envP`: the abstract and packed environments describe the same
    request and entities (`StoreCorr`), and the inputs satisfy the hypotheses
    erasure needs (`EraseNodup`, `RecSorted`).
  * `SimOK i`: from related states, one abstract step of `i` and one packed
    step of `toPInstr refs i` give related results (`StepRel`), unless the
    abstract step faults. Each opcode gets its own `SimOK` theorem; the
    simulation of whole runs (`Thm/VM/Simulate.lean`) only needs `SimOK` for the
    instructions of the program.

  The packed step may grow the arena; `Fits` (the result arena has `UInt32`
  offsets) is a hypothesis of `SimOK`, discharged for whole runs by a bound on
  the packed run.
-/
module

public import CedarxSpec.Semantics.InstrSem
public import CedarxSpec.Semantics.PackedSem
public import CedarxSpec.Exec.Load
public import CedarxSpec.Thm.VM.ValCorrEq
public import CedarxSpec.Thm.VM.ValCorrCopy
public import CedarxSpec.Thm.VM.StoreCorr
import all CedarxSpec.Semantics.InstrSem
import all CedarxSpec.Semantics.PackedSem
import all CedarxSpec.Exec.Load
import all CedarxSpec.Exec.Arena
import all CedarxSpec.Thm.VM.ValCorrEq
import all CedarxSpec.Thm.VM.ValCorrCopy
import CedarxSpec.Thm.VM.ValCorrBasic
import CedarxSpec.Thm.VM.SeedWF
import CedarxSpec.Thm.VM.ArenaWF

namespace Cedarx.Simulate

open Cedar.Spec
open Cedarx.Packed
open Cedarx.InstrSem

/-! ### Relations -/

/-- The Cedar value of a literal-table entry. -/
public def litValue : Lit → Value
  | .str s => .prim (.string s)
  | .uid u => .prim (.entityUID u)
  | .ip net => .ext (.ipaddr net)

/-- Every literal is held by the arena at its seeded ref. -/
public def LitsRel (a : Arena) (lits : Array Lit) (refs : Array Ref) : Prop :=
  ∀ (l : Nat) (lit : Lit), lits[l]? = some lit → VCorr a (litValue lit) refs[l]!

/-- The abstract stack (head = top) against the stack arrays: the value at depth
    `d` from the bottom is in cell `d`, and is canonical. -/
public def StackRel (a : Arena) (tags : ByteArray) (pays : Array UInt64) : List Value → Prop
  | [] => True
  | v :: vs =>
    CellCorr a v (tags.get! vs.length) (pays[vs.length]!) ∧ Canonical v ∧ StackRel a tags pays vs

/-- Related machine states. -/
public structure Rel (cap : Nat) (lits : Array Lit) (refs : Array Ref) (s : State) (cfg : Config) :
    Prop where
  pc    : cfg.pc = s.pc
  sp    : cfg.sp = s.stack.length
  tsize : cfg.tags.size = cap
  psize : cfg.pays.size = cap
  stack : StackRel cfg.arena cfg.tags cfg.pays s.stack
  lits  : LitsRel cfg.arena lits refs

/-- The values a request or entity store contributes satisfy what erasure
    needs: distinct erased set elements and sorted record keys. -/
public def InputOK (v : Value) : Prop := EraseNodup v ∧ RecSorted v

/-- Related environments. -/
public structure EnvRel (env : Env) (envP : SemEnv) : Prop where
  req   : envP.req = env.req
  store : StoreCorr envP.store env.es
  ctx   : InputOK (.record env.req.context)
  ents  : ∀ ud ∈ env.es.toList,
    (∀ kv ∈ ud.2.attrs.toList, InputOK kv.2) ∧ (∀ kv ∈ ud.2.tags.toList, InputOK kv.2)

/-- Related terminal outcomes. A `fault` of the abstract machine relates to
    anything, and anything relates to the VM running out of memory (the VM has
    a bounded arena, the abstract machine does not); there is no other
    freedom. -/
public def OutRel : Outcome → POutcome → Arena → Prop
  | .ok v,      .ok t p,      a => CellCorr a v t p
  | .err e,     .err e',      _ => e = e'
  | .outOfFuel, .outOfFuel,   _ => True
  | .fault,     _,            _ => True
  | _,          .outOfMemory, _ => True
  | _,          _,            _ => False

/-- Related step results. -/
public def StepRel (cap : Nat) (lits : Array Lit) (refs : Array Ref) : StepResult → StepOut → Prop
  | .next s,      .next cfg  => Rel cap lits refs s cfg
  | .halt .fault, _          => True
  | _,            .halt .outOfMemory _ => True
  | .halt o,      .halt o' a => OutRel o o' a
  | _,            _          => False

/-- The arena after a packed step still has `UInt32` offsets. -/
public def Fits : StepOut → Prop
  | .next cfg  => cfg.arena.data.size < UInt32.size
  | .halt _ a  => a.data.size < UInt32.size

/-- The per-opcode simulation obligation. -/
public def SimOK (i : Instr) : Prop :=
  ∀ (cap : Nat) (env : Env) (refs : Array Ref) (envP : SemEnv) (s : State) (cfg : Config),
    EnvRel env envP → Rel cap env.lits refs s cfg → s.stack.length < cap →
    Fits (stepInstr envP cfg (toPInstr refs i)) →
    StepRel cap env.lits refs (exec1 env s i) (stepInstr envP cfg (toPInstr refs i))

/-! ### Stack array lemmas -/

public theorem bget_set_self (t : ByteArray) (i : Nat) (v : UInt8) (h : i < t.size) :
    (t.set! i v).get! i = v := by
  rcases t with ⟨bs⟩
  simp only [ByteArray.set!, ByteArray.get!]
  simp only [ByteArray.size] at h
  exact Array.getElem!_set!_self bs i v h

public theorem bget_set_ne (t : ByteArray) (i j : Nat) (v : UInt8) (h : j ≠ i) :
    (t.set! j v).get! i = t.get! i := by
  rcases t with ⟨bs⟩
  simp only [ByteArray.set!, ByteArray.get!]
  exact Array.getElem!_set!_ne bs j i v h

public theorem bsize_set (t : ByteArray) (i : Nat) (v : UInt8) : (t.set! i v).size = t.size := by
  rcases t with ⟨bs⟩
  simp [ByteArray.set!, ByteArray.size]

public theorem aget_set_self (a : Array UInt64) (i : Nat) (v : UInt64) (h : i < a.size) :
    (a.setIfInBounds i v)[i]! = v := Array.getElem!_set!_self a i v h

public theorem aget_set_ne (a : Array UInt64) (i j : Nat) (v : UInt64) (h : j ≠ i) :
    (a.setIfInBounds j v)[i]! = a[i]! := Array.getElem!_set!_ne a j i v h

/-! ### `StackRel` -/

/-- `StackRel` only reads cells below the stack height. -/
public theorem StackRel.congr {a : Arena} {tags tags' : ByteArray} {pays pays' : Array UInt64} :
    ∀ {vs : List Value}, StackRel a tags pays vs →
      (∀ i < vs.length, tags'.get! i = tags.get! i ∧ pays'[i]! = pays[i]!) →
      StackRel a tags' pays' vs
  | [], _, _ => trivial
  | v :: vs, ⟨hv, hc, hvs⟩, h => by
    have ⟨ht, hp⟩ := h vs.length (by simp)
    refine ⟨by rw [ht, hp]; exact hv, hc, StackRel.congr hvs fun i hi => h i ?_⟩
    simp; omega

/-- `StackRel` survives arena growth. -/
public theorem StackRel.extend {a a' : Arena} (he : Extends a a') {tags : ByteArray}
    {pays : Array UInt64} : ∀ {vs : List Value}, StackRel a tags pays vs → StackRel a' tags pays vs
  | [], _ => trivial
  | _ :: _, ⟨hv, hc, hvs⟩ => ⟨CellCorr.extend he hv, hc, StackRel.extend he hvs⟩

public theorem LitsRel.extend {a a' : Arena} (he : Extends a a') {lits : Array Lit}
    {refs : Array Ref} (h : LitsRel a lits refs) : LitsRel a' lits refs :=
  fun l lit hl => VCorr.extend he _ _ (h l lit hl)

/-- Writing at or above the stack height leaves the stack related. -/
public theorem StackRel.set_above {a : Arena} {tags : ByteArray} {pays : Array UInt64}
    {vs : List Value} (h : StackRel a tags pays vs) (k : Nat) (hk : vs.length ≤ k) (t : UInt8)
    (p : UInt64) : StackRel a (tags.set! k t) (pays.setIfInBounds k p) vs :=
  h.congr fun _ _ => ⟨bget_set_ne _ _ _ _ (by omega), aget_set_ne _ _ _ _ (by omega)⟩

/-- Writing a pays cell only, at or above the stack height. -/
public theorem StackRel.setp_above {a : Arena} {tags : ByteArray} {pays : Array UInt64}
    {vs : List Value} (h : StackRel a tags pays vs) (k : Nat) (hk : vs.length ≤ k) (p : UInt64) :
    StackRel a tags (pays.setIfInBounds k p) vs :=
  h.congr fun _ _ => ⟨rfl, aget_set_ne _ _ _ _ (by omega)⟩

/-- Writing a tags cell only, at or above the stack height. -/
public theorem StackRel.sett_above {a : Arena} {tags : ByteArray} {pays : Array UInt64}
    {vs : List Value} (h : StackRel a tags pays vs) (k : Nat) (hk : vs.length ≤ k) (t : UInt8) :
    StackRel a (tags.set! k t) pays vs :=
  h.congr fun _ _ => ⟨bget_set_ne _ _ _ _ (by omega), rfl⟩

/-! ### Building related states -/

/-- Related states after writing a related cell at the height of `vs`. -/
public theorem rel_put {cap pc : Nat} {lits : Array Lit} {refs : Array Ref} {tags : ByteArray}
    {pays : Array UInt64} {vs : List Value} {v : Value} {t : UInt8} {p : UInt64} {arena : Arena}
    (hts : tags.size = cap) (hps : pays.size = cap) (hlen : vs.length < cap)
    (hst : StackRel arena tags pays vs) (hl : LitsRel arena lits refs)
    (hv : CellCorr arena v t p) (hc : Canonical v) :
    Rel cap lits refs { pc := pc, stack := v :: vs }
      { pc := pc, sp := vs.length + 1, tags := tags.set! vs.length t,
        pays := pays.setIfInBounds vs.length p, arena } := by
  refine ⟨rfl, rfl, by simp [hts], by simp [hps], ⟨?_, hc, hst.set_above _ (Nat.le_refl _) t p⟩, hl⟩
  rw [bget_set_self _ _ _ (by omega), aget_set_self _ _ _ (by omega)]
  exact hv

/-- Related states after writing only the pays cell at the height of `vs`. -/
public theorem rel_putp {cap pc : Nat} {lits : Array Lit} {refs : Array Ref} {tags : ByteArray}
    {pays : Array UInt64} {vs : List Value} {v : Value} {p : UInt64} {arena : Arena}
    (hts : tags.size = cap) (hps : pays.size = cap) (hlen : vs.length < cap)
    (hst : StackRel arena tags pays vs) (hl : LitsRel arena lits refs)
    (hv : CellCorr arena v (tags.get! vs.length) p) (hc : Canonical v) :
    Rel cap lits refs { pc := pc, stack := v :: vs }
      { pc := pc, sp := vs.length + 1, tags := tags, pays := pays.setIfInBounds vs.length p,
        arena } := by
  refine ⟨rfl, rfl, hts, by simp [hps], ⟨?_, hc, hst.setp_above _ (Nat.le_refl _) p⟩, hl⟩
  rw [aget_set_self _ _ _ (by omega)]
  exact hv

/-- Related states after writing only the tags cell at the height of `vs`. -/
public theorem rel_putt {cap pc : Nat} {lits : Array Lit} {refs : Array Ref} {tags : ByteArray}
    {pays : Array UInt64} {vs : List Value} {v : Value} {t : UInt8} {arena : Arena}
    (hts : tags.size = cap) (hps : pays.size = cap) (hlen : vs.length < cap)
    (hst : StackRel arena tags pays vs) (hl : LitsRel arena lits refs)
    (hv : CellCorr arena v t (pays[vs.length]!)) (hc : Canonical v) :
    Rel cap lits refs { pc := pc, stack := v :: vs }
      { pc := pc, sp := vs.length + 1, tags := tags.set! vs.length t, pays, arena } := by
  refine ⟨rfl, rfl, by simp [hts], hps, ⟨?_, hc, hst.sett_above _ (Nat.le_refl _) t⟩, hl⟩
  rw [bget_set_self _ _ _ (by omega)]
  exact hv

/-- Related states with the stack arrays unchanged. -/
public theorem rel_keep {cap pc : Nat} {lits : Array Lit} {refs : Array Ref} {tags : ByteArray}
    {pays : Array UInt64} {vs : List Value} {arena : Arena}
    (hts : tags.size = cap) (hps : pays.size = cap)
    (hst : StackRel arena tags pays vs) (hl : LitsRel arena lits refs) :
    Rel cap lits refs { pc := pc, stack := vs } { pc := pc, sp := vs.length, tags, pays, arena } :=
  ⟨rfl, rfl, hts, hps, hst, hl⟩

/-! ### Seeded literals -/

theorem push_get!_lt (refs : Array Ref) (r : Ref) (i : Nat) (h : i < refs.size) :
    (refs.push r)[i]! = refs[i]! := by
  rw [getElem!_pos (refs.push r) i (by simp; omega), getElem!_pos refs i h]
  exact Array.getElem_push_lt h

theorem push_get!_eq (refs : Array Ref) (r : Ref) : (refs.push r)[refs.size]! = r := by
  rw [getElem!_pos (refs.push r) refs.size (by simp)]
  simp

public theorem seedLitsList_lits (a : Arena) (refs : Array Ref) :
    ∀ (pre ls : List Lit) {a' : Arena} {refs' : Array Ref},
      refs.size = pre.length → LitsRel a pre.toArray refs →
      seedLitsList a refs ls = (a', refs') → a'.data.size < UInt32.size →
      LitsRel a' (pre ++ ls).toArray refs' := by
  intro pre ls
  induction ls generalizing a refs pre with
  | nil =>
    intro a' refs' _ hl he _
    simp only [seedLitsList, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    simpa using hl
  | cons l ls ih =>
    intro a' refs' hsz hl he hb
    -- one push, then the tail
    have step : ∀ (a₁ : Arena) (r : Ref), Extends a a₁ → VCorr a₁ (litValue l) r →
        seedLitsList a₁ (refs.push r) ls = (a', refs') →
        LitsRel a' (pre ++ l :: ls).toArray refs' := by
      intro a₁ r hext hv he'
      have hl1 : LitsRel a₁ (pre ++ [l]).toArray (refs.push r) := by
        intro i lit hi
        simp only [List.getElem?_toArray] at hi
        by_cases hlt : i < pre.length
        · rw [List.getElem?_append_left hlt] at hi
          have hi' : pre.toArray[i]? = some lit := by simpa using hi
          have := VCorr.extend hext _ _ (hl i lit hi')
          rw [push_get!_lt refs r i (by omega)]; exact this
        · rw [List.getElem?_append_right (by omega)] at hi
          have hi2 : i = pre.length := by
            cases h : i - pre.length with
            | zero => omega
            | succ k => rw [h] at hi; simp at hi
          subst hi2
          simp at hi
          subst hi
          rw [← hsz, push_get!_eq]; exact hv
      have := ih a₁ (refs.push r) (pre ++ [l]) (by simp [hsz]) hl1 he' hb
      simpa using this
    cases l with
    | str s =>
      simp only [seedLitsList] at he
      have hb1 := Nat.lt_of_le_of_lt (seedLitsList_extends _ _ _ he).size_le hb
      rw [pushStr_size] at hb1
      exact step _ _ (pushStr_extends a s) (pushStr_corr a s hb1) he
    | uid u =>
      simp only [seedLitsList] at he
      have hb1 := Nat.lt_of_le_of_lt (seedLitsList_extends _ _ _ he).size_le hb
      rw [pushUid_size] at hb1
      exact step _ _ (pushUid_extends a _ _) (pushUid_corr a u (by omega)) he
    | ip net =>
      simp only [seedLitsList] at he
      have hb1 := Nat.lt_of_le_of_lt (seedLitsList_extends _ _ _ he).size_le hb
      rw [pushIpNet_size] at hb1
      exact step _ _ (pushIpNet_extends a net) (pushIpNet_corr a net hb1) he

/-- The seeded arena holds every literal at its ref. -/
public theorem seedLits_lits (lits : Array Lit) (hb : (seedLits lits).1.data.size < UInt32.size) :
    LitsRel (seedLits lits).1 lits (seedLits lits).2 := by
  have := seedLitsList_lits {} #[] [] lits.toList (by simp) (by intro l lit h; simp at h) rfl hb
  simpa [seedLits] using this

/-! ### Popped cells -/

public theorem cellsCorr_append {a : Arena} {tags : ByteArray} {pays : Array UInt64} :
    ∀ {start : Nat} {l₁ l₂ : List Value}, CellsCorr a tags pays start l₁ →
      CellsCorr a tags pays (start + l₁.length) l₂ → CellsCorr a tags pays start (l₁ ++ l₂)
  | _, [], _, _, h₂ => by simpa using h₂
  | start, v :: l₁, l₂, h₁, h₂ => by
    refine ⟨h₁.1, cellsCorr_append h₁.2 ?_⟩
    simp only [List.length_cons] at h₂
    rwa [show start + 1 + l₁.length = start + (l₁.length + 1) by omega]

/-- The top `xs` of a related stack are the cells from the height of the rest,
    in push order. -/
public theorem stackRel_split {a : Arena} {tags : ByteArray} {pays : Array UInt64} :
    ∀ (xs rest : List Value), StackRel a tags pays (xs ++ rest) →
      CellsCorr a tags pays rest.length xs.reverse ∧ (∀ v ∈ xs, Canonical v) ∧
      StackRel a tags pays rest
  | [], rest, h => ⟨trivial, by simp, h⟩
  | x :: xs, rest, ⟨hx, hc, h⟩ => by
    obtain ⟨h1, h2, h3⟩ := stackRel_split xs rest h
    refine ⟨?_, ?_, h3⟩
    · simp only [List.reverse_cons]
      apply cellsCorr_append h1
      have : (xs.append rest).length = rest.length + xs.reverse.length := by simp; omega
      rw [this] at hx
      exact ⟨hx, trivial⟩
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hc
      · exact h2 v hv

public theorem popN_append (xs rest : List Value) :
    popN xs.length (xs ++ rest) = some (xs.reverse, rest) := by
  simp [popN]

end Cedarx.Simulate
