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

import CedarcProofs.RustCompilerCompleteness
import CedarcProofs.RustCompilerTotalitySchema
import CedarxSpec.Thm.VM.ByteLemmas

/-!
# Completeness of the Rust `cedarc --schema` on well-formed schemas

`rust_cedarc_schema_complete`: for every well-formed, non-vacuous Lean schema whose types are
nested at most `maxDepth` deep and whose compiled schema has fewer than `2^32` bytes, and every
hash that returns 32 bytes, the Rust `cedarc --schema` returns bytes (`RustCompileSchema`).

The proof has a Lean part and a Rust part. The Lean part shows that the Lean compiler succeeds:
`compileTables` returns tables on every well-formed schema whose types are nested at most
`maxDepth` deep (`compileTables_total`), since the records of a well-formed schema have sorted
keys and the ancestors of its actions are well-formed sets; and `encodeTables` writes these
tables when their size is below `2^32` (`encodeTables_ok`), since every count, string length and
node index that it writes as a `u32` is at most that size. The Rust part is the converse
`rust_cedarc_schema_total` (`RustCompilerTotalitySchema.lean`).
-/

open Cedar.Spec Cedar.Validation Cedar.Data Cedarc.Schema Cedarx.Packed

namespace CedarcProofs.SchOk

/-- `TypeDepth d t` states that the type `t` is nested at most `d` deep: a type that is not a set
    or a record has depth 1, `.set t` has the depth of `t` plus one, and a record has the largest
    depth of its attribute types plus one. `compileType s ns d t` fails only when `t` is deeper
    than `d` or contains a record with unsorted keys; `compileSchema` calls it with
    `d = maxDepth = 1000`. -/
inductive TypeDepth : Nat → CedarType → Prop
  | bool {d b} : TypeDepth (d + 1) (.bool b)
  | int {d} : TypeDepth (d + 1) .int
  | string {d} : TypeDepth (d + 1) .string
  | entity {d ety} : TypeDepth (d + 1) (.entity ety)
  | ext {d x} : TypeDepth (d + 1) (.ext x)
  | set {d t} : TypeDepth d t → TypeDepth (d + 1) (.set t)
  | record {d} {rty : RecordType} : (∀ p ∈ rty.toList, TypeDepth d p.2.getType) →
      TypeDepth (d + 1) (.record rty)

theorem attrs_wf {env : TypeEnv} : ∀ {l : List (Attr × QualifiedType)},
    validateAttrsWellFormed env l = .ok () → ∀ p ∈ l, p.2.getType.validateWellFormed env = .ok ()
  | [], _, p, hp => by cases hp
  | (k, q) :: l, h, p, hp => by
    rw [validateAttrsWellFormed] at h
    simp only [bind, Except.bind] at h
    split at h
    · cases h
    · rename_i hq
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · cases q <;> simpa [QualifiedType.validateWellFormed, Qualified.getType] using hq
      · exact attrs_wf h p hp

theorem keysSorted_of_wf {rty : RecordType} (h : rty.wellFormed = true) : keysSorted rty.toList = true :=
  (Thm.keysSorted_iff _).2 (Thm.sortedBy_keySorted (Map.wf_iff_sorted.1 (Map.wellFormed_correct.1 h)))

theorem record_wf {env : TypeEnv} {rty : RecordType}
    (h : (CedarType.record rty).validateWellFormed env = .ok ()) :
    rty.wellFormed = true ∧ validateAttrsWellFormed env rty.toList = .ok () := by
  rw [CedarType.validateWellFormed] at h
  by_cases hc : rty.wellFormed = true
  · simp only [hc, ↓reduceIte, bind, Except.bind] at h
    exact ⟨hc, h⟩
  · simp [hc, bind, Except.bind] at h

theorem set_wf {env : TypeEnv} {t : CedarType}
    (h : (CedarType.set t).validateWellFormed env = .ok ()) : t.validateWellFormed env = .ok () := by
  rw [CedarType.validateWellFormed] at h; exact h

theorem compileFields_total {s : Schema} {d : Nat} :
    ∀ (l : List (Attr × QualifiedType)) (ns : Tbl),
    (∀ p ∈ l, ∀ ns, ∃ r, compileType s ns d p.2.getType = .ok r) →
    ∃ r, compileFields s ns d l = .ok r
  | [], ns, _ => ⟨(ns, []), by simp [compileFields]⟩
  | (k, q) :: l, ns, h => by
    obtain ⟨r₁, h₁⟩ := h (k, q) (by simp) ns
    obtain ⟨r₂, h₂⟩ := compileFields_total l r₁.1 (fun p hp => h p (by simp [hp]))
    exact ⟨(r₂.1, (k, q.isRequired, r₁.2) :: r₂.2), by
      simp only [compileFields, bind, Except.bind] at h₁ ⊢; rw [h₁]; simp only [h₂]⟩

theorem compileType_total {s : Schema} {env : TypeEnv} :
    ∀ {d t}, TypeDepth d t → t.validateWellFormed env = .ok () →
    ∀ ns, ∃ r, compileType s ns d t = .ok r := by
  intro d t hd
  induction hd with
  | bool => intro _h ns; clear _h; rename_i b; cases b <;> exact ⟨_, by rw [compileType]⟩
  | int => intro _h ns; clear _h; exact ⟨_, by rw [compileType]⟩
  | string => intro _h ns; clear _h; exact ⟨_, by rw [compileType]⟩
  | entity => intro _h ns; clear _h; exact ⟨_, by rw [compileType]⟩
  | ext => intro _h ns; clear _h; rename_i x; cases x <;> exact ⟨_, by rw [compileType]⟩
  | set _ ih =>
    intro hw ns
    obtain ⟨r, hr⟩ := ih (set_wf hw) ns
    exact ⟨intern r.1 (.set r.2), by simp only [compileType, bind, Except.bind, hr]⟩
  | record _ ih =>
    rename_i d rty _
    intro hw ns
    obtain ⟨hwf, ha⟩ := record_wf hw
    obtain ⟨r, hr⟩ := compileFields_total (s := s) (d := d) rty.toList ns
      (fun p hp ns => ih p hp (attrs_wf ha p hp) ns)
    exact ⟨intern r.1 (.record r.2), by
      simp only [compileType, keysSorted_of_wf hwf, ↓reduceIte, bind, Except.bind, hr]⟩

/-- Every type of the schema `s` is nested at most `maxDepth` deep. -/
def SchemaDepthOk (s : Schema) : Prop :=
  (∀ p ∈ s.ets.toList, TypeDepth maxDepth (.record p.2.attrs) ∧
    ∀ t, p.2.tags? = some t → TypeDepth maxDepth t) ∧
  (∀ p ∈ s.acts.toList, TypeDepth maxDepth (.record p.2.context))

theorem unit_bind_ok {ε} {a : Except ε Unit} {f : Unit → Except ε Unit} :
    (a >>= f) = .ok () ↔ a = .ok () ∧ f () = .ok () := by
  cases a <;> simp [bind, Except.bind]

theorem standard_wf {env : TypeEnv} {e : StandardSchemaEntry}
    (h : e.validateWellFormed env = .ok ()) :
    (CedarType.record e.attrs).validateWellFormed env = .ok () ∧
      ∀ t, e.tags = some t → t.validateWellFormed env = .ok () := by
  simp only [StandardSchemaEntry.validateWellFormed] at h
  split at h
  · simp only [unit_bind_ok] at h
    refine ⟨h.2.2.1, fun t ht => ?_⟩
    have h4 := h.2.2.2.2
    rw [ht] at h4
    exact (unit_bind_ok.1 h4).1
  · simp [bind, Except.bind] at h

theorem entry_wf {env : TypeEnv} {e : EntitySchemaEntry}
    (h : e.validateWellFormed env = .ok ()) :
    (CedarType.record e.attrs).validateWellFormed env = .ok () ∧
      ∀ t, e.tags? = some t → t.validateWellFormed env = .ok () := by
  cases e with
  | standard e => exact standard_wf h
  | enum es =>
    refine ⟨?_, fun t ht => by cases ht⟩
    show (CedarType.record Map.empty).validateWellFormed env = .ok ()
    rw [CedarType.validateWellFormed]
    simp [Map.empty, Map.wellFormed, Map.toList, List.isSortedBy, validateAttrsWellFormed, bind,
      Except.bind]

theorem action_wf {env : TypeEnv} {a : ActionSchemaEntry}
    (h : a.validateWellFormed env = .ok ()) :
    a.ancestors.wellFormed = true ∧ (CedarType.record a.context).validateWellFormed env = .ok () := by
  simp only [ActionSchemaEntry.validateWellFormed] at h
  split at h
  · split at h
    · split at h
      · rename_i h3
        simp only [unit_bind_ok] at h
        exact ⟨h3, h.2.2.2.2.2.2.1⟩
      · simp [bind, Except.bind] at h
    · simp [bind, Except.bind] at h
  · simp [bind, Except.bind] at h

theorem schema_entries_wf {s : Schema} (hw : s.validateWellFormed = .ok ()) (hnv : NonVacuous s) :
    (∀ p ∈ s.ets.toList, ∃ env, (CedarType.record p.2.attrs).validateWellFormed env = .ok () ∧
      ∀ t, p.2.tags? = some t → t.validateWellFormed env = .ok ()) ∧
    (∀ p ∈ s.acts.toList, ∃ env, p.2.ancestors.wellFormed = true ∧
      (CedarType.record p.2.context).validateWellFormed env = .ok ()) := by
  obtain ⟨env, henv⟩ := Thm.nonVacuous_iff.1 hnv
  have he := (Thm.forM_ok_iff _ _).1 hw env henv
  have hes : env.ets = s.ets ∧ env.acts = s.acts := by
    simp only [Schema.environments, List.mem_map] at henv
    obtain ⟨_, _, rfl⟩ := henv
    exact ⟨rfl, rfl⟩
  simp only [TypeEnv.validateWellFormed, unit_bind_ok] at he
  obtain ⟨h1, h2, -⟩ := he
  simp only [EntitySchema.validateWellFormed, hes.1] at h1
  simp only [ActionSchema.validateWellFormed, hes.2] at h2
  split at h1
  · split at h2
    · simp only [unit_bind_ok] at h1 h2
      refine ⟨fun p hp => ⟨env, entry_wf ((Thm.forM_ok_iff _ _).1 h1.2 p hp)⟩,
        fun p hp => ⟨env, action_wf ?_⟩⟩
      have := (Thm.forM_ok_iff _ _).1 h2.2.1 p hp
      split at this
      · simp [bind, Except.bind] at this
      · exact (unit_bind_ok.1 this).2
    · simp [bind, Except.bind] at h2
  · simp [bind, Except.bind] at h1

theorem compileEntry_total {s : Schema} {ety : EntityType} {e : EntitySchemaEntry} {env : TypeEnv}
    (hd : TypeDepth maxDepth (.record e.attrs) ∧ ∀ t, e.tags? = some t → TypeDepth maxDepth t)
    (hw : (CedarType.record e.attrs).validateWellFormed env = .ok () ∧
      ∀ t, e.tags? = some t → t.validateWellFormed env = .ok ()) (ns : Tbl) :
    ∃ r, compileEntry s ns ety e = .ok r := by
  obtain ⟨r₁, h₁⟩ := compileType_total (s := s) hd.1 hw.1 ns
  have ht : ∀ ns', ∃ r, compileTags s ns' e.tags? = .ok r := by
    intro ns'
    cases htg : e.tags? with
    | none => exact ⟨(ns', none), rfl⟩
    | some t =>
      obtain ⟨r, hr⟩ := compileType_total (s := s) (hd.2 t htg) (hw.2 t htg) ns'
      exact ⟨(r.1, some r.2), by simp only [compileTags, bind, Except.bind, hr]; rfl⟩
  obtain ⟨r₃, h₃⟩ := ht (entityNodes s r₁.1 e.ancestors.toList).1
  simp only [compileEntry, bind, Except.bind, h₁, h₃]
  exact ⟨_, rfl⟩

theorem compileAction_total {s : Schema} {u : EntityUID} {a : ActionSchemaEntry} {env : TypeEnv}
    (hd : TypeDepth maxDepth (.record a.context))
    (hw : a.ancestors.wellFormed = true ∧ (CedarType.record a.context).validateWellFormed env = .ok ())
    (ns : Tbl) : ∃ r, compileAction s ns u a = .ok r := by
  obtain ⟨r₁, h₁⟩ := compileType_total (s := s) hd hw.2
    (entityNodes s (entityNodes s ns a.appliesToPrincipal.toList).1 a.appliesToResource.toList).1
  simp only [compileAction, bind, Except.bind, h₁, hw.1, ↓reduceIte]
  exact ⟨_, rfl⟩

theorem compileEntries_total {s : Schema} :
    ∀ (l : List (EntityType × EntitySchemaEntry)) (ns : Tbl),
    (∀ p ∈ l, ∀ ns, ∃ r, compileEntry s ns p.1 p.2 = .ok r) →
    ∃ r, compileEntries s ns l = .ok r
  | [], ns, _ => ⟨(ns, []), by simp [compileEntries]⟩
  | (ety, e) :: l, ns, h => by
    obtain ⟨r₁, h₁⟩ := h (ety, e) (by simp) ns
    obtain ⟨r₂, h₂⟩ := compileEntries_total l r₁.1 (fun p hp => h p (by simp [hp]))
    simp only [compileEntries, bind, Except.bind] at h₁ ⊢
    rw [h₁]; simp only [h₂]; exact ⟨_, rfl⟩

theorem compileActions_total {s : Schema} :
    ∀ (l : List (EntityUID × ActionSchemaEntry)) (ns : Tbl),
    (∀ p ∈ l, ∀ ns, ∃ r, compileAction s ns p.1 p.2 = .ok r) →
    ∃ r, compileActions s ns l = .ok r
  | [], ns, _ => ⟨(ns, []), by simp [compileActions]⟩
  | (u, a) :: l, ns, h => by
    obtain ⟨r₁, h₁⟩ := h (u, a) (by simp) ns
    obtain ⟨r₂, h₂⟩ := compileActions_total l r₁.1 (fun p hp => h p (by simp [hp]))
    simp only [compileActions, bind, Except.bind] at h₁ ⊢
    rw [h₁]; simp only [h₂]; exact ⟨_, rfl⟩

/-- `compileTables` returns tables on a well-formed, non-vacuous schema whose types are nested
    at most `maxDepth` deep. -/
theorem compileTables_total {s : Schema} (hw : s.validateWellFormed = .ok ()) (hnv : NonVacuous s)
    (hd : SchemaDepthOk s) : ∃ cs, compileTables s = .ok cs := by
  obtain ⟨he, ha⟩ := schema_entries_wf hw hnv
  obtain ⟨r₁, h₁⟩ := compileEntries_total (s := s) s.ets.toList {} (fun p hp ns => by
    obtain ⟨env, hwe⟩ := he p hp
    exact compileEntry_total (hd.1 p hp) hwe ns)
  obtain ⟨r₂, h₂⟩ := compileActions_total (s := s) s.acts.toList r₁.1 (fun p hp ns => by
    obtain ⟨env, hwa⟩ := ha p hp
    exact compileAction_total (hd.2 p hp) hwa ns)
  simp only [compileTables, bind, Except.bind, h₁, h₂]
  exact ⟨_, rfl⟩

/-- `compileSchema` returns tables on a well-formed, non-vacuous schema whose types are nested
    at most `maxDepth` deep. -/
theorem compileSchema_total {s : Schema} (hw : s.validateWellFormed = .ok ()) (hnv : NonVacuous s)
    (hd : SchemaDepthOk s) : ∃ cs, compileSchema s = .ok cs := by
  rw [Thm.compileSchema_of_nonVacuous hw hnv]; exact compileTables_total hw hnv hd

/-- The result `r` of a writer called on the bytes `b` is `.ok b'`, where `b'` has `n` more bytes
    than `b`. -/
def Grows (r : Except String ByteArray) (b : ByteArray) (n : Nat) : Prop :=
  ∃ b', r = .ok b' ∧ b'.size = b.size + n

/-- The number of bytes that `wstr` appends for `x`: a `u32` length and the UTF-8 bytes. -/
def strSz (x : String) : Nat := 4 + x.toUTF8.size

/-- The number of bytes that `weids` appends. -/
def eidsSz : Eids → Nat
  | .any => 1
  | .oneOf es => 5 + (es.map strSz).sum

/-- The number of bytes that `wfield` appends. -/
def fieldSz (f : Attr × Bool × Nat) : Nat := strSz f.1 + 5

/-- The number of bytes that `wnode` appends. -/
def nodeSz : Node → Nat
  | .entity t e => 1 + strSz (encName t) + eidsSz e
  | .set _ => 5
  | .record fs => 5 + (fs.map fieldSz).sum
  | _ => 1

/-- The number of bytes that `wentry` appends. -/
def entrySz (e : Cedarc.Schema.EntityEntry) : Nat :=
  strSz (encName e.ety) + eidsSz e.eids + 4 + (4 + 4 * e.ancestors.length) +
    (match e.tags with | some _ => 5 | none => 1)

/-- The number of bytes that `wuid` appends. -/
def uidSz (u : EntityUID) : Nat := strSz (encName u.ty) + strSz u.eid

/-- The number of bytes that `waction` appends. -/
def actSz (a : ActionEntry) : Nat :=
  uidSz a.uid + (4 + (a.ancestors.map uidSz).sum) + (4 + 4 * a.principals.length) +
    (4 + 4 * a.resources.length) + 4

/-- The number of bytes that `encodeTables` appends for the compiled schema `cs`. -/
def tablesSize (cs : CompiledSchema) : Nat :=
  (4 + (cs.nodes.toList.map nodeSz).sum) + (4 + (cs.ets.map entrySz).sum) +
    (4 + (cs.acts.map actSz).sum) + (4 + 4 * cs.acts.length)

theorem le_sum {α} {g : α → Nat} : ∀ {xs : List α} {x : α}, x ∈ xs → g x ≤ (xs.map g).sum
  | _ :: _, _, .head _ => by simp
  | _ :: _, _, .tail _ h => by simp only [List.map_cons, List.sum_cons]; have := le_sum (g := g) h; omega

theorem length_le_sum {α} {g : α → Nat} (hg : ∀ x, 1 ≤ g x) :
    ∀ xs : List α, xs.length ≤ (xs.map g).sum
  | [] => by simp
  | x :: xs => by simp only [List.length_cons, List.map_cons, List.sum_cons]; have := hg x; have := length_le_sum hg xs; omega

theorem wu32_ok (b : ByteArray) {n : Nat} (h : n < 2^32) : Grows (wu32 b n) b 4 :=
  ⟨pushU32 b n.toUInt32, by simp [wu32, show n < 4294967296 by simpa using h], size_pushU32 _ _⟩

theorem wstr_ok (b : ByteArray) {x : String} (h : x.toUTF8.size < 2^32) : Grows (wstr b x) b (strSz x) := by
  obtain ⟨b1, h1, s1⟩ := wu32_ok b h
  exact ⟨pushBytes b1 x.toUTF8, by simp only [wstr, bind, Except.bind, h1], by rw [size_pushBytes, s1, strSz]; omega⟩

theorem witems_ok {α} {f : ByteArray → α → Except String ByteArray} {g : α → Nat} :
    ∀ (xs : List α) (b : ByteArray), (∀ x ∈ xs, ∀ b, Grows (f b x) b (g x)) →
    Grows (witems f b xs) b (xs.map g).sum
  | [], b, _ => ⟨b, rfl, by simp⟩
  | x :: xs, b, h => by
    obtain ⟨b1, h1, s1⟩ := h x (by simp) b
    obtain ⟨b2, h2, s2⟩ := witems_ok xs b1 (fun y hy => h y (by simp [hy]))
    exact ⟨b2, by simp only [witems, bind, Except.bind, h1, h2], by simp only [List.map_cons, List.sum_cons]; omega⟩

theorem wlist_ok {α} {f : ByteArray → α → Except String ByteArray} {g : α → Nat}
    (xs : List α) (b : ByteArray) (hl : xs.length < 2^32) (h : ∀ x ∈ xs, ∀ b, Grows (f b x) b (g x)) :
    Grows (wlist b xs f) b (4 + (xs.map g).sum) := by
  obtain ⟨b1, h1, s1⟩ := wu32_ok b hl
  obtain ⟨b2, h2, s2⟩ := witems_ok xs b1 h
  exact ⟨b2, by simp only [wlist, bind, Except.bind, h1, h2], by omega⟩

theorem strSz_pos (x : String) : 1 ≤ strSz x := by unfold strSz; omega

theorem weids_ok (b : ByteArray) {e : Eids} (h : eidsSz e < 2^32) : Grows (weids b e) b (eidsSz e) := by
  cases e with
  | any => exact ⟨_, rfl, by simp [eidsSz, size_pushU8]⟩
  | oneOf es =>
    simp only [eidsSz] at h
    have hl := length_le_sum strSz_pos es
    obtain ⟨b2, h2, s2⟩ := wlist_ok (g := strSz) es (pushU8 b 1) (by omega) (fun x hx b =>
      wstr_ok b (by have := le_sum (g := strSz) hx; simp only [strSz] at this; omega))
    exact ⟨b2, h2, by rw [s2, size_pushU8, eidsSz]; omega⟩

/-- The node indices of `n` are below `N`. -/
def nodeIdx (N : Nat) : Node → Prop
  | .set j => j < N
  | .record fs => ∀ f ∈ fs, f.2.2 < N
  | _ => True

/-- The node indices of the entity entry `e` are below `N`. -/
def entryIdx (N : Nat) (e : Cedarc.Schema.EntityEntry) : Prop :=
  e.attrs < N ∧ (∀ i ∈ e.ancestors, i < N) ∧ ∀ t, e.tags = some t → t < N

/-- The node indices of the action entry `a` are below `N`. -/
def actIdx (N : Nat) (a : Cedarc.Schema.ActionEntry) : Prop :=
  (∀ i ∈ a.principals, i < N) ∧ (∀ i ∈ a.resources, i < N) ∧ a.context < N

/-- Every node index of the compiled schema `cs` is below `N`. -/
def IdxBelow (N : Nat) (cs : Cedarc.Schema.CompiledSchema) : Prop :=
  (∀ n ∈ cs.nodes.toList, nodeIdx N n) ∧ (∀ e ∈ cs.ets, entryIdx N e) ∧ ∀ a ∈ cs.acts, actIdx N a

theorem wfield_ok (b : ByteArray) {f : Attr × Bool × Nat} (h : fieldSz f < 2^32) (hi : f.2.2 < 2^32) :
    Grows (wfield b f) b (fieldSz f) := by
  obtain ⟨b1, h1, s1⟩ := wstr_ok b (x := f.1) (by simp only [fieldSz, strSz] at h; omega)
  obtain ⟨b2, h2, s2⟩ := wu32_ok (pushU8 b1 (if f.2.1 then 1 else 0)) hi
  exact ⟨b2, by simp only [wfield, bind, Except.bind, h1, h2], by
    rw [s2, size_pushU8, s1, fieldSz]; omega⟩

theorem wnode_ok (b : ByteArray) {n : Node} (h : nodeSz n < 2^32) (hi : nodeIdx (2^32) n) :
    Grows (wnode b n) b (nodeSz n) := by
  cases n with
  | entity t e =>
    simp only [nodeSz] at h
    obtain ⟨b1, h1, s1⟩ := wstr_ok (pushU8 b 5) (x := encName t) (by simp only [strSz] at h; omega)
    obtain ⟨b2, h2, s2⟩ := weids_ok b1 (e := e) (by omega)
    exact ⟨b2, by simp only [wnode, bind, Except.bind, h1, h2], by
      rw [s2, s1, size_pushU8, nodeSz]; omega⟩
  | set j =>
    obtain ⟨b1, h1, s1⟩ := wu32_ok (pushU8 b 6) (n := j) hi
    exact ⟨b1, by simp only [wnode, h1], by rw [s1, size_pushU8, nodeSz]⟩
  | record fs =>
    simp only [nodeSz] at h
    have hl := length_le_sum (g := fieldSz) (fun f => by unfold fieldSz; omega) fs
    obtain ⟨b1, h1, s1⟩ := wlist_ok (g := fieldSz) fs (pushU8 b 7) (by omega) (fun f hf b =>
      wfield_ok b (by have := le_sum (g := fieldSz) hf; omega) (hi f hf))
    exact ⟨b1, by simp only [wnode, h1], by rw [s1, size_pushU8, nodeSz]; omega⟩
  | _ => exact ⟨_, rfl, by simp [nodeSz, size_pushU8]⟩

theorem sum_const4 {α} : ∀ l : List α, (l.map fun _ => 4).sum = 4 * l.length
  | [] => rfl
  | _ :: l => by simp only [List.map_cons, List.sum_cons, List.length_cons, sum_const4 l]; omega

theorem wu32s_ok (b : ByteArray) {l : List Nat} (hl : 4 + 4 * l.length < 2^32) (hi : ∀ i ∈ l, i < 2^32) :
    Grows (wlist b l wu32) b (4 + 4 * l.length) := by
  obtain ⟨b1, h1, s1⟩ := wlist_ok (g := fun _ => 4) l b (by omega) (fun i hi' b => wu32_ok b (hi i hi'))
  refine ⟨b1, h1, ?_⟩
  rw [s1, sum_const4]

theorem wentry_ok (b : ByteArray) {e : Cedarc.Schema.EntityEntry} (h : entrySz e < 2^32)
    (hi : entryIdx (2^32) e) : Grows (wentry b e) b (entrySz e) := by
  have hs : strSz (encName e.ety) + eidsSz e.eids + 4 + (4 + 4 * e.ancestors.length) + 1 ≤ entrySz e := by
    unfold entrySz; split <;> omega
  obtain ⟨b1, h1, s1⟩ := wstr_ok b (x := encName e.ety) (by simp only [strSz] at hs; omega)
  obtain ⟨b2, h2, s2⟩ := weids_ok b1 (e := e.eids) (by omega)
  obtain ⟨b3, h3, s3⟩ := wu32_ok b2 hi.1
  obtain ⟨b4, h4, s4⟩ := wu32s_ok b3 (l := e.ancestors) (by omega) hi.2.1
  simp only [wentry, bind, Except.bind, h1, h2, h3, h4]
  cases ht : e.tags with
  | some t =>
    obtain ⟨b5, h5, s5⟩ := wu32_ok (pushU8 b4 1) (hi.2.2 t ht)
    refine ⟨b5, h5, ?_⟩
    rw [s5, size_pushU8]; simp only [entrySz, ht]; omega
  | none =>
    refine ⟨_, rfl, ?_⟩
    rw [size_pushU8]; simp only [entrySz, ht]; omega

theorem wuid_ok (b : ByteArray) {u : EntityUID} (h : uidSz u < 2^32) : Grows (wuid b u) b (uidSz u) := by
  simp only [uidSz, strSz] at h
  obtain ⟨b1, h1, s1⟩ := wstr_ok b (x := encName u.ty) (by omega)
  obtain ⟨b2, h2, s2⟩ := wstr_ok b1 (x := u.eid) (by omega)
  exact ⟨b2, by simp only [wuid, bind, Except.bind, h1, h2], by rw [s2, s1, uidSz]; omega⟩

theorem uidSz_pos (u : EntityUID) : 1 ≤ uidSz u := by unfold uidSz strSz; omega

theorem waction_ok (b : ByteArray) {a : Cedarc.Schema.ActionEntry} (h : actSz a < 2^32)
    (hi : actIdx (2^32) a) : Grows (waction b a) b (actSz a) := by
  simp only [actSz] at h
  obtain ⟨b1, h1, s1⟩ := wuid_ok b (u := a.uid) (by omega)
  have hl := length_le_sum uidSz_pos a.ancestors
  obtain ⟨b2, h2, s2⟩ := wlist_ok (g := uidSz) a.ancestors b1 (by omega) (fun u hu b =>
    wuid_ok b (by have := le_sum (g := uidSz) hu; omega))
  obtain ⟨b3, h3, s3⟩ := wu32s_ok b2 (l := a.principals) (by omega) hi.1
  obtain ⟨b4, h4, s4⟩ := wu32s_ok b3 (l := a.resources) (by omega) hi.2.1
  obtain ⟨b5, h5, s5⟩ := wu32_ok b4 hi.2.2
  exact ⟨b5, by simp only [waction, bind, Except.bind, h1, h2, h3, h4, h5], by
    rw [s5, s4, s3, s2, s1, actSz]; omega⟩

theorem actionOrder_length (acts : List Cedarc.Schema.ActionEntry) :
    (actionOrder acts).length = acts.length := by
  simp [actionOrder, List.length_mergeSort]

theorem actionOrder_lt {acts : List Cedarc.Schema.ActionEntry} {i : Nat} (h : i ∈ actionOrder acts) :
    i < acts.length := by
  simp only [actionOrder] at h
  exact List.mem_range.1 (List.mem_mergeSort.1 h)

theorem nodeSz_pos (n : Node) : 1 ≤ nodeSz n := by cases n <;> simp [nodeSz] <;> omega
theorem entrySz_pos (e : Cedarc.Schema.EntityEntry) : 1 ≤ entrySz e := by unfold entrySz; omega
theorem actSz_pos (a : Cedarc.Schema.ActionEntry) : 1 ≤ actSz a := by unfold actSz; omega

/-- `encodeTables` appends `tablesSize cs` bytes when that size is below `2^32` and every node
    index is below `2^32`. -/
theorem encodeTables_ok (b : ByteArray) {cs : Cedarc.Schema.CompiledSchema}
    (h : tablesSize cs < 2^32) (hi : IdxBelow (2^32) cs) :
    Grows (encodeTables b cs) b (tablesSize cs) := by
  unfold tablesSize at h
  have l1 := length_le_sum nodeSz_pos cs.nodes.toList
  have l2 := length_le_sum entrySz_pos cs.ets
  have l3 := length_le_sum actSz_pos cs.acts
  obtain ⟨b1, h1, s1⟩ := wlist_ok (g := nodeSz) cs.nodes.toList b (by omega) (fun n hn b =>
    wnode_ok b (by have := le_sum (g := nodeSz) hn; omega) (hi.1 n hn))
  obtain ⟨b2, h2, s2⟩ := wlist_ok (g := entrySz) cs.ets b1 (by omega) (fun e he b =>
    wentry_ok b (by have := le_sum (g := entrySz) he; omega) (hi.2.1 e he))
  obtain ⟨b3, h3, s3⟩ := wlist_ok (g := actSz) cs.acts b2 (by omega) (fun a ha b =>
    waction_ok b (by have := le_sum (g := actSz) ha; omega) (hi.2.2 a ha))
  obtain ⟨b4, h4, s4⟩ := wu32s_ok b3 (l := actionOrder cs.acts) (by rw [actionOrder_length]; omega)
    (fun i hi' => by have := actionOrder_lt hi'; omega)
  refine ⟨b4, by simp only [encodeTables, bind, Except.bind, h1, h2, h3, h4], ?_⟩
  rw [s4, s3, s2, s1, actionOrder_length, tablesSize]; omega

/-- Every node of the table `t` has its children below its own index. -/
def Inv (t : Tbl) : Prop := ∀ k (n : Node), t.nodes[k]? = some n → Cedarc.Schema.Node.below k n = true

theorem push_inv {t : Tbl} {n : Node} (hi : Inv t) (hb : Cedarc.Schema.Node.below t.nodes.size n = true) :
    Inv (push t n).1 := by
  intro k x hx
  simp only [push, Array.getElem?_push] at hx
  split at hx
  · rename_i hk; subst hk; cases hx; exact hb
  · exact hi k x hx

theorem intern_inv {t : Tbl} {n : Node} (hi : Inv t) (hb : Cedarc.Schema.Node.below t.nodes.size n = true) :
    Inv (intern t n).1 := by
  unfold intern
  split
  · split
    · exact hi
    · exact push_inv hi hb
  · exact push_inv hi hb

theorem compileFields_inv {s : Schema} {d : Nat}
    (hT : ∀ ns t r, compileType s ns d t = .ok r → Inv ns → Inv r.1) :
    ∀ l ns r, compileFields s ns d l = .ok r → Inv ns → Inv r.1
  | [], ns, r, h, hi => by
    simp only [compileFields, Except.ok.injEq] at h; subst h; exact hi
  | (k, q) :: l, ns, r, h, hi => by
    simp only [compileFields, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        exact compileFields_inv hT l r₁.1 r₂ h₂ (hT ns _ r₁ h₁ hi)

theorem compileType_inv {s : Schema} :
    ∀ d ns t r, compileType s ns d t = .ok r → Inv ns → Inv r.1
  | 0, ns, t, r, h, _ => by simp [compileType] at h
  | d + 1, ns, t, r, h, hi => by
    have leaf : ∀ (n : Node), Cedarc.Schema.Node.below ns.nodes.size n = true → r = intern ns n → Inv r.1 := by
      rintro n hb rfl; exact intern_inv hi hb
    cases t with
    | bool b =>
      cases b <;> simp only [compileType, Except.ok.injEq] at h <;> exact leaf _ rfl h.symm
    | int => simp only [compileType, Except.ok.injEq] at h; exact leaf _ rfl h.symm
    | string => simp only [compileType, Except.ok.injEq] at h; exact leaf _ rfl h.symm
    | entity ety => simp only [compileType, Except.ok.injEq] at h; exact leaf _ rfl h.symm
    | ext x =>
      cases x <;> simp only [compileType, Except.ok.injEq] at h <;> exact leaf _ rfl h.symm
    | set t =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · cases h
      · rename_i r₁ h₁
        simp only [Except.ok.injEq] at h
        obtain ⟨_, lt₁, _⟩ := Thm.compileType_ok d ns t r₁ h₁
        subst h
        exact intern_inv (compileType_inv d ns t r₁ h₁ hi) (by simpa [Cedarc.Schema.Node.below] using lt₁)
    | record rty =>
      simp only [compileType, bind, Except.bind] at h
      split at h
      · split at h
        · cases h
        · rename_i r₁ h₁
          simp only [Except.ok.injEq] at h
          obtain ⟨_, _, _, _, lt₁⟩ :=
            Thm.compileFields_ok_of (fun ns t r h => Thm.compileType_ok d ns t r h) rty.toList ns r₁ h₁
          subst h
          exact intern_inv (compileFields_inv (fun ns t r h => compileType_inv d ns t r h)
            rty.toList ns r₁ h₁ hi) (by simpa [Cedarc.Schema.Node.below, List.all_eq_true] using lt₁)
      · cases h

theorem entityNodes_inv (s : Schema) : ∀ (ns : Tbl) (ts : List EntityType),
    Inv ns → Inv (entityNodes s ns ts).1
  | ns, [], hi => hi
  | ns, t :: ts, hi => by
    simp only [entityNodes]
    exact entityNodes_inv s _ ts (intern_inv hi rfl)

theorem compileEntry_inv {s : Schema} {ns : Tbl} {ety : EntityType} {e : EntitySchemaEntry}
    {r : Tbl × Cedarc.Schema.EntityEntry} (h : compileEntry s ns ety e = .ok r) (hi : Inv ns) :
    Inv r.1 := by
  simp only [compileEntry, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₁ h₁
    have i₂ := entityNodes_inv s r₁.1 e.ancestors.toList (compileType_inv _ _ _ _ h₁ hi)
    split at h
    · cases h
    · rename_i r₃ h₃
      simp only [Except.ok.injEq] at h
      subst h
      revert h₃
      cases e.tags? with
      | some t =>
        simp only [compileTags, bind, Except.bind]
        intro h₃
        split at h₃
        · cases h₃
        · rename_i r₄ h₄
          simp only [pure, Except.pure, Except.ok.injEq] at h₃
          subst h₃
          exact compileType_inv _ _ _ _ h₄ i₂
      | none =>
        simp only [compileTags, pure, Except.pure, Except.ok.injEq]
        rintro rfl; exact i₂

theorem compileAction_inv {s : Schema} {ns : Tbl} {u : EntityUID} {a : ActionSchemaEntry}
    {r : Tbl × Cedarc.Schema.ActionEntry} (h : compileAction s ns u a = .ok r) (hi : Inv ns) :
    Inv r.1 := by
  simp only [compileAction, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₃ h₃
    split at h
    · simp only [Except.ok.injEq] at h
      subst h
      exact compileType_inv _ _ _ _ h₃ (entityNodes_inv s _ _ (entityNodes_inv s _ _ hi))
    · cases h

theorem compileEntries_inv (s : Schema) : ∀ (ns : Tbl) (l : List (EntityType × EntitySchemaEntry))
    (r : Tbl × List Cedarc.Schema.EntityEntry), compileEntries s ns l = .ok r → Inv ns → Inv r.1
  | ns, [], r, h, hi => by
    simp only [compileEntries, Except.ok.injEq] at h; subst h; exact hi
  | ns, (u, a) :: l, r, h, hi => by
    simp only [compileEntries, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        exact compileEntries_inv s _ l r₂ h₂ (compileEntry_inv h₁ hi)

theorem compileActions_inv (s : Schema) : ∀ (ns : Tbl) (l : List (EntityUID × ActionSchemaEntry))
    (r : Tbl × List Cedarc.Schema.ActionEntry), compileActions s ns l = .ok r → Inv ns → Inv r.1
  | ns, [], r, h, hi => by
    simp only [compileActions, Except.ok.injEq] at h; subst h; exact hi
  | ns, (u, a) :: l, r, h, hi => by
    simp only [compileActions, bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        exact compileActions_inv s _ l r₂ h₂ (compileAction_inv h₁ hi)

/-- Every node of the tables that `compileTables` returns has its children below its index. -/
theorem compileTables_inv {s : Schema} {cs : Cedarc.Schema.CompiledSchema}
    (h : compileTables s = .ok cs) : ∀ k (n : Node), cs.nodes[k]? = some n → Cedarc.Schema.Node.below k n = true := by
  simp only [compileTables, bind, Except.bind] at h
  split at h
  · cases h
  · rename_i r₁ h₁
    split at h
    · cases h
    · rename_i r₂ h₂
      simp only [Except.ok.injEq] at h
      subst h
      exact compileActions_inv s _ _ r₂ h₂ (compileEntries_inv s _ _ r₁ h₁ (by intro k n h; simp at h))

theorem below_nodeIdx {k : Nat} {n : Node} (h : Cedarc.Schema.Node.below k n = true) : nodeIdx k n := by
  cases n with
  | set j => simpa [Cedarc.Schema.Node.below, nodeIdx] using h
  | record fs =>
    simp only [Cedarc.Schema.Node.below, List.all_eq_true, decide_eq_true_eq] at h
    exact h
  | _ => trivial

theorem nodeIdx_mono {N M : Nat} (hNM : N ≤ M) {n : Node} (h : nodeIdx N n) : nodeIdx M n := by
  cases n with
  | set j => simp only [nodeIdx] at h ⊢; omega
  | record fs => exact fun f hf => by have := h f hf; omega
  | _ => trivial

theorem forall₂_mem {α β} {R : α → β → Prop} : ∀ {xs : List α} {ys : List β}, List.Forall₂ R xs ys →
    ∀ {x}, x ∈ xs → ∃ y, R x y
  | _, _, .nil, _, hx => by cases hx
  | _, _, .cons hr hs, _, hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨_, hr⟩
    · exact forall₂_mem hs hx

theorem entNodes_lt {s : Schema} {ns : Array Node} {is : List Nat} {ts : List EntityType}
    (h : Thm.EntNodes s ns is ts) {i : Nat} (hi : i ∈ is) : i < ns.size := by
  obtain ⟨_, hy⟩ := forall₂_mem h hi
  exact (Array.getElem?_eq_some_iff.mp hy).1

/-- Every node index of the tables that `compileSchema` returns is below the number of nodes. -/
theorem compileSchema_idx {s : Schema} {cs : Cedarc.Schema.CompiledSchema}
    (h : compileSchema s = .ok cs) : IdxBelow cs.nodes.size cs := by
  obtain ⟨-, he, ha⟩ := Thm.compileSchema_ok h
  have hinv := compileTables_inv (Thm.compileSchema_eq h).2.2
  refine ⟨fun n hn => ?_, fun e he' => ?_, fun a ha' => ?_⟩
  · obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hn
    simp only [Array.length_toList] at hk
    exact nodeIdx_mono (Nat.le_of_lt hk) (below_nodeIdx (hinv k _ (by simp [hk])))
  · obtain ⟨p, _, _, hd, hn, ht⟩ := forall₂_mem he he'
    refine ⟨hd.lt, fun i hi => entNodes_lt hn hi, fun t htg => ?_⟩
    rw [htg] at ht
    revert ht
    cases p.2.tags? with
    | some _ => exact fun ht => ht.lt
    | none => exact fun ht => ht.elim
  · obtain ⟨p, _, _, hp, hr, hc, _⟩ := forall₂_mem ha ha'
    exact ⟨fun i hi => entNodes_lt hp hi, fun i hi => entNodes_lt hr hi, hc.lt⟩

theorem idxBelow_mono {N M : Nat} (hNM : N ≤ M) {cs : Cedarc.Schema.CompiledSchema}
    (h : IdxBelow N cs) : IdxBelow M cs :=
  ⟨fun n hn => nodeIdx_mono hNM (h.1 n hn),
   fun e he => ⟨by have := (h.2.1 e he).1; omega,
     fun i hi => by have := (h.2.1 e he).2.1 i hi; omega,
     fun t ht => by have := (h.2.1 e he).2.2 t ht; omega⟩,
   fun a ha => ⟨fun i hi => by have := (h.2.2 a ha).1 i hi; omega,
     fun i hi => by have := (h.2.2 a ha).2.1 i hi; omega,
     by have := (h.2.2 a ha).2.2; omega⟩⟩

theorem nodes_le_tablesSize (cs : Cedarc.Schema.CompiledSchema) : cs.nodes.size ≤ tablesSize cs := by
  have := length_le_sum nodeSz_pos cs.nodes.toList
  simp only [Array.length_toList] at this
  unfold tablesSize; omega

/-- Returns the size in bytes of the compiled schema that `cedarc --schema` writes for `s`: the
    header of 40 bytes (magic, version and schema id) and the tables. It is `0` when
    `compileTables` fails on `s`. -/
def schemaMeas (s : Schema) : Nat :=
  match compileTables s with
  | .ok cs => 40 + tablesSize cs
  | .error _ => 0

/-- On a well-formed, non-vacuous schema `s` whose types are nested at most `maxDepth` deep and
    whose compiled schema has fewer than `2^32` bytes, `tablesOf s` returns at most
    `schemaMeas s` bytes, and
    `compileSchemaEncoded id s` returns `schemaMeas s` bytes for every schema id `id` of 32
    bytes. -/
theorem compileSchemaEncoded_total {s : Schema} (hw : s.validateWellFormed = .ok ())
    (hnv : NonVacuous s) (hd : SchemaDepthOk s) (hfit : schemaMeas s ≤ 2^32 - 1) :
    (∃ t, tablesOf s = .ok t ∧ t.size ≤ schemaMeas s) ∧
    ∀ id : ByteArray, id.size = 32 →
      ∃ b, compileSchemaEncoded id s = .ok b ∧ b.size = schemaMeas s := by
  obtain ⟨cs, hcs⟩ := compileTables_total hw hnv hd
  have hcs' : compileSchema s = .ok cs := by rw [Thm.compileSchema_of_nonVacuous hw hnv, hcs]
  simp only [schemaMeas, hcs] at hfit ⊢
  have hi : IdxBelow (2^32) cs :=
    idxBelow_mono (by have := nodes_le_tablesSize cs; omega) (compileSchema_idx hcs')
  refine ⟨?_, fun id hid => ?_⟩
  · obtain ⟨t, ht, st⟩ := encodeTables_ok .empty (cs := cs) (by omega) hi
    refine ⟨t, by simp only [tablesOf, hcs, bind, Except.bind, ht], ?_⟩
    rw [st]; simp
  · obtain ⟨h1, e1, s1⟩ := wu32_ok "CESC".toUTF8 (n := version) (by simp [version])
    obtain ⟨b, hb, sb⟩ := encodeTables_ok (pushBytes h1 id) (cs := cs) (by omega) hi
    have hsz : b.size = 40 + tablesSize cs := by
      rw [sb, size_pushBytes, s1, hid]
      have : "CESC".toUTF8.size = 4 := by decide
      omega
    refine ⟨b, ?_, hsz⟩
    simp only [compileSchemaEncoded, hcs', bind, Except.bind, encodeSchema, idSize, hid,
      ↓reduceIte, e1, hb, checkSchemaSize_of_le (show b.size ≤ schemaMax by
        rw [hsz]; simp only [schemaMax]; omega)]

/-- We say that the schema `s` *fits* if every type of `s` is nested at most `maxDepth` deep
    (`SchemaDepthOk s`) and the compiled schema that `cedarc --schema` writes for `s` has at most
    `2^32 - 1` bytes (`schemaMeas s ≤ 2^32 - 1`, the limit `schemaMax` that both writers check). -/
abbrev SchemaFits (s : Schema) : Prop := SchemaDepthOk s ∧ schemaMeas s ≤ 2^32 - 1

end CedarcProofs.SchOk

open Aeneas Aeneas.Std Result

namespace CedarcProofs

/-- The number of environments of the schema `s` is at most `cedarcCompileMeas inp s kind`. -/
theorem environments_le_cedarcCompileMeas {inp s kind} :
    s.environments.length ≤ cedarcCompileMeas inp s kind := by
  simp only [cedarcCompileMeas, setTMeas, typingMeasL]
  omega

/-- **Completeness of the Rust `cedarc --schema`.** Let the Rust schema `s` be related to the
    Lean schema `s'` (`hs`). Assume that `s'` is well formed (`hw`) and non-vacuous (`hnv`), that
    it fits (`hfits : SchOk.SchemaFits s'`: its types are nested at most `maxDepth` deep and its
    compiled schema has at most `2^32 - 1` bytes), that `s'` has at most `Usize.max` environments
    (`henv`), and that the hash `H` returns 32 bytes on every input (`hH`). Then the Rust `cedarc --schema`
    returns bytes `r` with the hash `H`:

        ∃ r, RustCompileSchema s H r

    and, by `rust_cedarc_schema`, `r` holds the bytes of the Lean compiler.

    The Lean compiler returns bytes under these hypotheses (`compileSchemaEncoded_total`), and
    the Rust compiler returns bytes whenever the Lean one does (`rust_cedarc_schema_total`). -/
theorem rust_cedarc_schema_complete {s : cedarc_kernel.types.Schema} {s' : Schema}
    (hs : RSchema s s') (hw : s'.validateWellFormed = .ok ()) (hnv : NonVacuous s')
    (hfits : SchOk.SchemaFits s')
    (henv : s'.environments.length ≤ Usize.max) (H : ByteArray → ByteArray) (hH : HashOut32 H) :
    ∃ r, RustCompileSchema s H r := by
  obtain ⟨hd, hfit⟩ := hfits
  obtain ⟨⟨t', ht', st'⟩, hc⟩ := SchOk.compileSchemaEncoded_total hw hnv hd hfit
  obtain ⟨b, hb, -⟩ := hc (H t') (hH t')
  obtain ⟨t, h1, h2⟩ := rust_cedarc_schema_total hs H
    (show (tablesOf s' >>= fun t => compileSchemaEncoded (H t) s') = .ok b by
      simp only [ht', Bind.bind, Except.bind, hb]) henv
  obtain ⟨t2, h1', et⟩ := rust_tables_of_total hs ht'
    (by have := usize_max_ge_u32; omega)
  rw [h1] at h1'
  simp only [Result.ok.injEq, core.result.Result.Ok.injEq] at h1'
  subst h1'
  obtain ⟨d, hd'⟩ := rbytes_exists (H t') (by rw [hH t']; have := usize_max_ge_u32; omega)
  have hdig : ∀ y, RBytes t y → RBytes d (H y) := fun y hy => by
    rw [rbytes_inj hy et]; exact hd'
  obtain ⟨r, hr, -⟩ := h2 d hdig
  exact ⟨r, t, d, h1, hdig, hr⟩

end CedarcProofs
