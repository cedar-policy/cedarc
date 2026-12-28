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
import CedarcProofs.Total.WellFormed
import CedarcSpec.Thm.Size

/-!
# Totality of `compile_schema_encoded`

`compile_schema` is `schema_wf`, then `compile_tables`; `encode_schema` writes the header and the
tables. The bounds on the node table follow from the bound on the bytes of
`compileSchemaEncoded` (`encodeTables_fits`), as for `tables_of`.
-/
open Aeneas Aeneas.Std Result
open Cedar.Spec Cedar.Data
open Cedar.Validation hiding ok err
open Cedarx.Packed
namespace CedarcProofs
open cedarc_kernel

theorem usize_max_ge : 4294967295 ≤ Usize.max := by
  have := System.Platform.numBits_eq
  simp only [Usize.max, Usize.numBits, UScalarTy.numBits]
  rcases this with h | h <;> rw [h] <;> decide

/-- The nodes that `encodeTables` writes fit in a `Vec` when its bytes do. -/
theorem encodeTables_fits {b y : ByteArray} {cs' : Cedarc.Schema.CompiledSchema}
    (h : Cedarc.Schema.encodeTables b cs' = .ok y) (hy : y.size ≤ Usize.max) :
    cs'.nodes.size ≤ Usize.max ∧ ∀ n ∈ cs'.nodes.toList, NodeFits n := by
  unfold Cedarc.Schema.encodeTables at h
  obtain ⟨v1, hv1, h'⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h'⟩ := bind_ok_ex h'
  have g := wlist_grows wentry_grows _ _ () _ hv2
  obtain ⟨v3, hv3, h'⟩ := bind_ok_ex h'
  have g3 := wlist_grows waction_grows _ _ () _ hv3
  have g4 := wlist_grows wu32_grows _ _ () _ h'
  obtain ⟨w, -, hw⟩ := wlist_items hv1
  have hl := witems_len (fun b x y h => wnode_adds h) _ _ _ hw
  refine ⟨by simp at hl; omega, fun n hn => ?_⟩
  obtain ⟨b0, y0, h0, hle⟩ := witems_mem wnode_grows _ _ _ hw n hn
  exact wnode_fits h0 (by omega)

theorem encode_tables_grows {b y : ByteArray} {cs' : Cedarc.Schema.CompiledSchema}
    (h : Cedarc.Schema.encodeTables b cs' = .ok y) : b.size ≤ y.size := by
  unfold Cedarc.Schema.encodeTables at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  have := wlist_grows wnode_grows _ _ () _ hv1
  have := wlist_grows wentry_grows _ _ () _ hv2
  have := wlist_grows waction_grows _ _ () _ hv3
  have := wlist_grows wu32_grows _ _ () _ h
  omega

/-- On a 64-bit platform, `Usize.max` is `2^64 - 1`. -/
theorem usize_max_of_64 (hplat : System.Platform.numBits = 64) : Usize.max = 2^64 - 1 := by
  simp [Usize.max, Usize.numBits, UScalarTy.numBits, hplat]

/-! ### The number of environments of a schema that `cedarc --schema` compiles -/

/-- Returns the number of principal and resource nodes of the compiled action `a`. -/
def appliesCount (a : Cedarc.Schema.ActionEntry) : Nat := a.principals.length + a.resources.length

/-- `entityNodes s ns ts` returns one node index per entity type of `ts`. -/
theorem entityNodes_length (s : Schema) : ∀ (ns : Cedarc.Schema.Tbl) (ts : List EntityType),
    (Cedarc.Schema.entityNodes s ns ts).2.length = ts.length
  | _, [] => rfl
  | ns, t :: ts => by
    simp only [Cedarc.Schema.entityNodes, List.length_cons, entityNodes_length s _ ts]

/-- If `compileAction s ns u a` returns the action `r.2`, then `r.2` has as many principal and
    resource nodes as `a` has principal and resource types. -/
theorem compileAction_count {s : Schema} {ns : Cedarc.Schema.Tbl} {u : EntityUID}
    {a : ActionSchemaEntry} {r : Cedarc.Schema.Tbl × Cedarc.Schema.ActionEntry}
    (h : Cedarc.Schema.compileAction s ns u a = .ok r) :
    appliesCount r.2 = a.appliesToPrincipal.toList.length + a.appliesToResource.toList.length := by
  simp only [Cedarc.Schema.compileAction, Bind.bind, Except.bind] at h
  split at h
  · cases h
  · split at h
    · simp only [Except.ok.injEq] at h
      subst h
      simp only [appliesCount, entityNodes_length]
    · cases h

/-- If `compileActions s ns l` returns the actions `r.2`, then the actions `r.2` have as many
    principal and resource nodes in total as the actions of `l` have principal and resource
    types. -/
theorem compileActions_count {s : Schema} : ∀ (ns : Cedarc.Schema.Tbl)
    (l : List (EntityUID × ActionSchemaEntry)) (r : Cedarc.Schema.Tbl × List Cedarc.Schema.ActionEntry),
    Cedarc.Schema.compileActions s ns l = .ok r →
    (r.2.map appliesCount).sum =
      (l.map fun p => p.2.appliesToPrincipal.toList.length + p.2.appliesToResource.toList.length).sum
  | ns, [], r, h => by
    simp only [Cedarc.Schema.compileActions, Except.ok.injEq] at h; subst h; rfl
  | ns, (u, a) :: l, r, h => by
    simp only [Cedarc.Schema.compileActions, Bind.bind, Except.bind] at h
    split at h
    · cases h
    · rename_i r₁ h₁
      split at h
      · cases h
      · rename_i r₂ h₂
        simp only [Except.ok.injEq] at h
        subst h
        simp only [List.map_cons, List.sum_cons, compileAction_count h₁,
          compileActions_count _ l r₂ h₂]

/-- If `compileSchema s` returns the tables `cs`, then the actions of `cs` have as many principal
    and resource nodes in total as the actions of `s` have principal and resource types. -/
theorem compileSchema_count {s : Schema} {cs : Cedarc.Schema.CompiledSchema}
    (h : Cedarc.Schema.compileSchema s = .ok cs) :
    (cs.acts.map appliesCount).sum =
      (s.acts.toList.map fun p =>
        p.2.appliesToPrincipal.toList.length + p.2.appliesToResource.toList.length).sum := by
  have ht : Cedarc.Schema.compileTables s = .ok cs := by
    unfold Cedarc.Schema.compileSchema at h
    cases hv : s.validateWellFormed with
    | error e => simp [hv, Except.mapError, Bind.bind, Except.bind] at h
    | ok u =>
      simp only [hv, Except.mapError, Bind.bind, Except.bind] at h
      split at h
      · simp [throw, throwThe, MonadExceptOf.throw] at h
      · exact h
  unfold Cedarc.Schema.compileTables at ht
  obtain ⟨r₁, -, ht⟩ := bind_ok_ex ht
  obtain ⟨r₂, h₂, ht⟩ := bind_ok_ex ht
  simp only [Except.ok.injEq] at ht
  subst ht
  exact compileActions_count _ _ r₂ h₂

/-- If every call of `lw` appends at least `g x` bytes for the item `x`, then `witems lw b l`
    appends at least the sum of `g` over `l`. -/
theorem witems_sum {β : Type} {lw : ByteArray → β → Except String ByteArray} {g : β → Nat}
    (h1 : ∀ b x y, lw b x = .ok y → b.size + g x ≤ y.size) :
    ∀ (l : List β) b y, Cedarc.Schema.witems lw b l = .ok y → b.size + (l.map g).sum ≤ y.size
  | [], b, y, h => by simp only [Cedarc.Schema.witems, Except.ok.injEq] at h; subst h; simp
  | z :: l, b, y, h => by
    simp only [Cedarc.Schema.witems, Bind.bind, Except.bind] at h
    split at h
    · simp at h
    · rename_i v hv
      have := h1 _ _ _ hv
      have := witems_sum h1 l v y h
      simp only [List.map_cons, List.sum_cons]; omega

/-- If `waction b a` returns `y`, then `y` has at least `appliesCount a` bytes more than `b`. -/
theorem waction_count {b y : ByteArray} {a : Cedarc.Schema.ActionEntry}
    (h : Cedarc.Schema.waction b a = .ok y) : b.size + appliesCount a ≤ y.size := by
  unfold Cedarc.Schema.waction at h
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  have := wuid_grows _ _ _ hv1
  have := wlist_grows wuid_grows _ _ () _ hv2
  have hu : ∀ b n y, Cedarc.Schema.wu32 b n = .ok y → b.size + 1 ≤ y.size := fun _ _ _ h => by
    rw [wu32_size h]; omega
  obtain ⟨w3, e3, i3⟩ := wlist_items hv3
  have := witems_len hu _ _ _ i3
  obtain ⟨w4, e4, i4⟩ := wlist_items hv4
  have := witems_len hu _ _ _ i4
  have := wu32_size h
  unfold appliesCount; omega

/-- If `compileSchemaEncoded id s` returns bytes `y`, then the actions of `s` have at most
    `y.size` principal and resource types in total. -/
theorem applies_le_encoded {id y : ByteArray} {s : Schema}
    (h : Cedarc.Schema.compileSchemaEncoded id s = .ok y) :
    (s.acts.toList.map fun p =>
      p.2.appliesToPrincipal.toList.length + p.2.appliesToResource.toList.length).sum ≤ y.size := by
  unfold Cedarc.Schema.compileSchemaEncoded at h
  obtain ⟨cs, hc, h⟩ := bind_ok_ex h
  rw [← compileSchema_count hc]
  unfold Cedarc.Schema.encodeSchema at h
  split at h
  · obtain ⟨v, -, h⟩ := bind_ok_ex h
    have h := (Cedarc.Schema.checkSchemaSize_bind h).1
    unfold Cedarc.Schema.encodeTables at h
    obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
    obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
    obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
    have := wlist_grows wu32_grows _ _ () _ h
    obtain ⟨w, -, hw⟩ := wlist_items hv3
    have := witems_sum (g := appliesCount) (fun _ _ _ h => waction_count h) _ _ _ hw
    omega
  · simp at h

/-- On a 64-bit platform, if `compileSchemaEncoded id s` returns bytes, then the schema `s` has
    at most `Usize.max` environments. The number of environments is at most the square of the
    number of principal and resource types of the actions of `s` (`Cedarc.Thm.environments_le`),
    which is at most the size of the compiled schema, at most `2^32 - 1` bytes. -/
theorem environments_le_usize (hplat : System.Platform.numBits = 64) {id y : ByteArray}
    {s : Schema} (h : Cedarc.Schema.compileSchemaEncoded id s = .ok y) :
    s.environments.length ≤ Usize.max := by
  have h1 := applies_le_encoded h
  have h2 := Cedarc.Schema.compileSchemaEncoded_size_le h
  simp only [Cedarc.Schema.schemaMax] at h2
  have h3 := Cedarc.Thm.environments_le s
  generalize (s.acts.toList.map fun p =>
    p.2.appliesToPrincipal.toList.length + p.2.appliesToResource.toList.length).sum = n at h1 h3
  have h4 : n ^ 2 ≤ 4294967295 ^ 2 := Nat.pow_le_pow_left (by omega) 2
  rw [usize_max_of_64 hplat]
  omega

theorem compile_schema_total {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    (henv : s'.environments.length ≤ Usize.max) {cs' : Cedarc.Schema.CompiledSchema}
    (h : Cedarc.Schema.compileSchema s' = .ok cs')
    (hF : cs'.nodes.size ≤ Usize.max ∧ ∀ n ∈ cs'.nodes.toList, NodeFits n) :
    ∃ cs, schema_check.compile_schema s = ok (.Ok cs) := by
  unfold schema_check.compile_schema
  have hb : envCount s.acts.val ≤ Usize.max := by rw [envCount_eq hs]; exact henv
  obtain ⟨w, hw, -⟩ := spec_ok_exists (schema_wf_total s hb)
  have ew := schema_wf_rel hs hw
  unfold Cedarc.Schema.compileSchema at h
  cases hv : s'.validateWellFormed with
  | error e => simp [hv, Except.mapError, Bind.bind, Except.bind] at h
  | ok u =>
    rw [hv] at ew
    simp only [hv, Except.mapError, Bind.bind, Except.bind] at h
    cases w with
    | Err e => simp [RWf] at ew
    | Ok u' =>
      obtain ⟨v, hv', -⟩ := spec_ok_exists (environments_total s hb)
      have he := environments_rel hs hv'
      cases hl : s'.environments with
      | nil => simp [hl, throw, throwThe, MonadExceptOf.throw] at h
      | cons _ _ =>
        simp only [hl, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte] at h
        have h0 : ¬ alloc.vec.Vec.len v = 0#usize := by
          intro h0
          have := congrArg UScalar.val h0
          simp [alloc.vec.Vec.len, he.length_eq, hl] at this
        obtain ⟨cs, hcs⟩ := compile_tables_total hs h hF
        exact ⟨cs, by simp [hw, hv', h0, hcs]⟩

theorem encode_schema_total {id : alloc.vec.Vec Std.U8} {id' : ByteArray} (hid : RBytes id id')
    {cs : schema_tables.CompiledSchema} {cs' : Cedarc.Schema.CompiledSchema} (hc : RCompiledSchema cs cs')
    {y : ByteArray} (h : Cedarc.Schema.encodeSchema id' cs' = .ok y) :
    ∃ r, schema_check.encode_schema id cs = ok (.Ok r) := by
  unfold Cedarc.Schema.encodeSchema at h
  split at h
  · rename_i hsz
    obtain ⟨v, hv, h⟩ := bind_ok_ex h
    obtain ⟨h, hyc⟩ := Cedarc.Schema.checkSchemaSize_bind h
    have hy : y.size ≤ Usize.max := by
      have := usize_max_ge; simp only [Cedarc.Schema.schemaMax] at hyc; omega
    have g := encode_tables_grows h
    have ev := wu32_size hv
    have hl := rbytes_size hid
    unfold schema_check.encode_schema
    have hlen : alloc.vec.Vec.len id = schema_check.ID_SIZE := by
      apply UScalar.eq_of_val_eq
      simp [alloc.vec.Vec.len, schema_check.ID_SIZE, Cedarc.Schema.idSize] at hsz ⊢; omega
    simp only [hlen, ↓reduceIte]
    have hmax := usize_max_ge
    obtain ⟨m, hm, -⟩ := spec_ok_exists (show schema_decode.cesc_magic ⦃ _ => True ⦄ by
      unfold schema_decode.cesc_magic; tot)
    have hm' := cesc_magic_ok hm
    have hmb : RBytes m "CESC".toUTF8 := hm'
    obtain ⟨r1, hr1⟩ := wu32_total (n := schema_check.VERSION) hmb (by simp [schema_check.VERSION, Cedarc.Schema.version]) hv
      (by rw [size_pushBytes] at g; omega)
    have hr1' := wrel_of_total (wu32_rel hmb (by simp [schema_check.VERSION, Cedarc.Schema.version]) hr1) hv
    rw [size_pushBytes] at g
    have := rbytes_size hr1'
    obtain ⟨v1, hv1, -⟩ := spec_ok_exists (push_bytes_spec r1 id (by omega))
    have hv1' := rbytes_push_bytes hr1' hid hv1
    obtain ⟨r, hr⟩ := encode_tables_total hv1' hc h hy
    have hcs := check_schema_size_ok (b := r)
      (by rw [← rbytes_size (wrel_of_total (encode_tables_rel hv1' hc hr) h)]; exact hyc)
    exact ⟨r, by simp [hm, hr1, hv1, hr, hcs]⟩
  · simp at h

/-- `compile_schema_encoded id s` returns the bytes of `compileSchemaEncoded id' s'` when the
    environments of the schema fit in a `Vec`. -/
theorem compile_schema_encoded_total {id : alloc.vec.Vec Std.U8} {id' : ByteArray}
    (hid : RBytes id id') {s : types.Schema} {s' : Schema} (hs : RSchema s s')
    (henv : s'.environments.length ≤ Usize.max) {y : ByteArray}
    (h : Cedarc.Schema.compileSchemaEncoded id' s' = .ok y) :
    ∃ r, schema_check.compile_schema_encoded id s = ok (.Ok r) ∧ RBytes r y := by
  have hy : y.size ≤ Usize.max := by
    have := Cedarc.Schema.compileSchemaEncoded_size_le h
    have := usize_max_ge; simp only [Cedarc.Schema.schemaMax] at *; omega
  unfold Cedarc.Schema.compileSchemaEncoded at h
  obtain ⟨cs', hc, h⟩ := bind_ok_ex h
  have hF : cs'.nodes.size ≤ Usize.max ∧ ∀ n ∈ cs'.nodes.toList, NodeFits n := by
    have h' := h
    unfold Cedarc.Schema.encodeSchema at h'
    split at h'
    · obtain ⟨v, -, h'⟩ := bind_ok_ex h'
      exact encodeTables_fits (Cedarc.Schema.checkSchemaSize_bind h').1 hy
    · simp at h'
  obtain ⟨cs, hcs⟩ := compile_schema_total hs henv hc hF
  obtain ⟨cs'', e, hrc⟩ := compile_schema_rel hs hcs
  rw [hc] at e; simp only [Except.ok.injEq] at e; subst e
  obtain ⟨r, hr⟩ := encode_schema_total hid hrc h
  exact ⟨r, by simp [schema_check.compile_schema_encoded, hcs, hr],
    wrel_of_total (encode_schema_rel hid hrc hr) h⟩


/-! ### The Lean writers append bytes that do not depend on the buffer -/

/-- `lw` on another buffer `c` returns, and appends as many bytes. -/
def Shift {β : Type} (lw : ByteArray → β → Except String ByteArray) : Prop :=
  ∀ b x y, lw b x = .ok y → ∀ c, ∃ z, lw c x = .ok z ∧ z.size + b.size = y.size + c.size

theorem wu32_shift : Shift Cedarc.Schema.wu32 := by
  intro b n y h c
  unfold Cedarc.Schema.wu32 at h ⊢
  split at h
  · simp only [Except.ok.injEq] at h; subst h
    rename_i hn
    exact ⟨pushU32 c n.toUInt32, by simp [hn], by simp [size_pushU32]; omega⟩
  · simp at h

theorem wstr_shift : Shift Cedarc.Schema.wstr := by
  intro b s y h c
  have e0 := wstr_size h
  unfold Cedarc.Schema.wstr at h ⊢
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  obtain ⟨z1, hz1, e1⟩ := wu32_shift _ _ v hv c
  refine ⟨pushBytes z1 s.toUTF8, by simp only [Bind.bind, Except.bind, hz1], ?_⟩
  have := wu32_size hv
  rw [size_pushBytes]; omega

theorem witems_shift {β : Type} {lw : ByteArray → β → Except String ByteArray} (hs : Shift lw) :
    ∀ (l : List β) b y, Cedarc.Schema.witems lw b l = .ok y → ∀ c,
      ∃ z, Cedarc.Schema.witems lw c l = .ok z ∧ z.size + b.size = y.size + c.size
  | [], b, y, h, c => by
    simp only [Cedarc.Schema.witems, Except.ok.injEq] at h ⊢; subst h; exact ⟨c, rfl, by omega⟩
  | x :: l, b, y, h, c => by
    simp only [Cedarc.Schema.witems, Bind.bind, Except.bind] at h ⊢
    split at h
    · simp at h
    · rename_i v hv
      obtain ⟨z1, hz1, e1⟩ := hs b x v hv c
      obtain ⟨z2, hz2, e2⟩ := witems_shift hs l v y h z1
      exact ⟨z2, by simp [hz1, hz2], by omega⟩

theorem wlist_shift {β : Type} {lw : ByteArray → β → Except String ByteArray} (hs : Shift lw)
    {l : List β} {b y : ByteArray} (h : Cedarc.Schema.wlist b l lw = .ok y) (c : ByteArray) :
    ∃ z, Cedarc.Schema.wlist c l lw = .ok z ∧ z.size + b.size = y.size + c.size := by
  simp only [Cedarc.Schema.wlist] at h ⊢
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  obtain ⟨z1, hz1, e1⟩ := wu32_shift b _ v hv c
  obtain ⟨z2, hz2, e2⟩ := witems_shift hs l v y h z1
  exact ⟨z2, by simp [Bind.bind, Except.bind, hz1, hz2], by omega⟩

theorem pushU8_shift {β : Type} (k : UInt8) {lw : ByteArray → β → Except String ByteArray}
    (hs : Shift lw) : Shift (fun b x => lw (pushU8 b k) x) := by
  intro b x y h c
  obtain ⟨z, hz, e⟩ := hs _ x y h (pushU8 c k)
  exact ⟨z, hz, by simp [size_pushU8] at e; omega⟩

theorem weids_shift : Shift Cedarc.Schema.weids := by
  intro b e y h c
  cases e with
  | any =>
    simp only [Cedarc.Schema.weids, Except.ok.injEq] at h ⊢; subst h
    exact ⟨_, rfl, by simp [size_pushU8]; omega⟩
  | oneOf es =>
    simp only [Cedarc.Schema.weids] at h ⊢
    obtain ⟨z, hz, e⟩ := wlist_shift wstr_shift h (pushU8 c 1)
    exact ⟨z, hz, by simp [size_pushU8] at e; omega⟩

theorem wfield_shift : Shift Cedarc.Schema.wfield := by
  intro b f y h c
  unfold Cedarc.Schema.wfield at h ⊢
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  obtain ⟨z1, hz1, e1⟩ := wstr_shift _ _ v hv c
  obtain ⟨z2, hz2, e2⟩ := wu32_shift _ _ y h (pushU8 z1 (if f.2.1 then 1 else 0))
  exact ⟨z2, by simp only [Bind.bind, Except.bind, hz1, hz2], by simp [size_pushU8] at e2; omega⟩

theorem wnode_shift : Shift Cedarc.Schema.wnode := by
  intro b n y h c
  cases n <;> simp only [Cedarc.Schema.wnode] at h ⊢
  case entity t e =>
    obtain ⟨v, hv, h⟩ := bind_ok_ex h
    obtain ⟨z1, hz1, e1⟩ := wstr_shift _ _ v hv (pushU8 c 5)
    obtain ⟨z2, hz2, e2⟩ := weids_shift _ _ y h z1
    exact ⟨z2, by simp only [Bind.bind, Except.bind, hz1, hz2], by simp [size_pushU8] at e1; omega⟩
  case set i =>
    obtain ⟨z, hz, e⟩ := wu32_shift _ _ y h (pushU8 c 6)
    exact ⟨z, hz, by simp [size_pushU8] at e; omega⟩
  case record fs =>
    obtain ⟨z, hz, e⟩ := wlist_shift wfield_shift h (pushU8 c 7)
    exact ⟨z, hz, by simp [size_pushU8] at e; omega⟩
  all_goals (simp only [Except.ok.injEq] at h ⊢; subst h; exact ⟨_, rfl, by simp [size_pushU8]; omega⟩)

theorem wentry_shift : Shift Cedarc.Schema.wentry := by
  intro b e y h c
  unfold Cedarc.Schema.wentry at h ⊢
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  obtain ⟨z1, hz1, e1⟩ := wstr_shift _ _ v1 hv1 c
  obtain ⟨z2, hz2, e2⟩ := weids_shift _ _ v2 hv2 z1
  obtain ⟨z3, hz3, e3⟩ := wu32_shift _ _ v3 hv3 z2
  obtain ⟨z4, hz4, e4⟩ := wlist_shift wu32_shift hv4 z3
  simp only [Bind.bind, Except.bind, hz1, hz2, hz3, hz4]
  cases ht : e.tags <;> rw [ht] at h <;> simp only at h ⊢
  · simp only [Except.ok.injEq] at h ⊢; subst h
    exact ⟨_, rfl, by simp [size_pushU8]; omega⟩
  · obtain ⟨z5, hz5, e5⟩ := wu32_shift _ _ y h (pushU8 z4 1)
    exact ⟨z5, hz5, by simp [size_pushU8] at e5; omega⟩

theorem wuid_shift : Shift Cedarc.Schema.wuid := by
  intro b u y h c
  unfold Cedarc.Schema.wuid at h ⊢
  obtain ⟨v, hv, h⟩ := bind_ok_ex h
  obtain ⟨z1, hz1, e1⟩ := wstr_shift _ _ v hv c
  obtain ⟨z2, hz2, e2⟩ := wstr_shift _ _ y h z1
  exact ⟨z2, by simp only [Bind.bind, Except.bind, hz1, hz2], by omega⟩

theorem waction_shift : Shift Cedarc.Schema.waction := by
  intro b a y h c
  unfold Cedarc.Schema.waction at h ⊢
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨v4, hv4, h⟩ := bind_ok_ex h
  obtain ⟨z1, hz1, e1⟩ := wuid_shift _ _ v1 hv1 c
  obtain ⟨z2, hz2, e2⟩ := wlist_shift wuid_shift hv2 z1
  obtain ⟨z3, hz3, e3⟩ := wlist_shift wu32_shift hv3 z2
  obtain ⟨z4, hz4, e4⟩ := wlist_shift wu32_shift hv4 z3
  obtain ⟨z5, hz5, e5⟩ := wu32_shift _ _ y h z4
  exact ⟨z5, by simp only [Bind.bind, Except.bind, hz1, hz2, hz3, hz4, hz5], by omega⟩

theorem encodeTables_shift {b y : ByteArray} {cs : Cedarc.Schema.CompiledSchema}
    (h : Cedarc.Schema.encodeTables b cs = .ok y) (c : ByteArray) :
    ∃ z, Cedarc.Schema.encodeTables c cs = .ok z ∧ z.size + b.size = y.size + c.size := by
  unfold Cedarc.Schema.encodeTables at h ⊢
  obtain ⟨v1, hv1, h⟩ := bind_ok_ex h
  obtain ⟨v2, hv2, h⟩ := bind_ok_ex h
  obtain ⟨v3, hv3, h⟩ := bind_ok_ex h
  obtain ⟨z1, hz1, e1⟩ := wlist_shift wnode_shift hv1 c
  obtain ⟨z2, hz2, e2⟩ := wlist_shift wentry_shift hv2 z1
  obtain ⟨z3, hz3, e3⟩ := wlist_shift waction_shift hv3 z2
  obtain ⟨z4, hz4, e4⟩ := wlist_shift wu32_shift h z3
  exact ⟨z4, by simp only [Bind.bind, Except.bind, hz1, hz2, hz3, hz4], by omega⟩

/-- The bytes of `tablesOf` are no longer than those of `compileSchemaEncoded`, which holds the
    same tables after a header. -/
theorem tablesOf_size_le {s : Schema} {id t b : ByteArray} (ht : Cedarc.Schema.tablesOf s = .ok t)
    (hb : Cedarc.Schema.compileSchemaEncoded id s = .ok b) : t.size ≤ b.size := by
  unfold Cedarc.Schema.tablesOf at ht
  unfold Cedarc.Schema.compileSchemaEncoded at hb
  obtain ⟨cs, hc, ht⟩ := bind_ok_ex ht
  obtain ⟨cs', hc', hb⟩ := bind_ok_ex hb
  have : cs' = cs := by
    unfold Cedarc.Schema.compileSchema at hc'
    cases hv : s.validateWellFormed with
    | error e => simp [hv, Except.mapError, Bind.bind, Except.bind] at hc'
    | ok u =>
      simp only [hv, Except.mapError, Bind.bind, Except.bind] at hc'
      by_cases he : s.environments.isEmpty
      · simp [he, throw, throwThe, MonadExceptOf.throw] at hc'
      simp only [he, Bool.false_eq_true, ↓reduceIte] at hc'
      rw [hc] at hc'; simp only [Except.ok.injEq] at hc'; exact hc'.symm
  subst this
  unfold Cedarc.Schema.encodeSchema at hb
  split at hb
  · obtain ⟨v, -, hb⟩ := bind_ok_ex hb
    obtain ⟨z, hz, e⟩ := encodeTables_shift (Cedarc.Schema.checkSchemaSize_bind hb).1 .empty
    rw [ht] at hz; simp only [Except.ok.injEq] at hz; subst hz
    simp at e; omega
  · simp at hb

end CedarcProofs
