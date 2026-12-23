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

import KernelProofs.ProtoEntity
import KernelProofs.ProtoRequest
import KernelProofs.EndToEnd
import KernelProofs.CheckedEndToEnd

/-!
# The protobuf loader gives the store of `end_to_end`

`load_entities_correct`: when `load_entities` (`kernel/src/proto.rs`) returns the store segment
`bf` and the `KEntities` `fe`, and `build_index fe` succeeds (as `Store::from_protobuf` requires),
`Cedarx.Proto.entities` (the restatement of `CedarProto`'s decoder) decodes the same bytes to
entities `es`, and `bf` and `fe` hold `es` in the sense of the store hypothesis
`EndToEnd.MainCrateStore` of `end_to_end`.

`build_index` is needed for one fact: it rejects two entities with the same UID, so the UIDs the
loader read are distinct, and `toEntities` (a `mapOfArray`) keeps all of them.

`end_to_end_proto`, `end_to_end_proto_decision`, `end_to_end_proto_t` and
`end_to_end_proto_decision_t` are the four `end_to_end` theorems with the store that
`proto::load_entities` loads from the bytes `b` (`Store::from_protobuf`) in place of
`MainCrateStore`, on the entities `Cedarx.Proto.entities` decodes from `b`.

`end_to_end_proto_checked`, `end_to_end_proto_checked_decision`, `end_to_end_proto_checked_t` and
`end_to_end_proto_checked_decision_t` are the same for the four `CheckedEndToEnd` theorems: the
store is the loader's, and `load_entities_correct` supplies `MainCrateStore` for them. Their other
hypotheses are those of the `CheckedEndToEnd` theorems.

`load_entities_canonical`: when the loader accepts the bytes, the entities `es` that
`Cedarx.Proto.entities` decodes are canonical, their entity map is well formed and their ancestor sets
are well formed. The `_ctx` variants of the eight theorems above use it: the entity side of
`InputsCanonical` and, for the checked ones, `hanc` are proved, and the hypothesis `hctx` states that the
context of the request is canonical. The four `end_to_end_proto_checked*_packed` theorems also replace
`hctx` and `hreq` by `hreqP : MainCrateRequestP rq vars` (the packed request satisfies `PW`, see
`CheckedEndToEnd`) and conclude that a canonical request related to the packed one exists.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedar.Spec (Value EntityUID EntityData Entities)

namespace KernelProofs.ProtoLoad

open KernelProofs.ProtoWire KernelProofs.ProtoEntity KernelProofs.ProtoExpr KernelProofs.Pack
open KernelProofs.Index (ukb)
open KernelProofs.IndexBuild (gv ib KRel)

theorem sortedBy_of_pairwise' {β} : ∀ {ls : List (EntityUID × β)},
    ls.Pairwise (fun x y => x.1 < y.1) → List.SortedBy Prod.fst ls
  | [], _ => .nil
  | [_], _ => .cons_nil
  | _ :: y :: ys, h => by
    rw [List.pairwise_cons] at h
    exact .cons_cons (h.1 y (by simp)) (sortedBy_of_pairwise' h.2)

theorem flatten_split {α} (L : List (List α)) (k : Nat) (hk : k < L.length) :
    L.flatten = (L.take k).flatten ++ (L[k] ++ (L.drop (k + 1)).flatten) := by
  have h1 : L.take k ++ L[k] :: L.drop (k + 1) = L := by
    rw [← List.drop_eq_getElem_cons hk, List.take_append_drop]
  calc L.flatten = (L.take k ++ L[k] :: L.drop (k + 1)).flatten := by rw [h1]
    _ = _ := by rw [List.flatten_append, List.flatten_cons]

/-- `L.flatten` at the start of `L[k]`, plus `j`. -/
theorem flatten_getElem {α} (L : List (List α)) (k : Nat) (hk : k < L.length) (j : Nat)
    (hj : j < L[k].length) (hb : (L.take k).flatten.length + j < L.flatten.length) :
    L.flatten[(L.take k).flatten.length + j] = L[k][j] := by
  have e := flatten_split L k hk
  simp only [e]
  rw [List.getElem_append_right (by omega)]
  simp only [Nat.add_sub_cancel_left]
  rw [List.getElem_append_left hj]

theorem cnts_getElem : ∀ (a : Nat) (L : List (List EntityUID)) (k : Nat) (hk : k ≤ L.length),
    (cnts a L)[k]'(by
      have : ∀ a (L : List (List EntityUID)), (cnts a L).length = L.length + 1 := by
        intro a L; induction L generalizing a <;> simp [cnts, *]
      rw [this]; omega) = a + (L.take k).flatten.length
  | a, [], 0, _ => by simp [cnts]
  | a, l :: L, 0, _ => by simp [cnts]
  | a, l :: L, k + 1, hk => by
    simp only [cnts, List.getElem_cons_succ, List.take_succ_cons, List.flatten_cons,
      List.length_append]
    rw [cnts_getElem _ L k (by simp at hk; omega)]; omega

theorem cnts_length : ∀ (a : Nat) (L : List (List EntityUID)), (cnts a L).length = L.length + 1
  | _, [] => rfl
  | a, _ :: L => by simp [cnts, cnts_length _ L]

/-- `gv v k` when `v` holds the numbers `l`. -/
theorem gv_of_map {v : alloc.vec.Vec Std.U32} {l : List Nat} (h : v.val.map (·.val) = l) (k : Nat)
    (hk : k < l.length) : gv v k = l[k] := by
  have hk' : k < v.val.length := by rw [← h] at hk; simpa using hk
  have := congrArg (·[k]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hk', Option.map_some,
    List.getElem?_eq_getElem hk, Option.some.injEq] at this
  simp only [gv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk', Option.getD_some]
  exact this

/-- The keys of the entities a successful `build_index` saw are distinct. -/
theorem uids_distinct {fe : build_index.KEntities} {ix : index.SortedIndex} {us : List EntityUID}
    (hix : build_index.build_index fe = ok (.Ok ix)) (hlen : us.length = fe.attrs.length)
    (hkey : ∀ k (hk : k < us.length), ib fe.buf fe.off k = ukb us[k]) :
    ∀ i j (hi : i < us.length) (hj : j < us.length), us[i] = us[j] → i = j := by
  obtain ⟨ks, ent, item_id, F⟩ := IndexBuild.build_index_ok hix
  have hk : ∀ k (hk : k < us.length), Index.kb ix (gv item_id k) = ukb us[k] := by
    intro k hk
    obtain ⟨hlt, hent⟩ := F.ids k (by omega)
    have E := (F.ents _ hlt).ok hent (by omega)
    rw [E.key, F.buf, F.off, hkey k hk]
  intro i j hi hj e
  have h1 := hk i hi
  have h2 := hk j hj
  rw [e] at h1
  have := IndexBuild.kb_inj F.ixok (F.ids i (by omega)).1 (F.ids j (by omega)).1 (h1.trans h2.symm)
  have hi' := (F.ids i (by omega)).2
  have hj' := (F.ids j (by omega)).2
  rw [this] at hi'
  omega

/-- The decoder's entities, as the pairs `toEntities` reads. -/
def pairs (xs : List Cedarx.Proto.Entity) : List (EntityUID × EntityData) :=
  xs.map fun x => (x.uid, edata x)

theorem toEntities_eq (x : Cedarx.Proto.Entities) :
    x.toEntities = Cedar.Data.mapOfArray (pairs x.entities.toList).toArray := by
  simp only [Cedarx.Proto.Entities.toEntities, pairs]
  congr 1
  apply Array.ext'
  simp only [Array.toList_map]
  congr 1

/-- With distinct UIDs, `find?` on `toEntities` returns the data of the entity with the UID. -/
theorem find_iff {xs : List Cedarx.Proto.Entity}
    (hd : (pairs xs).Pairwise (fun a b => a.1 ≠ b.1)) (u : EntityUID) (d : EntityData) :
    (Cedar.Data.mapOfArray (pairs xs).toArray).find? u = some d ↔ (u, d) ∈ pairs xs := by
  obtain ⟨l, hl, hp, hs⟩ := Cedarx.Proto.Thm.mapOfArray_of_distinct
    Cedar.Thm.EntityUID.strictLT.asymmetric
    (fun a b h1 h2 => by
      by_contra hne; rcases Cedar.Thm.EntityUID.strictLT.connected a b hne with h | h <;> contradiction)
    Cedar.Thm.EntityUID.strictLT.transitive (pairs xs).toArray (by simpa using hd)
  rw [hl]
  have wf : (Cedar.Data.Map.mk l).WellFormed :=
    Cedar.Data.Map.wf_iff_sorted.mpr (sortedBy_of_pairwise' hs)
  rw [← Cedar.Data.Map.in_list_iff_find?_some wf]
  simp only [Cedar.Data.Map.toList]
  rw [hp.mem_iff]

/-- `load_entities` then `build_index`: the loader's store holds the entities that
    `Cedarx.Proto.entities` decodes from the same bytes (`MainCrateStore`). The extension strings
    are parsed by `cedar-common-kernel`'s parsers, which agree with Cedar's (`ext_agree`). -/
theorem load_entities_correct (b : Slice Std.U8) {bf : alloc.vec.Vec Std.U8}
    {fe : build_index.KEntities} {ix : index.SortedIndex}
    (h : proto.load_entities b = ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = ok (.Ok ix)) :
    ∃ es, Cedarx.Proto.entities (sBytes b) = .ok es ∧ EndToEnd.MainCrateStore es bf fe := by
  obtain ⟨x, hent, items, addrs, stf, hpack, hargs, hat, htg, hbuf, hoff, hpst⟩ :=
    load_entities_ok b ext_agree h
  set xs := x.entities.toList with hxs
  set us := xs.map (·.uid) with hus
  set ancs := xs.map (·.ancestors.toList) with has
  set ds := xs.map edata with hds
  have hlA : addrs.length = fe.attrs.length := by
    have := congrArg List.length hat; simp only [List.length_map] at this; exact this.symm
  have hlI : items.length = addrs.length := packStore_length hpack
  have hlD : items.length = ds.length := hargs.length_eq
  have hlU : us.length = fe.attrs.length := by
    simp only [hus, hds, List.length_map] at hlD ⊢; omega
  have hlX : xs.length = fe.attrs.length := by simpa [hus] using hlU
  have hkey : ∀ k (hk : k < us.length), ib fe.buf fe.off k = ukb us[k] := by
    intro k hk
    rw [ib_of_kcat (L := us ++ ancs.flatten) (S := []) (R := []) (by simpa using hbuf)
      (by simpa using hoff) k (by simp; omega)]
    rw [List.getElem_append_left hk]
  have hdist := uids_distinct hix hlU hkey
  have hpd : (pairs xs).Pairwise (fun a b => a.1 ≠ b.1) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij e
    simp only [pairs, List.length_map] at hi hj
    simp only [pairs, List.getElem_map] at e
    have := hdist i j (by simp [hus]; omega) (by simp [hus]; omega) (by simpa [hus] using e)
    omega
  -- the parent ranges
  have hpstk : ∀ k, k ≤ xs.length → gv fe.pst k = xs.length + (ancs.take k).flatten.length := by
    intro k hk
    rw [gv_of_map hpst k (by rw [cnts_length]; simp [has]; omega), cnts_getElem _ _ k
      (by simp [has]; omega)]
    rw [hxs]; simp
  have hask : ∀ k (hk : k < xs.length), ancs[k]'(by simp [has]; exact hk) = xs[k].ancestors.toList := by
    intro k hk; simp [has]
  have hnext : ∀ k (hk : k < xs.length),
      gv fe.pst (k + 1) = gv fe.pst k + xs[k].ancestors.toList.length := by
    intro k hk
    have hak : k < ancs.length := by simp [has]; exact hk
    rw [hpstk (k + 1) (by omega), hpstk k (by omega), List.take_add_one,
      List.getElem?_eq_getElem hak]
    simp [hask k hk]
    omega
  have hibj : ∀ k (hk : k < xs.length) j (hj : j < xs[k].ancestors.toList.length),
      ib fe.buf fe.off (gv fe.pst k + j) = ukb (xs[k].ancestors.toList[j]) := by
    intro k hk j hj
    have hak : k < ancs.length := by simp [has]; exact hk
    have hj' : j < ancs[k].length := by rw [hask k hk]; exact hj
    have hlen2 : (ancs.take k).flatten.length + ancs[k].length ≤ ancs.flatten.length := by
      rw [flatten_split ancs k hak]; simp only [List.length_append]; omega
    have hflat := flatten_getElem ancs k hak j hj' (by omega)
    have hul : us.length = xs.length := by simp only [hus, List.length_map]
    rw [hpstk k (by omega)]
    rw [ib_of_kcat (L := us ++ ancs.flatten) (S := []) (R := []) (by simpa using hbuf)
      (by simpa using hoff) _ (by simp only [List.length_append]; omega)]
    rw [List.getElem_append_right (by omega)]
    congr 1
    have e : xs.length + (ancs.take k).flatten.length + j - us.length =
        (ancs.take k).flatten.length + j := by omega
    simp only [e, hflat]
    congr 1
    exact (hask k hk).symm ▸ rfl
  have hmemS : ∀ (a : Array EntityUID) (u : EntityUID),
      u ∈ Cedar.Data.setOfArray a ↔ u ∈ a.toList := by
    intro a u
    rw [← Cedar.Data.Set.mem_elts_iff_mem_set, Cedarx.Proto.Thm.mem_setOfArray]
    simp
  have hdk : ∀ k (hk : k < xs.length), ds[k]'(by simp [hds]; exact hk) = edata xs[k] := by
    intro k hk; simp [hds]
  have hfind : ∀ u d, x.toEntities.find? u = some d ↔ (u, d) ∈ pairs xs := by
    intro u d; rw [toEntities_eq]; exact find_iff hpd u d
  refine ⟨x.toEntities, hent, ⟨⟨alloc.vec.Vec.new Std.U32, stf, items, addrs, ds, us, hpack, hargs,
    ?_⟩⟩⟩
  exact {
    len_ds := by omega
    len_addrs := hlA
    len_us := hlU
    key := fun k hk => hkey k (by omega)
    find := fun k hk => by
      rw [hfind]
      have hk' : k < (pairs xs).length := by simp [pairs]; omega
      have : (pairs xs)[k] = (us[k]'(by omega), ds[k]'(by simp [hds]; omega)) := by
        simp [pairs, hus, hds]
      rw [← this]; exact List.getElem_mem hk'
    all := fun u d hf => by
      rw [hfind] at hf
      simp only [pairs, List.mem_map, Prod.mk.injEq] at hf
      obtain ⟨y, hy, rfl, -⟩ := hf
      exact List.mem_map_of_mem hy
    attrs := fun k hk => by
      have := congrArg (·[k]?) hat
      simp only [List.getElem?_map] at this
      rw [List.getElem?_eq_getElem (by scalar_tac), List.getElem?_eq_getElem (by omega)] at this
      simpa using this
    tags := fun k hk => by
      rw [List.getD_eq_getElem?_getD, htg, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
      rfl
    par_anc := fun k hk t h1 h2 => by
      have hk' : k < xs.length := by omega
      rw [hnext k hk'] at h2
      obtain ⟨j, rfl⟩ : ∃ j, t = gv fe.pst k + j := ⟨t - gv fe.pst k, by omega⟩
      refine ⟨xs[k].ancestors.toList[j]'(by omega), ?_, hibj k hk' j (by omega)⟩
      rw [hdk k hk', edata, hmemS]
      exact List.getElem_mem _
    anc_par := fun k hk u hu => by
      have hk' : k < xs.length := by omega
      rw [hdk k hk', edata, hmemS] at hu
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
      exact ⟨gv fe.pst k + j, by omega, by rw [hnext k hk']; omega, hibj k hk' j hj⟩ }

/-- The entities that `Cedarx.Proto.entities` decodes from the bytes `b` that `load_entities`
    loaded have canonical attribute and tag records, a well-formed entity map and well-formed
    ancestor sets. -/
theorem load_entities_canonical (b : Slice Std.U8) {bf : alloc.vec.Vec Std.U8}
    {fe : build_index.KEntities} {es : Cedar.Spec.Entities}
    (h : proto.load_entities b = ok (.Ok (bf, fe)))
    (hes : Cedarx.Proto.entities (sBytes b) = .ok es) :
    Cedarc.Compiler.EsCanonical es ∧ Cedar.Data.Map.WellFormed es ∧
      ∀ u d, es.find? u = some d → d.ancestors.WellFormed := by
  obtain ⟨x, hent, -, -, -, -, -, -, -, -, -, -, hcanon⟩ := load_entities_ok_canon b ext_agree h
  rw [hes] at hent
  cases hent
  rw [toEntities_eq] at *
  have hmem : ∀ u d, (Cedar.Data.mapOfArray (pairs x.entities.toList).toArray).find? u = some d →
      ∃ y ∈ x.entities.toList, d = edata y := by
    intro u d hf
    have h1 := Cedar.Data.Map.find?_mem_toList hf
    have h2 := Cedarx.Proto.Thm.mem_mapOfArray _ u d h1
    simp only [List.toList_toArray, pairs, List.mem_map, Prod.mk.injEq] at h2
    obtain ⟨y, hy, -, rfl⟩ := h2
    exact ⟨y, hy, rfl⟩
  refine ⟨fun u d hf => ?_, Cedarx.Proto.Thm.mapOfArray_wf_uid _, fun u d hf => ?_⟩
  · obtain ⟨y, hy, rfl⟩ := hmem u d hf
    exact hcanon y hy
  · obtain ⟨y, hy, rfl⟩ := hmem u d hf
    exact Cedarx.Proto.Thm.setOfArray_wf_uid _

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end` with the store from protobuf: the entities are those `Cedarx.Proto.entities`
    decodes from the bytes `b` that `load_entities` loaded (`Store::from_protobuf`), in place of
    the hypothesis `MainCrateStore`. The hypotheses on `es` are those of `end_to_end`. -/
theorem end_to_end_proto (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp kps.links lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req es) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end hplat hc v hv hdec hfp hmem hwf hin htr hreq hstore hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical. -/
theorem end_to_end_proto_ctx (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp kps.links lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req es) ⦄) := by
  obtain ⟨hcan, hwfes, -⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end hplat hc v hv hdec hfp hmem hwf ⟨hctx, hcan, hwfes⟩ htr hreq hstore hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_decision` with the store from protobuf, as `end_to_end_proto`. -/
theorem end_to_end_proto_decision (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp kps.links lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end_decision hplat hc v hv hdec hfp hmem hwf hin htr hreq hstore hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_decision` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical. -/
theorem end_to_end_proto_decision_ctx (hplat : System.Platform.numBits = 64)
    {schema : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps schema .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp kps.links lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es ps).decision = .allow)) ⦄) := by
  obtain ⟨hcan, hwfes, -⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end_decision hplat hc v hv hdec hfp hmem hwf ⟨hctx, hcan, hwfes⟩ htr hreq hstore hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_t` with the store from protobuf, as `end_to_end_proto`. -/
theorem end_to_end_proto_t (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata}
    {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp schema .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp flk lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req es) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end_t hplat hc v hv hdec hfp hlinks hlx hmem hwf hin htr hreq hstore hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_t` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical. -/
theorem end_to_end_proto_t_ctx (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata}
    {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp schema .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized Index.EI fp flk lx kps.effects bf rq vars ix wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req es r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req es) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req es) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req es) ⦄) := by
  obtain ⟨hcan, hwfes, -⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end_t hplat hc v hv hdec hfp hlinks hlx hmem hwf ⟨hctx, hcan, hwfes⟩ htr hreq hstore hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_decision_t` with the store from protobuf, as `end_to_end_proto`. -/
theorem end_to_end_proto_decision_t (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata}
    {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp schema .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hin : Cedarc.Compiler.InputsCanonical req es)
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp flk lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end_decision_t hplat hc v hv hdec hfp hlinks hlx hmem hwf hin htr hreq hstore
    hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_decision_t` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical. -/
theorem end_to_end_proto_decision_t_ctx (hplat : System.Platform.numBits = 64)
    {schema : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata}
    {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp schema .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    (b : Slice Std.U8) {es : Entities} (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {req : Request} {env : TypeEnv} (hmem : env ∈ schema.environments)
    (hwf : InstanceOfWellFormedEnvironment req es env) (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix)) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide Index.EI fp flk lx bf rq vars ix wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req es (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨hcan, hwfes, -⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact EndToEnd.end_to_end_decision_t hplat hc v hv hdec hfp hlinks hlx hmem hwf ⟨hctx, hcan, hwfes⟩ htr hreq hstore
    hix

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- **End to end, checked, with the store from protobuf.** `end_to_end_checked` with the store
    that `load_entities` loads from the bytes `b` (`Store::from_protobuf`) in place of
    `MainCrateStore`: the entities are those `Cedarx.Proto.entities` decodes from `b`. The other
    hypotheses are those of `end_to_end_checked`. -/
theorem end_to_end_proto_checked (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical, and `hanc` is dropped. -/
theorem end_to_end_proto_checked_ctx (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked hplat hc v hv hdec hfp hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_checked_decision` with the store from protobuf, as `end_to_end_proto_checked`. -/
theorem end_to_end_proto_checked_decision (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps).decision = .allow)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical, and `hanc` is dropped. -/
theorem end_to_end_proto_checked_decision_ctx (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps).decision = .allow)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision hplat hc v hv hdec hfp hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_checked_t` with the store from protobuf, as `end_to_end_proto_checked`. -/
theorem end_to_end_proto_checked_t (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_t hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_t` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical, and `hanc` is dropped. -/
theorem end_to_end_proto_checked_t_ctx (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_t hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_checked_decision_t` with the store from protobuf, as `end_to_end_proto_checked`. -/
theorem end_to_end_proto_checked_decision_t (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision_t hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_t` with the entity side of `InputsCanonical` proved from the loader's run (`load_entities_canonical`): the hypothesis is `hctx`, the context is canonical, and `hanc` is dropped. -/
theorem end_to_end_proto_checked_decision_t_ctx (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision_t hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix e1 e2 e3 hcr hce hemp hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_ctx` from the packed request: the Cedar request `req` is not a hypothesis. It exists
    (`EndToEnd.request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_ctx hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_ctx` from the packed request: the Cedar request `req` is not a hypothesis. It exists
    (`EndToEnd.request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_decision_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_decision_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_decision_ctx hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_t_ctx` from the packed request: the Cedar request `req` is not a hypothesis. It exists
    (`EndToEnd.request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_t_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_t_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_t_ctx hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_t_ctx` from the packed request: the Cedar request `req` is not a hypothesis. It exists
    (`EndToEnd.request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_decision_t_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_decision_t_packed (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_decision_t_ctx hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_ctx` from the protobuf bytes `br` of the request: the Cedar request `req` is not a hypothesis. It is the
    request `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_ctx hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_ctx` from the protobuf bytes `br` of the request: the Cedar request `req` is not a hypothesis. It is the
    request `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_decision_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_decision_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_decision_ctx hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_t_ctx` from the protobuf bytes `br` of the request: the Cedar request `req` is not a hypothesis. It is the
    request `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_t_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_t_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.insertActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.insertActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.insertActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_t_ctx hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_t_ctx` from the protobuf bytes `br` of the request: the Cedar request `req` is not a hypothesis. It is the
    request `Cedarx.Proto.request` decodes from `br` (`ProtoRequest.load_request_exists`), with a canonical context, and the conclusion of `end_to_end_proto_checked_decision_t_ctx` holds
    for it. -/
theorem end_to_end_proto_checked_decision_t_preq (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix : build_index.build_index fe = Result.ok (.Ok ix))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf ix = Result.ok true)
    {bf' : alloc.vec.Vec Std.U8} {empty : Std.U32} (hemp : WithActions.MainCrateEmpty bf bf' empty)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.insertActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_decision_t_ctx hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix e1 e2 e3 hcr hce hemp hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- **End to end, checked, with the store from protobuf, from the loaded store.** As
    `end_to_end_proto_checked`, on the store `Store::from_protobuf` builds: the store
    `load_entities` loads from `b`, indexed into `ix0`, then `add_parent_actions ks bf ix0`, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The response is Cedar's on `addActions cs es`. -/
theorem end_to_end_proto_checked_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_loaded` with the entity side of `InputsCanonical` proved from the
    loader's run, as `end_to_end_proto_checked_ctx`. -/
theorem end_to_end_proto_checked_ctx_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_ctx` on the loaded store, as
    `end_to_end_proto_checked_ctx_loaded`. -/
theorem end_to_end_proto_checked_decision_ctx_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_ctx_loaded` from the packed request, as
    `end_to_end_proto_checked_packed`. -/
theorem end_to_end_proto_checked_packed_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_ctx_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_ctx_loaded` from the protobuf bytes `br` of the request, as
    `end_to_end_proto_checked_preq`. -/
theorem end_to_end_proto_checked_preq_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .full md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp kps.links lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost ps req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => ps[k.val]!.id) =
              ps.filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => ps[x.1.val]!.id) =
              ps.filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_ctx_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_ctx_loaded` from the protobuf bytes `br` of the request, as
    `end_to_end_proto_checked_decision_preq`. -/
theorem end_to_end_proto_checked_decision_preq_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_decision_ctx_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_decision_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_t` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_t_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_t_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_t_ctx` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_t_ctx_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_t_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_t` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_decision_t_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hin : Cedarc.Compiler.InputsCanonical req es)
    (hanc : ∀ u d, es.find? u = some d → d.ancestors.WellFormed) (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision_t_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hin hanc htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_t_ctx` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_decision_t_ctx_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {req : Request} {es : Entities} (hctx : Canonical (.record req.context))
    (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreq : EndToEnd.MainCrateRequest req rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄) := by
  obtain ⟨hcan, hwfes, hanc'⟩ := load_entities_canonical b hload hes
  obtain ⟨es', hes', hstore⟩ := load_entities_correct b hload hix0
  rw [hes] at hes'
  cases hes'
  exact CheckedEndToEnd.end_to_end_checked_decision_t_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs ⟨hctx, hcan, hwfes⟩ hanc' htr hreq hstore hix0 hadd e1 e2 e3 hcr hce hnb hlen

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_packed` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_decision_packed_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {ps : Policies} {md : Cedarx.Packed.Wire.Metadata} {bytes : ByteArray}
    (hc : Cedarc.compileArtifact ps sch .decision md = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧
    (∀ (lx : links.KLinkIndex) (wk : alloc.vec.Vec Std.U8)
        (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp kps.links lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) ps).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_decision_ctx_loaded hplat hc v hv hdec hfp hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_t_packed` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_t_packed_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_t_ctx_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_t_packed` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_decision_t_packed_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (hreqP : EndToEnd.MainCrateRequestP rq vars)
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hctx, hreq⟩ := EndToEnd.request_exists hreqP
  exact ⟨req, hctx, hreq,
    end_to_end_proto_checked_decision_t_ctx_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_t_preq` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_t_preq_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .full md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : LinksEnd.LoadIndex flk lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_FULL ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
      (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
      (res tres : alloc.vec.Vec Std.U8) (permits forbids : alloc.vec.Vec Std.U32)
      (erroring : alloc.vec.Vec (Std.U32 × prog.CedarError)),
      authz.is_authorized (WithActions.WAI Index.EI) fp flk lx kps.effects bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res
        tres permits forbids erroring ⦃ r => Authz.AuthzPost (inp.statics ++ lps) req (Cedarc.Schema.addActions cs es) r ∧
          ∀ allow, r.1 = .Ok allow →
            r.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .permit · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.1.val.map (fun k => (inp.statics ++ lps)[k.val]!.id) =
              (inp.statics ++ lps).filterMap (satisfiedWithEffect .forbid · req (Cedarc.Schema.addActions cs es)) ∧
            r.2.2.2.2.2.2.2.2.2.val.map (fun x => (inp.statics ++ lps)[x.1.val]!.id) =
              (inp.statics ++ lps).filterMap (errored · req (Cedarc.Schema.addActions cs es)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_t_ctx_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

open Cedar.Spec Cedar.Validation Cedar.Thm Cedarx Cedarx.Packed in
/-- `end_to_end_proto_checked_decision_t_preq` on the loaded store: the store that `add_parent_actions` returns, as in
    `CheckedEndToEnd.end_to_end_checked_loaded`. The conclusion is on `addActions cs es`. -/
theorem end_to_end_proto_checked_decision_t_preq_loaded (hplat : System.Platform.numBits = 64)
    {sch : Schema} {inp : Cedarc.TInput} {md : Cedarx.Packed.Wire.Metadata} {ld bytes : ByteArray}
    (hc : Cedarc.compileArtifactT inp sch .decision md ld = .ok bytes)
    (v : alloc.vec.Vec Std.U8) (hv : v.val.map toU8 = bytes.data.toList)
    {kps : artifact.KPolicySet} (hdec : artifact.decode_policy_set v = Result.ok (.Ok kps))
    {fp : prog.Program} (hfp : LoadProg kps.prog fp)
    {flk : links.KLinks} (hlinks : LinksEnd.LoadLinks kps.links flk)
    {lx : links.KLinkIndex} (hlx : links.link_index flk = Result.ok lx)
    {sid sbytes : ByteArray} (hsc : Cedarc.Schema.compileSchemaArtifact sid sch = .ok sbytes)
    (sv : alloc.vec.Vec Std.U8) (hsv : sv.val.map toU8 = sbytes.data.toList)
    {ks : schema.KSchema} (hsdec : schema.decode_schema sv = Result.ok (.Ok ks))
    {cs : Cedarc.Schema.CompiledSchema} (hcs : Cedarc.Schema.compileSchema sch = .ok cs)
    {es : Entities} (htr : es.Transitive)
    {rq : alloc.vec.Vec Std.U8} {vars : exec.Vars} (br : Slice Std.U8)
    (hrq : proto.load_request br = Result.ok (.Ok (rq, vars)))
    (b : Slice Std.U8) (hes : Cedarx.Proto.entities (sBytes b) = .ok es)
    {bf : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    {ix0 : index.SortedIndex} (hload : proto.load_entities b = Result.ok (.Ok (bf, fe)))
    (hix0 : build_index.build_index fe = Result.ok (.Ok ix0))
    {ix : index.SortedIndex} {empty : Std.U32} {bf' : alloc.vec.Vec Std.U8}
    (hadd : actions.add_parent_actions ks bf ix0 = Result.ok (.Ok (ix, empty), bf'))
    (e1 e2 e3 : alloc.vec.Vec Std.U8)
    (hcr : schema.check_request ks e1 rq e2 e3 vars = Result.ok true)
    (hce : schema.check_entities ks bf' ix = Result.ok true)
    {nbase : Std.U32} (hnb : Index.N ix ≤ nbase.val) (hlen : nbase.val + ks.acts.val.length < 2^32) :
    ∃ req : Request, Cedarx.Proto.request (sBytes br) = .ok req ∧
    Canonical (.record req.context) ∧ EndToEnd.MainCrateRequest req rq vars ∧
    (kps.kind = artifact.KIND_DECISION ∧ ∃ lps, inp.linked = .ok lps ∧
    (∀ (wk : alloc.vec.Vec Std.U8) (stack : alloc.vec.Vec prog.Cell)
        (refs : alloc.vec.Vec Std.U32) (fields : alloc.vec.Vec (Std.U32 × Std.U32))
        (res tres : alloc.vec.Vec Std.U8),
      authz.decide (WithActions.WAI Index.EI) fp flk lx bf' rq vars ⟨ix, ks, nbase, empty⟩ wk stack refs fields res tres ⦃ r =>
        (∀ f, r.1 = .Err f → f = .OutOfMemory) ∧
        (∀ allow, r.1 = .Ok allow →
          (allow = true ↔ (isAuthorized req (Cedarc.Schema.addActions cs es) (inp.statics ++ lps)).decision = .allow)) ⦄)) := by
  obtain ⟨req, hrqd, hctx, hreq⟩ := ProtoRequest.load_request_exists br hrq
  exact ⟨req, hrqd, hctx, hreq,
    end_to_end_proto_checked_decision_t_ctx_loaded hplat hc v hv hdec hfp hlinks hlx hsc sv hsv hsdec hcs hctx htr hreq b hes hload hix0 hadd e1 e2 e3 hcr hce hnb hlen⟩

end KernelProofs.ProtoLoad
