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

import CedarxProofs.ProtoLoad
import CedarxProofs.IndexBuildComplete
import CedarxProofs.ProtoStrictEnt

/-!
# The `KEntities` of the protobuf loader is well formed

`load_entities_valid`: the `KEntities` that `load_entities` returns satisfies the hypotheses of
`build_index_complete` that are about its layout: `ValidOff` on the key buffer and the offsets, and
the lengths of `pst` and `tags`.

`load_entities_build_complete` composes it with `load_entities_complete` (`ProtoStrictEnt.lean`)
and `build_index_complete`: on an input of the fragment of `ProtoStrictEnt.lean` whose decoded
entities have pairwise different UIDs, `load_entities` returns a store and `build_index` returns an
index, or `TooLarge` only when the ancestor runs do not fit in `u32` (`ClosureFits`).
`load_entities` accepts two entities with the same UID and `build_index` rejects them, so the
different UIDs are a hypothesis.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel
open Cedar.Spec (Value EntityUID EntityData Entities)

namespace CedarxProofs.ProtoLoad

open CedarxProofs.ProtoWire CedarxProofs.ProtoEntity CedarxProofs.ProtoExpr CedarxProofs.ProtoRec
open CedarxProofs.Pack CedarxProofs.Utf8 CedarxProofs.ProtoUtf8 CedarxProofs.ProtoName CedarxProofs.ProtoValues
open CedarxProofs.IndexBuild (gv ib KRel)
open Cedarx.Proto.Thm
open private parseMessageHelper from Protobuf.Message
open CedarxProofs.Index (ukb)

/-- The offsets `off` are the end offsets of the keys of `L`: offset `j` is the length of the
    keys of the first `j` UIDs. -/
theorem gv_of_ends {off : alloc.vec.Vec Std.U32} {L : List EntityUID}
    (ho : off.val.map (·.val) = ends 0 L) (j : Nat) (hj : j ≤ L.length) :
    IndexBuild.gv off j = (kcat (L.take j)).length := by
  have hj' : j < off.val.length := by
    have := congrArg List.length ho
    simp only [List.length_map, ends_length] at this; omega
  have := congrArg (·[j]?) ho
  simp only [List.getElem?_map, List.getElem?_eq_getElem hj', Option.map_some] at this
  rw [List.getElem?_eq_getElem (by rw [ends_length]; omega), ends_getElem 0 L j hj] at this
  simp only [Option.some.injEq] at this
  simp only [IndexBuild.gv, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    Option.getD_some]
  omega

/-- The key buffer and the offsets of keys `kcat L` and `ends 0 L` are a `ValidOff`. -/
theorem validOff_of_kcat {buf : alloc.vec.Vec Std.U8} {off : alloc.vec.Vec Std.U32}
    {L : List EntityUID} (hb : buf.val.map toU8 = kcat L) (ho : off.val.map (·.val) = ends 0 L) :
    IndexBuild.ValidOff buf off L.length := by
  have hbl : buf.length = (kcat L).length := by
    have := congrArg List.length hb
    simpa [alloc.vec.Vec.length] using this
  have hol : off.length = L.length + 1 := by
    have := congrArg List.length ho
    simpa [alloc.vec.Vec.length, ends_length] using this
  have hstep : ∀ t (ht : t < L.length),
      IndexBuild.gv off (t + 1) = IndexBuild.gv off t + (ukb L[t]).length := by
    intro t ht
    rw [gv_of_ends ho (t + 1) (by omega), gv_of_ends ho t (by omega), kcat_take_succ L t ht,
      List.length_append]
  refine ⟨hol, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hstep t ht]; omega
  · rw [gv_of_ends ho (t + 1) (by omega), hbl]
    conv_rhs => rw [← List.take_append_drop (t + 1) L, kcat_append]
    rw [List.length_append]; omega
  · rw [hstep t ht]
    have := Index.ukb_length L[t]
    omega

/-- `load_entities` returns a key buffer and offsets that are a `ValidOff` on all the keys (the
    entities', then the parents'), a `pst` with one more entry than there are entities, and as
    many `tags` as entities. These are the layout hypotheses of `build_index_complete`. -/
theorem load_entities_valid (b : Slice Std.U8) {bf : alloc.vec.Vec Std.U8}
    {fe : build_index.KEntities} (h : proto.load_entities b = ok (.Ok (bf, fe))) :
    IndexBuild.ValidOff fe.buf fe.off (fe.off.length - 1) ∧
      fe.pst.length = fe.attrs.length + 1 ∧ fe.tags.length = fe.attrs.length := by
  obtain ⟨x, hent, items, addrs, stf, hpack, hargs, hat, htg, hbuf, hoff, hpst, -⟩ :=
    load_entities_ok_canon b ext_agree h
  set xs := x.entities.toList with hxs
  have hlA : addrs.length = fe.attrs.length := by
    have := congrArg List.length hat; simp only [List.length_map] at this; exact this.symm
  have hlI : items.length = addrs.length := packStore_length hpack
  have hlD : items.length = (xs.map edata).length := hargs.length_eq
  have hlX : xs.length = fe.attrs.length := by
    simp only [List.length_map] at hlD; omega
  have hol : fe.off.length = (xs.map (·.uid) ++ (xs.map (·.ancestors.toList)).flatten).length + 1 := by
    have := congrArg List.length hoff
    simpa [alloc.vec.Vec.length, ends_length] using this
  refine ⟨?_, ?_, ?_⟩
  · have := validOff_of_kcat hbuf hoff
    have e : fe.off.length - 1 = (xs.map (·.uid) ++ (xs.map (·.ancestors.toList)).flatten).length := by
      omega
    rw [e]; exact this
  · have := congrArg List.length hpst
    simp only [alloc.vec.Vec.length, List.length_map, cnts_length] at this ⊢
    simp only [alloc.vec.Vec.length] at hlX
    omega
  · have := congrArg List.length htg
    simp only [alloc.vec.Vec.length, List.length_map] at this ⊢
    have h2 := congrArg List.length hat
    simp only [List.length_map] at h2
    omega

theorem load_entities_ok_parse (b : Slice Std.U8) (hx : ExtAgree) {seg : alloc.vec.Vec Std.U8} {fe : build_index.KEntities}
    (h : proto.load_entities b = ok (.Ok (seg, fe))) :
    ∃ x : Cedarx.Proto.Entities,
      (letI : _root_.Proto.Message Cedarx.Proto.Entities := Cedarx.Proto.entitiesMsg (b.length + 1);
        (_root_.Proto.Message.interpret? (sBytes b) : Except String Cedarx.Proto.Entities)) = .ok x ∧
      Cedarx.Proto.entities (sBytes b) = .ok x.toEntities ∧
      ∃ items addrs stf,
        PackStore 0#u32 (alloc.vec.Vec.new Std.U8) (alloc.vec.Vec.new Std.U32) items seg stf addrs ∧
        List.Forall₂ EntArgs items (x.entities.toList.map edata) ∧
        fe.attrs.val = addrs.map (·.1) ∧ fe.tags.val = addrs.map (·.2) ∧
        fe.buf.val.map toU8 = kcat (x.entities.toList.map (·.uid) ++
          (x.entities.toList.map (·.ancestors.toList)).flatten) ∧
        fe.off.val.map (·.val) = ends 0 (x.entities.toList.map (·.uid) ++
          (x.entities.toList.map (·.ancestors.toList)).flatten) ∧
        fe.pst.val.map (·.val) = cnts x.entities.size (x.entities.toList.map (·.ancestors.toList)) ∧
        ∀ e ∈ x.entities.toList, Cedarx.Packed.Canonical (.record (Cedar.Data.mapOfArray e.attrs)) ∧
          Cedarx.Packed.Canonical (.record (Cedar.Data.mapOfArray e.tags)) := by
  have hbl : b.length = b.val.length := rfl
  have hsz : (sBytes b).size = b.length := sBytes_size b
  unfold proto.load_entities at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hlen
  obtain ⟨v, hv, h⟩ := bind_eq_ok.mp h
  have hv' := push_ok hv
  obtain ⟨⟨r, bd⟩, hr, h⟩ := bind_eq_ok.mp h
  rcases r with _ | err
  · unfold proto.entities at hr
    have I0 : BInv ⟨alloc.vec.Vec.new Std.U8, alloc.vec.Vec.new Std.U8, v, alloc.vec.Vec.new Std.U8, v, v,
        alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32, alloc.vec.Vec.new Std.U32,
        alloc.vec.Vec.new Std.U8⟩ (default : Cedarx.Proto.Entities).entities.toList [] [] := by
      have hv0 : v.val.map (·.val) = [0] := by rw [hv']; rfl
      exact ⟨⟨rfl, hv0⟩, ⟨rfl, hv0⟩, hv0, .nil _ _, .nil, rfl, rfl, fun x hx => absurd hx List.not_mem_nil⟩
    obtain ⟨x, hrun, items, addrs, I⟩ := entities_loop_ok b hx (Slice.len b) (by simp) b.length
      (by omega) _ _ _ 0#usize default [] [] bd (by simp) I0 hr
    have hrun' : Runs (@parseMessageHelper _ _ (Cedarx.Proto.entitiesMsg (b.length + 1))
        (sBytes b).size default) (sBytes b) 0 (sBytes b).size x := by
      rw [hsz]; simpa using hrun
    have hint := @interpret_of_runs _ _ (Cedarx.Proto.entitiesMsg (b.length + 1)) _ _ hrun'
    have hent : Cedarx.Proto.entities (sBytes b) = .ok x.toEntities := by
      unfold Cedarx.Proto.entities
      rw [hsz, hint]
      rfl
    refine ⟨x, hint, hent, ?_⟩
    simp only [uncurry_apply_pair, core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok] at h
    split at h
    · simp at h
    rename_i hne
    split at h
    · simp at h
    rename_i hsh
    obtain ⟨buf, hbuf, h⟩ := bind_eq_ok.mp h
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok.mp h
    obtain ⟨⟨b1, off⟩, hoff, h⟩ := bind_eq_ok.mp h
    simp only [uncurry_apply_pair] at h
    split at h
    · rename_i hb1
      subst hb1
      obtain ⟨i3, hi3, h⟩ := bind_eq_ok.mp h
      obtain ⟨⟨b2, pst⟩, hpst, h⟩ := bind_eq_ok.mp h
      simp only [uncurry_apply_pair] at h
      split at h
      · rename_i hb2
        subst hb2
        have := ok_inj h
        simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        refine ⟨items, addrs, bd.st, I.pack, I.args, I.atr, I.tgs, ?_, ?_, ?_, I.canon⟩
        · show buf.val.map toU8 = _
          have hp := ProtoName.push_range_ok (b := bd.pkeys.deref) (o := 0#usize) (by simp)
            (by simp [alloc.vec.Vec.deref]) hbuf
          rw [hp, I.ek.1, kcat_append, ← I.pk.1]
          simp [ProtoWire.bs, alloc.vec.Vec.deref, List.slice]
        · show off.val.map (·.val) = _
          have hshv : (alloc.vec.Vec.len bd.ekeys).val ≤ 4294967295 := by
            simp only [GT.gt, not_lt] at hsh; scalar_tac
          have hi2v : i2.val = bd.ekeys.val.length := by
            rw [IndexBuild.lift_eq hi2, cast_u32_val hshv]; simp
          have hdr : List.map (fun x => x.val + i2.val) (List.drop (1#usize).val bd.poff.val) =
              ((bd.poff.val.map (·.val)).drop 1).map (· + i2.val) := by
            simp [Function.comp_def]
          have hk := congrArg List.length I.ek.1
          simp only [List.length_map] at hk
          rw [push_shifted_ok hoff, I.ek.2, hdr, I.pk.2, ends_append, ends_shift (0 + _), hi2v, hk]
          simp
        · show pst.val.map (·.val) = _
          have hnev : (alloc.vec.Vec.len bd.attrs).val ≤ 4294967295 := by
            simp only [GT.gt, not_lt] at hne; scalar_tac
          have hi3v : i3.val = bd.attrs.val.length := by
            rw [IndexBuild.lift_eq hi3, cast_u32_val hnev]; simp
          have hdr : List.map (fun x => x.val + i3.val) (List.drop (0#usize).val bd.pcount.val) =
              (bd.pcount.val.map (·.val)).map (· + i3.val) := by
            simp
          rw [push_shifted_ok hpst, hdr, I.pc, hi3v, I.atr]
          have hl := packStore_length I.pack
          have hl2 := I.args.length_eq
          simp only [List.length_map, Array.length_toList] at hl2
          simp only [alloc.vec.Vec.new, List.length_map, ← hl, hl2,
            Array.size_eq_length_toList]
          exact (cnts_shift _ _).symm
      · simp at h
    · simp at h
  · err_close h



/-- The `KEntities` of `load_entities` holds the entities that `Cedarx.Proto.entities` decodes
    (`KRel`), when the entity UIDs of the decoded message are pairwise different. -/
theorem load_entities_krel (b : Slice Std.U8) {bf : alloc.vec.Vec Std.U8}
    {fe : build_index.KEntities} (h : proto.load_entities b = ok (.Ok (bf, fe)))
    (hd : ∀ x : Cedarx.Proto.Entities,
      (letI : _root_.Proto.Message Cedarx.Proto.Entities := Cedarx.Proto.entitiesMsg (b.length + 1);
        (_root_.Proto.Message.interpret? (sBytes b) : Except String Cedarx.Proto.Entities)) = .ok x →
      (x.entities.toList.map (·.uid)).Nodup) :
    ∃ es ds addrs us, Cedarx.Proto.entities (sBytes b) = .ok es ∧ KRel fe es ds addrs us ∧
      us.Nodup := by
  obtain ⟨x, hint, hent, items, addrs, stf, hpack, hargs, hat, htg, hbuf, hoff, hpst, -⟩ :=
    load_entities_ok_parse b ext_agree h
  have hnd := hd x hint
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
  have hpd : (pairs xs).Pairwise (fun a b => a.1 ≠ b.1) := by
    have := hnd
    rw [List.Nodup, List.pairwise_map] at this
    simp only [pairs]
    rw [List.pairwise_map]
    exact this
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
  refine ⟨x.toEntities, ds, addrs, us, hent, ?_, hnd⟩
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

/-- `load_entities` then `build_index`, on an input of the fragment (`entitiesS`) with
    `10 * b.length ≤ 2^30` whose decoded entities have pairwise different UIDs: `load_entities` returns a store, and `build_index` returns an index, or
    `TooLarge` only when the ancestor runs do not fit in `u32` (`ClosureFits`). -/
theorem load_entities_build_complete (hplat : System.Platform.numBits = 64) (b : Slice Std.U8)
    (hm : ProtoStrict.entitiesS (sBytes b) = some ()) (hsz : 10 * b.length ≤ 2^30)
    (hd : ∀ x : Cedarx.Proto.Entities,
      (letI : _root_.Proto.Message Cedarx.Proto.Entities := Cedarx.Proto.entitiesMsg (b.length + 1);
        (_root_.Proto.Message.interpret? (sBytes b) : Except String Cedarx.Proto.Entities)) = .ok x →
      (x.entities.toList.map (·.uid)).Nodup) :
    ∃ bf fe, proto.load_entities b = ok (.Ok (bf, fe)) ∧
      build_index.build_index fe ⦃ r =>
        (r = .Err build_index.IndexError.TooLarge ∧ ¬ IndexBuild.ClosureFits fe) ∨ ∃ ix, r = .Ok ix ⦄ := by
  have hbl : b.length < 2^30 := by omega
  obtain ⟨r, hr, bf, fe, rfl, hb, ho⟩ :=
    of_spec (ProtoStrict.load_entities_complete hplat b hm hsz)
  refine ⟨bf, fe, hr, ?_⟩
  obtain ⟨hv, hpst, htl⟩ := load_entities_valid b hr
  obtain ⟨es, ds, addrs, us, -, hrel, hnd⟩ := load_entities_krel b hr hd
  refine WP.spec_mono (IndexBuild.build_index_complete hplat hrel hnd hv hpst htl) ?_
  rintro r (⟨h1, h2 | h2⟩ | h)
  · exfalso; apply h2; constructor <;> omega
  · exact Or.inl ⟨h1, h2⟩
  · exact Or.inr h

end CedarxProofs.ProtoLoad
