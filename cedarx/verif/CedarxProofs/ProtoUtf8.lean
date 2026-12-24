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

import CedarxProofs.ProtoWire

/-!
# The UTF-8 check of the protobuf loader

`proto::string` checks its payload with `utf8::utf8_ok`, which returns `validateUTF8` of the
bytes (`Utf8.utf8_ok_eq`). `string_ok`: what it accepts is what `Proto.parse_string` reads.
-/

open Aeneas Aeneas.Std Result
open cedarx_kernel

namespace CedarxProofs.ProtoUtf8

open CedarxProofs.ProtoWire CedarxProofs.Utf8

open Cedarx.Proto.Thm in
/-- `string` reads what `Proto.parse_string` reads: a length-delimited field whose bytes are the
    UTF-8 encoding of the string. -/
theorem string_ok (b : Slice Std.U8) (p e : Std.Usize) (wt : Std.U8) (he : e.val ≤ b.length)
    {o q : Std.Usize} (h : proto.string b p e wt = ok (.Ok (o, q))) :
      wt.val = 2 ∧ p.val < o.val ∧ o.val ≤ q.val ∧ q.val ≤ e.val ∧
      ∃ s : String, Runs _root_.Proto.parse_string (sBytes b) p.val q.val s ∧
        s.toUTF8 = (sBytes b).extract o.val q.val := by
  unfold proto.string at h
  obtain ⟨r, hr, h⟩ := bind_eq_ok.mp h
  rcases r with ⟨o', q'⟩ | err
  · obtain ⟨hw, h1, h2, h3, h4⟩ := ok_of_spec (sub_spec b p e wt he) hr o' q' rfl
    simp only [core.result.Result.Insts.CoreOpsTry.branch, Std.bind_ok, uncurry_apply_pair] at h
    obtain ⟨r1, hr1, h⟩ := bind_eq_ok.mp h
    have hval := ok_of_spec (utf8_ok_eq b q' o' h2 (by omega)) hr1
    split at h
    · rename_i hrt
      have := ok_inj h
      simp only [core.result.Result.Ok.injEq, Prod.mk.injEq] at this
      obtain ⟨rfl, rfl⟩ := this
      have hvalid : (ex b o'.val q'.val).IsValidUTF8 := by
        rw [← ByteArray.validateUTF8_eq_true_iff, ← hval]; exact hrt
      refine ⟨hw, h1, h2, h3, String.fromUTF8 _ hvalid, ?_, rfl⟩
      refine runs_string h4 h2 (by rw [sBytes_size]; omega) ?_
      simp only [String.fromUTF8?, ex] at hvalid ⊢
      simp only [hvalid, ↓reduceDIte]
    · simp at h
  · err_close h

end CedarxProofs.ProtoUtf8
