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

import KernelProofs.ProtoStrictVal
import KernelProofs.ProtoValues
import Batteries.Tactic.OpenPrivate

/-!
# What the strict decoder accepts, Cedar's decoder accepts

The completeness of `ProtoStrictVal.lean` and the soundness of `ProtoValues.lean` give, for the
value layer: when the strict decoder accepts a value (a map entry), `proto::value`
(`proto::map_entry`) returns `Ok`, and the value it returns is the one that cedar-spec's parser
reads on the same bytes and `Cedarx.Proto.exprToValue` turns into a Cedar value (`VRel`).
-/

open Aeneas Aeneas.Std Aeneas.Std.WP Result
open cedarx_kernel
open Cedarx.Proto.Thm
open Cedar.Spec (Prim Value Expr ExtFun Attr)

namespace KernelProofs.ProtoStrict

open KernelProofs.ProtoValues KernelProofs.ProtoExpr KernelProofs.ProtoRec
open private parseMessageHelper from Protobuf.Message

theorem strict_value_agrees (b : Slice Std.U8) (hsz : 4 * b.length + 2 ≤ Usize.max)
    (s e : Std.Usize) (dp : Std.U32) (hd : dp.val ≤ 128) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) (h : value (sBytes b) s.val e.val dp.val = some ()) :
    ∃ pv, proto.value b s e dp = ok (.Ok pv) ∧
      ∃ x : Expr, Runs (@parseMessageHelper Expr _ (EM (e.val - s.val + 1)) (e.val - s.val) default)
          (sBytes b) s.val e.val x ∧
        ∃ val, Cedarx.Proto.exprToValue x = .ok val ∧ VRel val pv := by
  have hv := (val_both_complete b hsz (128 - dp.val) dp.val le_rfl hd).1 s e dp rfl he hse h
  obtain ⟨pv, hpv, hok⟩ := of_spec hv
  obtain ⟨pv', rfl⟩ := hok
  exact ⟨pv', hpv, value_ok b ext_agree s e hse he (e.val - s.val) dp le_rfl pv' hpv⟩

theorem strict_map_entry_agrees (b : Slice Std.U8) (hsz : 4 * b.length + 2 ≤ Usize.max)
    (s e : Std.Usize) (dp : Std.U32) (hd : dp.val ≤ 128) (he : e.val ≤ b.length)
    (hse : s.val ≤ e.val) {k : List UInt8} (h : mapEntry (sBytes b) s.val e.val dp.val = some k) :
    ∃ kv, proto.map_entry b s e dp = ok (.Ok kv) ∧ kb kv.1 = k ∧
      ∃ (k' : String) (x : Expr),
        Runs (forIn Lean.Loop.mk ((default : String), (default : Expr))
          (@mapBody String Expr _ (FE (e.val - s.val)) s.val (e.val - s.val)) :
            BParsec (String × Expr)) (sBytes b) s.val e.val (k', x) ∧
        kb kv.1 = utf8 k' ∧ ∃ val, Cedarx.Proto.exprToValue x = .ok val ∧ VRel val kv.2 := by
  have hm := (val_both_complete b hsz (128 - dp.val) dp.val le_rfl hd).2.2 s e dp k rfl he hse h
  obtain ⟨r, hr, kv, rfl, hk⟩ := of_spec hm
  exact ⟨kv, hr, hk, map_entry_ok b ext_agree s e hse he (e.val - s.val) dp hd (by omega) kv hr⟩

end KernelProofs.ProtoStrict
