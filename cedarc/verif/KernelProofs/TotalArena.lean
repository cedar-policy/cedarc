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
import KernelProofs.TotalSchemaWrite
import CommonProofs.IpTotal

/-!
# Totality of the arena appenders

`push_u64`, `push_str`, `push_uid`, `push_ip` and `push_ip_net` (`arena.rs`) return `ok` when the
buffer they extend stays within `Usize.max` bytes. The casts to `u32` are `as u32` in Rust and
cannot fail.
-/
open Aeneas Aeneas.Std Result
namespace KernelProofs
open cedarc_kernel

@[step] theorem push_u64_spec (b : alloc.vec.Vec Std.U8) (v : Std.U64)
    (h : b.val.length + 8 ≤ Usize.max) :
    arena.push_u64 b v ⦃ r => r.val.length = b.val.length + 8 ⦄ := by
  unfold arena.push_u64; tot

theorem push_str_total (a : bytecode.Arena) (s : alloc.vec.Vec Std.U8)
    (h : a.data.val.length + 5 + s.val.length ≤ Usize.max) :
    arena.push_str a s ⦃ r => r.1.data.val.length = a.data.val.length + 5 + s.val.length ⦄ := by
  unfold arena.push_str; tot

theorem push_uid_total (a : bytecode.Arena) (t e : alloc.vec.Vec Std.U8)
    (h : a.data.val.length + 9 + t.val.length + e.val.length ≤ Usize.max) :
    arena.push_uid a t e ⦃ r => r.1.data.val.length = a.data.val.length + 9 + t.val.length + e.val.length ⦄ := by
  unfold arena.push_uid; tot

theorem push_ip_total (a : bytecode.Arena) (v6 : Bool) (pre : Std.U8) (hi lo : Std.U64)
    (h : a.data.val.length + 19 ≤ Usize.max) :
    arena.push_ip a v6 pre hi lo ⦃ r => r.1.data.val.length = a.data.val.length + 19 ⦄ := by
  unfold arena.push_ip arena.bool_byte; tot2

theorem push_ip_net_total (a : bytecode.Arena) (n : cedar_common_kernel.ext.ipaddr.IpNet)
    (h : a.data.val.length + 19 ≤ Usize.max) :
    arena.push_ip_net a n ⦃ r => r.1.data.val.length = a.data.val.length + 19 ⦄ := by
  unfold arena.push_ip_net
  obtain ⟨⟨v6, pre, hi, lo⟩, hf, -⟩ := spec_ok_exists (CommonProofs.ip_fields_total n)
  rw [hf, Std.bind_ok]
  exact push_ip_total a v6 pre hi lo h

end KernelProofs
