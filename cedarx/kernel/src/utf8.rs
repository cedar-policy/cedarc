/*
 * Copyright Cedar Contributors
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *      https://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 */

//! UTF-8 validation, shared by the decoder of the compiled policy set (`decode`) and the
//! protobuf loader (`proto`).
//!
//! `utf8_ok` is written as Lean's `ByteArray.validateUTF8`
//! (`Init/Data/String/Decode.lean`: `parseFirstByte`, `verify₂` to `verify₄`),
//! so that the proof is a step-by-step match: `verif/CedarxProofs/Utf8.lean`
//! (`utf8_ok_eq`) proves that it returns `validateUTF8` of `b[o..q]`.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// `isInvalidContinuationByte`.
#[inline(always)]
fn bad_cont(y: u8) -> bool {
    y & 0xc0 != 0x80
}

/// `verify₂`.
#[inline(always)]
fn verify2(w: u8, x: u8) -> bool {
    if bad_cont(x) {
        return false;
    }
    let r = (((w & 0x1f) as u32) << 6) | ((x & 0x3f) as u32);
    0x80 <= r
}

/// `verify₃`.
#[inline(always)]
fn verify3(w: u8, x: u8, y: u8) -> bool {
    if bad_cont(x) || bad_cont(y) {
        return false;
    }
    let r = (((w & 0x0f) as u32) << 12) | (((x & 0x3f) as u32) << 6) | ((y & 0x3f) as u32);
    0x800 <= r && (r < 0xd800 || 0xdfff < r)
}

/// `verify₄`.
#[inline(always)]
fn verify4(w: u8, x: u8, y: u8, z: u8) -> bool {
    if bad_cont(x) || bad_cont(y) || bad_cont(z) {
        return false;
    }
    let r = (((w & 0x07) as u32) << 18)
        | (((x & 0x3f) as u32) << 12)
        | (((y & 0x3f) as u32) << 6)
        | ((z & 0x3f) as u32);
    0x10000 <= r && r <= 0x10ffff
}

/// The length of the character at `b[i]`, in `b[..q]`, if `validateUTF8At` accepts it
/// (on `b[o..q]` at `i - o`), else 0.
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < q, q <= b.len()
    ensures r <= q - i
))]
fn utf8_at(b: &[u8], q: usize, i: usize) -> usize {
    let w = b[i];
    if w & 0x80 == 0 {
        1
    } else if w & 0xe0 == 0xc0 {
        if q - i > 1 && verify2(w, b[i + 1]) {
            2
        } else {
            0
        }
    } else if w & 0xf0 == 0xe0 {
        if q - i > 2 && verify3(w, b[i + 1], b[i + 2]) {
            3
        } else {
            0
        }
    } else if w & 0xf8 == 0xf0 {
        if q - i > 3 && verify4(w, b[i + 1], b[i + 2], b[i + 3]) {
            4
        } else {
            0
        }
    } else {
        0
    }
}

/// `b[o..q]` is valid UTF-8 (`ByteArray.validateUTF8` of it).
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires o <= q, q <= b.len()
))]
pub fn utf8_ok(b: &[u8], q: usize, o: usize) -> bool {
    let mut i = o;
    let mut ok = true;
    // The ASCII prefix, a step of length 1 each.
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant o <= i, i <= q, q <= b.len(),
        decreases q - i
    ))]
    while i < q && b[i] < 0x80 {
        i += 1;
    }
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant o <= i, i <= q, q <= b.len(),
        decreases q - i
    ))]
    while i < q {
        let k = utf8_at(b, q, i);
        if k == 0 {
            ok = false;
            i = q;
        } else {
            i += k;
        }
    }
    ok
}
