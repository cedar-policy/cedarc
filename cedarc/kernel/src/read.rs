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

//! The byte reader of `spec/CedarcSpec/Exec/Read.lean`: a reader of `R α := StateT Nat
//! (Except String)` is a function of the buffer and the offset that returns the value and
//! the next offset, or a `ReadErr` (the glue formats the message). `items f` and `list b f`
//! take the item reader as a value of a type implementing `Rd`.

use crate::err::ReadErr;
use alloc::vec::Vec;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// An item reader `f : R α` of `items` and `list`.
pub trait Rd<T> {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(T, usize), ReadErr>;
}

/// `u8` (`Read.lean:35`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn u8(b: &Vec<u8>, p: usize) -> Result<(u8, usize), ReadErr> {
    if p < b.len() {
        Ok((b[p], p + 1))
    } else {
        Err(ReadErr::Truncated(p))
    }
}

/// `u32` (`Read.lean:39`): `p + 4 ≤ b.size`, then `Packed.readU32 b p` (`Bytes.lean:75`),
/// little-endian.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn u32(b: &Vec<u8>, p: usize) -> Result<(usize, usize), ReadErr> {
    if p <= b.len() && b.len() - p >= 4 {
        let n = (b[p] as u32)
            | ((b[p + 1] as u32) << 8)
            | ((b[p + 2] as u32) << 16)
            | ((b[p + 3] as u32) << 24);
        Ok((n as usize, p + 4))
    } else {
        Err(ReadErr::TruncatedU32(p))
    }
}

/// `b.extract p (p + n)` for `p + n ≤ b.size`.
#[cfg_attr(verus_keep_ghost, verus_spec(
    requires p <= b.len(), n <= b.len() - p
))]
pub fn extract(b: &Vec<u8>, p: usize, n: usize) -> Vec<u8> {
    let mut out = Vec::new();
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant p <= b.len(), n <= b.len() - p, i <= n,
        decreases n - i
    ))]
    while i < n {
        out.push(b[p + i]);
        i += 1;
    }
    out
}

/// `bytes` (`Read.lean:43`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn bytes(b: &Vec<u8>, n: usize, p: usize) -> Result<(Vec<u8>, usize), ReadErr> {
    if p <= b.len() && n <= b.len() - p {
        Ok((extract(b, p, n), p + n))
    } else {
        Err(ReadErr::TruncatedBytes(p, n))
    }
}

/// `b &&& 0xc0 == 0x80` (`UInt8.isUTF8ContinuationByte`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn is_cont(b: u8) -> bool {
    b & 0xc0 == 0x80
}

/// The size of the character at `i`, or 0 if it is not valid there:
/// `ByteArray.validateUTF8At` (`Init/Data/String/Decode.lean:1097`, `parseFirstByte` and
/// `verify₁…₄`) and `UInt8.utf8ByteSize` (1516).
#[cfg_attr(verus_keep_ghost, verus_spec(r =>
    requires i < s.len(),
    ensures r <= s.len() - i
))]
pub fn utf8_at(s: &Vec<u8>, i: usize) -> usize {
    let w = s[i];
    if w & 0x80 == 0 {
        1
    } else if w & 0xe0 == 0xc0 {
        if s.len() - i > 1 && is_cont(s[i + 1]) {
            let r = (((w & 0x1f) as u32) << 6) | ((s[i + 1] & 0x3f) as u32);
            if 0x80 <= r { 2 } else { 0 }
        } else {
            0
        }
    } else if w & 0xf0 == 0xe0 {
        if s.len() - i > 2 && is_cont(s[i + 1]) && is_cont(s[i + 2]) {
            let r = (((w & 0x0f) as u32) << 12)
                | (((s[i + 1] & 0x3f) as u32) << 6)
                | ((s[i + 2] & 0x3f) as u32);
            if 0x800 <= r && (r < 0xd800 || 0xdfff < r) {
                3
            } else {
                0
            }
        } else {
            0
        }
    } else if w & 0xf8 == 0xf0 {
        if s.len() - i > 3 && is_cont(s[i + 1]) && is_cont(s[i + 2]) && is_cont(s[i + 3]) {
            let r = (((w & 0x07) as u32) << 18)
                | (((s[i + 1] & 0x3f) as u32) << 12)
                | (((s[i + 2] & 0x3f) as u32) << 6)
                | ((s[i + 3] & 0x3f) as u32);
            if 0x10000 <= r && r <= 0x10ffff { 4 } else { 0 }
        } else {
            0
        }
    } else {
        0
    }
}

/// `ByteArray.validateUTF8` (`Init/Data/String/Basic.lean:89`), the test of
/// `String.fromUTF8?` (185).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn validate_utf8(s: &Vec<u8>) -> bool {
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= s.len(),
        decreases s.len() - i
    ))]
    while i < s.len() {
        let k = utf8_at(s, i);
        if k == 0 {
            return false;
        }
        i += k;
    }
    true
}

/// `str` (`Read.lean:48`): the bytes of a valid UTF-8 string.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn str(b: &Vec<u8>, p: usize) -> Result<(Vec<u8>, usize), ReadErr> {
    match u32(b, p) {
        Ok((n, q)) => match bytes(b, n, q) {
            Ok((s, r)) => {
                if validate_utf8(&s) {
                    Ok((s, r))
                } else {
                    Err(ReadErr::NotUtf8(q))
                }
            }
            Err(e) => Err(e),
        },
        Err(e) => Err(e),
    }
}

/// `items f n` (`Read.lean:56`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn items<T, F: Rd<T>>(
    f: &F,
    b: &Vec<u8>,
    n: usize,
    p: usize,
) -> Result<(Vec<T>, usize), ReadErr> {
    let mut out = Vec::new();
    let mut q = p;
    let mut i = 0;
    #[cfg_attr(verus_keep_ghost, verus_spec(
        invariant i <= n,
        decreases n - i
    ))]
    while i < n {
        match f.rd(b, q) {
            Ok((x, r)) => {
                out.push(x);
                q = r;
            }
            Err(e) => return Err(e),
        }
        i += 1;
    }
    Ok((out, q))
}

/// `list b f` (`Read.lean:64`).
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn list<T, F: Rd<T>>(b: &Vec<u8>, f: &F, p: usize) -> Result<(Vec<T>, usize), ReadErr> {
    match u32(b, p) {
        Ok((n, q)) => items(f, b, n, q),
        Err(e) => Err(e),
    }
}

/// `atEnd` (`Read.lean:69`); the error has `b.size - p` (0 if `p > b.size`) and `p`.
#[cfg_attr(verus_keep_ghost, verus_spec)]
pub fn at_end(b: &Vec<u8>, p: usize) -> Result<((), usize), ReadErr> {
    if p == b.len() {
        Ok(((), p))
    } else if p < b.len() {
        Err(ReadErr::Trailing(b.len() - p, p))
    } else {
        Err(ReadErr::Trailing(0, p))
    }
}

/// The reader `u32 b`.
pub struct RdU32;

impl Rd<usize> for RdU32 {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(usize, usize), ReadErr> {
        u32(b, p)
    }
}

/// The reader `str b`.
pub struct RdStr;

impl Rd<Vec<u8>> for RdStr {
    fn rd(&self, b: &Vec<u8>, p: usize) -> Result<(Vec<u8>, usize), ReadErr> {
        str(b, p)
    }
}
