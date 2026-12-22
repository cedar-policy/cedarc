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

//! Reading the cells of a run, outside the kernel: the bytes of a string or
//! UID, and the elements and fields of a set or record. The terms are the
//! kernel's (`cedarz_kernel::term`).

use cedarx_kernel::exec::cell_from;
use cedarx_kernel::{Cell, count, off, rec_field, seg, set_elem, str_view, uid_key, uid_ty};
use cedarz_kernel::term::Mem;

pub static EMPTY: Vec<u8> = Vec::new();

/// The segments a cell can refer to: the input (`st`), the program's
/// literals (`li`) and the working arena (`wk`).
#[derive(Clone, Copy)]
pub struct Segs<'a> {
    pub st: &'a Vec<u8>,
    pub li: &'a Vec<u8>,
    pub wk: &'a Vec<u8>,
}

impl<'a> Segs<'a> {
    pub fn new(st: &'a Vec<u8>, li: &'a Vec<u8>, wk: &'a Vec<u8>) -> Segs<'a> {
        Segs { st, li, wk }
    }

    /// Returns the kernel's view of the segments, with an empty request segment.
    pub fn mem(&self) -> Mem<'a> {
        Mem {
            st: self.st,
            rq: &EMPTY,
            li: self.li,
        }
    }

    pub fn seg(&self, a: u32) -> &'a Vec<u8> {
        seg(self.st, &EMPTY, self.li, self.wk, a)
    }

    pub fn cell_at(&self, a: u32) -> Cell {
        cell_from(self.st, &EMPTY, self.li, self.wk, a)
    }

    fn bytes(s: &[u8], o: usize, n: usize) -> Vec<u8> {
        s.get(o..o + n).unwrap_or(&[]).to_vec()
    }

    /// Returns the bytes of the string at `a`.
    pub fn str_bytes(&self, a: u32) -> Vec<u8> {
        let s = self.seg(a);
        let (o, n) = str_view(s, off(a));
        Self::bytes(s, o, n)
    }

    /// Returns the key bytes of the UID at `a` (`uid_key`), by which the store is indexed.
    pub fn uid_key(&self, a: u32) -> Vec<u8> {
        let s = self.seg(a);
        let (o, n) = uid_key(s, off(a));
        Self::bytes(s, o, n)
    }

    /// Returns the encoded type bytes of the UID at `a`.
    pub fn uid_ty(&self, a: u32) -> Vec<u8> {
        let s = self.seg(a);
        let (o, n) = uid_ty(s, off(a));
        Self::bytes(s, o, n)
    }

    /// Returns the elements of the set at `a`, as cells.
    pub fn set_elems(&self, a: u32) -> Vec<Cell> {
        let s = self.seg(a);
        let o = off(a);
        (0..count(s, o))
            .map(|i| self.cell_at(set_elem(s, o, i)))
            .collect()
    }

    /// Returns the fields of the record at `a`: the key bytes and the value cell of each.
    pub fn rec_fields(&self, a: u32) -> Vec<(Vec<u8>, Cell)> {
        let s = self.seg(a);
        let o = off(a);
        (0..count(s, o))
            .map(|i| {
                let (k, v) = rec_field(s, o, i);
                (self.str_bytes(k), self.cell_at(v))
            })
            .collect()
    }
}
