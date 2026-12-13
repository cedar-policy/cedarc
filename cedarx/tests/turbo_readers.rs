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

//! Differential test of `cedarx_kernel::turbo::index` against the kernel's lookups
//! (`cedarx_kernel::index`): every optimized function returns what its kernel
//! counterpart returns, on random and edge inputs, including indexes that fail
//! `SortedIndex::check` (unsorted keys, duplicate keys, offsets that do not
//! fit, ancestor lists that are not sorted) and ranges outside their segment.
//!
//! The functions are proved equal to the kernel's in Verus
//! (`cedarx/kernel/verus/verify.sh`, second run); this test checks the proof's
//! statement on the compiled code.

use cedarx_kernel::Entities;
use cedarx_kernel::SortedIndex;
use cedarx_kernel::index::{fingerprint, key_cmp, words_cmp};
use cedarx_kernel::turbo::index as turbo;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    /// A byte from a small alphabet, so that equal words and equal prefixes are common.
    fn byte(&mut self) -> u8 {
        match self.below(8) {
            0 => 0xFF,
            1 => 0x80,
            2 => self.next() as u8,
            k => k as u8 & 3,
        }
    }
    fn bytes(&mut self, n: usize) -> Vec<u8> {
        (0..n).map(|_| self.byte()).collect()
    }
}

const LENS: [usize; 9] = [0, 1, 7, 8, 9, 15, 16, 17, 64];

/// The offsets at and around the end of a segment of length `len`, and a few others.
fn offsets(len: usize, rng: &mut Rng) -> Vec<usize> {
    let mut v = vec![
        0,
        1,
        7,
        8,
        len / 2,
        usize::MAX,
        usize::MAX - 1,
        len,
        len + 1,
        len + 8,
    ];
    if len > 0 {
        v.push(len - 1);
    }
    for k in 0..=24usize {
        if len >= k {
            v.push(len - k);
        }
    }
    v.push(rng.below(len + 3));
    v
}

fn counts(len: usize) -> Vec<usize> {
    let mut v: Vec<usize> = (0..=20).collect();
    v.extend([32, 33, 63, 64, 65, len, len + 1, usize::MAX, usize::MAX - 7]);
    v
}

#[test]
fn words_cmp_equals_kernel() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let mut checked = 0usize;
    for &l1 in &LENS {
        for &l2 in &LENS {
            for _ in 0..6 {
                let s1 = rng.bytes(l1);
                // The second segment often holds a copy of a piece of the first.
                let mut s2 = rng.bytes(l2);
                if l1 > 0 && l2 > 0 && rng.below(2) == 0 {
                    let k = rng.below(l1.min(l2) + 1);
                    let (a, b) = (rng.below(l1 - k + 1), rng.below(l2 - k + 1));
                    s2[b..b + k].copy_from_slice(&s1[a..a + k]);
                }
                for o1 in offsets(l1, &mut rng) {
                    for o2 in offsets(l2, &mut rng) {
                        for n in counts(l1.max(l2)) {
                            let k = words_cmp(&s1, o1, &s2, o2, n);
                            let f = turbo::words_cmp(&s1, o1, &s2, o2, n);
                            assert_eq!(k, f, "words_cmp l1={l1} l2={l2} o1={o1} o2={o2} n={n}");
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(checked > 100_000);
}

/// A sorted index of `m` distinct keys, with `fps` and `starts` consistent, built in the key order.
fn valid_index(rng: &mut Rng, m: usize) -> SortedIndex {
    let mut keys: Vec<Vec<u8>> = Vec::new();
    while keys.len() < m {
        let n = 8 + rng.below(20);
        keys.push(rng.bytes(n));
    }
    keys.sort_by(|a, b| match key_cmp(a, 0, a.len(), b, 0, b.len()) {
        0 => std::cmp::Ordering::Less,
        1 => std::cmp::Ordering::Equal,
        _ => std::cmp::Ordering::Greater,
    });
    keys.dedup();
    let m = keys.len();
    let mut ix = SortedIndex::default();
    ix.starts.push(0);
    for k in &keys {
        ix.fps.push(fingerprint(k, 0, k.len()));
        ix.keys.extend_from_slice(k);
        ix.starts.push(ix.keys.len() as u32);
        ix.has_data.push(rng.below(4) != 0);
        ix.attrs.push(rng.next() as u32);
        ix.tags.push(rng.next() as u32);
    }
    ix.anc_start.push(0);
    for _ in 0..m {
        if m > 0 {
            let mut ids: Vec<u32> = (0..rng.below(m.min(6) + 1))
                .map(|_| rng.below(m) as u32)
                .collect();
            ids.sort();
            ids.dedup();
            ix.ancs.extend(ids);
        }
        ix.anc_start.push(ix.ancs.len() as u32);
    }
    ix
}

/// An index whose fields are random: not sorted, and offsets and ids that do not fit.
fn corrupt(rng: &mut Rng, mut ix: SortedIndex) -> SortedIndex {
    let m = ix.has_data.len();
    for _ in 0..1 + rng.below(4) {
        match rng.below(10) {
            0 if !ix.fps.is_empty() => {
                let i = rng.below(ix.fps.len());
                ix.fps[i] = rng.next();
            }
            1 if !ix.fps.is_empty() => {
                let i = rng.below(ix.fps.len());
                ix.fps[i] = ix.fps[i].wrapping_add(1);
            }
            2 if !ix.starts.is_empty() => {
                let i = rng.below(ix.starts.len());
                ix.starts[i] = [
                    0,
                    1,
                    u32::MAX,
                    rng.next() as u32,
                    rng.below(ix.keys.len() + 3) as u32,
                ][rng.below(5)];
            }
            3 => {
                let n = rng.below(ix.keys.len() + 1);
                ix.keys.truncate(n);
            }
            4 if !ix.ancs.is_empty() => {
                let i = rng.below(ix.ancs.len());
                ix.ancs[i] = [u32::MAX, m as u32, rng.below(m + 2) as u32][rng.below(3)];
            }
            5 if !ix.anc_start.is_empty() => {
                let i = rng.below(ix.anc_start.len());
                ix.anc_start[i] = [0, u32::MAX, rng.below(ix.ancs.len() + 3) as u32][rng.below(3)];
            }
            6 => {
                let n = rng.below(m + 1);
                ix.fps.truncate(n);
            }
            7 => {
                let n = rng.below(m + 1);
                ix.starts.truncate(n);
            }
            8 => {
                let n = rng.below(ix.anc_start.len() + 1);
                ix.anc_start.truncate(n);
            }
            _ if ix.fps.len() > 1 => {
                // Two entries swapped: the keys are no longer sorted.
                let n = ix.fps.len();
                ix.fps.swap(rng.below(n), rng.below(n));
            }
            _ => {}
        }
        if ix.fps.is_empty() {
            break;
        }
    }
    ix
}

/// The query ranges: the keys of the index, the keys altered, random bytes, and ranges that
/// are not in their segment.
fn queries(rng: &mut Rng, ix: &SortedIndex) -> Vec<(Vec<u8>, usize, usize)> {
    let mut qs = Vec::new();
    let m = ix.has_data.len();
    for _ in 0..24 {
        let mut k = if m > 0 && !ix.keys.is_empty() && rng.below(3) != 0 {
            let i = rng.below(m);
            let a = ix.starts.get(i).copied().unwrap_or(0) as usize;
            let b = ix.starts.get(i + 1).copied().unwrap_or(0) as usize;
            if a <= b && b <= ix.keys.len() {
                ix.keys[a..b].to_vec()
            } else {
                let n = 8 + rng.below(20);
                rng.bytes(n)
            }
        } else {
            let n = rng.below(26);
            rng.bytes(n)
        };
        match rng.below(6) {
            0 if !k.is_empty() => {
                let i = rng.below(k.len());
                k[i] ^= 1;
            }
            1 if !k.is_empty() => {
                k.pop();
            }
            2 => k.push(rng.byte()),
            _ => {}
        }
        let (o, pad) = (rng.below(5), rng.below(5));
        let mut s = rng.bytes(o);
        s.extend_from_slice(&k);
        s.extend(rng.bytes(pad));
        let n = k.len();
        qs.push((s.clone(), o, n));
        // Ranges that start or end outside the segment.
        qs.push((s.clone(), o, n + pad + 1));
        qs.push((s.clone(), s.len().saturating_sub(n / 2), n));
        qs.push((s.clone(), usize::MAX - 2, n));
        qs.push((s, o, usize::MAX));
    }
    qs
}

fn check_index(rng: &mut Rng, ix: &SortedIndex) -> usize {
    let m = ix.has_data.len();
    let mut checked = 0;
    let ids: Vec<u32> = (0..m as u32 + 3).chain([u32::MAX, u32::MAX - 1]).collect();
    for (s, o, n) in queries(rng, ix) {
        assert_eq!(ix.find(&s, o, n), turbo::find(ix, &s, o, n), "find");
        assert_eq!(
            ix.entity(0, &s, o, n),
            turbo::entity(ix, &s, o, n),
            "entity"
        );
        let q = fingerprint(&s, o, n);
        for &q in &[q, q ^ 1, 0, u64::MAX] {
            for i in (0..m + 3).chain([usize::MAX - 1]) {
                assert_eq!(
                    ix.cmp_at(i, q, &s, o, n),
                    turbo::cmp_at(ix, i, q, &s, o, n),
                    "cmp_at i={i}"
                );
                checked += 1;
            }
        }
        for &h in &ids {
            assert_eq!(
                ix.find_hint(h, &s, o, n),
                turbo::find_hint(ix, h, &s, o, n),
                "find_hint h={h}"
            );
            assert_eq!(
                ix.entity_hint(h, &s, o, n),
                turbo::entity_hint(ix, h, &s, o, n),
                "entity_hint h={h}"
            );
            assert_eq!(
                ix.anc_find(h, &s, o, n),
                turbo::anc_find(ix, h, &s, o, n),
                "anc_find id={h}"
            );
            assert_eq!(
                ix.is_ancestor(h, &s, o, n),
                turbo::anc_find(ix, h, &s, o, n),
                "is_ancestor id={h}"
            );
            checked += 1;
        }
    }
    checked
}

#[test]
fn index_lookups_equal_kernel() {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let mut checked = 0;
    // The empty index, and indexes of 1 to 40 keys, valid and then corrupted.
    for m in (0..=12).chain([20, 40]) {
        for _ in 0..12 {
            let ix = valid_index(&mut rng, m);
            if m > 0 {
                assert!(ix.check(), "the generator must build valid indexes (m={m})");
            }
            checked += check_index(&mut rng, &ix);
            for _ in 0..4 {
                let c = corrupt(&mut rng, ix.clone());
                checked += check_index(&mut rng, &c);
            }
        }
    }
    assert!(checked > 100_000);
}

/// On a valid index, `entity` finds every key, and `anc_find` agrees with a scan of the
/// ancestor ids.
#[test]
fn valid_index_finds_its_keys() {
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    for m in [1usize, 2, 5, 17, 64] {
        let ix = valid_index(&mut rng, m);
        assert!(ix.check());
        for i in 0..ix.has_data.len() {
            let (a, b) = (ix.starts[i] as usize, ix.starts[i + 1] as usize);
            let k = &ix.keys[a..b].to_vec();
            assert_eq!(turbo::find(&ix, k, 0, k.len()), Some(i as u32));
            let want = if ix.has_data[i] { Some(i as u32) } else { None };
            assert_eq!(turbo::entity(&ix, k, 0, k.len()), want);
            for id in 0..ix.has_data.len() {
                let (lo, hi) = (ix.anc_start[id] as usize, ix.anc_start[id + 1] as usize);
                let expect = ix.ancs[lo..hi].contains(&(i as u32));
                assert_eq!(turbo::anc_find(&ix, id as u32, k, 0, k.len()), expect);
            }
        }
    }
}
