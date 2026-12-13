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

//! Differential test of `cedarx_kernel::turbo::memo` against the kernel's lookups: whatever a
//! memo answers (from a slot, from a search, the first lookups of a run, the principal's and the
//! resource's slots) is what `SortedIndex::entity` and `SortedIndex::is_ancestor` return on the
//! same key bytes, on random runs. The addresses are of the four segments; the literal and
//! working segments change between lookups at the same address (a caught error reuses the
//! working arena's addresses), and some addresses read outside their segment.
//!
//! The memo is proved in Verus to return `spec_entity` and `spec_anc_find` of the key bytes it is
//! given, with the invariant of the epoch and the slots (`kernel/src/turbo/memo.rs`); this test
//! checks that statement on the compiled code.

use cedarx_kernel::index::{fingerprint, key_cmp};
use cedarx_kernel::turbo::memo::{Memo, new_memo};
use cedarx_kernel::{Entities, SEG_SHIFT, SortedIndex, uid_key};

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
}

/// The key bytes of a UID: `[u32 tlen][ty][u32 elen][eid]`.
fn key(ty: &[u8], eid: &[u8]) -> Vec<u8> {
    let mut k = (ty.len() as u32).to_le_bytes().to_vec();
    k.extend_from_slice(ty);
    k.extend_from_slice(&(eid.len() as u32).to_le_bytes());
    k.extend_from_slice(eid);
    k
}

/// The value bytes of a UID: the tag, then the key bytes.
fn uid_value(k: &[u8]) -> Vec<u8> {
    let mut v = vec![3u8];
    v.extend_from_slice(k);
    v
}

/// A sorted index of the `keys`, with random entity flags and ancestor lists.
fn index_of(rng: &mut Rng, mut keys: Vec<Vec<u8>>) -> SortedIndex {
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
        ix.attrs.push(0);
        ix.tags.push(0);
    }
    ix.anc_start.push(0);
    for _ in 0..m {
        let mut ids: Vec<u32> = (0..rng.below(m.min(5) + 1))
            .map(|_| rng.below(m) as u32)
            .collect();
        ids.sort();
        ids.dedup();
        ix.ancs.extend(ids);
        ix.anc_start.push(ix.ancs.len() as u32);
    }
    ix
}

fn random_keys(rng: &mut Rng, m: usize) -> Vec<Vec<u8>> {
    let tys: [&[u8]; 3] = [b"User", b"Group", b"A::B"];
    (0..m)
        .map(|i| {
            let eid = format!("e{}", rng.below(m * 2 + 1) + i % 2);
            key(tys[rng.below(3)], eid.as_bytes())
        })
        .collect()
}

/// A segment with UIDs of `keys` at random offsets, some of them overwritten by other bytes;
/// returns the segment and the offsets of the UIDs.
fn segment(rng: &mut Rng, keys: &[Vec<u8>], max: usize, foreign: bool) -> (Vec<u8>, Vec<usize>) {
    let mut s = Vec::new();
    let mut at = Vec::new();
    let count = 1 + rng.below(max);
    for _ in 0..count {
        for _ in 0..rng.below(7) {
            s.push(rng.next() as u8);
        }
        at.push(s.len());
        let k = if foreign || rng.below(8) == 0 {
            // A UID that is not in the index.
            key(b"Other", format!("x{}", rng.below(5)).as_bytes())
        } else {
            keys[rng.below(keys.len())].clone()
        };
        s.extend_from_slice(&uid_value(&k));
    }
    // Some offsets read garbage, or run past the end.
    at.push(s.len().saturating_sub(3));
    at.push(s.len() + 2);
    at.push(0);
    (s, at)
}

/// A segment with four UIDs at the offsets 0, 40, 80 and 120: the first four keys, or, if
/// `foreign`, the same keys with the last byte changed, which are not in the index.
fn layout(keys: &[Vec<u8>], foreign: bool) -> (Vec<u8>, Vec<usize>) {
    let mut s = Vec::new();
    let mut at = Vec::new();
    for i in 0..4 {
        at.push(s.len());
        let mut k = keys[i % keys.len()].clone();
        if foreign {
            *k.last_mut().unwrap() = b'~';
        }
        s.extend_from_slice(&uid_value(&k));
        s.resize(40 * (i + 1), 0);
    }
    (s, at)
}

fn addr(seg: u32, off: usize) -> u32 {
    seg << SEG_SHIFT | off as u32
}

#[test]
fn memo_equals_kernel_lookups() {
    let mut rng = Rng(0x2545_F491_4F6C_DD1D);
    let mut memo = new_memo();
    let mut checked = 0usize;
    let mut hits_possible = 0usize;
    for round in 0..600 {
        let m = 1 + rng.below(12);
        let keys = random_keys(&mut rng, m);
        let ix = index_of(&mut rng, keys.clone());
        let (st, st_at) = segment(&mut rng, &keys, 8, false);
        let (rq, rq_at) = segment(&mut rng, &keys, 6, false);
        let (mut li, mut li_at) = segment(&mut rng, &keys, 4, false);
        let (mut wk, mut wk_at) = segment(&mut rng, &keys, 4, false);
        let pick =
            |rng: &mut Rng, st_at: &[usize], rq_at: &[usize], li_at: &[usize], wk_at: &[usize]| {
                let seg = rng.below(4) as u32;
                let at = [st_at, rq_at, li_at, wk_at][seg as usize];
                addr(seg, at[rng.below(at.len())])
            };
        // The principal and the resource are sometimes the same address, or addresses that
        // are not memoizable.
        let p = pick(&mut rng, &st_at, &rq_at, &li_at, &wk_at);
        let r = if rng.below(5) == 0 {
            p
        } else {
            pick(&mut rng, &st_at, &rq_at, &li_at, &wk_at)
        };
        memo.begin(p, r);
        for step in 0..60 {
            if step % 17 == 16 {
                // A caught error clears the working arena and the program writes it again.
                (wk, wk_at) = segment(&mut rng, &keys, 4, false);
            }
            if step % 29 == 28 {
                // Another program's literals.
                (li, li_at) = segment(&mut rng, &keys, 4, false);
            }
            let a = match rng.below(4) {
                0 => p,
                1 => r,
                _ => pick(&mut rng, &st_at, &rq_at, &li_at, &wk_at),
            };
            let s = match a >> SEG_SHIFT {
                0 => &st,
                1 => &rq,
                2 => &li,
                _ => &wk,
            };
            let (o, n) = uid_key(s, (a & 0x3FFF_FFFF) as usize);
            let want = ix.entity(a, s, o, n);
            let got = memo.entity(&ix, &st, &rq, a, s, o, n);
            assert_eq!(got, want, "entity round={round} step={step} a={a:#x}");
            let id = if rng.below(8) == 0 {
                rng.below(m + 3) as u32
            } else {
                want.unwrap_or(rng.below(m) as u32)
            };
            let b = pick(&mut rng, &st_at, &rq_at, &li_at, &wk_at);
            let sb = match b >> SEG_SHIFT {
                0 => &st,
                1 => &rq,
                2 => &li,
                _ => &wk,
            };
            let (ob, nb) = uid_key(sb, (b & 0x3FFF_FFFF) as usize);
            let want = ix.is_ancestor(id, sb, ob, nb);
            let got = memo.is_ancestor(&ix, &st, &rq, id, b, sb, ob, nb);
            assert_eq!(
                got, want,
                "is_ancestor round={round} step={step} b={b:#x} id={id}"
            );
            checked += 2;
            hits_possible += (a >> SEG_SHIFT <= 1) as usize + (b >> SEG_SHIFT <= 1) as usize;
        }
    }
    assert!(checked >= 70_000);
    assert!(
        hits_possible > 20_000,
        "the test must use memoizable addresses"
    );
}

/// One run with many lookups of a few UIDs (so that slots are hit), then another run with another
/// request and the same addresses: nothing of the first run is used.
#[test]
fn memo_does_not_keep_a_run() {
    let mut rng = Rng(0xD1B5_4A32_D192_ED03);
    let keys = random_keys(&mut rng, 6);
    let ix = index_of(&mut rng, keys.clone());
    let mut memo: Memo = new_memo();
    for _ in 0..200 {
        let (st, st_at) = segment(&mut rng, &keys, 3, false);
        let (rq, rq_at) = segment(&mut rng, &keys, 3, false);
        memo.begin(addr(1, rq_at[0]), addr(0, st_at[0]));
        for _ in 0..40 {
            let (seg, at) = if rng.below(2) == 0 {
                (0, &st_at)
            } else {
                (1, &rq_at)
            };
            let a = addr(seg, at[rng.below(at.len())]);
            let s = if seg == 0 { &st } else { &rq };
            let (o, n) = uid_key(s, (a & 0x3FFF_FFFF) as usize);
            assert_eq!(
                memo.entity(&ix, &st, &rq, a, s, o, n),
                ix.entity(a, s, o, n)
            );
            let id = rng.below(7) as u32;
            assert_eq!(
                memo.is_ancestor(&ix, &st, &rq, id, a, s, o, n),
                ix.is_ancestor(id, s, o, n)
            );
        }
    }
}

/// `begin` 2^32 times: the epoch wraps once and no entry of before the wrap is valid.
#[test]
#[cfg_attr(debug_assertions, ignore = "4 billion calls: run with --release")]
fn memo_epoch_wraps() {
    let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
    let keys = random_keys(&mut rng, 6);
    let ix = index_of(&mut rng, keys.clone());
    let mut memo = new_memo();
    let check = |memo: &mut Memo, rng: &mut Rng, foreign: bool| {
        let (st, st_at) = layout(&keys, foreign);
        let (rq, rq_at) = layout(&keys, foreign);
        memo.begin(addr(1, rq_at[0]), addr(0, st_at[0]));
        for _ in 0..60 {
            let (seg, at) = if rng.below(2) == 0 {
                (0, &st_at)
            } else {
                (1, &rq_at)
            };
            let a = addr(seg, at[rng.below(at.len())]);
            let s = if seg == 0 { &st } else { &rq };
            let (o, n) = uid_key(s, (a & 0x3FFF_FFFF) as usize);
            assert_eq!(
                memo.entity(&ix, &st, &rq, a, s, o, n),
                ix.entity(a, s, o, n)
            );
            let id = rng.below(7) as u32;
            assert_eq!(
                memo.is_ancestor(&ix, &st, &rq, id, a, s, o, n),
                ix.is_ancestor(id, s, o, n)
            );
        }
    };
    // The last of four runs fills slots with epoch 5. `begin` then runs u32::MAX - 1 times, so
    // the epoch passes the wrap and the next run has epoch 5 again. Its UIDs are not in the
    // index: a slot of the first run that survived the wrap would answer `Some`.
    for _ in 0..4 {
        check(&mut memo, &mut rng, false);
    }
    for _ in 0..u32::MAX - 1 {
        memo.begin(0, 0);
    }
    check(&mut memo, &mut rng, true);
}
