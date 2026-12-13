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

//! `UncheckedStore::from_json` and `UncheckedStore::from_protobuf` on malformed input: truncations
//! and seeded byte mutations of valid files. The loaders must return a store or an error, never
//! panic. `Store::from_json` and `Store::from_protobuf` call them first, so this covers their
//! parsing. No result is compared; `proto_spec.rs` and `ext_parsers.rs` check what the loaders
//! accept.

use cedar_policy::Entities;
use cedar_policy::proto::traits::Protobuf;
use cedarx::UncheckedStore;
use serde_json::json;

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
}

fn corpus() -> Vec<serde_json::Value> {
    let ext = |f: &str, a: &str| json!({"__extn": {"fn": f, "arg": a}});
    vec![
        json!([]),
        json!([{"uid": {"type": "A", "id": "a"}, "attrs": {}, "parents": []}]),
        json!([
            {"uid": {"type": "N::User", "id": "é\u{1F600}"},
             "attrs": {
                "b": true, "n": -7, "s": "x\ny", "set": [1, [2, 3], {"k": "v"}],
                "rec": {"a": {"b": {"c": 1}}},
                "e": {"__entity": {"type": "N::Group", "id": "g"}},
                "d": ext("decimal", "1.2300"), "ip": ext("ip", "10.0.0.1/24"),
                "t": ext("datetime", "1970-01-01"), "u": ext("duration", "-5ms"),
             },
             "parents": [{"type": "N::Group", "id": "g"}, {"type": "N::Group", "id": "h"}],
             "tags": {"t1": 1, "t2": "two"}},
            {"uid": {"type": "N::Group", "id": "g"}, "attrs": {}, "parents": [{"type": "N::Group", "id": "h"}]},
            {"uid": {"type": "N::Group", "id": "h"}, "attrs": {}, "parents": []},
        ]),
    ]
}

/// A mutation of `b`: a prefix, or some bytes changed, deleted, inserted or duplicated.
fn mutate(r: &mut Rng, b: &[u8]) -> Vec<u8> {
    let mut v = b.to_vec();
    if v.is_empty() {
        return vec![r.next() as u8];
    }
    if r.below(8) == 0 {
        v.truncate(r.below(v.len()));
        return v;
    }
    for _ in 0..1 + r.below(3) {
        let i = r.below(v.len().max(1));
        match r.below(5) {
            0 if !v.is_empty() => v[i] = r.next() as u8,
            1 if !v.is_empty() => v[i] ^= 1 << r.below(8),
            2 if !v.is_empty() => {
                v.remove(i);
            }
            3 => v.insert(i, r.next() as u8),
            _ if !v.is_empty() => {
                let n = (1 + r.below(8)).min(v.len() - i);
                let d = v[i..i + n].to_vec();
                v.splice(i..i, d);
            }
            _ => {}
        }
    }
    v
}

const ROUNDS: usize = 2000;

#[test]
fn from_json_does_not_panic() {
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    for doc in corpus() {
        let b = serde_json::to_vec(&doc).unwrap();
        assert!(UncheckedStore::from_json(std::str::from_utf8(&b).unwrap()).is_ok());
        for _ in 0..ROUNDS {
            let m = String::from_utf8_lossy(&mutate(&mut r, &b)).into_owned();
            let _ = UncheckedStore::from_json(&m);
        }
        for n in 0..b.len() {
            let _ = UncheckedStore::from_json(&String::from_utf8_lossy(&b[..n]));
        }
    }
}

#[test]
fn from_protobuf_does_not_panic() {
    let mut r = Rng(0xD1B5_4A32_D192_ED03);
    for doc in corpus() {
        let b = Entities::from_json_value(doc, None)
            .unwrap()
            .encode()
            .unwrap();
        assert!(UncheckedStore::from_protobuf(&b).is_ok());
        for _ in 0..ROUNDS {
            let _ = UncheckedStore::from_protobuf(&mutate(&mut r, &b));
        }
        for n in 0..b.len() {
            let _ = UncheckedStore::from_protobuf(&b[..n]);
        }
    }
}
