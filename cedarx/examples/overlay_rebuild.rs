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

//! The time of `UncheckedStore::new` on k = 1, 2 and 100 entities with one parent
//! each, the rebuild floor that the entity overlay (`docs/ENTITY_OVERLAY_DESIGN.md` §1) is compared
//! with.
//!
//!     cargo run --release --features internals --example overlay_rebuild [-- <rounds> [ms per round]]
//!
//! Prints the minimum over the rounds of the mean time per call, in ns. Entities have one
//! attribute, so the build also packs a record. The parents are `Group::"g<i % 8>"`, which are
//! not entities of the store.

use std::hint::black_box;
use std::time::{Duration, Instant};

use cedarx::{Entity, EntityUid, UncheckedStore, Value};

fn entities(n: usize) -> Vec<Entity> {
    (0..n)
        .map(|i| {
            let mut e = Entity::new(EntityUid::parse_type("User", format!("u{i}")));
            e.attrs.insert("n".to_string(), Value::Long(i as i64));
            e.parents
                .push(EntityUid::parse_type("Group", format!("g{}", i % 8)));
            e
        })
        .collect()
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let rounds: usize = args.first().and_then(|s| s.parse().ok()).unwrap_or(15);
    let ms: u64 = args.get(1).and_then(|s| s.parse().ok()).unwrap_or(100);
    for k in [1usize, 2, 100] {
        let es = entities(k);
        let mut best = f64::MAX;
        for _ in 0..rounds {
            let (mut calls, start) = (0u64, Instant::now());
            while start.elapsed() < Duration::from_millis(ms) {
                for _ in 0..16 {
                    let s = UncheckedStore::new(black_box(es.iter().cloned())).unwrap();
                    black_box(&s);
                }
                calls += 16;
            }
            best = best.min(start.elapsed().as_nanos() as f64 / calls as f64);
        }
        println!("k={k:<4} UncheckedStore::new {best:.0} ns (includes cloning the {k} entities)");
    }
}
