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

//! Heap memory of validation: cedar-policy's `Validator` against what `cedarc` does at
//! compile time, on the cases of the benchmark (`cedarx-integration/examples/bench.rs`, the same
//! fixtures, tasks and requests).
//!
//!     cargo run --release --example validate_memory
//!
//! A counting global allocator over `System` (the pattern of `cedarx-integration/examples/memory.rs`,
//! without the allocation counts) keeps the live heap bytes and their high-water mark. Both
//! sides run in this process under that allocator, so the numbers are comparable; the
//! `cedarc` tool itself runs under jemalloc, and its process RSS is not measured here.
//! Each measurement runs once before the measured run, so that lazily initialized statics
//! are not counted, and the live heap after dropping what it built is checked to be back
//! to its value before (`residual`, the largest difference of the case).
//!
//! Per case (`c_` is cedar-policy, `v_` is cedarx, as in `memory.rs`):
//!
//! - `c_validator_live`, `c_validator_peak`: `Validator::new(schema)`, from a clone of the
//!   parsed schema (the clone is made before the measurement); the live heap of the
//!   `Validator` and the high-water mark while it is built.
//! - `c_validate_peak`: `Validator::validate(&policies, ValidationMode::Strict)` on that
//!   `Validator` (the mode of cedar-benchmarking and of `bench.rs`), the high-water mark
//!   above the live heap before the call, the result dropped.
//! - `v_input_live`, `v_input_peak`: what the `cedarc` tool does before it compiles:
//!   `decode_pb` (cedar-policy's `Schema` and `PolicySet` from the protobuf) and `from_ast`
//!   (the conversion to the kernel's types); the live heap of the `Input` and the
//!   high-water mark while it is built. The protobuf bytes are allocated before the
//!   measurement and not counted.
//! - `v_compile_peak`: `compile_policy_set_encoded` for the full program on that `Input`
//!   (validation, typing, the compilation to the compiled policy set), the high-water mark above
//!   the live heap before the call, the compiled policy set dropped; `v_artifact_bytes` is its
//!   size.
//! - `v_total_peak`: the two steps above, from the protobuf bytes to the compiled policy set, as
//!   one measurement (`cedarc --full`, less reading the file).
//! - `v_schema_live`, `v_schema_peak`: `compile_schema` on the kernel's schema, as
//!   `cedarc --schema` does; the live heap of the compiled schema and the high-water mark.
//!
//! `cedarc` also types the policies and compiles them, which `Validator::validate` does not;
//! `v_compile_peak` is not the memory of validation alone. `VALMEM_JSON=<file>` writes one
//! JSON object per case; `BENCH_CASES=a,b` runs only those cases.
//! `cedarx/scripts/memory_table.py` runs it and renders the table.

use cedarx_integration::fixture;

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use cedar_policy::{ValidationMode, Validator};
use cedarc::{compile_policy_set_encoded, compile_schema, decode_pb, from_ast, metadata};
use cedarc_kernel::bytecode::Kind;
use cedarx::cedar::validation_request;

struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

fn grew(n: usize) {
    let live = LIVE.fetch_add(n, Relaxed) + n;
    PEAK.fetch_max(live, Relaxed);
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if !p.is_null() {
            grew(l.size());
        }
        p
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(l) };
        if !p.is_null() {
            grew(l.size());
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) };
        LIVE.fetch_sub(l.size(), Relaxed);
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
        let q = unsafe { System.realloc(p, l, new) };
        if !q.is_null() {
            if new >= l.size() {
                grew(new - l.size());
            } else {
                LIVE.fetch_sub(l.size() - new, Relaxed);
            }
        }
        q
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// The live heap at the start of a measurement; the high-water mark is reset to it.
#[derive(Clone, Copy)]
struct Mark(usize);

fn mark() -> Mark {
    let live = LIVE.load(Relaxed);
    PEAK.store(live, Relaxed);
    Mark(live)
}

/// Live bytes and high-water mark since `m`.
#[derive(Clone, Copy)]
struct Delta {
    live: i64,
    peak: usize,
}

fn since(m: Mark) -> Delta {
    Delta {
        live: LIVE.load(Relaxed) as i64 - m.0 as i64,
        peak: PEAK.load(Relaxed) - m.0,
    }
}

/// The largest live-heap difference after dropping what a measurement built.
static RESIDUAL: AtomicUsize = AtomicUsize::new(0);

fn residual(m: Mark) {
    let d = (LIVE.load(Relaxed) as i64 - m.0 as i64).unsigned_abs() as usize;
    RESIDUAL.fetch_max(d, Relaxed);
}

/// The live heap and high-water mark of building `f()` and keeping it, after one unmeasured run.
fn built<T>(f: impl Fn() -> T) -> Delta {
    drop(black_box(f()));
    let m = mark();
    let v = black_box(f());
    let d = since(m);
    drop(v);
    residual(m);
    d
}

/// The high-water mark of `f()`, whose result is dropped, after one unmeasured run.
fn peak_of<T>(f: impl Fn() -> T) -> usize {
    drop(black_box(f()));
    let m = mark();
    drop(black_box(f()));
    let d = since(m);
    residual(m);
    d.peak
}

/// The allocator counts a known allocation, and the live heap is back after it is dropped.
fn selftest() {
    let m = mark();
    let v: Vec<u8> = Vec::with_capacity(1 << 20);
    let b = Box::new([7u64; 1000]);
    black_box((&v, &b));
    let d = since(m);
    assert_eq!(d.live, (1 << 20) + 8000, "live bytes of a known allocation");
    assert_eq!(d.peak, (1 << 20) + 8000, "high-water mark");
    drop((v, b));
    assert_eq!(since(m).live, 0, "after the drop");
    println!("selftest: ok");
}

fn main() {
    selftest();
    let mut cases = Vec::new();
    let mut skipped: Vec<(String, String)> = Vec::new();
    for r in fixture::bench_cases(10_000) {
        match r {
            Ok(f) if f.requests.is_empty() => {
                skipped.push((f.name, "no request conforms to the schema".into()))
            }
            Ok(f) => cases.push(f),
            Err(e) => skipped.push(e),
        }
    }
    if let Ok(only) = std::env::var("BENCH_CASES") {
        let only: Vec<&str> = only.split(',').collect();
        cases.retain(|c| only.contains(&c.name.as_str()));
    }
    let mut json = std::env::var_os("VALMEM_JSON").map(|p| std::fs::File::create(p).unwrap());
    println!(
        "{:<36} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
        "case", "Validator", "peak", "validate", "input", "compile", "total", "schema"
    );
    for c in &cases {
        let pb = match validation_request(&c.schema, &c.policies) {
            Ok(b) => b,
            Err(e) => {
                skipped.push((c.name.clone(), e.to_string()));
                continue;
            }
        };
        // The same input the `cedarc` tool reads; a case that `cedarc` rejects is skipped.
        let input = match decode_pb(&pb).and_then(|(s, p)| from_ast(&p, &s)) {
            Ok(i) => i,
            Err(e) => {
                skipped.push((
                    c.name.clone(),
                    e.to_string().lines().next().unwrap_or("").to_string(),
                ));
                continue;
            }
        };
        let md = metadata(&pb, &input.schema, Vec::new());
        let artifact = match compile_policy_set_encoded(&input, Kind::Full, &md) {
            Ok(a) => a,
            Err(e) => {
                skipped.push((
                    c.name.clone(),
                    e.to_string().lines().next().unwrap_or("").to_string(),
                ));
                continue;
            }
        };
        let artifact_bytes = artifact.len();
        drop(artifact);
        let schema = c.schema.clone();
        let validator_built = built(|| Validator::new(schema.clone()));
        let validator = Validator::new(c.schema.clone());
        let c_validate = peak_of(|| validator.validate(&c.policies, ValidationMode::Strict));
        drop(validator);
        let input_built = built(|| decode_pb(&pb).and_then(|(s, p)| from_ast(&p, &s)).unwrap());
        let v_compile = peak_of(|| compile_policy_set_encoded(&input, Kind::Full, &md).unwrap());
        let v_total = peak_of(|| {
            let i = decode_pb(&pb).and_then(|(s, p)| from_ast(&p, &s)).unwrap();
            let md = metadata(&pb, &i.schema, Vec::new());
            compile_policy_set_encoded(&i, Kind::Full, &md).unwrap()
        });
        let schema_built = built(|| compile_schema(&input.schema).unwrap());
        let res = RESIDUAL.swap(0, Relaxed);
        println!(
            "{:<36} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10} {:>10}",
            c.name,
            validator_built.live,
            validator_built.peak,
            c_validate,
            input_built.live,
            v_compile,
            v_total,
            schema_built.live
        );
        if let Some(j) = json.as_mut() {
            writeln!(
                j,
                "{{\"case\":{:?},\"policies\":{},\"c_validator_live\":{},\"c_validator_peak\":{},\"c_validate_peak\":{},\"v_input_live\":{},\"v_input_peak\":{},\"v_compile_peak\":{},\"v_total_peak\":{},\"v_artifact_bytes\":{},\"v_schema_live\":{},\"v_schema_peak\":{},\"residual\":{}}}",
                c.name,
                c.policies.policies().count(),
                validator_built.live,
                validator_built.peak,
                c_validate,
                input_built.live,
                input_built.peak,
                v_compile,
                v_total,
                artifact_bytes,
                schema_built.live,
                schema_built.peak,
                res
            )
            .unwrap();
        }
    }
    for (n, why) in &skipped {
        println!("skipped {n}: {why}");
    }
}
