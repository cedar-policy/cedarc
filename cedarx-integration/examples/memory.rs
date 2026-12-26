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

//! Memory: cedarx against cedar-policy, on the cases of the benchmark
//! (`examples/bench.rs`, the same fixtures, tasks and requests).
//!
//!     cargo run --release --example memory
//!
//! A counting global allocator (over `System`) keeps the live heap bytes, their
//! high-water mark, and the number and the bytes of the allocations
//! (`alloc`, `alloc_zeroed` and `realloc`; a `realloc` counts as one allocation
//! of its new size). It is the allocator of this example only, so the timing
//! benchmark (`bench`, its own binary) runs on `System` unchanged.
//!
//! Per case:
//!
//! - **Load** (`*_live`, `*_peak`, `*_allocs`, `*_rss_kb`): load a structure
//!   from bytes that are already in memory: the inputs are allocated before the
//!   measurement and are not counted (their sizes are the `*_bytes` fields).
//!   `_live` is the live heap after the load, the structure alive, less the
//!   live heap before; `_peak` the high-water mark during the load above the
//!   live heap before; `_allocs` the number of allocations. Each load runs once
//!   before the measured one, so that lazily initialized statics are not
//!   counted, and the live heap after dropping the structure is checked to be
//!   back to its value before (`residual`, the largest difference of the case).
//!   `_rss_kb` is the change of `VmRSS` (`/proc/self/status`) across the
//!   measured load, after `malloc_trim(0)`: page-grained, and only meaningful
//!   for loads of hundreds of KB.
//! - **Authorization** (`<path>_allocs`, `_bytes`, `_peak`, `_peak1`,
//!   `_state`): two passes over the case's requests on the loaded policies and
//!   store, the requests packed beforehand (as in the per-request table of
//!   `bench`). The first pass starts from the loaded state and creates the
//!   per-thread state (a `Vm`, a reused `Response`, a `UncheckedSession`, an
//!   `Authorizer`); `_peak1` is its high-water mark above the loaded state and
//!   `_state` the live bytes it leaves (the per-thread state). The second pass
//!   is the steady state: `_allocs` and `_bytes` per request, and `_peak` its
//!   high-water mark above its start.
//! - **Request** (`c_req_*`, `c_req_schema_*`, `v_pack_*`): mean over the
//!   requests of the live bytes of one request and of what building it
//!   allocates: `cedar_policy::Request::new` on clones of the parts (the call
//!   the loading table of `bench` times; the clones share their heap parts
//!   through `Arc`s), with no schema and with the schema, against
//!   `LoadedRequest::new` on a `cedarx::Request`.
//!
//! `MEM_JSON=<file>` writes one JSON object per case; `BENCH_CASES=a,b` runs
//! only those cases. `scripts/memory_table.py` runs it and renders the table.

use cedarx_integration::{compile_schema_bytes, fixture};

use std::alloc::{GlobalAlloc, Layout, System};
use std::hint::black_box;
use std::io::Write;
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering::Relaxed};

use cedar_policy::proto::traits::Protobuf;
use cedarx::{
    CompiledSchema, Decision, LoadedRequest, PolicySet, Response, UncheckedPolicySet,
    UncheckedSession, UncheckedStore, Vm, cedar, kind,
};

use fixture::Fixture as Case;

struct Counting;

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);
static ALLOCS: AtomicUsize = AtomicUsize::new(0);
static BYTES: AtomicUsize = AtomicUsize::new(0);

fn grew(n: usize) {
    let live = LIVE.fetch_add(n, Relaxed) + n;
    PEAK.fetch_max(live, Relaxed);
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if !p.is_null() {
            ALLOCS.fetch_add(1, Relaxed);
            BYTES.fetch_add(l.size(), Relaxed);
            grew(l.size());
        }
        p
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(l) };
        if !p.is_null() {
            ALLOCS.fetch_add(1, Relaxed);
            BYTES.fetch_add(l.size(), Relaxed);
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
            ALLOCS.fetch_add(1, Relaxed);
            BYTES.fetch_add(new, Relaxed);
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

/// The counters at the start of a measurement; the high-water mark is reset
/// to the live bytes.
#[derive(Clone, Copy)]
struct Mark {
    live: usize,
    allocs: usize,
    bytes: usize,
}

fn mark() -> Mark {
    let live = LIVE.load(Relaxed);
    PEAK.store(live, Relaxed);
    Mark {
        live,
        allocs: ALLOCS.load(Relaxed),
        bytes: BYTES.load(Relaxed),
    }
}

/// Live bytes, high-water mark, allocations and allocated bytes since `m`.
#[derive(Clone, Copy, Default)]
struct Delta {
    live: i64,
    peak: usize,
    allocs: usize,
    bytes: usize,
}

fn since(m: Mark) -> Delta {
    Delta {
        live: LIVE.load(Relaxed) as i64 - m.live as i64,
        peak: PEAK.load(Relaxed) - m.live,
        allocs: ALLOCS.load(Relaxed) - m.allocs,
        bytes: BYTES.load(Relaxed) - m.bytes,
    }
}

fn rss_kb() -> i64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    let l = s.lines().find(|l| l.starts_with("VmRSS:")).unwrap();
    l.split_whitespace().nth(1).unwrap().parse().unwrap()
}

fn trim() {
    unsafe { libc::malloc_trim(0) };
}

/// The largest live-heap difference after dropping what a measurement built.
static RESIDUAL: AtomicUsize = AtomicUsize::new(0);

fn residual(m: Mark) {
    let d = (LIVE.load(Relaxed) as i64 - m.live as i64).unsigned_abs() as usize;
    RESIDUAL.fetch_max(d, Relaxed);
}

/// One load: see the module comment.
#[derive(Default)]
struct Load {
    live: i64,
    peak: usize,
    allocs: usize,
    rss_kb: i64,
}

fn load<T>(f: impl Fn() -> T) -> Load {
    drop(black_box(f()));
    trim();
    let r0 = rss_kb();
    let m = mark();
    let v = black_box(f());
    let d = since(m);
    let r1 = rss_kb();
    drop(v);
    residual(m);
    Load {
        live: d.live,
        peak: d.peak,
        allocs: d.allocs,
        rss_kb: r1 - r0,
    }
}

/// Authorization on loaded data: see the module comment.
struct Authz {
    allocs: f64,
    bytes: f64,
    peak: usize,
    peak1: usize,
    state: i64,
}

fn authz<S>(n: usize, setup: impl FnOnce() -> S, mut call: impl FnMut(&mut S, usize)) -> Authz {
    let m0 = mark();
    let mut st = setup();
    for i in 0..n {
        call(&mut st, i);
    }
    let d1 = since(m0);
    let m2 = mark();
    for i in 0..n {
        call(&mut st, i);
    }
    let d2 = since(m2);
    drop(st);
    residual(m0);
    Authz {
        allocs: d2.allocs as f64 / n as f64,
        bytes: d2.bytes as f64 / n as f64,
        peak: d2.peak,
        peak1: d1.peak,
        state: d1.live,
    }
}

/// Mean, over `n` builds, of the live bytes of what `f(i)` returns, of the
/// allocations and of the allocated bytes.
fn per_request<T>(n: usize, mut f: impl FnMut(usize) -> T) -> (f64, f64, f64) {
    drop(black_box(f(0)));
    let (mut live, mut allocs, mut bytes) = (0i64, 0usize, 0usize);
    for i in 0..n {
        let m = mark();
        let v = black_box(f(i));
        let d = since(m);
        drop(v);
        residual(m);
        live += d.live;
        allocs += d.allocs;
        bytes += d.bytes;
    }
    let n = n as f64;
    (live as f64 / n, allocs as f64 / n, bytes as f64 / n)
}

/// The allocator counts a known allocation, and the live heap is back after
/// it is dropped.
fn selftest() {
    let m = mark();
    let v: Vec<u8> = Vec::with_capacity(1 << 20);
    let b = Box::new([7u64; 1000]);
    black_box((&v, &b));
    let d = since(m);
    assert_eq!(d.live, (1 << 20) + 8000, "live bytes of a known allocation");
    assert_eq!(d.allocs, 2, "allocations");
    assert_eq!(d.bytes, (1 << 20) + 8000, "allocated bytes");
    assert_eq!(d.peak, (1 << 20) + 8000, "high-water mark");
    let mut w = v;
    w.extend_from_slice(&[1u8; 16]);
    w.shrink_to_fit();
    black_box(&w);
    assert_eq!(since(m).live, 16 + 8000, "after a shrinking realloc");
    drop((w, b));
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
    let mut json = std::env::var_os("MEM_JSON").map(|p| std::fs::File::create(p).unwrap());
    println!(
        "{:<36} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9} {:>8} {:>8}",
        "case", "pol text", "pol pb", "full", "ent json", "ent pb", "store", "B/req c", "B/req v"
    );
    for c in &cases {
        let compiled = c
            .artifacts()
            .and_then(|(f, d)| Ok((f, d, compile_schema_bytes(&c.schema)?)));
        let (bytes, dbytes, cesc) = match compiled {
            Ok(b) => b,
            Err(e) => {
                let first = e.to_string().lines().next().unwrap_or("").to_string();
                skipped.push((c.name.clone(), first));
                continue;
            }
        };
        RESIDUAL.store(0, Relaxed);
        let row = measure(c, &bytes, &dbytes, &cesc);
        println!(
            "{:<36} {:>9} {:>9} {:>9} {:>9} {:>9} {:>9} {:>8.0} {:>8.0}",
            c.name,
            row.get("c_pol_text_live"),
            row.get("c_pol_proto_live"),
            row.get("v_full_live"),
            row.get("c_ent_json_live"),
            row.get("c_ent_proto_live"),
            row.get("v_ent_proto_live"),
            row.getf("cedar_bytes"),
            row.getf("full_bytes"),
        );
        if let Some(j) = json.as_mut() {
            writeln!(j, "{}", row.json()).unwrap();
        }
    }
    println!("bytes; B/req: allocated per request, cedar-policy and cedarx full");
    for (n, why) in &skipped {
        println!("skipped {n}: {why}");
    }
}

/// The fields of a row, in order.
struct Row(Vec<(String, String)>);

impl Row {
    fn put(&mut self, k: &str, v: impl std::fmt::Display) {
        self.0.push((k.to_string(), v.to_string()));
    }
    fn load(&mut self, k: &str, l: Load) {
        self.put(&format!("{k}_live"), l.live);
        self.put(&format!("{k}_peak"), l.peak);
        self.put(&format!("{k}_allocs"), l.allocs);
        self.put(&format!("{k}_rss_kb"), l.rss_kb);
    }
    fn authz(&mut self, k: &str, a: Authz) {
        self.put(&format!("{k}_allocs"), format!("{:.3}", a.allocs));
        self.put(&format!("{k}_bytes"), format!("{:.1}", a.bytes));
        self.put(&format!("{k}_peak"), a.peak);
        self.put(&format!("{k}_peak1"), a.peak1);
        self.put(&format!("{k}_state"), a.state);
    }
    fn request(&mut self, k: &str, (live, allocs, bytes): (f64, f64, f64)) {
        self.put(&format!("{k}_live"), format!("{live:.1}"));
        self.put(&format!("{k}_allocs"), format!("{allocs:.2}"));
        self.put(&format!("{k}_bytes"), format!("{bytes:.1}"));
    }
    fn get(&self, k: &str) -> &str {
        &self.0.iter().find(|(a, _)| a == k).unwrap().1
    }
    fn getf(&self, k: &str) -> f64 {
        self.get(k).parse().unwrap()
    }
    fn json(&self) -> String {
        let fields: Vec<String> = self.0.iter().map(|(k, v)| format!("{k:?}:{v}")).collect();
        format!("{{{}}}", fields.join(","))
    }
}

fn measure(c: &Case, artifact: &[u8], dartifact: &[u8], cesc: &[u8]) -> Row {
    let ptext = c.policies.to_string();
    let pproto = <cedar_policy::PolicySet as Protobuf>::encode(&c.policies).unwrap();
    let mut ebuf = Vec::new();
    c.entities.write_to_json(&mut ebuf).unwrap();
    let etext = String::from_utf8(ebuf).unwrap();
    let eproto = c.entities.encode().unwrap();
    let sproto = <cedar_policy::Schema as Protobuf>::encode(&c.schema).unwrap();
    let parts: Vec<_> = c
        .requests
        .iter()
        .map(|r| {
            (
                r.principal().unwrap().clone(),
                r.action().unwrap().clone(),
                r.resource().unwrap().clone(),
                r.context().unwrap().clone(),
            )
        })
        .collect();
    let reqs: Vec<cedarx::Request> = c
        .requests
        .iter()
        .map(|r| cedar::request(r).unwrap())
        .collect();
    let n = reqs.len();

    let mut row = Row(Vec::new());
    row.put("case", format!("{:?}", c.name));
    row.put(
        "policies",
        UncheckedPolicySet::<kind::FullProgram>::from_bytes(artifact)
            .unwrap()
            .policies()
            .len(),
    );
    row.put("requests", n);
    row.put("entities", c.entities.iter().count());
    row.put("text_bytes", ptext.len());
    row.put("pproto_bytes", pproto.len());
    row.put("artifact_bytes", artifact.len());
    row.put("dartifact_bytes", dartifact.len());
    row.put("json_bytes", etext.len());
    row.put("eproto_bytes", eproto.len());
    row.put("schema_text_bytes", c.schema_text.len());
    row.put("sproto_bytes", sproto.len());
    row.put("cesc_bytes", cesc.len());

    // The policies.
    row.load(
        "c_pol_text",
        load(|| cedar_policy::PolicySet::from_str(&ptext).unwrap()),
    );
    row.load(
        "c_pol_proto",
        load(|| <cedar_policy::PolicySet as Protobuf>::decode(&pproto[..]).unwrap()),
    );
    row.load(
        "v_full",
        load(|| UncheckedPolicySet::<kind::FullProgram>::from_bytes(artifact).unwrap()),
    );
    row.load(
        "v_dec",
        load(|| UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(dartifact).unwrap()),
    );
    // The entities, with no schema.
    row.load(
        "c_ent_json",
        load(|| cedar_policy::Entities::from_json_str(&etext, None).unwrap()),
    );
    row.load(
        "c_ent_proto",
        load(|| <cedar_policy::Entities as Protobuf>::decode(&eproto[..]).unwrap()),
    );
    row.load(
        "v_ent_json",
        load(|| UncheckedStore::from_json(&etext).unwrap()),
    );
    row.load(
        "v_ent_proto",
        load(|| UncheckedStore::from_protobuf(&eproto).unwrap()),
    );
    // With validation, from protobuf: the schema, then everything together.
    row.load(
        "c_schema_text",
        load(|| {
            cedar_policy::Schema::from_cedarschema_str(&c.schema_text)
                .unwrap()
                .0
        }),
    );
    row.load(
        "c_schema_proto",
        load(|| <cedar_policy::Schema as Protobuf>::decode(&sproto[..]).unwrap()),
    );
    row.load(
        "v_cschema",
        load(|| CompiledSchema::from_bytes(cesc).unwrap()),
    );
    let c_ents = |schema: &cedar_policy::Schema| {
        let es = <cedar_policy::Entities as Protobuf>::decode_unchecked(&eproto[..]).unwrap();
        cedar_policy::Entities::from_entities(es.iter().cloned(), Some(schema)).unwrap()
    };
    row.load(
        "c_valid",
        load(|| {
            let schema = <cedar_policy::Schema as Protobuf>::decode(&sproto[..]).unwrap();
            let ps = <cedar_policy::PolicySet as Protobuf>::decode(&pproto[..]).unwrap();
            let es = c_ents(&schema);
            (schema, ps, es)
        }),
    );
    row.load(
        "v_valid",
        load(|| {
            let schema = CompiledSchema::from_bytes(cesc).unwrap().into_shared();
            let set = PolicySet::<kind::FullProgram>::from_bytes(&schema, artifact).unwrap();
            let store = set
                .check_store(UncheckedStore::from_protobuf(&eproto).unwrap())
                .unwrap();
            (set, store)
        }),
    );

    // Authorization on the loaded policies and store.
    let set = UncheckedPolicySet::<kind::FullProgram>::from_bytes(artifact).unwrap();
    let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(dartifact).unwrap();
    let store = UncheckedStore::from_protobuf(&eproto).unwrap();
    // What the full program holds: its instructions, of `size_of::<Op>()`
    // bytes each, its literal arena and its stack heights.
    let prog = set.program();
    row.put("full_ops", prog.ops.capacity());
    row.put("op_size", std::mem::size_of::<cedarx::Op>());
    row.put("full_lits", prog.lits.capacity());
    row.put("full_heights", prog.heights.capacity());
    let packed: Vec<LoadedRequest> = reqs
        .iter()
        .map(|r| LoadedRequest::new(r).unwrap())
        .collect();
    {
        // The same decisions as cedar-policy, before measuring.
        let a = cedar_policy::Authorizer::new();
        let mut vm = Vm::new();
        for (i, q) in c.requests.iter().enumerate() {
            let exp = a.is_authorized(q, &c.policies, &c.entities).decision()
                == cedar_policy::Decision::Allow;
            let full = set
                .is_authorized(&mut vm, &store, &packed[i])
                .unwrap()
                .decision;
            let dec = dset.decide(&mut vm, &store, &packed[i]).unwrap();
            assert_eq!(full == Decision::Allow, exp, "{}: request {i}", c.name);
            assert_eq!(dec == Decision::Allow, exp, "{}: request {i}", c.name);
        }
    }
    row.authz(
        "cedar",
        authz(n, cedar_policy::Authorizer::new, |a, i| {
            black_box(a.is_authorized(black_box(&c.requests[i]), &c.policies, &c.entities));
        }),
    );
    row.authz(
        "full",
        authz(n, Vm::new, |vm, i| {
            black_box(
                set.is_authorized(vm, &store, black_box(&packed[i]))
                    .unwrap(),
            );
        }),
    );
    row.authz(
        "full_into",
        authz(
            n,
            || (Vm::new(), Response::default()),
            |(vm, out), i| {
                set.is_authorized_into(vm, &store, black_box(&packed[i]), out)
                    .unwrap();
                black_box(&*out);
            },
        ),
    );
    row.authz(
        "session",
        authz(
            n,
            || UncheckedSession::new(&set, &store),
            |s, i| {
                black_box(s.is_authorized(black_box(&reqs[i])).unwrap());
            },
        ),
    );
    row.authz(
        "decide",
        authz(n, Vm::new, |vm, i| {
            black_box(dset.decide(vm, &store, black_box(&packed[i])).unwrap());
        }),
    );

    // One request.
    row.request(
        "c_req",
        per_request(n, |i| {
            let (p, a, r, x) = &parts[i];
            cedar_policy::Request::new(p.clone(), a.clone(), r.clone(), x.clone(), None).unwrap()
        }),
    );
    row.request(
        "c_req_schema",
        per_request(n, |i| {
            let (p, a, r, x) = &parts[i];
            cedar_policy::Request::new(p.clone(), a.clone(), r.clone(), x.clone(), Some(&c.schema))
                .unwrap()
        }),
    );
    row.request(
        "v_pack",
        per_request(n, |i| LoadedRequest::new(&reqs[i]).unwrap()),
    );
    row.put("residual", RESIDUAL.load(Relaxed));
    row
}
