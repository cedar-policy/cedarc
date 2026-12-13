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

//! Experimental: the benchmark of `docs/SLICING_DESIGN.md` §10. 1368
//! policies, all `principal == User::"..."`, sliced to one principal. The policy set is
//! generated here from a seeded xorshift.
//!
//!     cargo build --release in ../cedarc, then
//!     taskset -c 2 cargo run --release --features slicing --example slice_bench [OUT.txt]
//!
//! A counting allocator over `System`, as in
//! `examples/memory.rs`, gives the live heap after a load and the high-water mark during it;
//! the counting is off while time is measured. The times use the unchecked entry points
//! (`UncheckedPolicySet`, `UncheckedSlicedPolicySet`), a reused `Response` and a reused `Vm`.
//! About a minute per run.

use cedarx_integration::{compile_bytes, fixture};

use std::alloc::{GlobalAlloc, Layout, System};
use std::fmt::Write as _;
use std::hint::black_box;
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering::Relaxed};
use std::time::Instant;

use cedar_policy::{Context, Entities, EntityUid, Request, Schema};
use cedarx::{
    Decision, PackedRequest, Response, SliceWith, SliceWithHierarchy, UncheckedPolicySet,
    UncheckedSlicedPolicySet, UncheckedStore, Vm, cedar, kind,
};
use fixture::Rng;

struct Counting;

static ON: AtomicBool = AtomicBool::new(false);
static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

fn grew(n: usize) {
    let live = LIVE.fetch_add(n, Relaxed) + n;
    PEAK.fetch_max(live, Relaxed);
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if !p.is_null() && ON.load(Relaxed) {
            grew(l.size());
        }
        p
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(l) };
        if !p.is_null() && ON.load(Relaxed) {
            grew(l.size());
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) };
        if ON.load(Relaxed) {
            LIVE.fetch_sub(l.size(), Relaxed);
        }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
        let q = unsafe { System.realloc(p, l, new) };
        if !q.is_null() && ON.load(Relaxed) {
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

fn rss_kb() -> i64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap();
    let l = s.lines().find(|l| l.starts_with("VmRSS:")).unwrap();
    l.split_whitespace().nth(1).unwrap().parse().unwrap()
}

/// Live heap after one load, the high-water mark during it (both above the live heap before),
/// and the change of RSS across it after `malloc_trim(0)`. The load runs once before, as in
/// `memory.rs`. Returns the loaded value too.
struct Mem {
    live: i64,
    peak: usize,
    rss_kb: i64,
    /// The same after `malloc_trim(0)` with the value alive.
    rss_trim_kb: i64,
}

fn measure<T>(f: impl Fn() -> T) -> (Mem, T) {
    drop(black_box(f()));
    unsafe { libc::malloc_trim(0) };
    let r0 = rss_kb();
    ON.store(true, Relaxed);
    let l0 = LIVE.load(Relaxed);
    PEAK.store(l0, Relaxed);
    let v = black_box(f());
    let live = LIVE.load(Relaxed) as i64 - l0 as i64;
    let peak = PEAK.load(Relaxed) - l0;
    ON.store(false, Relaxed);
    let r1 = rss_kb();
    unsafe { libc::malloc_trim(0) };
    let r2 = rss_kb();
    (
        Mem {
            live,
            peak,
            rss_kb: r1 - r0,
            rss_trim_kb: r2 - r0,
        },
        v,
    )
}

fn median_us(n: usize, mut f: impl FnMut()) -> f64 {
    let mut ts: Vec<f64> = (0..n)
        .map(|_| {
            let t = Instant::now();
            f();
            t.elapsed().as_nanos() as f64 / 1e3
        })
        .collect();
    ts.sort_by(|a, b| a.partial_cmp(b).unwrap());
    ts[n / 2]
}

const ACTIONS: [&str; 8] = [
    "read", "write", "delete", "share", "list", "download", "comment", "export",
];
const FOLDERS: usize = 60;
const DOCS: usize = 400;
const USERS: usize = 18;

fn schema_text() -> String {
    let mut s = String::from(
        "entity Group;\n\
         entity User in [Group] { department: String, level: Long };\n\
         entity Folder in [Folder];\n\
         entity Doc in [Folder] { owner: User, classification: String, tags: Set<String> };\n",
    );
    for a in ACTIONS {
        writeln!(
            s,
            "action {a} appliesTo {{ principal: [User], resource: [Doc, Folder], context: {{ mfa: Bool, hour: Long }} }};"
        )
        .unwrap();
    }
    s
}

/// `n` policies, `principals` principals (sizes alternate around `n / principals`: 72 and 80 for
/// 18 principals and 1368 policies), shuffled.
fn policies(n: usize, principals: usize, resource_scope: bool, seed: u64) -> String {
    let mut rng = Rng(seed);
    let mut sizes = vec![n / principals; principals];
    if principals == USERS && n == 1368 {
        for (i, s) in sizes.iter_mut().enumerate() {
            *s = if i % 2 == 0 { 72 } else { 80 };
        }
    }
    assert_eq!(sizes.iter().sum::<usize>(), n);
    let mut out = Vec::new();
    let mut id = 0;
    for (pi, sz) in sizes.iter().enumerate() {
        for _ in 0..*sz {
            let k = rng.below(5);
            let acts: Vec<&str> = {
                let mut a = ACTIONS.to_vec();
                let take = [1, 1, 1, 2, 3][k];
                let mut v = Vec::new();
                for _ in 0..take {
                    v.push(a.remove(rng.below(a.len())));
                }
                v
            };
            let ascope = if acts.len() == 1 {
                format!(r#"action == Action::"{}""#, acts[0])
            } else {
                let l: Vec<String> = acts.iter().map(|a| format!(r#"Action::"{a}""#)).collect();
                format!("action in [{}]", l.join(", "))
            };
            let r = rng.below(100);
            let rscope = if !resource_scope || r >= 75 {
                "resource".to_string()
            } else if r < 45 {
                format!(r#"resource in Folder::"f{}""#, rng.below(FOLDERS))
            } else {
                format!(r#"resource == Doc::"d{}""#, rng.below(DOCS))
            };
            let eff = if rng.below(10) == 0 {
                "forbid"
            } else {
                "permit"
            };
            let c = rng.below(100);
            let cond = if c < 35 {
                String::new()
            } else if c < 60 {
                " when { context.mfa }".into()
            } else if c < 80 {
                r#" when { resource is Doc && resource.classification != "secret" }"#.into()
            } else {
                let lo = rng.below(13);
                let hi = 13 + rng.below(11);
                format!(" when {{ context.hour >= {lo} && context.hour < {hi} }}")
            };
            out.push(format!(
                r#"@id("p{id}") {eff}(principal == User::"u{pi}", {ascope}, {rscope}){cond};"#
            ));
            id += 1;
        }
    }
    for i in (1..out.len()).rev() {
        out.swap(i, rng.below(i + 1));
    }
    out.join("\n") + "\n"
}

fn entities(schema: &Schema) -> Entities {
    let mut es = Vec::new();
    for g in 0..3 {
        es.push(serde_json::json!({"uid": {"type": "Group", "id": format!("g{g}")}, "attrs": {}, "parents": []}));
    }
    for u in 0..USERS {
        es.push(serde_json::json!({
            "uid": {"type": "User", "id": format!("u{u}")},
            "attrs": {"department": format!("dep{}", u % 4), "level": (u % 7) as i64},
            "parents": [{"type": "Group", "id": format!("g{}", u % 3)}]
        }));
    }
    for f in 0..FOLDERS {
        let parents = if f == 0 {
            vec![]
        } else {
            vec![serde_json::json!({"type": "Folder", "id": format!("f{}", (f - 1) / 4)})]
        };
        es.push(serde_json::json!({"uid": {"type": "Folder", "id": format!("f{f}")}, "attrs": {}, "parents": parents}));
    }
    for d in 0..DOCS {
        es.push(serde_json::json!({
            "uid": {"type": "Doc", "id": format!("d{d}")},
            "attrs": {
                "owner": {"__entity": {"type": "User", "id": format!("u{}", d % USERS)}},
                "classification": if d % 5 == 0 { "secret" } else { "internal" },
                "tags": []
            },
            "parents": [{"type": "Folder", "id": format!("f{}", d % FOLDERS)}]
        }));
    }
    Entities::from_json_value(serde_json::Value::Array(es), Some(schema)).unwrap()
}

/// Requests for the fixed variables: the fixed ones are as given, the others random.
fn requests(
    schema: &Schema,
    n: usize,
    p: Option<&str>,
    a: Option<&str>,
    r: Option<&str>,
    seed: u64,
) -> Vec<Request> {
    let mut rng = Rng(seed);
    (0..n)
        .map(|_| {
            let pu = p
                .map(String::from)
                .unwrap_or_else(|| format!(r#"User::"u{}""#, rng.below(USERS)));
            let au = a
                .map(String::from)
                .unwrap_or_else(|| format!(r#"Action::"{}""#, ACTIONS[rng.below(8)]));
            let ru = r.map(String::from).unwrap_or_else(|| {
                if rng.below(4) == 0 {
                    format!(r#"Folder::"f{}""#, rng.below(FOLDERS))
                } else {
                    format!(r#"Doc::"d{}""#, rng.below(DOCS))
                }
            });
            let ctx = serde_json::json!({"mfa": rng.coin(), "hour": rng.below(24) as i64});
            Request::new(
                EntityUid::from_str(&pu).unwrap(),
                EntityUid::from_str(&au).unwrap(),
                EntityUid::from_str(&ru).unwrap(),
                Context::from_json_value(ctx, None).unwrap(),
                Some(schema),
            )
            .unwrap()
        })
        .collect()
}

fn uid(s: &str) -> cedarx::EntityUid {
    cedar::uid(&EntityUid::from_str(s).unwrap())
}

/// Bytes of the decoded program: `size_of::<Op>()` per instruction, 4 per height, the arena.
fn program_bytes(set: &UncheckedPolicySet<kind::FullProgram>) -> (usize, usize, usize) {
    let p = set.program();
    (
        p.ops.len(),
        p.lits.len(),
        p.ops.len() * std::mem::size_of::<cedarx::Op>() + 4 * p.heights.len() + p.lits.len(),
    )
}

fn per_request_ns(reqs: &[PackedRequest], mut f: impl FnMut(&PackedRequest)) -> f64 {
    for q in reqs {
        f(q);
    }
    let mut best = f64::MAX;
    for _ in 0..3 {
        let t = Instant::now();
        for q in reqs {
            f(q);
        }
        best = best.min(t.elapsed().as_nanos() as f64 / reqs.len() as f64);
    }
    best
}

fn kb(b: i64) -> String {
    format!("{:.1}", b as f64 / 1000.0)
}

struct Config {
    name: &'static str,
    p: Option<&'static str>,
    a: Option<&'static str>,
    r: Option<&'static str>,
    /// Slice with the ancestors the store holds for the fixed entities (`SliceWithHierarchy`).
    hier: bool,
}

#[allow(clippy::too_many_arguments)]
fn run(
    out: &mut String,
    label: &str,
    text: &str,
    schema: &Schema,
    ents: &Entities,
    configs: &[Config],
    loads: usize,
    nreq: usize,
) {
    let pset = cedar_policy::PolicySet::from_str(text).unwrap();
    let t = Instant::now();
    let artifact = compile_bytes::<kind::FullProgram>(schema, &pset).unwrap();
    let compile_ms = t.elapsed().as_secs_f64() * 1e3;
    let store: UncheckedStore = cedar::store(ents).unwrap();
    writeln!(
        out,
        "\n## {label}: {} policies, artifact {} bytes, cedarc {:.0} ms",
        pset.policies().count(),
        artifact.len(),
        compile_ms
    )
    .unwrap();

    let (m_full, full) =
        measure(|| UncheckedPolicySet::<kind::FullProgram>::from_bytes(&artifact).unwrap());
    let (_, fo) = measure(|| {
        UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
            &artifact,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap()
    });
    let (ops, lits, pbytes) = program_bytes(&full);
    let t_full = median_us(loads, || {
        black_box(
            UncheckedPolicySet::<kind::FullProgram>::from_bytes(black_box(&artifact)).unwrap(),
        );
    });
    let t_full_o = median_us(loads, || {
        black_box(
            UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
                black_box(&artifact),
                &cedarx::LoadOptions { optimize: true },
            )
            .unwrap(),
        );
    });
    let (m_fo, _) = measure(|| {
        UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
            &artifact,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap()
    });
    writeln!(
        out,
        "unsliced from_bytes: ops {ops}, arena {lits} B, program {pbytes} B, live {} KB, peak {} KB, rss {} KB, rss after trim {} KB, load {:.0} us; optimize: ops {}, live {} KB, load {:.0} us",
        kb(m_full.live), kb(m_full.peak as i64), m_full.rss_kb, m_full.rss_trim_kb, t_full, fo.program().ops.len(), kb(m_fo.live), t_full_o
    )
    .unwrap();
    drop(fo);

    writeln!(out, "\nconfig | policies | ops | arena B | program B | live KB | peak KB | rss KB | rss trim KB | load us | load optims us | live/unsliced | req ns sliced | req ns unsliced").unwrap();
    for c in configs {
        let mut w = SliceWith::new();
        if let Some(p) = c.p {
            w = w.principal(uid(p));
        }
        if let Some(a) = c.a {
            w = w.action(uid(a));
        }
        if let Some(r) = c.r {
            w = w.resource(uid(r));
        }
        let hw = c.hier.then(|| {
            let anc = |u: &str| -> Vec<cedarx::EntityUid> {
                let u = EntityUid::from_str(u).unwrap();
                ents.ancestors(&u)
                    .map(|a| a.map(cedar::uid).collect())
                    .unwrap_or_default()
            };
            let mut h = SliceWithHierarchy::new();
            if let Some(p) = c.p {
                h = h.principal(uid(p), anc(p));
            }
            if let Some(a) = c.a {
                h = h.action(uid(a), anc(a));
            }
            if let Some(r) = c.r {
                h = h.resource(uid(r), anc(r));
            }
            h
        });
        let load = |optims: bool| {
            match (&hw, optims) {
                (None, false) => UncheckedSlicedPolicySet::from_bytes(
                    &artifact,
                    &w,
                    &cedarx::SliceOptions::default(),
                ),
                (None, true) => UncheckedSlicedPolicySet::from_bytes(
                    &artifact,
                    &w,
                    &cedarx::SliceOptions {
                        optimize: true,
                        hierarchy: None,
                    },
                ),
                (Some(h), false) => UncheckedSlicedPolicySet::from_bytes(
                    &artifact,
                    &h.uids(),
                    &cedarx::SliceOptions {
                        optimize: false,
                        hierarchy: Some(h.clone()),
                    },
                ),
                (Some(h), true) => UncheckedSlicedPolicySet::from_bytes(
                    &artifact,
                    &h.uids(),
                    &cedarx::SliceOptions {
                        optimize: true,
                        hierarchy: Some(h.clone()),
                    },
                ),
            }
            .unwrap()
        };
        let (m, s) = measure(|| load(false));
        let (m_o, s_o) = measure(|| load(true));
        let (sops, slits, sbytes) = program_bytes(s.inner());
        let tl = median_us(loads, || {
            black_box(load(black_box(false)));
        });
        let tlo = median_us(loads, || {
            black_box(load(black_box(true)));
        });
        let reqs = requests(schema, nreq, c.p, c.a, c.r, 99);
        let packed: Vec<PackedRequest> = reqs
            .iter()
            .map(|q| PackedRequest::new(&cedar::request(q).unwrap()).unwrap())
            .collect();
        // Same response as the unsliced set (indices through original_index), and as cedar-policy.
        {
            let auth = cedar_policy::Authorizer::new();
            let (mut vm, mut vm2) = (Vm::new(), Vm::new());
            for (q, pq) in reqs.iter().zip(&packed) {
                let a = full.is_authorized(&mut vm, &store, pq).unwrap();
                let b = s.is_authorized(&mut vm2, &store, pq).unwrap();
                let orig = |i: u32| s.original_index(i);
                let det: Vec<u32> = b.determining.iter().map(|&i| orig(i)).collect();
                assert_eq!(a.decision, b.decision, "{}: decision", c.name);
                assert_eq!(a.determining, det, "{}: determining", c.name);
                let err: Vec<u32> = b.erroring.iter().map(|(i, _)| orig(*i)).collect();
                let err_a: Vec<u32> = a.erroring.iter().map(|(i, _)| *i).collect();
                assert_eq!(err_a, err, "{}: erroring", c.name);
                let exp =
                    auth.is_authorized(q, &pset, ents).decision() == cedar_policy::Decision::Allow;
                assert_eq!(
                    a.decision == Decision::Allow,
                    exp,
                    "{}: cedar-policy",
                    c.name
                );
            }
        }
        let (mut vm, mut resp) = (Vm::new(), Response::default());
        let ns_s = per_request_ns(&packed, |q| {
            s.is_authorized_into(&mut vm, &store, black_box(q), &mut resp)
                .unwrap();
            black_box(&resp);
        });
        let ns_u = per_request_ns(&packed, |q| {
            full.is_authorized_into(&mut vm, &store, black_box(q), &mut resp)
                .unwrap();
            black_box(&resp);
        });
        writeln!(
            out,
            "{} | {} | {sops} | {slits} | {sbytes} | {} | {} | {} | {} | {:.0} | {:.0} | {:.1}% | {ns_s:.0} | {ns_u:.0}   (optimize: ops {}, live {} KB)",
            c.name,
            s.len(),
            kb(m.live),
            kb(m.peak as i64),
            m.rss_kb,
            m.rss_trim_kb,
            tl,
            tlo,
            100.0 * m.live as f64 / m_full.live as f64,
            s_o.inner().program().ops.len(),
            kb(m_o.live),
        )
        .unwrap();
    }
}

fn main() {
    let loads: usize = std::env::var("LOADS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(100);
    let nreq: usize = std::env::var("REQS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(2000);
    let (schema, _) = Schema::from_cedarschema_str(&schema_text()).unwrap();
    let ents = entities(&schema);
    let mut out = String::new();
    writeln!(
        out,
        "slice_bench: loads {loads}, requests {nreq}, cpu {}",
        std::fs::read_to_string("/proc/cpuinfo")
            .unwrap()
            .lines()
            .find(|l| l.starts_with("model name"))
            .unwrap_or("")
    )
    .unwrap();
    let main_configs = [
        Config {
            name: "principal u1",
            p: Some(r#"User::"u1""#),
            a: None,
            r: None,
            hier: false,
        },
        Config {
            name: "principal u0",
            p: Some(r#"User::"u0""#),
            a: None,
            r: None,
            hier: false,
        },
        Config {
            name: "principal u1, action read",
            p: Some(r#"User::"u1""#),
            a: Some(r#"Action::"read""#),
            r: None,
            hier: false,
        },
        Config {
            name: "action read",
            p: None,
            a: Some(r#"Action::"read""#),
            r: None,
            hier: false,
        },
        Config {
            name: "resource d7",
            p: None,
            a: None,
            r: Some(r#"Doc::"d7""#),
            hier: false,
        },
        Config {
            name: "principal absent (User::\"nobody\")",
            p: Some(r#"User::"nobody""#),
            a: None,
            r: None,
            hier: false,
        },
        Config {
            name: "resource d7, with ancestors",
            p: None,
            a: None,
            r: Some(r#"Doc::"d7""#),
            hier: true,
        },
        Config {
            name: "principal u1, resource d7, with ancestors",
            p: Some(r#"User::"u1""#),
            a: None,
            r: Some(r#"Doc::"d7""#),
            hier: true,
        },
    ];
    let t = policies(1368, USERS, true, 7);
    run(
        &mut out,
        "use case: 1368 policies, 18 principals",
        &t,
        &schema,
        &ents,
        &main_configs,
        loads,
        nreq,
    );
    let t = policies(1368, USERS, false, 8);
    run(
        &mut out,
        "sensitivity: 1368 policies, 18 principals, no resource scope",
        &t,
        &schema,
        &ents,
        &main_configs[..4],
        loads,
        nreq,
    );
    let t = policies(1368, 6, true, 9);
    run(
        &mut out,
        "sensitivity: 1368 policies, 6 principals (228 each)",
        &t,
        &schema,
        &ents,
        &main_configs[..1],
        loads,
        nreq,
    );
    print!("{out}");
    if let Some(p) = std::env::args().nth(1) {
        std::fs::write(p, &out).unwrap();
    }
}
