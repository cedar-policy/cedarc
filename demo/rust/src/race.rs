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

//! The race of the last step: cedarx and cedar-policy, both validated, load the same policies,
//! entities and schema, then authorize the same stream of requests on their own cores.
//!
//! Each engine records when each loading phase starts, and a counter of the requests it has
//! finished. A sampler thread reads both counters every 100 µs. The recording is what the
//! interface plots, live and then replayed in slow motion: the replay changes the speed of the
//! display, not of the engines.
//!
//! What each side does, from the files on disk:
//!
//! - cedarx: `schema.cesc` (`CompiledSchema::from_bytes`), `full.cepa`
//!   (`PolicySet::from_bytes`, checked against the compiled schema), `entities.json`
//!   (`Store::from_json`, checked against the compiled schema); then `Session::is_authorized_into`,
//!   which checks the request against the compiled schema on every call. The compile
//!   (`cedarc --schema`, `cedarc --full`) happened before, offline.
//! - cedar-policy: `schema.cedarschema` (`Schema::from_cedarschema_str`), `policy.cedar`
//!   (`PolicySet::from_str`), the validator (`Validator::validate`, strict), `entities.json`
//!   (`Entities::from_json_str` with the schema); then, on every call, `Request::new` with the
//!   schema (which validates the request) and `Authorizer::is_authorized`.

use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::path::{Path, PathBuf};
use std::str::FromStr;
use std::sync::atomic::{AtomicBool, AtomicI64, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, OnceLock};
use std::thread;
use std::time::{Duration, Instant};

use cedarx::{CompiledSchema, PolicySet, Session, Store, cedar};

pub type Res<T> = Result<T, String>;

/// A loading phase of an engine and the time it started, in ns after the start of the race.
#[derive(Clone, Debug)]
pub struct Phase {
    pub label: &'static str,
    pub start_ns: u64,
}

/// What an engine has done so far.
pub struct Engine {
    pub count: AtomicU64,
    pub phases: Mutex<Vec<Phase>>,
    /// The time the first request finished, ns; `u64::MAX` before.
    pub first_ns: AtomicU64,
}

impl Engine {
    fn new() -> Engine {
        Engine {
            count: AtomicU64::new(0),
            phases: Mutex::new(Vec::new()),
            first_ns: AtomicU64::new(u64::MAX),
        }
    }
}

/// The counters of both engines at a time: requests finished, and live heap bytes.
#[derive(Clone, Copy, Debug)]
pub struct Sample {
    pub t_ns: u64,
    pub x: u64,
    pub c: u64,
    pub x_mem: i64,
    pub c_mem: i64,
}

// ----------------------------------------------------------------------------------------
// Memory. Both engines run in this process, on their own threads, so the resident set cannot
// be split between them. This allocator counts the live heap bytes (allocated minus freed)
// by the thread that allocates, and a thread tagged as an engine adds to that engine's
// counter. Each thread keeps a local delta and publishes it when it reaches 4 KiB, so the
// counters are exact up to 4 KiB per engine. Frees are charged to the thread that frees, which
// is the thread that allocated: neither engine hands heap data to another thread.

#[repr(align(128))]
struct Live(AtomicI64);

static LIVE: [Live; 3] = [
    Live(AtomicI64::new(0)),
    Live(AtomicI64::new(0)),
    Live(AtomicI64::new(0)),
];

thread_local! {
    static TAG: Cell<u8> = const { Cell::new(0) };
    static PENDING: Cell<i64> = const { Cell::new(0) };
}

const FLUSH: i64 = 4096;

fn account(d: i64) {
    let _ = TAG.try_with(|t| {
        let tag = t.get();
        if tag == 0 {
            return;
        }
        let _ = PENDING.try_with(|p| {
            let v = p.get() + d;
            if v >= FLUSH || v <= -FLUSH {
                LIVE[tag as usize].0.fetch_add(v, Ordering::Relaxed);
                p.set(0);
            } else {
                p.set(v);
            }
        });
    });
}

/// Count the live heap bytes of the threads tagged with `tag_engine`.
pub struct Counting;

// SAFETY: every call is forwarded unchanged to the system allocator; the accounting does not
// allocate (const thread locals without destructors, and atomics).
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        if !p.is_null() {
            account(l.size() as i64);
        }
        p
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc_zeroed(l) };
        if !p.is_null() {
            account(l.size() as i64);
        }
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) };
        account(-(l.size() as i64));
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        let q = unsafe { System.realloc(p, l, n) };
        if !q.is_null() {
            account(n as i64 - l.size() as i64);
        }
        q
    }
}

/// Charge the heap use of the calling thread to an engine: 1 cedarx, 2 cedar-policy.
fn tag_engine(tag: u8) {
    TAG.with(|t| t.set(tag));
}

fn live(tag: usize) -> i64 {
    LIVE[tag].0.load(Ordering::Relaxed)
}

pub struct Race {
    pub t0: OnceLock<Instant>,
    pub go: AtomicBool,
    pub stop: AtomicBool,
    pub finished: AtomicBool,
    pub x: Engine,
    pub c: Engine,
    pub samples: Mutex<Vec<Sample>>,
    pub error: Mutex<Option<String>>,
    pub secs: f64,
}

impl Race {
    pub fn elapsed_ns(&self) -> u64 {
        self.t0.get().map_or(0, |t| t.elapsed().as_nanos() as u64)
    }
}

/// The files of the large example, after `prepare`.
#[derive(Clone)]
pub struct Prepared {
    pub dir: PathBuf,
    pub cesc: PathBuf,
    pub cepa: PathBuf,
    pub policies: usize,
    pub entities: usize,
    pub cesc_bytes: usize,
    pub cepa_bytes: usize,
    pub policy_bytes: usize,
    pub compile_ms: (f64, f64),
}

fn read(p: &Path) -> Res<String> {
    std::fs::read_to_string(p).map_err(|e| format!("{}: {e}", p.display()))
}

/// Compile the large example with `cedarc` into `work`: `schema.cesc` and `full.cepa`.
pub fn prepare(example: &Path, work: &Path, cedarc: &Path) -> Res<Prepared> {
    std::fs::create_dir_all(work).map_err(|e| format!("{}: {e}", work.display()))?;
    let (schema, _) =
        cedar_policy::Schema::from_cedarschema_str(&read(&example.join("schema.cedarschema"))?)
            .map_err(|e| format!("schema: {e}"))?;
    let text = read(&example.join("policy.cedar"))?;
    let policies =
        cedar_policy::PolicySet::from_str(&text).map_err(|e| format!("policies: {e}"))?;
    let input = cedar::validation_request(&schema, &policies).map_err(|e| e.to_string())?;
    let pb = work.join("input.pb");
    std::fs::write(&pb, &input).map_err(|e| format!("{}: {e}", pb.display()))?;
    let cesc = work.join("schema.cesc");
    let cepa = work.join("full.cepa");
    let run = |flag: &str, out: &Path| -> Res<f64> {
        let t = Instant::now();
        let o = std::process::Command::new(cedarc)
            .arg(flag)
            .arg(&pb)
            .arg(out)
            .output()
            .map_err(|e| format!("{}: {e}", cedarc.display()))?;
        if !o.status.success() {
            return Err(format!(
                "cedarc {flag}: {}",
                String::from_utf8_lossy(&o.stderr)
            ));
        }
        Ok(t.elapsed().as_secs_f64() * 1e3)
    };
    let ms_schema = run("--schema", &cesc)?;
    let ms_full = run("--full", &cepa)?;
    let entities = {
        let v: serde_json::Value = serde_json::from_str(&read(&example.join("entities.json"))?)
            .map_err(|e| format!("entities.json: {e}"))?;
        v.as_array().map_or(0, |a| a.len())
    };
    Ok(Prepared {
        dir: example.to_path_buf(),
        cesc_bytes: std::fs::metadata(&cesc).map_or(0, |m| m.len() as usize),
        cepa_bytes: std::fs::metadata(&cepa).map_or(0, |m| m.len() as usize),
        cesc,
        cepa,
        policies: policies.policies().count(),
        entities,
        policy_bytes: text.len(),
        compile_ms: (ms_schema, ms_full),
    })
}

/// The request stream: every principal, action and resource of the schema that the schema
/// allows together, over the entities of the example, in a fixed pseudo-random order.
fn request_triples(
    schema: &cedar_policy::Schema,
    entities_json: &str,
    cap: usize,
) -> Res<
    Vec<(
        cedar_policy::EntityUid,
        cedar_policy::EntityUid,
        cedar_policy::EntityUid,
    )>,
> {
    let v: serde_json::Value =
        serde_json::from_str(entities_json).map_err(|e| format!("entities.json: {e}"))?;
    let mut uids: Vec<cedar_policy::EntityUid> = Vec::new();
    for e in v.as_array().ok_or("entities.json: expected an array")? {
        let (t, i) = (e["uid"]["type"].as_str(), e["uid"]["id"].as_str());
        if let (Some(t), Some(i)) = (t, i) {
            uids.push(
                format!("{t}::{i:?}")
                    .parse()
                    .map_err(|e| format!("entity {t}::{i}: {e}"))?,
            );
        }
    }
    let mut out = Vec::new();
    for a in schema.actions() {
        let (Some(ps), Some(rs)) = (
            schema.principals_for_action(a),
            schema.resources_for_action(a),
        ) else {
            continue;
        };
        let (ps, rs): (Vec<_>, Vec<_>) = (ps.cloned().collect(), rs.cloned().collect());
        for p in uids.iter().filter(|u| ps.contains(u.type_name())) {
            for r in uids.iter().filter(|u| rs.contains(u.type_name())) {
                out.push((p.clone(), a.clone(), r.clone()));
            }
        }
    }
    // A fixed shuffle, so that neighbouring requests are unrelated.
    let mut s: u64 = 0x9E37_79B9_7F4A_7C15;
    for i in (1..out.len()).rev() {
        s = s
            .wrapping_mul(6364136223846793005)
            .wrapping_add(1442695040888963407);
        out.swap(i, ((s >> 33) as usize) % (i + 1));
    }
    out.truncate(cap);
    Ok(out)
}

#[cfg(target_os = "linux")]
fn pin(cpu: Option<usize>) {
    let Some(cpu) = cpu else { return };
    // SAFETY: a plain call into libc with a zeroed, then filled, cpu_set_t.
    unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        libc::CPU_SET(cpu, &mut set);
        libc::sched_setaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &set);
    }
}

/// The three highest-numbered cpus the process may run on (cedarx, cedar-policy, sampler).
#[cfg(target_os = "linux")]
fn cpus() -> [Option<usize>; 3] {
    // SAFETY: as in `pin`.
    let allowed: Vec<usize> = unsafe {
        let mut set: libc::cpu_set_t = std::mem::zeroed();
        if libc::sched_getaffinity(0, std::mem::size_of::<libc::cpu_set_t>(), &mut set) != 0 {
            return [None; 3];
        }
        (0..libc::CPU_SETSIZE as usize)
            .filter(|&c| libc::CPU_ISSET(c, &set))
            .collect()
    };
    if allowed.len() < 4 {
        return [None; 3];
    }
    let n = allowed.len();
    [
        Some(allowed[n - 1]),
        Some(allowed[n - 2]),
        Some(allowed[n - 3]),
    ]
}

// macOS has no cpu affinity API, so threads are not pinned there.
#[cfg(not(target_os = "linux"))]
fn pin(_cpu: Option<usize>) {}

#[cfg(not(target_os = "linux"))]
fn cpus() -> [Option<usize>; 3] {
    [None; 3]
}

fn phase(r: &Race, e: &Engine, label: &'static str) {
    e.phases.lock().unwrap().push(Phase {
        label,
        start_ns: r.elapsed_ns(),
    });
}

fn wait_go(r: &Race) {
    while !r.go.load(Ordering::Acquire) {
        std::hint::spin_loop();
    }
}

fn run_cedarx(r: &Race, p: &Prepared, reqs: &[cedarx::Request], cpu: Option<usize>) -> Res<()> {
    pin(cpu);
    tag_engine(1);
    // Read here, outside the clock, only the names; every file is read inside its phase.
    wait_go(r);
    phase(r, &r.x, "schema");
    let cesc = std::fs::read(&p.cesc).map_err(|e| e.to_string())?;
    let schema = CompiledSchema::from_bytes(&cesc)
        .map_err(|e| e.to_string())?
        .into_shared();
    phase(r, &r.x, "policies");
    let cepa = std::fs::read(&p.cepa).map_err(|e| e.to_string())?;
    let set = PolicySet::from_bytes(&schema, &cepa).map_err(|e| e.to_string())?;
    phase(r, &r.x, "entities");
    let text = read(&p.dir.join("entities.json"))?;
    let store = Store::from_json(&schema, &text).map_err(|e| e.to_string())?;
    let mut session = Session::new(&set, &store);
    let mut out = cedarx::Response::default();
    phase(r, &r.x, "requests");
    let (mut n, mut i) = (0u64, 0usize);
    while !r.stop.load(Ordering::Relaxed) {
        for _ in 0..64 {
            session
                .is_authorized_into(&reqs[i], &mut out)
                .map_err(|e| e.to_string())?;
            std::hint::black_box(&out);
            i += 1;
            if i == reqs.len() {
                i = 0;
            }
            n += 1;
            if n == 1 {
                r.x.first_ns.store(r.elapsed_ns(), Ordering::Relaxed);
            }
            // Publish after every request while the count is small, then every 8.
            if n < 64 || n % 8 == 0 {
                r.x.count.store(n, Ordering::Relaxed);
            }
        }
    }
    r.x.count.store(n, Ordering::Relaxed);
    Ok(())
}

fn run_cedar(
    r: &Race,
    p: &Prepared,
    example: &Path,
    triples: &[(
        cedar_policy::EntityUid,
        cedar_policy::EntityUid,
        cedar_policy::EntityUid,
    )],
    cpu: Option<usize>,
) -> Res<()> {
    pin(cpu);
    tag_engine(2);
    wait_go(r);
    phase(r, &r.c, "schema");
    let (schema, _) =
        cedar_policy::Schema::from_cedarschema_str(&read(&example.join("schema.cedarschema"))?)
            .map_err(|e| format!("schema: {e}"))?;
    phase(r, &r.c, "policies");
    let policies = cedar_policy::PolicySet::from_str(&read(&example.join("policy.cedar"))?)
        .map_err(|e| format!("policies: {e}"))?;
    phase(r, &r.c, "validate");
    let validator = cedar_policy::Validator::new(schema.clone());
    let res = validator.validate(&policies, cedar_policy::ValidationMode::Strict);
    if !res.validation_passed() {
        return Err("cedar-policy: the policy set does not validate".into());
    }
    phase(r, &r.c, "entities");
    let entities =
        cedar_policy::Entities::from_json_str(&read(&p.dir.join("entities.json"))?, Some(&schema))
            .map_err(|e| format!("entities: {e}"))?;
    let authorizer = cedar_policy::Authorizer::new();
    phase(r, &r.c, "requests");
    let (mut n, mut i) = (0u64, 0usize);
    while !r.stop.load(Ordering::Relaxed) {
        for _ in 0..16 {
            let (pr, ac, rs) = &triples[i];
            let req = cedar_policy::Request::new(
                pr.clone(),
                ac.clone(),
                rs.clone(),
                cedar_policy::Context::empty(),
                Some(&schema),
            )
            .map_err(|e| e.to_string())?;
            std::hint::black_box(authorizer.is_authorized(&req, &policies, &entities));
            i += 1;
            if i == triples.len() {
                i = 0;
            }
            n += 1;
            if n == 1 {
                r.c.first_ns.store(r.elapsed_ns(), Ordering::Relaxed);
            }
            r.c.count.store(n, Ordering::Relaxed);
        }
    }
    Ok(())
}

fn sampler(r: &Race, cpu: Option<usize>) {
    pin(cpu);
    wait_go(r);
    let step = 100_000u64;
    let mut next = 0u64;
    while !r.stop.load(Ordering::Relaxed) {
        let t = r.elapsed_ns();
        if t >= next {
            let s = Sample {
                t_ns: t,
                x: r.x.count.load(Ordering::Relaxed),
                c: r.c.count.load(Ordering::Relaxed),
                x_mem: live(1),
                c_mem: live(2),
            };
            r.samples.lock().unwrap().push(s);
            next = t + step;
        } else {
            std::hint::spin_loop();
        }
    }
    let s = Sample {
        t_ns: r.elapsed_ns(),
        x: r.x.count.load(Ordering::Relaxed),
        c: r.c.count.load(Ordering::Relaxed),
        x_mem: live(1),
        c_mem: live(2),
    };
    r.samples.lock().unwrap().push(s);
}

/// Build the requests (outside the clock) and start both engines and the sampler. The race
/// runs for `secs` seconds; poll `Race::finished`.
pub fn start(p: &Prepared, secs: f64) -> Res<Arc<Race>> {
    let example = p.dir.clone();
    let (schema, _) =
        cedar_policy::Schema::from_cedarschema_str(&read(&example.join("schema.cedarschema"))?)
            .map_err(|e| format!("schema: {e}"))?;
    let triples = request_triples(&schema, &read(&example.join("entities.json"))?, 8192)?;
    if triples.is_empty() {
        return Err("no requests".into());
    }
    let reqs: Vec<cedarx::Request> = triples
        .iter()
        .map(|(pr, ac, rs)| {
            let q = cedar_policy::Request::new(
                pr.clone(),
                ac.clone(),
                rs.clone(),
                cedar_policy::Context::empty(),
                Some(&schema),
            )
            .map_err(|e| e.to_string())?;
            cedar::request(&q).map_err(|e| e.to_string())
        })
        .collect::<Res<_>>()?;
    let race = Arc::new(Race {
        t0: OnceLock::new(),
        go: AtomicBool::new(false),
        stop: AtomicBool::new(false),
        finished: AtomicBool::new(false),
        x: Engine::new(),
        c: Engine::new(),
        samples: Mutex::new(Vec::with_capacity(secs as usize * 10_000 + 1024)),
        error: Mutex::new(None),
        secs,
    });
    let cpu = cpus();
    let fail = |r: &Race, e: String| {
        *r.error.lock().unwrap() = Some(e);
        r.stop.store(true, Ordering::Relaxed);
    };
    let hx = {
        let (r, p) = (race.clone(), p.clone());
        thread::spawn(move || {
            if let Err(e) = run_cedarx(&r, &p, &reqs, cpu[0]) {
                fail(&r, format!("cedarx: {e}"));
            }
        })
    };
    let hc = {
        let (r, p) = (race.clone(), p.clone());
        thread::spawn(move || {
            if let Err(e) = run_cedar(&r, &p, &example, &triples, cpu[1]) {
                fail(&r, format!("cedar-policy: {e}"));
            }
        })
    };
    let hs = {
        let r = race.clone();
        thread::spawn(move || sampler(&r, cpu[2]))
    };
    {
        let r = race.clone();
        thread::spawn(move || {
            // Let the threads reach the starting line, then fire.
            thread::sleep(Duration::from_millis(100));
            let _ = r.t0.set(Instant::now());
            r.go.store(true, Ordering::Release);
            let t = Instant::now();
            while t.elapsed().as_secs_f64() < r.secs && !r.stop.load(Ordering::Relaxed) {
                thread::sleep(Duration::from_millis(10));
            }
            r.stop.store(true, Ordering::Relaxed);
            let _ = hx.join();
            let _ = hc.join();
            let _ = hs.join();
            r.finished.store(true, Ordering::Release);
        });
    }
    Ok(race)
}

/// The count of an engine (`c`: cedar-policy) at `t_ns`, from the samples: the last sample at
/// or before `t_ns`.
pub fn count_at(samples: &[Sample], t_ns: u64, cedar: bool) -> u64 {
    let k = samples.partition_point(|s| s.t_ns <= t_ns);
    if k == 0 {
        return 0;
    }
    let s = samples[k - 1];
    if cedar { s.c } else { s.x }
}
