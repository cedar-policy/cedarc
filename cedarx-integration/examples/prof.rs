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

//! Run one case in a loop, for profiling.
//!
//!     cargo run --release --example prof -- <case> [full|decide] [seconds]
//!
//! With `PROF_OUT=<file>`, a `SIGPROF` sampler (a POSIX timer, every 50 µs)
//! records the interrupted instruction address, and writes the addresses to the
//! file, one per line, relative to the load address of the executable.
//! `scripts/prof.py` resolves them with `addr2line`.
//!
//! The sampler is the only `unsafe` code of the crate's targets: the signal
//! handler writes to a preallocated buffer through an atomic index, which is
//! async-signal-safe.

use cedarx_integration::fixture;

use std::hint::black_box;
use std::io::Write;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

use cedarx::{UncheckedPolicySet, Vm, kind};

const MAX_SAMPLES: usize = 1 << 20;
static SAMPLES: [AtomicU64; MAX_SAMPLES] = [const { AtomicU64::new(0) }; MAX_SAMPLES];
static NSAMPLES: AtomicUsize = AtomicUsize::new(0);
static TIMER: AtomicUsize = AtomicUsize::new(0);

extern "C" fn on_prof(_: libc::c_int, _: *mut libc::siginfo_t, ctx: *mut libc::c_void) {
    // SAFETY: the kernel passes a `ucontext_t` to an `SA_SIGINFO` handler.
    let pc =
        unsafe { (*(ctx as *const libc::ucontext_t)).uc_mcontext.gregs[libc::REG_RIP as usize] };
    let i = NSAMPLES.fetch_add(1, Ordering::Relaxed);
    if i < MAX_SAMPLES {
        SAMPLES[i].store(pc as u64, Ordering::Relaxed);
    }
}

fn start_sampler() {
    // SAFETY: installs a handler that only does atomic stores, and a POSIX
    // timer (high resolution, unlike `setitimer`) that signals the process.
    unsafe {
        let mut sa: libc::sigaction = std::mem::zeroed();
        sa.sa_sigaction = on_prof as *const () as usize;
        sa.sa_flags = libc::SA_SIGINFO | libc::SA_RESTART;
        libc::sigaction(libc::SIGPROF, &sa, std::ptr::null_mut());
        let mut sev: libc::sigevent = std::mem::zeroed();
        sev.sigev_notify = libc::SIGEV_SIGNAL;
        sev.sigev_signo = libc::SIGPROF;
        let mut timer: libc::timer_t = std::ptr::null_mut();
        libc::timer_create(libc::CLOCK_MONOTONIC, &mut sev, &mut timer);
        let period = libc::timespec {
            tv_sec: 0,
            tv_nsec: 50_000,
        };
        let spec = libc::itimerspec {
            it_interval: period,
            it_value: period,
        };
        libc::timer_settime(timer, 0, &spec, std::ptr::null_mut());
        TIMER.store(timer as usize, Ordering::Relaxed);
    }
}

fn stop_sampler() {
    let t = TIMER.load(Ordering::Relaxed);
    if t != 0 {
        // SAFETY: deletes the timer created by `start_sampler`.
        unsafe {
            libc::timer_delete(t as libc::timer_t);
        }
    }
}

/// The load address of the executable (the start of its first mapping).
fn load_base() -> u64 {
    let exe = std::fs::read_link("/proc/self/exe").unwrap();
    let maps = std::fs::read_to_string("/proc/self/maps").unwrap();
    for l in maps.lines() {
        if l.ends_with(exe.to_str().unwrap()) {
            let start = l.split('-').next().unwrap();
            return u64::from_str_radix(start, 16).unwrap();
        }
    }
    0
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let name = args.first().expect("case");
    let mode = args.get(1).map(String::as_str).unwrap_or("full");
    let secs: f64 = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(5.0);
    let c = fixture::bench_cases(10_000)
        .into_iter()
        .flatten()
        .find(|f| &f.name == name)
        .expect("no such case");
    let (full, dec) = c.artifacts().unwrap();
    let set: UncheckedPolicySet = UncheckedPolicySet::from_bytes(&full).unwrap();
    let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dec).unwrap();
    let (store, packed) = c.packed();
    let mut vm = Vm::new();
    let out = std::env::var_os("PROF_OUT");
    if out.is_some() {
        start_sampler();
    }
    let t0 = Instant::now();
    let end = t0 + Duration::from_secs_f64(secs);
    let mut n = 0u64;
    while Instant::now() < end {
        for _ in 0..1000 {
            let i = (n % packed.len() as u64) as usize;
            match mode {
                "full" => {
                    black_box(set.is_authorized(&mut vm, &store, &packed[i]).unwrap());
                }
                "decide" => {
                    black_box(dset.decide(&mut vm, &store, &packed[i]).unwrap());
                }
                m => panic!("mode {m}"),
            }
            n += 1;
        }
    }
    let el = t0.elapsed();
    stop_sampler();
    eprintln!(
        "{n} iterations, {:.1} ns each",
        el.as_nanos() as f64 / n as f64
    );
    if let Some(p) = out {
        let base = load_base();
        let k = NSAMPLES.load(Ordering::Relaxed).min(MAX_SAMPLES);
        let mut f = std::io::BufWriter::new(std::fs::File::create(p).unwrap());
        for s in &SAMPLES[..k] {
            writeln!(f, "{:x}", s.load(Ordering::Relaxed).wrapping_sub(base)).unwrap();
        }
        eprintln!("{k} samples");
    }
}
