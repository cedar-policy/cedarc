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

//! Hardware counters per request, from `perf_event_open` (no `perf` binary needed).
//!
//!     cargo run --release --example counters -- <case>[,<case>...] [full|decide] [requests]
//!
//! For each case, runs `requests` requests (default 20000, cycling through the case's
//! requests) after a warm-up, and prints per request the CPU cycles, the instructions
//! retired, the instructions per cycle, the branch misses and the L1 data cache misses.
//! Each counter is opened for this thread, user space only; `perf_event_paranoid` at 2
//! allows it. A counter the machine does not have prints as `-` (on this host's AMD EPYC
//! the L1 data cache event reads 0).
//!
//! Unlike the times of `kbench.rs`, the instruction counts do not depend on where LLVM
//! places the code (BYTECODE_DESIGN.md §6.7), so they compare two builds without noise.
//!
//! The `unsafe` code is the `perf_event_open` system call and the `read`s and `ioctl`s
//! on the descriptors it returns.

use cedarx_integration::fixture;

use std::hint::black_box;

use cedarx::{UncheckedPolicySet, Vm, kind};

#[repr(C)]
#[derive(Default)]
struct PerfEventAttr {
    type_: u32,
    size: u32,
    config: u64,
    sample_period: u64,
    sample_type: u64,
    read_format: u64,
    flags: u64,
    wakeup_events: u32,
    bp_type: u32,
    config1: u64,
    config2: u64,
    branch_sample_type: u64,
    sample_regs_user: u64,
    sample_stack_user: u32,
    clockid: i32,
    sample_regs_intr: u64,
    aux_watermark: u32,
    sample_max_stack: u16,
    reserved: u16,
}

const PERF_TYPE_HARDWARE: u32 = 0;
const PERF_TYPE_HW_CACHE: u32 = 3;
// flags: disabled (bit 0), exclude_kernel (bit 5), exclude_hv (bit 6)
const FLAGS: u64 = 1 | (1 << 5) | (1 << 6);
const PERF_EVENT_IOC_ENABLE: u64 = 0x2400;
const PERF_EVENT_IOC_DISABLE: u64 = 0x2401;
const PERF_EVENT_IOC_RESET: u64 = 0x2403;

struct Counter(i32);

impl Counter {
    fn open(type_: u32, config: u64) -> Option<Counter> {
        let attr = PerfEventAttr {
            type_,
            size: std::mem::size_of::<PerfEventAttr>() as u32,
            config,
            flags: FLAGS,
            ..Default::default()
        };
        // SAFETY: `attr` is a valid `perf_event_attr` of the size it declares.
        let fd = unsafe {
            libc::syscall(
                libc::SYS_perf_event_open,
                &attr as *const PerfEventAttr,
                0,
                -1,
                -1,
                0,
            )
        };
        if fd < 0 {
            None
        } else {
            Some(Counter(fd as i32))
        }
    }
    fn ctl(&self, req: u64) {
        // SAFETY: an ioctl without argument on a perf event descriptor.
        unsafe {
            libc::ioctl(self.0, req as _, 0);
        }
    }
    fn read(&self) -> u64 {
        let mut v: u64 = 0;
        // SAFETY: reads 8 bytes into `v`.
        unsafe {
            libc::read(self.0, &mut v as *mut u64 as *mut libc::c_void, 8);
        }
        v
    }
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let names = args.first().expect("cases");
    let decide = args.get(1).map(|s| s == "decide").unwrap_or(false);
    let n: usize = args.get(2).and_then(|s| s.parse().ok()).unwrap_or(20_000);
    // cycles, instructions, branch misses, L1D read misses
    let events = [
        (PERF_TYPE_HARDWARE, 0u64),
        (PERF_TYPE_HARDWARE, 1),
        (PERF_TYPE_HARDWARE, 5),
        // L1D (0) | read (0 << 8) | miss (1 << 16)
        (PERF_TYPE_HW_CACHE, 1 << 16),
    ];
    let counters: Vec<Option<Counter>> =
        events.iter().map(|(t, c)| Counter::open(*t, *c)).collect();
    println!(
        "{:18} {:>10} {:>10} {:>5} {:>8} {:>8}",
        "case", "cycles", "instrs", "IPC", "br-miss", "L1d-miss"
    );
    for name in names.split(',') {
        let c = fixture::load_named(name, 10_000);
        let (full, dec) = c.artifacts().unwrap();
        let set: UncheckedPolicySet = UncheckedPolicySet::from_bytes(&full).unwrap();
        let dset = UncheckedPolicySet::<kind::DecisionProgram>::from_bytes(&dec).unwrap();
        let (store, packed) = c.packed();
        let mut vm = Vm::new();
        let mut run = |k: usize| {
            for i in 0..k {
                let p = &packed[i % packed.len()];
                if decide {
                    black_box(dset.decide(&mut vm, &store, black_box(p)).unwrap());
                } else {
                    black_box(set.is_authorized(&mut vm, &store, black_box(p)).unwrap());
                }
            }
        };
        run(n / 10 + 1);
        for c in counters.iter().flatten() {
            c.ctl(PERF_EVENT_IOC_RESET);
            c.ctl(PERF_EVENT_IOC_ENABLE);
        }
        run(n);
        for c in counters.iter().flatten() {
            c.ctl(PERF_EVENT_IOC_DISABLE);
        }
        let v: Vec<Option<f64>> = counters
            .iter()
            .map(|c| c.as_ref().map(|c| c.read() as f64 / n as f64))
            .collect();
        let f = |x: Option<f64>| x.map(|x| format!("{x:.0}")).unwrap_or("-".into());
        let ipc = match (v[0], v[1]) {
            (Some(a), Some(b)) if a > 0.0 => format!("{:.2}", b / a),
            _ => "-".into(),
        };
        println!(
            "{:18} {:>10} {:>10} {:>5} {:>8} {:>8}",
            name,
            f(v[0]),
            f(v[1]),
            ipc,
            f(v[2]),
            f(v[3])
        );
    }
}
