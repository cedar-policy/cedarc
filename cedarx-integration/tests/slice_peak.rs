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

//! The peak of the allocations while a sliced set loads, with a counting global allocator.
//!
//! The loader decodes the whole compiled policy set (`decode_policy_set`) before it slices, so the
//! peak of a sliced load is that of the unsliced decode and the slice, not that of the sliced set
//! that remains. `from_bytes` also copies its input slice once for the decoder, which takes a
//! `&Vec<u8>`; the copy is dropped after the decode. `from_vec` does not make it. The test measures
//! both and asserts the margins below, with the numbers printed (`--nocapture`).
//!
//! The counter is global, so this file has one test function: libtest runs tests on threads, and
//! another test's allocations would move the counters.

use cedarx_integration::compile_bytes;
use std::alloc::{GlobalAlloc, Layout, System};
use std::str::FromStr;
use std::sync::atomic::{AtomicUsize, Ordering::SeqCst};

use cedar_policy::Schema;
use cedarx::{
    EntityUid, SliceWith, UncheckedPolicySet, UncheckedSlicedDecisionSet, UncheckedSlicedPolicySet,
    kind,
};

static LIVE: AtomicUsize = AtomicUsize::new(0);
static PEAK: AtomicUsize = AtomicUsize::new(0);

/// `System`, counting the live bytes and their maximum since the last `PEAK.store`.
struct Counting;

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        let p = unsafe { System.alloc(l) };
        let n = LIVE.fetch_add(l.size(), SeqCst) + l.size();
        PEAK.fetch_max(n, SeqCst);
        p
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        LIVE.fetch_sub(l.size(), SeqCst);
        unsafe { System.dealloc(p, l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, n: usize) -> *mut u8 {
        let q = unsafe { System.realloc(p, l, n) };
        if n > l.size() {
            let v = LIVE.fetch_add(n - l.size(), SeqCst) + n - l.size();
            PEAK.fetch_max(v, SeqCst);
        } else {
            LIVE.fetch_sub(l.size() - n, SeqCst);
        }
        q
    }
}

#[global_allocator]
static ALLOC: Counting = Counting;

const SCHEMA: &str = r#"
entity Group in [Group];
entity User in [Group] { level: Long };
entity Doc in [Group] { owner: User, public: Bool };
action read appliesTo { principal: User, resource: Doc, context: {} };
"#;

const POLICIES: usize = 300;

/// What a measured call allocated, above the live bytes when it started.
#[derive(Debug)]
struct Cost {
    /// The maximum of the live bytes during the call, minus the start.
    peak: usize,
    /// The live bytes after the call, minus the start, with the result still alive. Negative for
    /// `from_vec`: the call frees the `Vec` that was live at the start.
    live: isize,
}

/// Run `f`, returning its result (kept alive) and its cost.
fn measure<T>(f: impl FnOnce() -> T) -> (T, Cost) {
    let base = LIVE.load(SeqCst);
    PEAK.store(base, SeqCst);
    let out = f();
    let cost = Cost {
        peak: PEAK.load(SeqCst) - base,
        live: LIVE.load(SeqCst) as isize - base as isize,
    };
    (out, cost)
}

#[test]
fn loading_peak_of_a_sliced_set() {
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let mut text = String::new();
    for i in 0..POLICIES {
        text += &format!(
            "permit(principal, action, resource == Doc::\"d{i}\") when {{ resource.owner.level > {i} && principal.level < {} }};\n",
            i + 3
        );
    }
    let ps = cedar_policy::PolicySet::from_str(&text).unwrap();
    let full = compile_bytes::<kind::FullProgram>(&schema, &ps).unwrap();
    let dec = compile_bytes::<kind::DecisionProgram>(&schema, &ps).unwrap();
    let with = &SliceWith::new().resource(EntityUid::parse_type("Doc", "d7"));
    let n = full.len();

    // the clones are made before each measure, so the caller holds the bytes in both cases
    let c1 = full.clone();
    let (a, from_bytes) = measure(|| {
        UncheckedSlicedPolicySet::from_bytes(
            &c1,
            with,
            &cedarx::SliceOptions {
                optimize: true,
                hierarchy: None,
            },
        )
        .unwrap()
    });
    drop(a);
    let c2 = full.clone();
    let (b, from_vec) = measure(move || {
        UncheckedSlicedPolicySet::from_vec(
            c2,
            with,
            &cedarx::SliceOptions {
                optimize: true,
                hierarchy: None,
            },
        )
        .unwrap()
    });
    // `from_vec` took the clone and freed it, so its `live` is below the start by the clone; the
    // set is what remains
    let kept = b.len();
    drop(b);

    let (p, plain_bytes) = measure(|| {
        UncheckedPolicySet::<kind::FullProgram>::from_bytes_with(
            &c1,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap()
    });
    drop(p);
    let c3 = full.clone();
    let (p, plain_vec) = measure(move || {
        UncheckedPolicySet::<kind::FullProgram>::from_vec_with(
            c3,
            &cedarx::LoadOptions { optimize: true },
        )
        .unwrap()
    });
    drop(p);

    let d1 = dec.clone();
    let (d, dec_bytes) = measure(|| {
        UncheckedSlicedDecisionSet::from_bytes(
            &d1,
            with,
            &cedarx::SliceOptions {
                optimize: true,
                hierarchy: None,
            },
        )
        .unwrap()
    });
    drop(d);

    eprintln!("artifact {n} bytes, {POLICIES} policies, kept {kept}");
    eprintln!("sliced, from_bytes: {from_bytes:?}");
    eprintln!("sliced, from_vec:   {from_vec:?}");
    eprintln!("plain,  from_bytes: {plain_bytes:?}");
    eprintln!("plain,  from_vec:   {plain_vec:?}");
    eprintln!("sliced decision, from_bytes: {dec_bytes:?}");

    // `from_vec` does not copy the compiled policy set. The plain load peaks while it decodes, so
    // its peak is lower by the size of the compiled policy set. The sliced load has a later peak,
    // in `slice_program` (the copy is dropped by then), so `from_vec` lowers it by less; it never
    // raises it.
    assert!(
        plain_bytes.peak >= plain_vec.peak + n * 4 / 5,
        "plain peak from_bytes {} from_vec {} artifact {n}",
        plain_bytes.peak,
        plain_vec.peak
    );
    assert!(
        from_bytes.peak >= from_vec.peak,
        "{from_bytes:?} {from_vec:?}"
    );
    // the peak of a sliced load is the unsliced decode: the set that remains is a small part of it
    assert!(
        from_bytes.live * 10 < from_bytes.peak as isize,
        "live after {} peak {}",
        from_bytes.live,
        from_bytes.peak
    );
    assert!(
        from_bytes.live < n as isize,
        "the sliced set holds {} bytes, the artifact {n}",
        from_bytes.live
    );
    assert!(
        from_bytes.live < plain_bytes.live / 4,
        "{} against {}",
        from_bytes.live,
        plain_bytes.live
    );
}
