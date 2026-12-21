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

//! The cost per request of adding entities to a 100-entity store for one request
//! (`docs/ENTITY_OVERLAY_DESIGN.md` §11, Measurements), against the existing path and against
//! building a store that holds all the entities.
//!
//!     cargo run --release --features overlay --example overlay_cost [-- <rounds> [ms per round]]
//!
//! Prints, for each row, the
//! minimum over the rounds of the mean time per call in ns, and the allocations per call (counted
//! on this thread over 64 calls after warm-up). The `Entity` values of the added entities are built
//! once, outside the timed loop; the rebuild rows clone the 100 base entities and the added ones
//! in the loop, as a caller who holds a `Vec<Entity>` has to.
//!
//! Sections: `A` the whole call (full and decision programs, checked and unchecked); `B` the
//! phases of the overlay call, by timing `probe_open_overlay` (packing, `prepare_overlay` and, if
//! checked, `check_overlay`) and `probe_reprepare` (`prepare_overlay` alone), the run being the
//! whole call minus the open; `C` a set that reads the principal in eight policies, run on a base
//! principal and on an added principal, which shows the cost of the overlay lookup that misses and
//! the one that hits; `D` the largest sets the overlay accepts, on a base with 64 more groups.

use cedarx_integration::{compile_bytes, compile_schema_bytes};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::BTreeMap;
use std::hint::black_box;
use std::str::FromStr;
use std::time::{Duration, Instant};

use cedar_policy::Schema;
use cedarx::{
    CompiledSchema, Entity, EntityUid, PackedRequest, PolicySet, Request, Response, Store,
    UncheckedStore, Value, Vm, kind,
};

struct Counting;

thread_local! {
    static ON: Cell<bool> = const { Cell::new(false) };
    static ALLOCS: Cell<usize> = const { Cell::new(0) };
}

fn note() {
    if ON.with(|c| c.get()) {
        ALLOCS.with(|c| c.set(c.get() + 1));
    }
}

unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, l: Layout) -> *mut u8 {
        note();
        unsafe { System.alloc(l) }
    }
    unsafe fn alloc_zeroed(&self, l: Layout) -> *mut u8 {
        note();
        unsafe { System.alloc_zeroed(l) }
    }
    unsafe fn dealloc(&self, p: *mut u8, l: Layout) {
        unsafe { System.dealloc(p, l) }
    }
    unsafe fn realloc(&self, p: *mut u8, l: Layout, new: usize) -> *mut u8 {
        note();
        unsafe { System.realloc(p, l, new) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

const SCHEMA: &str = r#"
entity Group in [Group];
entity User in [Group] {
  level: Long,
  boss?: User,
  name?: String,
} tags String;
entity Doc in [Group] {
  owner: User,
  public: Bool,
};
action read, write appliesTo {
  principal: User,
  resource: Doc,
  context: {},
};
"#;

const POLICIES: &str = r#"
@id("p0") permit(principal, action == Action::"read", resource)
  when { principal in Group::"admins" };
@id("p1") permit(principal, action, resource)
  when { resource.owner == principal };
@id("p2") permit(principal, action, resource)
  when { principal has boss && principal.boss.level > 3 };
@id("p3") permit(principal, action, resource)
  when { principal.hasTag("badge") && principal.getTag("badge") == "gold" };
@id("p4") forbid(principal, action == Action::"write", resource in Group::"locked")
  when { !(principal in Group::"admins") };
@id("p5") permit(principal, action, resource)
  when { principal.level == 7 && principal.level * 4611686018427387904 > 0 };
@id("p6") permit(principal, action == Action::"write", resource)
  when { resource.owner.level > 8 };
@id("p7") permit(principal, action == Action::"read", resource)
  when { resource in Group::"public" };
@id("p8") forbid(principal, action, resource)
  when { principal in Group::"banned" || resource.owner in Group::"banned" };
"#;

/// Eight policies that each read the principal's entity, none of which is true for the requests
/// below, so that every policy runs.
const READS: &str = r#"
@id("r0") permit(principal, action, resource) when { principal.level > 100 };
@id("r1") permit(principal, action, resource) when { principal in Group::"g1" && principal.level > 100 };
@id("r2") permit(principal, action, resource) when { principal in Group::"g2" && principal.level > 100 };
@id("r3") permit(principal, action, resource) when { principal in Group::"g4" && principal.level > 100 };
@id("r4") permit(principal, action, resource) when { principal has boss && principal.boss.level > 100 };
@id("r5") permit(principal, action, resource) when { principal.hasTag("nope") };
@id("r6") permit(principal, action, resource) when { principal in Group::"g6" && principal.level > 100 };
@id("r7") permit(principal, action, resource) when { principal in Group::"locked" && principal.level > 100 };
"#;

fn uid(ty: &str, id: impl Into<String>) -> EntityUid {
    EntityUid::parse_type(ty, id)
}

fn user(i: usize) -> EntityUid {
    uid("User", format!("u{i}"))
}

/// 14 groups, `users` users and `docs` documents.
fn base_entities(users: usize, docs: usize) -> Vec<Entity> {
    let mut es = Vec::new();
    for i in 0..10 {
        let mut g = Entity::new(uid("Group", format!("g{i}")));
        if i < 9 {
            g = g.parent(uid("Group", format!("g{}", i + 1)));
        }
        es.push(g);
    }
    es.push(Entity::new(uid("Group", "admins")).parent(uid("Group", "g7")));
    es.push(Entity::new(uid("Group", "locked")));
    es.push(Entity::new(uid("Group", "public")));
    es.push(Entity::new(uid("Group", "banned")));
    for i in 0..users {
        let mut u = Entity::new(user(i))
            .attr("level", Value::Long((i % 11) as i64))
            .parent(uid("Group", format!("g{}", i % 10)));
        if i % 7 == 0 {
            u = u.parent(uid("Group", "admins"));
        }
        if i % 5 == 0 && i > 0 {
            u = u.attr("boss", Value::EntityUid(user(i - 1)));
        }
        if i % 3 == 0 {
            let b = if i % 2 == 0 { "gold" } else { "silver" };
            u = u.tag("badge", Value::String(b.into()));
        }
        es.push(u);
    }
    for i in 0..docs {
        let mut d = Entity::new(uid("Doc", format!("d{i}")))
            .attr("owner", Value::EntityUid(user(i % users.max(1))))
            .attr("public", Value::Bool(i % 2 == 0))
            .parent(uid("Group", format!("g{}", i % 10)));
        if i % 4 == 0 {
            d = d.parent(uid("Group", "locked"));
        }
        if i % 6 == 0 {
            d = d.parent(uid("Group", "public"));
        }
        es.push(d);
    }
    es
}

/// The added entities: a user with an attribute, a tag, an entity attribute and two parents, and
/// a document that it owns.
fn added(k: usize) -> Vec<Entity> {
    let n0 = Entity::new(uid("User", "n0"))
        .attr("level", Value::Long(7))
        .attr("boss", Value::EntityUid(user(3)))
        .tag("badge", Value::String("gold".into()))
        .parent(uid("Group", "g3"))
        .parent(uid("Group", "admins"));
    let nd0 = Entity::new(uid("Doc", "nd0"))
        .attr("owner", Value::EntityUid(uid("User", "n0")))
        .attr("public", Value::Bool(true))
        .parent(uid("Group", "g2"));
    match k {
        0 => vec![],
        1 => vec![n0],
        _ => vec![n0, nd0],
    }
}

fn request(p: EntityUid, a: &str, r: EntityUid) -> Request {
    Request {
        principal: p,
        action: uid("Action", a),
        resource: r,
        context: BTreeMap::new(),
    }
}

/// Sixteen requests on entities of the base.
fn base_requests() -> Vec<PackedRequest> {
    (0..16)
        .map(|i| {
            let q = request(
                user((i * 7) % 60),
                ["read", "write"][i % 2],
                uid("Doc", format!("d{}", (i * 5) % 26)),
            );
            PackedRequest::new(&q).unwrap()
        })
        .collect()
}

/// Sixteen requests whose principal is the added user, and whose resource is the added document
/// if `k == 2`.
fn added_requests(k: usize) -> Vec<PackedRequest> {
    (0..16)
        .map(|i| {
            let r = if k == 2 {
                uid("Doc", "nd0")
            } else {
                uid("Doc", format!("d{}", (i * 5) % 26))
            };
            PackedRequest::new(&request(uid("User", "n0"), ["read", "write"][i % 2], r)).unwrap()
        })
        .collect()
}

struct Opts {
    rounds: usize,
    ms: u64,
}

/// The minimum over the rounds of the mean time of `f`, and its allocations per call.
fn measure(o: &Opts, f: &mut dyn FnMut(usize)) -> (f64, f64) {
    for i in 0..256 {
        f(i);
    }
    let mut best = f64::MAX;
    for _ in 0..o.rounds {
        let (mut n, t0) = (0usize, Instant::now());
        while t0.elapsed() < Duration::from_millis(o.ms) {
            for _ in 0..16 {
                f(n);
                n += 1;
            }
        }
        best = best.min(t0.elapsed().as_nanos() as f64 / n as f64);
    }
    ALLOCS.with(|c| c.set(0));
    ON.with(|c| c.set(true));
    for i in 0..64 {
        f(i);
    }
    ON.with(|c| c.set(false));
    (best, ALLOCS.with(|c| c.get()) as f64 / 64.0)
}

fn row(o: &Opts, name: &str, f: &mut dyn FnMut(usize)) -> f64 {
    let (ns, al) = measure(o, f);
    println!("{name:<58} {ns:>10.1} ns {al:>7.2} allocs");
    ns
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let o = Opts {
        rounds: args.first().and_then(|s| s.parse().ok()).unwrap_or(9),
        ms: args.get(1).and_then(|s| s.parse().ok()).unwrap_or(100),
    };
    let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
    let cesc = compile_schema_bytes(&schema).unwrap();
    let cs = CompiledSchema::from_bytes(&cesc).unwrap().into_shared();
    let ps = cedar_policy::PolicySet::from_str(POLICIES).unwrap();
    let rps = cedar_policy::PolicySet::from_str(READS).unwrap();
    let full: PolicySet<kind::FullProgram> = PolicySet::from_bytes(
        &cs,
        &compile_bytes::<kind::FullProgram>(&schema, &ps).unwrap(),
    )
    .unwrap();
    let dec: PolicySet<kind::DecisionProgram> = PolicySet::from_bytes(
        &cs,
        &compile_bytes::<kind::DecisionProgram>(&schema, &ps).unwrap(),
    )
    .unwrap();
    let rfull: PolicySet<kind::FullProgram> = PolicySet::from_bytes(
        &cs,
        &compile_bytes::<kind::FullProgram>(&schema, &rps).unwrap(),
    )
    .unwrap();

    let ents = base_entities(60, 26);
    let ustore = UncheckedStore::new(ents.clone()).unwrap();
    let cstore = Store::new(&cs, ents.clone()).unwrap();
    println!(
        "base: {} entities, {} policies, {} reading policies",
        ents.len(),
        9,
        8
    );

    let mut vm = Vm::new();
    let mut resp = Response::default();
    let breq = base_requests();
    let adds = [added(0), added(1), added(2)];

    // A. The whole call.
    for checked in [false, true] {
        for is_full in [true, false] {
            let path = if checked { "checked" } else { "unchecked" };
            let prog = if is_full { "full" } else { "decision" };
            println!("\n== A: {path}, {prog} program ==");
            // the existing method on the base requests
            let ex = &mut |i: usize| match (checked, is_full) {
                (false, true) => full
                    .inner()
                    .is_authorized_into(&mut vm, &ustore, &breq[i % 16], &mut resp)
                    .unwrap(),
                (false, false) => {
                    black_box(dec.inner().decide(&mut vm, &ustore, &breq[i % 16]).unwrap());
                }
                (true, true) => full
                    .is_authorized_packed_into(&mut vm, &cstore, &breq[i % 16], &mut resp)
                    .unwrap(),
                (true, false) => {
                    black_box(dec.decide_packed(&mut vm, &cstore, &breq[i % 16]).unwrap());
                }
            };
            row(&o, "no added entity (existing method)", ex);
            #[allow(clippy::needless_range_loop)]
            for k in 0..3usize {
                for scen in ["base", "added"] {
                    if k == 0 && scen == "added" {
                        continue;
                    }
                    let mut reqs = if scen == "base" {
                        base_requests()
                    } else {
                        added_requests(k)
                    };
                    let a = &adds[k];
                    let name = if k == 0 {
                        "with_entities(&[])".to_string()
                    } else {
                        format!("k={k}, overlay, request on {scen} entities")
                    };
                    let f = &mut |i: usize| {
                        let p = &mut reqs[i % 16];
                        match (checked, is_full) {
                            (false, true) => full
                                .inner()
                                .is_authorized_with_entities_into(&mut vm, &ustore, p, a, &mut resp)
                                .unwrap(),
                            (false, false) => {
                                black_box(
                                    dec.inner()
                                        .decide_with_entities(&mut vm, &ustore, p, a)
                                        .unwrap(),
                                );
                            }
                            (true, true) => full
                                .is_authorized_with_entities_into(&mut vm, &cstore, p, a, &mut resp)
                                .unwrap(),
                            (true, false) => {
                                black_box(
                                    dec.decide_with_entities(&mut vm, &cstore, p, a).unwrap(),
                                );
                            }
                        }
                    };
                    row(&o, &name, f);
                }
            }
            #[allow(clippy::needless_range_loop)]
            for k in 1..3usize {
                for scen in ["base", "added"] {
                    let reqs = if scen == "base" {
                        base_requests()
                    } else {
                        added_requests(k)
                    };
                    let a = &adds[k];
                    let name = format!("k={k}, Store::new(base ++ added) per request, {scen}");
                    let f = &mut |i: usize| {
                        let all: Vec<Entity> = ents.iter().chain(a).cloned().collect();
                        let p = &reqs[i % 16];
                        if checked {
                            let s = Store::new(&cs, all).unwrap();
                            if is_full {
                                full.is_authorized_packed_into(&mut vm, &s, p, &mut resp)
                                    .unwrap();
                            } else {
                                black_box(dec.decide_packed(&mut vm, &s, p).unwrap());
                            }
                        } else {
                            let s = UncheckedStore::new(all).unwrap();
                            if is_full {
                                full.inner()
                                    .is_authorized_into(&mut vm, &s, p, &mut resp)
                                    .unwrap();
                            } else {
                                black_box(dec.inner().decide(&mut vm, &s, p).unwrap());
                            }
                        }
                    };
                    row(&o, &name, f);
                }
            }
        }
    }

    // B. The phases, full program, request on the added entities.
    println!("\n== B: phases of an overlay call (full program) ==");
    #[allow(clippy::needless_range_loop)]
    for k in 1..3usize {
        let a = &adds[k];
        let mut reqs = added_requests(k);
        let name = |s: &str| format!("k={k}, {s}");
        let t_open = row(&o, &name("pack + prepare_overlay (unchecked)"), &mut |i| {
            full.inner()
                .probe_open_overlay(&mut vm, &ustore, &mut reqs[i % 16], a, None)
                .unwrap();
        });
        full.inner()
            .probe_open_overlay(&mut vm, &ustore, &mut reqs[0], a, None)
            .unwrap();
        let t_prep = row(&o, &name("prepare_overlay alone"), &mut |_| {
            black_box(full.inner().probe_reprepare(&mut vm, &ustore));
        });
        let t_chk = row(
            &o,
            &name("pack + prepare_overlay + check_overlay (checked)"),
            &mut |i| {
                full.inner()
                    .probe_open_overlay(&mut vm, &ustore, &mut reqs[i % 16], a, Some(&cs))
                    .unwrap();
            },
        );
        let t_all = row(&o, &name("whole call (unchecked)"), &mut |i| {
            full.inner()
                .is_authorized_with_entities_into(&mut vm, &ustore, &mut reqs[i % 16], a, &mut resp)
                .unwrap();
        });
        println!(
            "  k={k}: packing {:.1}, prepare_overlay {:.1}, check_overlay {:.1}, VM run {:.1} ns",
            t_open - t_prep,
            t_prep,
            t_chk - t_open,
            t_all - t_open
        );
    }

    // C. A set that reads the principal eight times.
    println!("\n== C: eight policies read the principal (full program, unchecked) ==");
    let a1 = &adds[1];
    let mut rb = base_requests();
    let mut ra = added_requests(1);
    let t_plain = row(&o, "existing method, base principal", &mut |i| {
        rfull
            .inner()
            .is_authorized_into(&mut vm, &ustore, &breq[i % 16], &mut resp)
            .unwrap();
    });
    let t_wb = row(
        &o,
        "k=1 overlay, base principal (overlay misses, base hits)",
        &mut |i| {
            rfull
                .inner()
                .is_authorized_with_entities_into(&mut vm, &ustore, &mut rb[i % 16], a1, &mut resp)
                .unwrap();
        },
    );
    let t_ob = row(&o, "  open only, base principal", &mut |i| {
        rfull
            .inner()
            .probe_open_overlay(&mut vm, &ustore, &mut rb[i % 16], a1, None)
            .unwrap();
    });
    let t_wa = row(
        &o,
        "k=1 overlay, added principal (overlay hits)",
        &mut |i| {
            rfull
                .inner()
                .is_authorized_with_entities_into(&mut vm, &ustore, &mut ra[i % 16], a1, &mut resp)
                .unwrap();
        },
    );
    let t_oa = row(&o, "  open only, added principal", &mut |i| {
        rfull
            .inner()
            .probe_open_overlay(&mut vm, &ustore, &mut ra[i % 16], a1, None)
            .unwrap();
    });
    let combined: Vec<Entity> = ents.iter().chain(a1).cloned().collect();
    let rstore = UncheckedStore::new(combined).unwrap();
    let ra2 = added_requests(1);
    let t_rs = row(
        &o,
        "existing method on the rebuilt store, added principal",
        &mut |i| {
            rfull
                .inner()
                .is_authorized_into(&mut vm, &rstore, &ra2[i % 16], &mut resp)
                .unwrap();
        },
    );
    println!(
        "  VM run only: existing {t_plain:.1}; overlay, base principal {:.1}; overlay, added principal {:.1}; rebuilt store, added principal {t_rs:.1} ns",
        t_wb - t_ob,
        t_wa - t_oa
    );

    // D. The limits: 16 added users, each with one parent, and each with 16 parents whose closed
    // ancestors number 64 (16 chains of four groups `c<j>_0 in c<j>_1 in c<j>_2 in c<j>_3`).
    println!("\n== D: 16 added entities (full program, unchecked) ==");
    let mut dents = ents.clone();
    for j in 0..16 {
        for d in 0..4 {
            let mut g = Entity::new(uid("Group", format!("c{j}_{d}")));
            if d < 3 {
                g = g.parent(uid("Group", format!("c{j}_{}", d + 1)));
            }
            dents.push(g);
        }
    }
    let dstore = UncheckedStore::new(dents.clone()).unwrap();
    println!("base: {} entities", dents.len());
    for (name, np) in [
        ("1 parent each", 1usize),
        ("16 parents each, 64 ancestors each", 16),
    ] {
        let a16: Vec<Entity> = (0..16)
            .map(|i| {
                let mut e =
                    Entity::new(uid("User", format!("s{i}"))).attr("level", Value::Long(i as i64));
                for j in 0..np {
                    e = e.parent(uid("Group", format!("c{j}_0")));
                }
                e
            })
            .collect();
        let mut reqs = base_requests();
        let t_open = row(
            &o,
            &format!("k=16, {name}: pack + prepare_overlay"),
            &mut |i| {
                full.inner()
                    .probe_open_overlay(&mut vm, &dstore, &mut reqs[i % 16], &a16, None)
                    .unwrap();
            },
        );
        let t_prep = row(
            &o,
            &format!("k=16, {name}: prepare_overlay alone"),
            &mut |_| {
                black_box(full.inner().probe_reprepare(&mut vm, &dstore));
            },
        );
        let t_all = row(&o, &format!("k=16, {name}: whole call"), &mut |i| {
            full.inner()
                .is_authorized_with_entities_into(
                    &mut vm,
                    &dstore,
                    &mut reqs[i % 16],
                    &a16,
                    &mut resp,
                )
                .unwrap();
        });
        println!(
            "  packing {:.1}, prepare_overlay {:.1}, VM run {:.1} ns",
            t_open - t_prep,
            t_prep,
            t_all - t_open
        );
        row(
            &o,
            &format!("k=16, {name}: UncheckedStore::new(base ++ added)"),
            &mut |i| {
                let all: Vec<Entity> = dents.iter().chain(&a16).cloned().collect();
                let s = UncheckedStore::new(all).unwrap();
                full.inner()
                    .is_authorized_into(&mut vm, &s, &reqs[i % 16], &mut resp)
                    .unwrap();
            },
        );
    }
}
