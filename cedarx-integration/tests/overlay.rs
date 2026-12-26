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

//! Entities added to a store for one request (`docs/ENTITY_OVERLAY_DESIGN.md` §11).
//!
//! The reference for every case is the store that holds all the entities: the base entities and
//! the added ones given to `Store::new` (checked) or `UncheckedStore::new` (unchecked). The test
//! authorizes the same requests on the base store with the added entities passed to
//! `*_with_entities`, and on the reference store with the existing methods, and compares the
//! `Response` (decision, determining policies, erroring policies) or the `Decision`.

use cedarx_integration::{compile_bytes, compile_schema_bytes};
use std::alloc::{GlobalAlloc, Layout, System};
use std::cell::Cell;
use std::collections::{BTreeMap, HashSet};
use std::str::FromStr;
use std::sync::{Arc, OnceLock};

use cedar_policy::{PolicyId, Schema};
use cedarx::{
    AuthzError, CompiledSchema, Decision, EntitiesError, Entity, EntityUid, LoadedRequest,
    PolicySet, Request, Response, SchemaError, Session, Store, UncheckedSession, UncheckedStore,
    Value, Vm, kind,
};

// An allocator that counts the allocations of the threads that ask it to.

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

/// The allocations that `f` makes on this thread.
fn allocations<R>(f: impl FnOnce() -> R) -> (R, usize) {
    ALLOCS.with(|c| c.set(0));
    ON.with(|c| c.set(true));
    let r = f();
    ON.with(|c| c.set(false));
    (r, ALLOCS.with(|c| c.get()))
}

/// The number of entries from which a store is searched with hints (`HINTED_MIN` of the crate).
const HINTED_MIN: usize = 48;

// The schema, the policies, the compiled policy sets.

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

struct Arts {
    cesc: Vec<u8>,
    full: Vec<u8>,
    dec: Vec<u8>,
    /// A set with one template and one link, for the refusal test.
    tfull: Vec<u8>,
}

fn arts() -> &'static Arts {
    static A: OnceLock<Arts> = OnceLock::new();
    A.get_or_init(|| {
        let (schema, _) = Schema::from_cedarschema_str(SCHEMA).unwrap();
        let ps = cedar_policy::PolicySet::from_str(POLICIES).unwrap();
        let mut tps = ps.clone();
        tps.add_template(
            cedar_policy::Template::parse(
                Some(PolicyId::new("T")),
                "permit(principal == ?principal, action, resource);",
            )
            .unwrap(),
        )
        .unwrap();
        let slot = cedar_policy::EntityUid::from_str(r#"User::"u1""#).unwrap();
        tps.link(
            PolicyId::new("T"),
            PolicyId::new("L"),
            std::collections::HashMap::from([(cedar_policy::SlotId::principal(), slot)]),
        )
        .unwrap();
        Arts {
            cesc: compile_schema_bytes(&schema).unwrap(),
            full: compile_bytes::<kind::FullProgram>(&schema, &ps).unwrap(),
            dec: compile_bytes::<kind::DecisionProgram>(&schema, &ps).unwrap(),
            tfull: compile_bytes::<kind::FullProgram>(&schema, &tps).unwrap(),
        }
    })
}

/// The sets of one compiled schema: the checked ones, and the unchecked sets inside them.
struct Env {
    cs: Arc<CompiledSchema>,
    full: PolicySet<kind::FullProgram>,
    dec: PolicySet<kind::DecisionProgram>,
}

fn env(optims: bool) -> Env {
    let a = arts();
    let cs = CompiledSchema::from_bytes(&a.cesc).unwrap().into_shared();
    let (full, dec) = if optims {
        (
            PolicySet::from_bytes_with(&cs, &a.full, &cedarx::LoadOptions { optimize: true })
                .unwrap(),
            PolicySet::from_bytes_with(&cs, &a.dec, &cedarx::LoadOptions { optimize: true })
                .unwrap(),
        )
    } else {
        (
            PolicySet::from_bytes(&cs, &a.full).unwrap(),
            PolicySet::from_bytes(&cs, &a.dec).unwrap(),
        )
    };
    Env { cs, full, dec }
}

// The entities.

fn uid(ty: &str, id: impl Into<String>) -> EntityUid {
    EntityUid::parse_type(ty, id)
}

fn user(i: usize) -> EntityUid {
    uid("User", format!("u{i}"))
}

/// About `users + docs + 14` entities: ten groups in a chain, three more groups, `users` users
/// and `docs` documents. Some users have the parent `Group::"ghost"` or `Group::"zz"`, which are
/// not entities of the store.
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
        if i % 11 == 0 {
            u = u.parent(uid("Group", "ghost"));
        }
        if i % 13 == 0 {
            u = u.parent(uid("Group", "zz"));
        }
        if i % 17 == 16 {
            u = u.parent(uid("Group", "banned"));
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

/// A base store, checked and unchecked.
struct Base {
    ents: Vec<Entity>,
    users: usize,
    ustore: UncheckedStore,
    cstore: Store,
}

fn base(env: &Env, users: usize, docs: usize) -> Base {
    let ents = base_entities(users, docs);
    Base {
        ustore: UncheckedStore::new(ents.clone()).unwrap(),
        cstore: Store::new(&env.cs, ents.clone()).unwrap(),
        ents,
        users,
    }
}

struct Rng(u64);

impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    fn chance(&mut self, num: usize, den: usize) -> bool {
        self.below(den) < num
    }
}

/// The UIDs an added entity may name as a parent, besides the base groups and the added groups.
const ADDED_GROUPS: usize = 4;
const ADDED_USERS: usize = 8;
const ADDED_DOCS: usize = 5;

fn a_user(i: usize) -> EntityUid {
    uid("User", format!("n{i}"))
}
fn a_doc(i: usize) -> EntityUid {
    uid("Doc", format!("nd{i}"))
}
fn a_group(i: usize) -> EntityUid {
    uid("Group", format!("ng{i}"))
}

/// A group that an added entity names as a parent: a base group, a group that is only named, an
/// unknown group, or an added group (which may be, or not be, among the entities added).
fn parent_group(r: &mut Rng) -> EntityUid {
    match r.below(10) {
        0..=4 => uid("Group", format!("g{}", r.below(10))),
        5 => uid("Group", "admins"),
        6 => uid("Group", ["locked", "public", "banned"][r.below(3)]),
        7 => uid("Group", ["ghost", "zz", "unknown"][r.below(3)]),
        _ => a_group(r.below(ADDED_GROUPS)),
    }
}

/// A user for an attribute value: a base user, an added one, or one that is nowhere.
fn user_ref(r: &mut Rng, base: &Base) -> EntityUid {
    match r.below(4) {
        0 | 1 => user(r.below(base.users)),
        2 => a_user(r.below(ADDED_USERS)),
        _ => uid("User", "nobody"),
    }
}

/// An added entity of the schema. `conforming` false makes one change that the schema rejects.
fn gen_entity(r: &mut Rng, base: &Base, id: &EntityUid, conforming: bool) -> Entity {
    let mut e = Entity::new(id.clone());
    let np = if id.eid == "ghost" {
        0
    } else {
        [0, 1, 1, 2, 3][r.below(5)]
    };
    for _ in 0..np {
        let p = parent_group(r);
        if r.chance(1, 8) {
            e = e.parent(p.clone());
        }
        e = e.parent(p);
    }
    match id.ty.encoded() {
        "User" => {
            let level = if r.chance(1, 4) {
                7
            } else {
                r.below(11) as i64
            };
            e = e.attr("level", Value::Long(level));
            if r.chance(1, 2) {
                e = e.attr("boss", Value::EntityUid(user_ref(r, base)));
            }
            if r.chance(1, 3) {
                e = e.attr("name", Value::String(format!("name{}", r.below(5))));
            }
            if r.chance(1, 2) {
                let b = if r.chance(1, 2) { "gold" } else { "silver" };
                e = e.tag("badge", Value::String(b.into()));
            }
        }
        "Doc" => {
            e = e.attr("owner", Value::EntityUid(user_ref(r, base)));
            e = e.attr("public", Value::Bool(r.chance(1, 2)));
        }
        _ => {}
    }
    if !conforming {
        e = match (id.ty.encoded(), r.below(5)) {
            ("User", 0) => e.attr("level", Value::String("high".into())),
            ("User", 1) => e.attr("extra", Value::Long(1)),
            ("User", 2) => {
                e.attrs.remove("level");
                e
            }
            ("Doc", 0) => {
                e.attrs.remove("owner");
                e
            }
            (_, 3) => e.parent(user(0)),
            (_, 4) => e.tag("badge", Value::Long(1)),
            (_, _) => e.attr("public", Value::Long(3)),
        };
    }
    e
}

/// A random set of added entities with distinct UIDs, none of them in the store, and none with an
/// added entity among its parents.
fn gen_added(r: &mut Rng, base: &Base, conforming: bool) -> Vec<Entity> {
    let mut cands: Vec<EntityUid> = Vec::new();
    cands.extend((0..ADDED_USERS).map(a_user));
    cands.extend((0..ADDED_DOCS).map(a_doc));
    cands.extend((0..ADDED_GROUPS).map(a_group));
    cands.push(uid("Group", "ghost"));
    let k = match r.below(10) {
        0 => 0,
        1..=4 => 1,
        5..=7 => 2,
        8 => 3 + r.below(3),
        _ => 6 + r.below(11),
    };
    let mut ids = Vec::new();
    while ids.len() < k && !cands.is_empty() {
        ids.push(cands.swap_remove(r.below(cands.len())));
    }
    let mut es: Vec<Entity> = ids.iter().map(|i| gen_entity(r, base, i, true)).collect();
    if !conforming && !es.is_empty() {
        let n = r.below(es.len());
        let id = es[n].uid.clone();
        es[n] = gen_entity(r, base, &id, false);
    }
    // an added entity cannot have an added entity as a parent (rule 9)
    for e in es.iter_mut() {
        e.parents.retain(|p| !ids.contains(p));
    }
    es
}

fn requests(r: &mut Rng, base: &Base, added: &[Entity], n: usize) -> Vec<Request> {
    let users: Vec<EntityUid> = [
        user(0),
        user(7),
        user(base.users - 1),
        uid("User", "nobody"),
    ]
    .into_iter()
    .chain(
        added
            .iter()
            .filter(|e| e.uid.ty.encoded() == "User")
            .map(|e| e.uid.clone()),
    )
    .collect();
    let docs: Vec<EntityUid> = [uid("Doc", "d0"), uid("Doc", "d4"), uid("Doc", "nodoc")]
        .into_iter()
        .chain(
            added
                .iter()
                .filter(|e| e.uid.ty.encoded() == "Doc")
                .map(|e| e.uid.clone()),
        )
        .collect();
    (0..n)
        .map(|_| Request {
            principal: users[r.below(users.len())].clone(),
            action: uid("Action", ["read", "write"][r.below(2)]),
            resource: docs[r.below(docs.len())].clone(),
            context: BTreeMap::new(),
        })
        .collect()
}

#[derive(Clone, Debug, PartialEq, Eq)]
enum Out {
    Full(Response),
    Dec(Decision),
}

type Res = Result<Out, AuthzError>;

/// The request on `base` with `added` as an overlay.
fn with_entities(
    e: &Env,
    checked: bool,
    full: bool,
    b: &Base,
    vm: &mut Vm,
    p: &mut LoadedRequest,
    added: &[Entity],
) -> Res {
    match (checked, full) {
        (true, true) => e
            .full
            .is_authorized_with_entities(vm, &b.cstore, p, added)
            .map(Out::Full),
        (true, false) => e
            .dec
            .decide_with_entities(vm, &b.cstore, p, added)
            .map(Out::Dec),
        (false, true) => e
            .full
            .inner()
            .is_authorized_with_entities(vm, &b.ustore, p, added)
            .map(Out::Full),
        (false, false) => e
            .dec
            .inner()
            .decide_with_entities(vm, &b.ustore, p, added)
            .map(Out::Dec),
    }
}

/// The request on the store of the base entities and `added`.
fn rebuilt(
    e: &Env,
    checked: bool,
    full: bool,
    b: &Base,
    vm: &mut Vm,
    p: &LoadedRequest,
    added: &[Entity],
) -> Res {
    let all: Vec<Entity> = b.ents.iter().chain(added).cloned().collect();
    if checked {
        let store = match Store::new(&e.cs, all) {
            Ok(s) => s,
            Err(err) => return Err(AuthzError::Invalid(err)),
        };
        if full {
            e.full.is_authorized_loaded(vm, &store, p).map(Out::Full)
        } else {
            e.dec.decide_loaded(vm, &store, p).map(Out::Dec)
        }
    } else {
        let store = UncheckedStore::new(all).unwrap();
        if full {
            e.full.inner().is_authorized(vm, &store, p).map(Out::Full)
        } else {
            e.dec.inner().decide(vm, &store, p).map(Out::Dec)
        }
    }
}

/// The error the overlay is defined to give for `added` over `b`, by the rules of §4.5 of the
/// design (position first, then rule 3, 4, 5, 6, 9), or `None` if no rule applies.
fn expected_error(b: &Base, checked: bool, added: &[Entity]) -> Option<EntitiesError> {
    let shown = |u: &EntityUid| format!("{}::{:?}", u.ty.encoded(), u.eid);
    if added.len() > 16 {
        return Some(EntitiesError::TooMany);
    }
    // The checked path answers as the store with every schema action, whether or not the store
    // holds them.
    let mut ents: HashSet<EntityUid> = b.ents.iter().map(|e| e.uid.clone()).collect();
    if checked {
        ents.insert(uid("Action", "read"));
        ents.insert(uid("Action", "write"));
    }
    let named: HashSet<EntityUid> = b
        .ents
        .iter()
        .flat_map(|e| e.parents.iter().cloned())
        .filter(|p| !ents.contains(p))
        .collect();
    for (i, e) in added.iter().enumerate() {
        if added[..i].iter().any(|f| f.uid == e.uid) {
            return Some(EntitiesError::DuplicateAdded(shown(&e.uid)));
        }
        if e.parents.len() > 16 {
            return Some(EntitiesError::TooManyParents(shown(&e.uid)));
        }
        if ents.contains(&e.uid) {
            return Some(EntitiesError::InStore(shown(&e.uid)));
        }
        if named.contains(&e.uid) && !e.parents.is_empty() {
            return Some(EntitiesError::NamedByStore(shown(&e.uid)));
        }
        if e.parents.iter().any(|p| added.iter().any(|f| &f.uid == p)) {
            return Some(EntitiesError::ParentIsAdded(shown(&e.uid)));
        }
    }
    None
}

/// The overlay and the rebuilt store agree on `cases` random added sets and requests, on the full
/// and the decision program, checked and unchecked.
fn differential(e: &Env, b: &Base, seed: u64, cases: usize) -> usize {
    let mut r = Rng(seed);
    let mut vm = Vm::new();
    let mut compared = 0;
    let mut errors = 0;
    for _ in 0..cases {
        let added = gen_added(&mut r, b, true);
        let reqs = requests(&mut r, b, &added, 8);
        for q in &reqs {
            let mut p = LoadedRequest::new(q).unwrap();
            let before = format!("{p:?}");
            for checked in [false, true] {
                for full in [true, false] {
                    let got = with_entities(e, checked, full, b, &mut vm, &mut p, &added);
                    assert_eq!(format!("{p:?}"), before, "the request changed");
                    assert_eq!(
                        got.as_ref().err().and_then(|x| match x {
                            AuthzError::Entities(x) => Some(x.clone()),
                            _ => None,
                        }),
                        None,
                        "{added:?}"
                    );
                    let want = rebuilt(e, checked, full, b, &mut vm, &p, &added);
                    assert_eq!(got, want, "checked {checked} full {full} {q:?} {added:?}");
                    compared += 1;
                    if let Ok(Out::Full(x)) = &got {
                        errors += x.erroring.len();
                    }
                }
            }
        }
    }
    assert!(errors > 0, "no policy raised a Cedar error");
    compared
}

/// 100 entities in the base, so the lookups go through `Hinted`.
#[test]
fn matches_rebuilt_store() {
    let e = env(false);
    let b = base(&e, 60, 30);
    assert!(b.ustore.len() > 100);
    let n = differential(&e, &b, 0x9e37_79b9_7f4a_7c15, 120);
    println!(
        "{n} overlay runs equal to the rebuilt store, base of {} entities",
        b.ustore.len()
    );
}

/// The same with the sets that `from_bytes_with` loads (fused programs).
#[test]
fn matches_rebuilt_store_optimized() {
    let e = env(true);
    let b = base(&e, 60, 30);
    differential(&e, &b, 0x2545_f491_4f6c_dd1d, 60);
}

/// A base below `HINTED_MIN` entries, so the lookups use the store directly.
#[test]
fn matches_rebuilt_store_small_base() {
    let e = env(false);
    let b = base(&e, 12, 6);
    assert!(b.ustore.len() < HINTED_MIN);
    differential(&e, &b, 0x1234_5678_9abc_def1, 120);
}

/// A base above `LARGE` entries, where the kernel resolves the principal and the resource once
/// per run (`Entities::large`).
#[test]
fn matches_rebuilt_store_large_base() {
    let e = env(false);
    let b = base(&e, 200, 100);
    assert!(b.ustore.len() > cedarx_kernel::index::LARGE);
    differential(&e, &b, 0x0f1e_2d3c_4b5a_6978, 40);
}

/// Hand-picked cases: the principal, the resource and an attribute value are added entities, and
/// the policies use `in`, `has` and `getTag` on them.
#[test]
fn added_entities_are_read_by_the_policies() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let mut vm = Vm::new();
    let added = vec![
        Entity::new(a_user(0))
            .attr("level", Value::Long(5))
            .attr("boss", Value::EntityUid(user(5)))
            .parent(uid("Group", "admins"))
            .tag("badge", Value::String("gold".into())),
        Entity::new(a_user(1))
            .attr("level", Value::Long(1))
            .attr("boss", Value::EntityUid(a_user(2)))
            .parent(uid("Group", "g3")),
        Entity::new(a_user(2)).attr("level", Value::Long(9)),
        Entity::new(a_group(0)).parent(uid("Group", "locked")),
        Entity::new(a_doc(0))
            .attr("owner", Value::EntityUid(a_user(1)))
            .attr("public", Value::Bool(true))
            .parent(uid("Group", "public")),
    ];
    let mut allowed = HashSet::new();
    for (p, a, res) in [
        (a_user(0), "read", a_doc(0)),
        (a_user(1), "write", a_doc(0)),
        (a_user(1), "read", a_doc(0)),
        (a_user(2), "write", a_doc(0)),
        (user(3), "write", a_doc(0)),
        (a_user(0), "write", uid("Doc", "d1")),
    ] {
        let q = Request {
            principal: p,
            action: uid("Action", a),
            resource: res,
            context: BTreeMap::new(),
        };
        let mut pr = LoadedRequest::new(&q).unwrap();
        for checked in [false, true] {
            for full in [true, false] {
                let got = with_entities(&e, checked, full, &b, &mut vm, &mut pr, &added);
                let want = rebuilt(&e, checked, full, &b, &mut vm, &pr, &added);
                assert_eq!(got, want, "{q:?}");
                if let Ok(Out::Full(r)) = got {
                    allowed.insert(format!("{:?} {:?}", r.decision, r.determining));
                }
            }
        }
    }
    assert!(
        allowed.len() > 2,
        "the cases do not reach different responses: {allowed:?}"
    );
}

/// The expected error for every input that a rule rejects, and no error for the others.
#[test]
fn rejections_follow_the_rules() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let mut vm = Vm::new();
    let mut r = Rng(0xdead_beef_1234_5671);
    let mut seen = HashSet::new();
    for round in 0..600 {
        let mut added = gen_added(&mut r, &b, true);
        // break a rule in some of the sets
        match round % 7 {
            1 if !added.is_empty() => {
                let n = r.below(added.len());
                added.insert(n, added[r.below(added.len())].clone());
            }
            2 if !added.is_empty() => {
                let n = r.below(added.len());
                let g = uid("Group", "g1");
                added[n].parents = vec![g; 17 + r.below(2)];
            }
            3 => {
                let n = r.below(added.len() + 1);
                let pick = [
                    user(r.below(60)),
                    uid("Group", "g3"),
                    uid("Doc", "d2"),
                    uid("Action", "read"),
                ][r.below(4)]
                .clone();
                added.insert(n, Entity::new(pick).attr("level", Value::Long(1)));
            }
            4 => {
                let n = r.below(added.len() + 1);
                let ghost = [uid("Group", "ghost"), uid("Group", "zz")][r.below(2)].clone();
                added.retain(|x| x.uid != ghost);
                let n = n.min(added.len());
                added.insert(n, Entity::new(ghost).parent(uid("Group", "g2")));
            }
            6 if !added.is_empty() => {
                // an added entity among the parents of an added entity, itself included
                let n = r.below(added.len());
                let m = r.below(added.len());
                let p = added[m].uid.clone();
                added[n].parents.push(p);
            }
            5 => {
                while added.len() < 17 {
                    let i = added.len();
                    added.push(Entity::new(uid("Group", format!("extra{i}"))));
                }
            }
            _ => {}
        }
        let q = requests(&mut r, &b, &added, 1).remove(0);
        for checked in [false, true] {
            let want = expected_error(&b, checked, &added);
            let mut p = LoadedRequest::new(&q).unwrap();
            let before = format!("{p:?}");
            let got = with_entities(&e, checked, true, &b, &mut vm, &mut p, &added);
            assert_eq!(format!("{p:?}"), before);
            match (&want, &got) {
                (Some(w), Err(AuthzError::Entities(g))) => {
                    assert_eq!(w, g, "checked {checked} {added:?}");
                    seen.insert(std::mem::discriminant(w));
                }
                (None, Err(AuthzError::Entities(g))) => panic!("rejected without a rule: {g}"),
                (Some(w), got) => panic!("expected {w:?}, got {got:?}"),
                (None, _) => {
                    let want = rebuilt(&e, checked, true, &b, &mut vm, &p, &added);
                    assert_eq!(got, want, "checked {checked} {added:?}");
                }
            }
            // the session works after an error
            let ok = with_entities(&e, checked, true, &b, &mut vm, &mut p, &[]);
            assert!(ok.is_ok());
        }
    }
    assert_eq!(
        seen.len(),
        6,
        "TooMany, DuplicateAdded, TooManyParents, InStore, NamedByStore, ParentIsAdded"
    );
}

/// One entity, each rule, with the exact error, through every public method.
#[test]
fn each_rule_through_the_methods() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let q = Request {
        principal: user(1),
        action: uid("Action", "read"),
        resource: uid("Doc", "d0"),
        context: BTreeMap::new(),
    };
    let err = |x: EntitiesError| -> Res { Err(AuthzError::Entities(x)) };
    let n0 = r#"User::"n0""#.to_string();
    let cases: Vec<(Vec<Entity>, EntitiesError)> = vec![
        (
            (0..17).map(|i| Entity::new(a_user(i))).collect(),
            EntitiesError::TooMany,
        ),
        (
            vec![Entity::new(a_user(0)), Entity::new(a_user(0))],
            EntitiesError::DuplicateAdded(n0.clone()),
        ),
        (
            vec![{
                let mut x = Entity::new(a_user(0)).attr("level", Value::Long(1));
                x.parents = vec![uid("Group", "g1"); 17];
                x
            }],
            EntitiesError::TooManyParents(n0.clone()),
        ),
        (
            vec![Entity::new(user(3))],
            EntitiesError::InStore(r#"User::"u3""#.into()),
        ),
        (
            vec![Entity::new(uid("Group", "ghost")).parent(uid("Group", "g1"))],
            EntitiesError::NamedByStore(r#"Group::"ghost""#.into()),
        ),
        (
            vec![
                Entity::new(a_user(0))
                    .attr("level", Value::Long(1))
                    .parent(a_user(0)),
            ],
            EntitiesError::ParentIsAdded(n0.clone()),
        ),
        (
            vec![
                Entity::new(a_user(0))
                    .attr("level", Value::Long(1))
                    .parent(a_group(0)),
                Entity::new(a_group(0)),
            ],
            EntitiesError::ParentIsAdded(n0.clone()),
        ),
    ];
    for (added, want) in &cases {
        let mut vm = Vm::new();
        let mut p = LoadedRequest::new(&q).unwrap();
        let before = format!("{p:?}");
        for checked in [false, true] {
            for full in [true, false] {
                let got = with_entities(&e, checked, full, &b, &mut vm, &mut p, added);
                assert_eq!(got, err(want.clone()), "checked {checked} full {full}");
                assert_eq!(format!("{p:?}"), before);
            }
        }
        // the sessions, and `_into`
        let mut s = Session::new(&e.full, &b.cstore);
        assert_eq!(
            s.is_authorized_with_entities(&q, added),
            Err(AuthzError::Entities(want.clone()))
        );
        let mut out = Response::default();
        assert_eq!(
            s.is_authorized_with_entities_into(&q, added, &mut out),
            Err(AuthzError::Entities(want.clone()))
        );
        let mut d = Session::new(&e.dec, &b.cstore);
        assert_eq!(
            d.decide_with_entities(&q, added),
            Err(AuthzError::Entities(want.clone()))
        );
        let mut u = UncheckedSession::new(e.full.inner(), &b.ustore);
        assert_eq!(
            u.is_authorized_with_entities(&q, added),
            Err(AuthzError::Entities(want.clone()))
        );
        // and a valid call afterwards
        assert_eq!(s.is_authorized_with_entities(&q, &[]), s.is_authorized(&q));
        assert!(!want.to_string().is_empty());
    }
    // more than 64 ancestors: a chain of 70 groups
    let mut ents = Vec::new();
    for i in 0..70 {
        let mut g = Entity::new(uid("Group", format!("c{i}")));
        if i < 69 {
            g = g.parent(uid("Group", format!("c{}", i + 1)));
        }
        ents.push(g);
    }
    let chain = UncheckedStore::new(ents.clone()).unwrap();
    let cchain = Store::new(&e.cs, ents).unwrap();
    let added = [Entity::new(a_user(0))
        .attr("level", Value::Long(1))
        .parent(uid("Group", "c0"))];
    let mut vm = Vm::new();
    let mut p = LoadedRequest::new(&q).unwrap();
    assert_eq!(
        e.full
            .inner()
            .is_authorized_with_entities(&mut vm, &chain, &mut p, &added),
        Err(AuthzError::Entities(EntitiesError::TooManyAncestors(
            n0.clone()
        )))
    );
    assert_eq!(
        e.dec.decide_with_entities(&mut vm, &cchain, &mut p, &added),
        Err(AuthzError::Entities(EntitiesError::TooManyAncestors(
            n0.clone()
        )))
    );
    // 64 ancestors are accepted: the entity has the parent c6, whose ancestors are c6..c69
    let added = [Entity::new(a_user(0))
        .attr("level", Value::Long(1))
        .parent(uid("Group", "c6"))];
    let got = e
        .full
        .inner()
        .is_authorized_with_entities(&mut vm, &chain, &mut p, &added);
    assert!(got.is_ok(), "{got:?}");
}

/// A value nested deeper than `MAX_DEPTH` is a pack error, as for `Store::new`, and the request is
/// unchanged.
#[test]
fn pack_error() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let mut v = Value::Long(1);
    for _ in 0..cedarx::arena::MAX_DEPTH + 2 {
        v = Value::Set(vec![v]);
    }
    let added = [
        Entity::new(a_user(0)).attr("level", Value::Long(1)),
        Entity::new(a_user(1)).attr("level", v),
    ];
    let q = Request {
        principal: user(1),
        action: uid("Action", "read"),
        resource: uid("Doc", "d0"),
        context: BTreeMap::new(),
    };
    let mut p = LoadedRequest::new(&q).unwrap();
    let before = format!("{p:?}");
    let mut vm = Vm::new();
    let got = e
        .full
        .inner()
        .is_authorized_with_entities(&mut vm, &b.ustore, &mut p, &added);
    assert_eq!(got, Err(AuthzError::Layout(cedarx::LayoutError::TooDeep)));
    assert_eq!(format!("{p:?}"), before);
}

/// The checked path rejects an added entity that does not conform, as `Store::new` rejects the store
/// that has it, and accepts the ones that conform; the unchecked path does not check, and does not
/// panic on them.
#[test]
fn schema_check_agrees_with_check_store() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let mut r = Rng(0x5eed_0000_cafe_f00d);
    let mut vm = Vm::new();
    let (mut valid, mut invalid, mut unchecked_equal, mut unchecked_differ) = (0, 0, 0, 0);
    for _ in 0..400 {
        let conforming = r.chance(1, 2);
        let added = gen_added(&mut r, &b, conforming);
        if added.is_empty() {
            continue;
        }
        let q = requests(&mut r, &b, &added, 1).remove(0);
        let mut p = LoadedRequest::new(&q).unwrap();
        let all: Vec<Entity> = b.ents.iter().chain(&added).cloned().collect();
        let whole = Store::new(&e.cs, all);
        let got = with_entities(&e, true, true, &b, &mut vm, &mut p, &added);
        if let Some(w) = expected_error(&b, true, &added) {
            // a rule refuses it before the schema is looked at
            assert_eq!(got, Err(AuthzError::Entities(w)));
            continue;
        }
        match whole {
            Ok(_) => {
                valid += 1;
                let want = rebuilt(&e, true, true, &b, &mut vm, &p, &added);
                assert_eq!(got, want, "{added:?}");
            }
            Err(SchemaError::Entity(_)) => {
                invalid += 1;
                assert!(
                    matches!(got, Err(AuthzError::Invalid(SchemaError::Entity(_)))),
                    "{added:?}"
                );
            }
            Err(x) => panic!("{x}"),
        }
        let got = with_entities(&e, false, true, &b, &mut vm, &mut p, &added);
        let want = rebuilt(&e, false, true, &b, &mut vm, &p, &added);
        if got == want {
            unchecked_equal += 1;
        } else {
            unchecked_differ += 1;
        }
    }
    assert!(
        valid > 20 && invalid > 20,
        "{valid} valid, {invalid} invalid"
    );
    println!(
        "schema check: {valid} valid, {invalid} invalid; unchecked path on all of them: \
         {unchecked_equal} equal to the rebuilt store, {unchecked_differ} different"
    );
}

/// An added schema action is `InStore` on the checked path, as on the store with every action,
/// whether or not the checked store holds the action entity. Without the schema (unchecked), it
/// is an entity like another.
#[test]
fn added_action() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let q = Request {
        principal: user(1),
        action: uid("Action", "read"),
        resource: uid("Doc", "d0"),
        context: BTreeMap::new(),
    };
    let added = [Entity::new(uid("Action", "read"))];
    let mut vm = Vm::new();
    let mut p = LoadedRequest::new(&q).unwrap();
    let in_store = AuthzError::Entities(EntitiesError::InStore(r#"Action::"read""#.into()));
    assert_eq!(
        with_entities(&e, true, true, &b, &mut vm, &mut p, &added),
        Err(in_store.clone())
    );
    let got = with_entities(&e, false, true, &b, &mut vm, &mut p, &added);
    assert_eq!(got, rebuilt(&e, false, true, &b, &mut vm, &p, &added));
    // The same on a checked store that holds `Action::"read"`.
    let mut ents = b.ents.clone();
    ents.push(Entity::new(uid("Action", "read")));
    let with_read = Store::new(&e.cs, ents).unwrap();
    let mut p = LoadedRequest::new(&q).unwrap();
    assert_eq!(
        e.full
            .is_authorized_with_entities(&mut vm, &with_read, &mut p, &added)
            .map(|_| ()),
        Err(in_store)
    );
}

/// A set with templates refuses added entities, and still answers without them.
#[test]
fn templates_are_refused() {
    let a = arts();
    let e = env(false);
    let set: PolicySet = PolicySet::from_bytes(&e.cs, &a.tfull).unwrap();
    assert!(!set.templates().is_empty());
    let b = base(&e, 60, 30);
    let q = Request {
        principal: user(1),
        action: uid("Action", "read"),
        resource: uid("Doc", "d0"),
        context: BTreeMap::new(),
    };
    let mut p = LoadedRequest::new(&q).unwrap();
    let before = format!("{p:?}");
    let mut vm = Vm::new();
    let added = [Entity::new(a_user(0)).attr("level", Value::Long(1))];
    let want = Err(AuthzError::Entities(EntitiesError::Templates));
    assert_eq!(
        set.is_authorized_with_entities(&mut vm, &b.cstore, &mut p, &added),
        want
    );
    assert_eq!(
        set.inner()
            .is_authorized_with_entities(&mut vm, &b.ustore, &mut p, &added),
        want
    );
    assert_eq!(format!("{p:?}"), before);
    // seventeen entities are TooMany before the templates are looked at
    let many: Vec<Entity> = (0..17).map(|i| Entity::new(a_user(i))).collect();
    assert_eq!(
        set.is_authorized_with_entities(&mut vm, &b.cstore, &mut p, &many),
        Err(AuthzError::Entities(EntitiesError::TooMany))
    );
    // no added entity: the existing path
    assert_eq!(
        set.is_authorized_with_entities(&mut vm, &b.cstore, &mut p, &[]),
        set.is_authorized_loaded(&mut vm, &b.cstore, &p)
    );
}

/// The sessions answer as the policy-set methods, and `_into` reuses one `Response`.
#[test]
fn sessions() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let mut r = Rng(0xabcd_ef01_2345_6789);
    let mut vm = Vm::new();
    let mut s = Session::new(&e.full, &b.cstore);
    let mut d = Session::new(&e.dec, &b.cstore);
    let mut us = UncheckedSession::new(e.full.inner(), &b.ustore);
    let mut ud = UncheckedSession::new(e.dec.inner(), &b.ustore);
    let mut out = Response::default();
    let mut uout = Response::default();
    for _ in 0..60 {
        let added = gen_added(&mut r, &b, true);
        let q = requests(&mut r, &b, &added, 1).remove(0);
        let mut p = LoadedRequest::new(&q).unwrap();
        let want = with_entities(&e, true, true, &b, &mut vm, &mut p, &added);
        assert_eq!(
            s.is_authorized_with_entities(&q, &added).map(Out::Full),
            want
        );
        let into = s
            .is_authorized_with_entities_into(&q, &added, &mut out)
            .map(|()| Out::Full(out.clone()));
        assert_eq!(into, want);
        let want = with_entities(&e, true, false, &b, &mut vm, &mut p, &added);
        assert_eq!(d.decide_with_entities(&q, &added).map(Out::Dec), want);
        let want = with_entities(&e, false, true, &b, &mut vm, &mut p, &added);
        assert_eq!(
            us.is_authorized_with_entities(&q, &added).map(Out::Full),
            want
        );
        let into = us
            .is_authorized_with_entities_into(&q, &added, &mut uout)
            .map(|()| Out::Full(uout.clone()));
        assert_eq!(into, want);
        let want = with_entities(&e, false, false, &b, &mut vm, &mut p, &added);
        assert_eq!(ud.decide_with_entities(&q, &added).map(Out::Dec), want);
        // the plain methods are unaffected
        assert_eq!(s.is_authorized(&q).map(Out::Full), {
            let mut p = LoadedRequest::new(&q).unwrap();
            with_entities(&e, true, true, &b, &mut vm, &mut p, &[])
        });
    }
}

/// After warm-up, a request with one or two added entities allocates nothing: the caller's
/// `Entity` values and `Request` are built outside the count (their `BTreeMap`s and `String`s
/// allocate, and the caller owns them).
#[test]
fn no_allocation_per_request() {
    let e = env(false);
    let b = base(&e, 60, 30);
    let q = Request {
        principal: a_user(0),
        action: uid("Action", "read"),
        resource: uid("Doc", "d3"),
        context: BTreeMap::new(),
    };
    let one = vec![
        Entity::new(a_user(0))
            .attr("level", Value::Long(5))
            .attr("name", Value::String("n".into()))
            .attr("boss", Value::EntityUid(user(5)))
            .parent(uid("Group", "admins"))
            .parent(uid("Group", "g2"))
            .tag("badge", Value::String("gold".into())),
    ];
    let mut two = one.clone();
    two.push(Entity::new(a_group(0)).parent(uid("Group", "locked")));
    two[0].parents.push(uid("Group", "g5"));
    let mut s = Session::new(&e.full, &b.cstore);
    let mut d = Session::new(&e.dec, &b.cstore);
    let mut us = UncheckedSession::new(e.full.inner(), &b.ustore);
    let mut ud = UncheckedSession::new(e.dec.inner(), &b.ustore);
    let mut out = Response::default();
    let mut uout = Response::default();
    for added in [&one, &two] {
        for _ in 0..4 {
            s.is_authorized_with_entities_into(&q, added, &mut out)
                .unwrap();
            d.decide_with_entities(&q, added).unwrap();
            us.is_authorized_with_entities_into(&q, added, &mut uout)
                .unwrap();
            ud.decide_with_entities(&q, added).unwrap();
        }
        let ((), n) = allocations(|| {
            for _ in 0..50 {
                s.is_authorized_with_entities_into(&q, added, &mut out)
                    .unwrap();
                d.decide_with_entities(&q, added).unwrap();
                us.is_authorized_with_entities_into(&q, added, &mut uout)
                    .unwrap();
                ud.decide_with_entities(&q, added).unwrap();
            }
        });
        assert_eq!(n, 0, "{} added entities", added.len());
    }
}

/// On a set whose runs use the memos (feature `turbo-memo`, a base below `HINTED_MIN`), the
/// overlay path, which uses the plain store, and the existing path on the rebuilt store, which
/// uses `Memoized`, give equal responses.
#[cfg(feature = "turbo-memo")]
#[test]
fn memoized_set() {
    let a = arts();
    let e = env(false);
    let b = base(&e, 12, 6);
    assert!(b.ustore.len() < HINTED_MIN);
    let mut set: cedarx::UncheckedPolicySet<kind::FullProgram> =
        cedarx::UncheckedPolicySet::from_bytes(&a.full).unwrap();
    set.set_memo_hits(8.0);
    let mut r = Rng(0x7777_1111_3333_5555);
    let mut vm = Vm::new();
    for _ in 0..80 {
        let added = gen_added(&mut r, &b, true);
        let q = requests(&mut r, &b, &added, 1).remove(0);
        let mut p = LoadedRequest::new(&q).unwrap();
        let all: Vec<Entity> = b.ents.iter().chain(&added).cloned().collect();
        let whole = UncheckedStore::new(all).unwrap();
        let got = set.is_authorized_with_entities(&mut vm, &b.ustore, &mut p, &added);
        let want = set.is_authorized(&mut vm, &whole, &p);
        assert_eq!(got, want, "{added:?}");
    }
}

/// On the checked path the overlay answers the same whether or not the store holds the schema's
/// action entities, in the hierarchy `edit` in `view` in `read`, and as cedar-policy on the
/// entities read with the schema (which adds every action) when no entity is added:
///
/// - an added schema action is `InStore`, after an error of an earlier position;
/// - an added `User` with a schema action as a parent is refused by the schema check, also when
///   the action has 64 ancestors, where the closure over the store with every action would exceed
///   the limit of rule 7 (`TooManyAncestors`) and the closure over a store without them does not.
#[test]
fn added_actions_do_not_depend_on_the_store() {
    let mut src = String::from(
        "entity User; entity Doc;
         action read appliesTo { principal: User, resource: Doc };
         action view in [read] appliesTo { principal: User, resource: Doc };
         action edit in [view] appliesTo { principal: User, resource: Doc };
         action c0 appliesTo { principal: User, resource: Doc };\n",
    );
    for i in 1..=64 {
        src.push_str(&format!(
            "action c{i} in [c{}] appliesTo {{ principal: User, resource: Doc }};\n",
            i - 1
        ));
    }
    let (schema, _) = Schema::from_cedarschema_str(&src).unwrap();
    let cp = cedar_policy::PolicySet::from_str(
        r#"@id("p0") permit(principal, action in Action::"view", resource);
           @id("p1") permit(principal, action, resource) when { Action::"edit" in Action::"read" };
           @id("p2") forbid(principal, action == Action::"edit", resource) unless { principal == User::"alice" };"#,
    )
    .unwrap();
    let art = compile_bytes::<kind::FullProgram>(&schema, &cp).unwrap();
    let dart = compile_bytes::<kind::DecisionProgram>(&schema, &cp).unwrap();
    let cs = CompiledSchema::from_bytes(&compile_schema_bytes(&schema).unwrap())
        .unwrap()
        .into_shared();
    let full = PolicySet::from_bytes(&cs, &art).unwrap();
    let dec = PolicySet::<kind::DecisionProgram>::from_bytes(&cs, &dart).unwrap();
    let users = vec![
        Entity::new(uid("User", "alice")),
        Entity::new(uid("User", "bob")),
        Entity::new(uid("Doc", "d")),
    ];
    let bare = Store::new(&cs, users.clone()).unwrap();
    assert_eq!(bare.len(), 3 + 3 + 65);
    // The same entities with every schema action, as cedar-policy's `Entities` holds them.
    let es = cedar_policy::Entities::from_json_str(
        r#"[{"uid":{"type":"User","id":"alice"},"attrs":{},"parents":[]},
            {"uid":{"type":"User","id":"bob"},"attrs":{},"parents":[]},
            {"uid":{"type":"Doc","id":"d"},"attrs":{},"parents":[]}]"#,
        Some(&schema),
    )
    .unwrap();
    let all = Store::from_cedar(&cs, &es).unwrap();
    assert_eq!(all.len(), 3 + 3 + 65);
    let authorizer = cedar_policy::Authorizer::new();
    let mut vm = Vm::new();
    let req = |p: &str, a: &str| Request {
        principal: uid("User", p),
        action: uid("Action", a),
        resource: uid("Doc", "d"),
        context: BTreeMap::new(),
    };
    for p in ["alice", "bob"] {
        for a in ["read", "view", "edit"] {
            let mut pr = LoadedRequest::new(&req(p, a)).unwrap();
            let creq = cedar_policy::Request::new(
                cedar_policy::EntityUid::from_str(&format!(r#"User::"{p}""#)).unwrap(),
                cedar_policy::EntityUid::from_str(&format!(r#"Action::"{a}""#)).unwrap(),
                cedar_policy::EntityUid::from_str(r#"Doc::"d""#).unwrap(),
                cedar_policy::Context::empty(),
                Some(&schema),
            )
            .unwrap();
            let want = authorizer.is_authorized(&creq, &cp, &es);
            let want_dec = match want.decision() {
                cedar_policy::Decision::Allow => Decision::Allow,
                cedar_policy::Decision::Deny => Decision::Deny,
            };
            let mut wdet: Vec<String> =
                want.diagnostics().reason().map(|x| x.to_string()).collect();
            wdet.sort();
            for store in [&bare, &all] {
                let got = full
                    .is_authorized_with_entities(&mut vm, store, &mut pr, &[])
                    .unwrap();
                assert_eq!(got.decision, want_dec, "{p} {a}");
                let mut det: Vec<String> = got
                    .determining
                    .iter()
                    .map(|&i| full.get(i).unwrap().id.clone())
                    .collect();
                det.sort();
                assert_eq!(det, wdet, "{p} {a}");
                assert_eq!(
                    dec.decide_with_entities(&mut vm, store, &mut pr, &[]),
                    Ok(want_dec),
                    "{p} {a}"
                );
            }
        }
    }
    let shown = |a: &str| format!(r#"Action::"{a}""#);
    let cases: Vec<(Vec<Entity>, AuthzError)> = vec![
        (
            vec![Entity::new(uid("Action", "edit")).parent(uid("Action", "view"))],
            AuthzError::Entities(EntitiesError::InStore(shown("edit"))),
        ),
        (
            vec![Entity::new(uid("Action", "view"))],
            AuthzError::Entities(EntitiesError::InStore(shown("view"))),
        ),
        (
            vec![
                Entity::new(uid("User", "carol")),
                Entity::new(uid("Action", "read")),
                Entity::new(uid("Action", "edit")),
            ],
            AuthzError::Entities(EntitiesError::InStore(shown("read"))),
        ),
        // an error of an earlier position comes first
        (
            vec![
                Entity::new(uid("User", "alice")),
                Entity::new(uid("Action", "read")),
            ],
            AuthzError::Entities(EntitiesError::InStore(r#"User::"alice""#.into())),
        ),
        // rule 4 for the same position comes before rule 5
        (
            vec![Entity {
                parents: vec![uid("Action", "view"); 17],
                ..Entity::new(uid("Action", "read"))
            }],
            AuthzError::Entities(EntitiesError::TooManyParents(shown("read"))),
        ),
        (
            vec![Entity::new(uid("User", "carol")).parent(uid("Action", "view"))],
            AuthzError::Invalid(SchemaError::Entity(uid("User", "carol"))),
        ),
        (
            vec![Entity::new(uid("User", "carol")).parent(uid("Action", "c64"))],
            AuthzError::Invalid(SchemaError::Entity(uid("User", "carol"))),
        ),
    ];
    for (added, want) in &cases {
        for store in [&bare, &all] {
            let mut pr = LoadedRequest::new(&req("alice", "read")).unwrap();
            assert_eq!(
                full.is_authorized_with_entities(&mut vm, store, &mut pr, added)
                    .map(|_| ()),
                Err(want.clone()),
                "{added:?}"
            );
            assert_eq!(
                dec.decide_with_entities(&mut vm, store, &mut pr, added),
                Err(want.clone()),
                "{added:?}"
            );
        }
    }
}
