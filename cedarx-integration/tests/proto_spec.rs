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

//! The Lean specification of the protobuf entity format (`Cedarx.Proto.entities`,
//! `spec/CedarxProto/Entities.lean`) against cedar-spec's decoder, through
//! `cedarx-proto-check` (`spec/Cli/ProtoCheck.lean`): on cedar-policy's encodings of
//! the entities of every fixture and task and of random stores, and on mutations of
//! them, both must fail or return the same entities.
//!
//! cedar-policy writes entities, attributes, tags and ancestors in hash-map order, so
//! each encoding is first put in a canonical order: the same seed gives the same files.
//!
//! `UncheckedStore::from_protobuf` must accept every encoding cedar-policy writes, and on every
//! file it accepts, give the store `UncheckedStore::new` builds from the entities of the
//! specification (`--dump`, which keeps type names and attributes that are not Cedar
//! syntax).

use cedarx_integration::fixture;

use fixture::Rng;

use std::path::{Path, PathBuf};
use std::process::Command;

use cedar_policy::Entities;
use cedar_policy::proto::traits::Protobuf;
use cedarx::{Entity, EntityTypeName, EntityUid, IpNet, UncheckedStore, Value};
use serde_json::{Value as J, json};

/// A random attribute value: every kind of value, nested at most `depth`.
fn value(r: &mut Rng, depth: u32) -> J {
    let k = r.below(if depth == 0 { 9 } else { 11 });
    let ext = |f: &str, a: &str| json!({"__extn": {"fn": f, "arg": a}});
    match k {
        0 => json!(r.below(2) == 1),
        1 => json!([i64::MIN, -1, 0, 7, i64::MAX][r.below(5)]),
        2 => json!(["", "a", "é", "日本", "\u{1F600}", "x y"][r.below(6)]),
        3 => json!({"__entity": {"type": (["A", "N::B", "N::M::C"][r.below(3)]),
                                  "id": (["", "1", "é"][r.below(3)])}}),
        4 => ext(
            "decimal",
            [
                "0.0",
                "-1.5",
                "922337203685477.5807",
                "-922337203685477.5808",
            ][r.below(4)],
        ),
        5 => ext(
            "ip",
            [
                "10.0.0.1",
                "192.168.0.0/16",
                "::1",
                "2001:db8::/32",
                "0.0.0.0/0",
            ][r.below(5)],
        ),
        6 => ext(
            "datetime",
            [
                "1970-01-01",
                "2024-02-29T23:59:59Z",
                "2024-01-01T00:00:00.123+0130",
                "0000-01-01",
            ][r.below(4)],
        ),
        7 => ext(
            "duration",
            ["0ms", "-1d2h", "1h30m", "9223372036854775807ms"][r.below(4)],
        ),
        8 => json!({"__extn": {"fn": "offset", "args": [
                {"__extn": {"fn": "datetime", "arg": "2024-01-01"}},
                {"__extn": {"fn": "duration", "arg": (["1d", "-2h", "0ms"][r.below(3)])}}]}}),
        9 => json!(
            (0..r.below(4))
                .map(|_| value(r, depth - 1))
                .collect::<Vec<_>>()
        ),
        _ => {
            let mut m = serde_json::Map::new();
            for _ in 0..r.below(5) {
                m.insert(
                    ["", "a", "b", "é", "zz"][r.below(5)].to_string(),
                    value(r, depth - 1),
                );
            }
            J::Object(m)
        }
    }
}

/// A random store of up to 12 entities of three types, with attributes, tags
/// and parents.
fn random_entities(r: &mut Rng) -> Entities {
    let n = 1 + r.below(12);
    let uid =
        |i: usize| json!({"type": (["A", "N::B", "N::M::C"][i % 3]), "id": (format!("e{i}"))});
    let ents: Vec<J> = (0..n)
        .map(|i| {
            let mut attrs = serde_json::Map::new();
            let mut tags = serde_json::Map::new();
            for _ in 0..r.below(5) {
                attrs.insert(
                    ["a", "b", "c", "", "é"][r.below(5)].to_string(),
                    value(r, 3),
                );
            }
            for _ in 0..r.below(3) {
                tags.insert(["t", "u"][r.below(2)].to_string(), value(r, 2));
            }
            // Parents come before, so that there is no cycle.
            let parents: Vec<J> = (0..if i == 0 { 0 } else { r.below(3) })
                .map(|_| uid(r.below(i)))
                .collect();
            json!({"uid": uid(i), "attrs": attrs, "parents": parents, "tags": tags})
        })
        .collect();
    Entities::from_json_value(J::Array(ents), None).unwrap()
}

/// Mutations of `b`: one byte changed, a truncation, and a field inserted.
fn mutations(r: &mut Rng, b: &[u8], k: usize) -> Vec<Vec<u8>> {
    let mut out = Vec::new();
    if b.is_empty() {
        return out;
    }
    for _ in 0..k {
        let mut m = b.to_vec();
        match r.below(3) {
            0 => {
                let i = r.below(m.len());
                m[i] = [0x00, 0x01, 0x02, 0x08, 0x0a, 0x7f, 0x80, 0xff][r.below(8)];
            }
            1 => m.truncate(r.below(m.len())),
            _ => {
                let i = r.below(m.len());
                let ins: &[u8] = [
                    &[0x08u8, 0x01][..],
                    &[0x12, 0x00],
                    &[0x1a, 0x01, 0x41],
                    &[0x78, 0x05],
                ][r.below(4)];
                m.splice(i..i, ins.iter().copied());
            }
        }
        out.push(m);
    }
    out
}

/// The length-delimited fields of the protobuf message `b`: each field's bytes
/// and the length of its tag and length prefix. cedar-policy's encoding of
/// `Entities` and `Entity` has no other fields.
fn fields(b: &[u8]) -> Vec<(&[u8], usize)> {
    let varint = |i: &mut usize| {
        let mut n = 0u64;
        for s in (0..).step_by(7) {
            let c = b[*i];
            *i += 1;
            n |= u64::from(c & 0x7f) << s;
            if c < 0x80 {
                break;
            }
        }
        n
    };
    let mut out = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let start = i;
        assert_eq!(varint(&mut i) & 7, 2, "not a length-delimited field");
        let len = varint(&mut i) as usize;
        out.push((&b[start..i + len], i - start));
        i += len;
    }
    out
}

/// `b`, cedar-policy's encoding of an `Entities` message, with the entities,
/// and in each entity the fields (uid, attributes, ancestors, tags), sorted by
/// their bytes. Attribute and tag values are already written in a fixed order.
fn canonical_encoding(b: &[u8]) -> Vec<u8> {
    let mut es: Vec<Vec<u8>> = fields(b)
        .into_iter()
        .map(|(f, h)| {
            let mut fs = fields(&f[h..]);
            fs.sort();
            let mut e = f[..h].to_vec();
            fs.iter().for_each(|(g, _)| e.extend_from_slice(g));
            e
        })
        .collect();
    es.sort();
    es.concat()
}

/// The entities of a `--dump` file of `cedarx-proto-check`.
fn dump_entities(j: &J) -> Vec<Entity> {
    fn s(j: &J) -> &str {
        j.as_str().unwrap()
    }
    fn uid(j: &J) -> EntityUid {
        let path: Vec<&str> = j[0].as_array().unwrap().iter().map(s).collect();
        EntityUid::new(EntityTypeName::from_components(path, s(&j[1])), s(&j[2]))
    }
    fn record(j: &J) -> std::collections::BTreeMap<String, Value> {
        let kvs = j.as_array().unwrap();
        let m: std::collections::BTreeMap<_, _> = kvs
            .iter()
            .map(|kv| (s(&kv[0]).to_string(), value(&kv[1])))
            .collect();
        assert_eq!(m.len(), kvs.len(), "duplicate key in {j}");
        m
    }
    fn value(j: &J) -> Value {
        let (k, v) = j.as_object().unwrap().iter().next().unwrap();
        let i = || v.as_i64().unwrap();
        match k.as_str() {
            "bool" => Value::Bool(v.as_bool().unwrap()),
            "long" => Value::Long(i()),
            "string" => Value::String(s(v).to_string()),
            "uid" => Value::EntityUid(uid(v)),
            "decimal" => Value::Decimal(i()),
            "datetime" => Value::Datetime(i()),
            "duration" => Value::Duration(i()),
            "ip" => {
                let addr: u128 = s(&v[1]).parse().unwrap();
                let pre = v[2].as_u64().unwrap() as u8;
                Value::Ip(if v[0].as_bool().unwrap() {
                    IpNet::v6(addr, pre).unwrap()
                } else {
                    IpNet::v4(u32::try_from(addr).unwrap(), pre).unwrap()
                })
            }
            "set" => Value::Set(v.as_array().unwrap().iter().map(value).collect()),
            "record" => Value::Record(record(v)),
            _ => panic!("unknown value {j}"),
        }
    }
    j.as_array()
        .unwrap()
        .iter()
        .map(|e| Entity {
            uid: uid(&e["uid"]),
            attrs: record(&e["attrs"]),
            parents: e["parents"].as_array().unwrap().iter().map(uid).collect(),
            tags: record(&e["tags"]),
        })
        .collect()
}

fn write(dir: &Path, n: &mut usize, b: &[u8]) {
    std::fs::write(dir.join(format!("{n:06}.pb")), b).unwrap();
    *n += 1;
}

#[test]
fn proto_spec() {
    let check = fixture::require_lean_exe("CEDARX_PROTO_CHECK", "cedarx-proto-check");
    let dir = std::env::temp_dir().join(format!("cedarx-proto-spec-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    let mut n = 0usize;
    let mut r = Rng(0x9E37_79B9_7F4A_7C15);
    let mut encodings: Vec<(String, Vec<u8>)> = Vec::new();
    let canonical = |e: &Entities| {
        let b = e.encode().unwrap();
        let c = canonical_encoding(&b);
        assert_eq!(c.len(), b.len());
        c
    };
    for f in fixture::cases(0).into_iter().flatten() {
        encodings.push((f.name.clone(), canonical(&f.entities)));
    }
    for i in 0..300 {
        let e = random_entities(&mut r);
        encodings.push((format!("random {i}"), canonical(&e)));
    }
    for (name, pb) in &encodings {
        UncheckedStore::from_protobuf(pb).unwrap_or_else(|e| panic!("{name}: {e}"));
        write(&dir, &mut n, pb);
    }
    let base = n;
    for (_, pb) in &encodings {
        let k = if pb.len() > 100_000 { 2 } else { 10 };
        for m in mutations(&mut r, pb, k) {
            write(&dir, &mut n, &m);
        }
    }
    let files: Vec<PathBuf> = (0..n).map(|i| dir.join(format!("{i:06}.pb"))).collect();
    let out = Command::new(&check)
        .arg("--dump")
        .arg(&dir)
        .args(&files)
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    eprintln!(
        "{} encodings and {} mutations; {}",
        base,
        n - base,
        stdout.lines().last().unwrap_or("")
    );
    assert!(
        out.status.success(),
        "{stdout}{}",
        String::from_utf8_lossy(&out.stderr)
    );
    // The Rust loader against the specification.
    let (mut accepted, mut compared) = (0usize, 0usize);
    for (i, f) in files.iter().enumerate() {
        let pb = std::fs::read(f).unwrap();
        let Ok(store) = UncheckedStore::from_protobuf(&pb) else {
            assert!(i >= base, "{}: the loader rejects an encoding", f.display());
            continue;
        };
        accepted += 1;
        let text = std::fs::read_to_string(dir.join(format!("{i:06}.dump"))).unwrap_or_else(|_| {
            panic!(
                "{}: the loader accepts it, the specification does not",
                f.display()
            )
        });
        let want = UncheckedStore::new(dump_entities(&serde_json::from_str(&text).unwrap()))
            .unwrap_or_else(|e| panic!("{}: UncheckedStore::new: {e}", f.display()));
        // Compared up to the order of packing.
        assert!(
            store.canonical() == want.canonical(),
            "{}: the loader's store is not the specification's",
            f.display()
        );
        compared += 1;
    }
    eprintln!(
        "loader: accepts {accepted} files, the same store as the specification on {compared}"
    );
    assert_eq!(compared, accepted);
    if std::env::var_os("PROTO_SPEC_KEEP").is_none() {
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
