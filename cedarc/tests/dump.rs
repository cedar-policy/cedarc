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

//! `cedarc::dump::typing` prints what `cedarc-dump --typing` (`spec/Cli/CedarcDump.lean`)
//! prints, on one small accepted and one rejected policy set. Needs `cedarc-dump` built
//! (`cd spec && lake build cedarc-dump`), or its path in `$CEDARC_DUMP`.

use std::path::{Path, PathBuf};
use std::process::Command;
use std::str::FromStr;

use cedar_policy::proto::traits::Protobuf;
use cedar_policy::{PolicySet, Schema};
use cedarc::dump;
use cedarc::from_pb;
use cedarc_kernel::typing::type_policies;

const SCHEMA: &str = r#"
entity Group;
entity User in [Group] { name: String, age?: Long, addr: { zip: String, city?: String } };
entity Doc { owner: User, ip: ipaddr } tags String;
action "view", "edit" appliesTo { principal: User, resource: Doc, context: { n: Long } };
action "list" appliesTo { principal: [User, Group], resource: Doc };
"#;

const ACCEPTED: &str = r#"
permit(principal in Group::"g\u{e9}", action, resource is Doc)
when { principal has name && principal.name like "a*\u{3b1}" && -(3) < 2
       && resource.owner.addr has city && {a: 1, b: "x"}.a == 1
       && resource.ip.isInRange(ip("10.0.0.0/8")) };
forbid(principal, action in [Action::"view", Action::"edit"], resource)
unless { context.n > 0 && (if resource.hasTag("k") then resource.getTag("k") == "" else true) };
permit(principal, action == Action::"list", resource) when { principal is User && principal has age && principal.age > 1 };
"#;

const REJECTED: &str = r#"
permit(principal, action, resource) when { principal.name };
"#;

fn varint(out: &mut Vec<u8>, mut n: u64) {
    while n >= 0x80 {
        out.push((n as u8) | 0x80);
        n >>= 7;
    }
    out.push(n as u8);
}

fn field(out: &mut Vec<u8>, num: u64, b: &[u8]) {
    varint(out, (num << 3) | 2);
    varint(out, b.len() as u64);
    out.extend_from_slice(b);
}

fn cedarc_dump() -> PathBuf {
    match std::env::var_os("CEDARC_DUMP") {
        Some(p) => PathBuf::from(p),
        None => Path::new(env!("CARGO_MANIFEST_DIR")).join("../spec/.lake/build/bin/cedarc-dump"),
    }
}

/// The Lean and the Rust dump of the typing of `policies`.
fn dumps(tag: &str, policies: &str) -> (String, String) {
    let (s, _) = Schema::from_cedarschema_str(SCHEMA).expect("schema");
    let ps = PolicySet::from_str(policies).expect("policies");
    let mut pb = Vec::new();
    field(&mut pb, 1, &s.encode().unwrap());
    field(&mut pb, 2, &ps.encode().unwrap());
    let path = std::env::temp_dir().join(format!("cedarc-dump-{}-{tag}.pb", std::process::id()));
    std::fs::write(&path, &pb).unwrap();
    let out = Command::new(cedarc_dump())
        .arg("--typing")
        .arg(&path)
        .output()
        .expect("run cedarc-dump (cd spec && lake build cedarc-dump)");
    std::fs::remove_file(&path).unwrap();
    assert!(
        out.status.success(),
        "cedarc-dump: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    let lean = String::from_utf8(out.stdout).unwrap();
    let inp = from_pb(&pb).expect("from_pb");
    let rust = dump::typing(&type_policies(&inp.tinput.statics, &inp.schema));
    (lean, rust)
}

#[test]
fn accepted_same_dump() {
    let (lean, rust) = dumps("ok", ACCEPTED);
    assert!(lean.starts_with("ok\n"), "{lean}");
    assert_eq!(lean.lines().count(), 4);
    for s in [
        "x67c3a9",
        "(justChar 945)",
        "(slim (bool ",
        " optional ",
        "(some ",
        "dead",
    ] {
        assert!(lean.contains(s), "{s}");
    }
    assert_eq!(lean, rust);
}

#[test]
fn rejected_same_dump() {
    let (lean, rust) = dumps("err", REJECTED);
    assert_eq!(lean, "error\n");
    assert_eq!(rust, "error\n");
}
