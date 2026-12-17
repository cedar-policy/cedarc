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

//! The class walk (`type_all_in_c`) against `atype_all` (`type_all_in`) on every policy of
//! every case in `benches/`: the same annotations at every node and the same root result in
//! every environment.

use cedarc::{Format, from_ast, parse_policies, parse_schema};
use cedarc_kernel::classes::canon_of_envs;
use cedarc_kernel::typing::{type_all_in, type_all_in_c};
use cedarc_kernel::validate::environments;
use std::path::Path;

#[path = "../kernel/tests/support/mcmp.rs"]
mod mcmp;

fn check_case(dir: &Path) -> Option<(usize, usize, usize)> {
    let pt = std::fs::read(dir.join("policy.cedar")).ok()?;
    let st = std::fs::read(dir.join("schema.cedarschema")).ok()?;
    let ps = parse_policies(&pt, Format::Cedar, None).ok()?;
    let s = parse_schema(&st, Format::Cedar).ok()?;
    let inp = from_ast(&ps, &s).ok()?;
    let envs = environments(&inp.schema);
    let canon = canon_of_envs(&envs);
    let (mut slots, mut classes) = (0, 0);
    for (k, p) in inp.tinput.statics.iter().enumerate() {
        let (m, rs) = type_all_in(p, &envs);
        let (mc, rsc, mem) = type_all_in_c(p, &envs, &canon);
        assert!(
            mcmp::m_eq(&m, &mc),
            "{}: policy {k}: annotations differ",
            dir.display()
        );
        assert_eq!(mem.len(), envs.len());
        for e in 0..envs.len() {
            assert!(
                mcmp::out_eq(&rs[e], &rsc[mem[e]]),
                "{}: policy {k} env {e}: root result differs",
                dir.display()
            );
        }
        slots += envs.len();
        classes += rsc.len();
    }
    Some((inp.tinput.statics.len(), slots, classes))
}

#[test]
fn bench_cases() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../benches");
    let mut checked = 0;
    for entry in std::fs::read_dir(&root).unwrap() {
        let dir = entry.unwrap().path();
        if let Some((n, slots, classes)) = check_case(&dir) {
            println!(
                "{:20} policies {:5} root classes {:6} of {:6} slots",
                dir.file_name().unwrap().to_string_lossy(),
                n,
                classes,
                slots
            );
            checked += 1;
        }
    }
    assert!(checked >= 20, "only {checked} cases checked");
}
