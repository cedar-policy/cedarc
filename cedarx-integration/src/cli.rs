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

//! `cedarc` as a process, for the benchmark that measures the command line itself
//! (`examples/relink.rs`: the start of the process and the files are part of what it times).
//! Everything else compiles in process (`crate::compile_bytes`, `crate::relink_bytes`).

use std::path::Path;
use std::process::Command;

use cedar_policy::proto::traits::Protobuf;
use cedarx::cedar::ConvertError;
use cedarx::kind::Kind;

use crate::Error;
use crate::fixture::PbInputs;

fn io(m: String) -> Error {
    Error::Cedarc(m)
}

/// A file stem that no other call of this process uses.
fn stem(what: &str) -> String {
    format!(
        "cedarc-{what}-{}-{:?}",
        std::process::id(),
        std::thread::current().id()
    )
    .replace(|c: char| !c.is_ascii_alphanumeric() && c != '-', "")
}

/// Runs `cedarc` on a schema and a policy set, written as protobuf files, for the program of
/// kind `K`, and returns the bytes of the compiled policy set.
pub fn compile_bytes<K: Kind>(
    cedarc: &Path,
    schema: &cedar_policy::Schema,
    policies: &cedar_policy::PolicySet,
) -> Result<Vec<u8>, Error> {
    let dir = std::env::temp_dir();
    let stem = stem("compile");
    let inp = PbInputs::write(&dir, &stem, schema, policies)
        .map_err(|e| Error::Convert(ConvertError::Convert(e)))?;
    let outp = dir.join(format!("{stem}.cepa"));
    let res = Command::new(cedarc).args(inp.args(K::NAME, &outp)).output();
    inp.remove();
    let res = res.map_err(|e| io(format!("running {}: {e}", cedarc.display())))?;
    if !res.status.success() {
        let _ = std::fs::remove_file(&outp);
        return Err(Error::Cedarc(
            String::from_utf8_lossy(&res.stderr).trim().to_string(),
        ));
    }
    let bytes = std::fs::read(&outp).map_err(|e| io(format!("{}: {e}", outp.display())));
    let _ = std::fs::remove_file(&outp);
    bytes
}

/// Runs `cedarc relink` on a compiled policy set: as `crate::relink_bytes`, through files.
pub fn relink_bytes(
    cedarc: &Path,
    artifact: &[u8],
    compiled_schema: &[u8],
    links: &cedar_policy::PolicySet,
    remove: &[&str],
) -> Result<Vec<u8>, Error> {
    let lpb = links
        .encode()
        .map_err(|e| Error::Convert(ConvertError::Convert(format!("links: {e}"))))?;
    let dir = std::env::temp_dir();
    let stem = stem("relink");
    let inp = dir.join(format!("{stem}.cepa"));
    let cesc = dir.join(format!("{stem}.cesc"));
    let lp = dir.join(format!("{stem}.pb"));
    let outp = dir.join(format!("{stem}-out.cepa"));
    let write =
        |p: &Path, b: &[u8]| std::fs::write(p, b).map_err(|e| io(format!("{}: {e}", p.display())));
    let cleanup = || {
        for p in [&inp, &cesc, &lp] {
            let _ = std::fs::remove_file(p);
        }
    };
    let written = write(&inp, artifact)
        .and_then(|_| write(&cesc, compiled_schema))
        .and_then(|_| write(&lp, &lpb));
    if let Err(e) = written {
        cleanup();
        return Err(e);
    }
    let mut cmd = Command::new(cedarc);
    cmd.arg("relink");
    for id in remove {
        cmd.arg("--remove").arg(id);
    }
    let res = cmd.arg(&inp).arg(&cesc).arg(&lp).arg(&outp).output();
    cleanup();
    let res = res.map_err(|e| io(format!("running {}: {e}", cedarc.display())))?;
    if !res.status.success() {
        let _ = std::fs::remove_file(&outp);
        return Err(Error::Cedarc(
            String::from_utf8_lossy(&res.stderr).trim().to_string(),
        ));
    }
    let bytes = std::fs::read(&outp).map_err(|e| io(format!("{}: {e}", outp.display())));
    let _ = std::fs::remove_file(&outp);
    bytes
}
