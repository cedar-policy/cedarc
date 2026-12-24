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

//! The `cedarx` binary (feature `cli`) on the compiled policy sets of `tests/fixture/doc`, the example of
//! `README.md`: the decision, the determining policies and the exit code of each kind, and the
//! errors.

use std::process::Command;

const DIR: &str = concat!(env!("CARGO_MANIFEST_DIR"), "/tests/fixture/doc");
const CONTEXT: &str =
    r#"{"authenticated": true, "source_ip": {"__extn": {"fn": "ip", "arg": "10.0.0.7"}}}"#;

/// The exit code, standard output and standard error of `cedarx` on the compiled policy set `cepa` and the
/// request of `principal` viewing `resource`, followed by `extra`.
fn cedarx(cepa: &str, principal: &str, resource: &str, extra: &[&str]) -> (i32, String, String) {
    let o = Command::new(env!("CARGO_BIN_EXE_cedarx"))
        .args(["--policies", &format!("{DIR}/{cepa}")])
        .args(["--schema", &format!("{DIR}/doc_example.cesc")])
        .args(["--entities", &format!("{DIR}/doc_example_entities.json")])
        .args(["--principal", principal, "--action", r#"Action::"view""#])
        .args(["--resource", resource])
        .args(extra)
        .output()
        .unwrap();
    (
        o.status.code().unwrap(),
        String::from_utf8(o.stdout).unwrap(),
        String::from_utf8(o.stderr).unwrap(),
    )
}

#[test]
fn authorizes() {
    let (alice, photo) = (r#"User::"alice""#, r#"Photo::"whiteboard.jpg""#);
    let ctx = ["--context", CONTEXT];
    let (code, out, _) = cedarx("doc_example.cepa", alice, photo, &ctx);
    assert_eq!(
        (code, out.as_str()),
        (0, "ALLOW\ndetermining policies: policy0\n")
    );
    let (code, out, _) = cedarx("doc_example_decision.cepa", alice, photo, &ctx);
    assert_eq!((code, out.as_str()), (0, "ALLOW\n"));
    let (code, out, _) = cedarx("doc_example.cepa", r#"User::"bob""#, photo, &ctx);
    assert_eq!(code, 2, "{out}");
    assert!(out.starts_with("DENY\n"), "{out}");
}

#[test]
fn errors() {
    let (alice, photo) = (r#"User::"alice""#, r#"Photo::"whiteboard.jpg""#);
    // The context of `view` has required attributes.
    let (code, _, err) = cedarx("doc_example.cepa", alice, photo, &[]);
    assert_eq!(code, 1);
    assert!(err.starts_with("cedarx: "), "{err}");
    let (code, _, err) = cedarx("doc_example.cepa", "alice", photo, &["--context", CONTEXT]);
    assert_eq!(code, 1);
    assert!(err.starts_with("cedarx: --principal alice"), "{err}");
    let (code, _, err) = cedarx(
        "doc_example.cepa",
        alice,
        photo,
        &["--context", CONTEXT, "--context", "{}"],
    );
    assert_eq!(code, 1);
    assert!(err.starts_with("usage: "), "{err}");
    let (code, _, err) = cedarx("missing.cepa", alice, photo, &["--context", CONTEXT]);
    assert_eq!(code, 1);
    assert!(err.starts_with("cedarx: cannot read"), "{err}");
}
