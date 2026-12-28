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

//! The string helpers of the extension parsers (`find`, `find_dcolon`, `to_nat`, `to_int`) on
//! edge cases.

use cedar_common_kernel::ext::util::*;

fn s(x: &str) -> &[u8] {
    x.as_bytes()
}

#[test]
fn finds() {
    // The pieces between the separators `find` returns.
    let pieces = |x: &str| {
        let b = s(x);
        let mut out = Vec::new();
        let mut i = 0;
        loop {
            let j = find(b, i, b'.');
            out.push(String::from_utf8(b[i..j].to_vec()).unwrap());
            if j == b.len() {
                return out;
            }
            i = j + 1;
        }
    };
    assert_eq!(pieces("a.b..c."), ["a", "b", "", "c", ""]);
    assert_eq!(pieces(""), [""]);
    // `"ababacabac".splitOn "aba" = ["", "bac", "c"]` is Lean's own example of first
    // matches; for "::" the cases are a run of three, a trailing single and a lone `:`.
    assert_eq!(find_dcolon(s("a:::b"), 0), 1);
    assert_eq!(find_dcolon(s("a:::b"), 3), 5);
    assert_eq!(find_dcolon(s("::::"), 0), 0);
    assert_eq!(find_dcolon(s("::::"), 2), 2);
    assert_eq!(find_dcolon(s("a:b:"), 0), 4);
    assert_eq!(find_dcolon(s("é::ü"), 0), 2);
    assert_eq!(find_dcolon(s(""), 0), 0);
    assert_eq!(to_nat(s("123456789012345678901234567890")), Some(NAT_SAT));
    assert_eq!(to_int(s("-0")), Some((true, 0)));
    assert_eq!(to_int(s("--1")), None);
}
