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

//! Building a `UncheckedStore` directly from serialized entities, with no intermediate
//! [`crate::Entity`] values: `UncheckedStore::from_json` reads Cedar's entity JSON
//! format, `UncheckedStore::from_protobuf` reads cedar-policy's protobuf `Entities`
//! message (`cedar-policy/protobuf_schema/core.proto`) with the kernel's
//! `load_entities` (`kernel/src/proto.rs`). Both decode every value straight
//! to the kernel's [`PValue`] and pack it, then the kernel's `build_index`
//! builds the index, as `UncheckedStore::new` does.
//!
//! These loaders are not covered by the proofs: the theorems are about the
//! store `UncheckedStore::new` builds from given entities. The tests check that both
//! build the same store as `cedar::store` on cedar-policy's parse of the same
//! data.
//!
//! As cedar-policy's parser with no schema, the JSON loader reads an array of
//! `{"uid", "attrs", "parents", "tags"}` objects; a UID is `{"type", "id"}` or
//! `{"__entity": {"type", "id"}}`; a value is a bool, an integer, a string, an
//! array (set), an object (record), `{"__entity": …}` or
//! `{"__extn": {"fn", "arg"}}` / `{"__extn": {"fn", "args"}}`. The extension
//! calls are `decimal`, `ip`, `datetime` and `duration` on a string, read with
//! the parsers of `cedar-common-kernel` (proved equal to Cedar's Lean parsers),
//! and `offset` on a datetime and a duration.

use std::fmt;

use cedar_common_kernel::ext::{datetime, decimal};
use cedarx_kernel::PValue;

use crate::store::{StoreBuilder, UncheckedStore};
use crate::value::{EntityTypeName, IpNet};

/// The error of loading serialized entities: the byte offset in the input, and the reason.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct EntityLoadError {
    /// The byte of the input where the problem was found.
    pub offset: usize,
    /// What is wrong at that byte.
    pub msg: String,
}

impl fmt::Display for EntityLoadError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "entities byte {}: {}", self.offset, self.msg)
    }
}

impl std::error::Error for EntityLoadError {}

/// The bytes of a JSON string as UTF-8. The parser reads a `&str` and its escapes produce
/// UTF-8, so the error is not reachable from `from_json`.
fn utf8(b: Vec<u8>, at: usize) -> Result<String, EntityLoadError> {
    String::from_utf8(b).map_err(|_| EntityLoadError {
        offset: at,
        msg: "invalid UTF-8".into(),
    })
}

fn utf8_str(b: &[u8], at: usize) -> Result<&str, EntityLoadError> {
    std::str::from_utf8(b).map_err(|_| EntityLoadError {
        offset: at,
        msg: "invalid UTF-8".into(),
    })
}

/// Values nest at most this deep in the input (the packer's own limit,
/// `MAX_DEPTH`, is checked when packing); this bounds the recursion.
const MAX_NEST: u32 = 128;

// Building the store.

/// Sort record fields by key bytes, as the packer requires; a key that
/// repeats is an error. Stable, so that with `last_wins` the last of equal keys
/// is kept (protobuf maps) and otherwise equal keys are rejected (JSON).
fn sort_fields(v: &mut Vec<(Vec<u8>, PValue)>, last_wins: bool) -> Result<(), String> {
    v.sort_by(|a, b| a.0.cmp(&b.0));
    if v.windows(2).any(|w| w[0].0 == w[1].0) {
        if !last_wins && let Some(w) = v.windows(2).find(|w| w[0].0 == w[1].0) {
            return Err(format!(
                "duplicate key {:?}",
                String::from_utf8_lossy(&w[0].0)
            ));
        }
        // Keep the last of each run of equal keys.
        let mut out: Vec<(Vec<u8>, PValue)> = Vec::with_capacity(v.len());
        for f in v.drain(..) {
            match out.last_mut() {
                Some(l) if l.0 == f.0 => *l = f,
                _ => out.push(f),
            }
        }
        *v = out;
    }
    Ok(())
}

// Extension values.

/// An extension value: decimals are the count of 1/10000, datetimes the
/// milliseconds since the Unix epoch, durations milliseconds.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Ext {
    Decimal(i64),
    Ip(IpNet),
    Datetime(i64),
    Duration(i64),
}

/// An argument of an extension call.
pub(crate) enum ExtArg {
    Str(String),
    Ext(Ext),
}

impl Ext {
    /// The kernel value, as `Value::to_pvalue`.
    fn pvalue(self) -> PValue {
        match self {
            Ext::Decimal(i) => PValue::Decimal(i),
            Ext::Datetime(i) => PValue::Datetime(i),
            Ext::Duration(i) => PValue::Duration(i),
            Ext::Ip(ip) => {
                let (v6, pre, hi, lo) = crate::arena::ip_net_fields(&ip);
                PValue::Ip(v6, pre, hi, lo)
            }
        }
    }
}

/// The value of the extension call `f(args)`.
pub(crate) fn ext_call(f: &str, args: Vec<ExtArg>) -> Result<Ext, String> {
    let bad = |what: &str| Err(format!("{f}: {what}"));
    match (f, &args[..]) {
        ("decimal", [ExtArg::Str(s)]) => decimal::parse(s.as_bytes(), 0, s.len())
            .map(Ext::Decimal)
            .ok_or_else(|| format!("bad decimal {s:?}")),
        ("ip", [ExtArg::Str(s)]) => IpNet::parse(s)
            .map(Ext::Ip)
            .map_err(|_| format!("bad ip {s:?}")),
        ("datetime", [ExtArg::Str(s)]) => datetime::parse(s.as_bytes(), 0, s.len())
            .map(Ext::Datetime)
            .ok_or_else(|| format!("bad datetime {s:?}")),
        ("duration", [ExtArg::Str(s)]) => datetime::duration_parse(s.as_bytes(), 0, s.len())
            .map(Ext::Duration)
            .ok_or_else(|| format!("bad duration {s:?}")),
        ("offset", [ExtArg::Ext(Ext::Datetime(t)), ExtArg::Ext(Ext::Duration(d))]) => t
            .checked_add(*d)
            .map(Ext::Datetime)
            .ok_or_else(|| "offset overflows".to_string()),
        ("decimal" | "ip" | "datetime" | "duration" | "offset", _) => bad("bad arguments"),
        _ => bad("unknown extension function"),
    }
}

// JSON.

struct Json<'a> {
    b: &'a [u8],
    i: usize,
    /// Buffers of `uid`, kept across calls: the type, the id, a field name.
    scratch: (Vec<u8>, Vec<u8>, Vec<u8>),
}

/// A JSON value kept as a tree: only the payloads of `__entity` and `__extn`
/// escapes, which are small, are parsed this way.
enum Tree {
    Null,
    Bool(bool),
    Long(i64),
    Str(Vec<u8>),
    Arr(Vec<Tree>),
    Obj(Vec<(Vec<u8>, Tree)>),
}

/// The encoded type name (`EntityTypeName::parse`) of the Cedar type name
/// `ty`, appended to `out`: `::` becomes `:/`, and a `:` inside a component is
/// doubled.
fn encode_type(ty: &[u8], out: &mut Vec<u8>) {
    let mut i = 0;
    while i < ty.len() {
        if ty[i] == b':' {
            if ty.get(i + 1) == Some(&b':') {
                out.extend_from_slice(b":/");
                i += 2;
            } else {
                out.extend_from_slice(b"::");
                i += 1;
            }
        } else {
            out.push(ty[i]);
            i += 1;
        }
    }
}

impl<'a> Json<'a> {
    fn err<T>(&self, msg: impl Into<String>) -> Result<T, EntityLoadError> {
        Err(EntityLoadError {
            offset: self.i,
            msg: msg.into(),
        })
    }

    fn ws(&mut self) {
        while let Some(b' ' | b'\t' | b'\n' | b'\r') = self.b.get(self.i) {
            self.i += 1;
        }
    }

    fn peek(&mut self) -> Option<u8> {
        self.ws();
        self.b.get(self.i).copied()
    }

    fn eat(&mut self, c: u8) -> Result<(), EntityLoadError> {
        if self.peek() == Some(c) {
            self.i += 1;
            Ok(())
        } else {
            self.err(format!("expected '{}'", c as char))
        }
    }

    /// After the first element of an array or object: `,` (true) or `close`
    /// (false).
    fn more(&mut self, close: u8) -> Result<bool, EntityLoadError> {
        match self.peek() {
            Some(b',') => {
                self.i += 1;
                Ok(true)
            }
            Some(c) if c == close => {
                self.i += 1;
                Ok(false)
            }
            _ => self.err(format!("expected ',' or '{}'", close as char)),
        }
    }

    /// Whether the array or object just opened is empty (and consume `close`).
    fn empty(&mut self, close: u8) -> bool {
        if self.peek() == Some(close) {
            self.i += 1;
            true
        } else {
            false
        }
    }

    fn hex4(&mut self) -> Result<u32, EntityLoadError> {
        let h = self.b.get(self.i..self.i + 4);
        let v = h
            .and_then(|h| std::str::from_utf8(h).ok())
            .and_then(|h| u32::from_str_radix(h, 16).ok());
        match v {
            Some(v) => {
                self.i += 4;
                Ok(v)
            }
            None => self.err("bad \\u escape"),
        }
    }

    /// A string, as its UTF-8 bytes.
    fn string(&mut self) -> Result<Vec<u8>, EntityLoadError> {
        let mut out = Vec::new();
        self.string_into(&mut out)?;
        Ok(out)
    }

    /// A string, its UTF-8 bytes appended to `out`.
    fn string_into(&mut self, out: &mut Vec<u8>) -> Result<(), EntityLoadError> {
        self.eat(b'"')?;
        loop {
            let start = self.i;
            while let Some(&c) = self.b.get(self.i) {
                if c == b'"' || c == b'\\' || c < 0x20 {
                    break;
                }
                self.i += 1;
            }
            out.extend_from_slice(&self.b[start..self.i]);
            match self.b.get(self.i) {
                Some(b'"') => {
                    self.i += 1;
                    return Ok(());
                }
                Some(b'\\') => {
                    self.i += 1;
                    let Some(&e) = self.b.get(self.i) else {
                        return self.err("unterminated string");
                    };
                    self.i += 1;
                    let c = match e {
                        b'"' => '"',
                        b'\\' => '\\',
                        b'/' => '/',
                        b'b' => '\u{8}',
                        b'f' => '\u{c}',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let hi = self.hex4()?;
                            let cp = if (0xD800..0xDC00).contains(&hi) {
                                if self.b.get(self.i..self.i + 2) != Some(b"\\u") {
                                    return self.err("lone surrogate");
                                }
                                self.i += 2;
                                let lo = self.hex4()?;
                                if !(0xDC00..0xE000).contains(&lo) {
                                    return self.err("lone surrogate");
                                }
                                0x10000 + ((hi - 0xD800) << 10) + (lo - 0xDC00)
                            } else {
                                hi
                            };
                            match char::from_u32(cp) {
                                Some(c) => c,
                                None => return self.err("lone surrogate"),
                            }
                        }
                        _ => return self.err("bad escape"),
                    };
                    let mut buf = [0; 4];
                    out.extend_from_slice(c.encode_utf8(&mut buf).as_bytes());
                }
                Some(_) => return self.err("control character in string"),
                None => return self.err("unterminated string"),
            }
        }
    }

    fn string_utf8(&mut self) -> Result<String, EntityLoadError> {
        // The input is a `&str` and escapes produce UTF-8, so the check does not fail.
        let at = self.i;
        let b = self.string()?;
        utf8(b, at)
    }

    /// An integer in the range of `i64`; JSON fractions and exponents are
    /// rejected, as Cedar has no such values.
    fn long(&mut self) -> Result<i64, EntityLoadError> {
        self.ws();
        let start = self.i;
        if self.b.get(self.i) == Some(&b'-') {
            self.i += 1;
        }
        while let Some(c) = self.b.get(self.i)
            && c.is_ascii_digit()
        {
            self.i += 1;
        }
        if let Some(b'.' | b'e' | b'E') = self.b.get(self.i) {
            return self.err("not an integer");
        }
        // `-` and ASCII digits only.
        let Ok(t) = std::str::from_utf8(&self.b[start..self.i]) else {
            return self.err("bad integer");
        };
        let digits = t.trim_start_matches('-');
        if digits.len() > 1 && digits.starts_with('0') {
            return self.err("leading zero");
        }
        match t.parse::<i64>() {
            Ok(n) => Ok(n),
            Err(_) => {
                self.i = start;
                self.err("bad integer")
            }
        }
    }

    fn lit(&mut self, word: &[u8]) -> Result<(), EntityLoadError> {
        if self.b[self.i..].starts_with(word) {
            self.i += word.len();
            Ok(())
        } else {
            self.err("bad literal")
        }
    }

    fn tree(&mut self, depth: u32) -> Result<Tree, EntityLoadError> {
        if depth > MAX_NEST {
            return self.err("value nests too deep");
        }
        Ok(match self.peek() {
            Some(b'n') => {
                self.lit(b"null")?;
                Tree::Null
            }
            Some(b't') => {
                self.lit(b"true")?;
                Tree::Bool(true)
            }
            Some(b'f') => {
                self.lit(b"false")?;
                Tree::Bool(false)
            }
            Some(b'"') => Tree::Str(self.string()?),
            Some(b'[') => {
                self.i += 1;
                let mut v = Vec::new();
                if !self.empty(b']') {
                    loop {
                        v.push(self.tree(depth + 1)?);
                        if !self.more(b']')? {
                            break;
                        }
                    }
                }
                Tree::Arr(v)
            }
            Some(b'{') => {
                self.i += 1;
                let mut v = Vec::new();
                if !self.empty(b'}') {
                    loop {
                        let k = self.string()?;
                        self.eat(b':')?;
                        v.push((k, self.tree(depth + 1)?));
                        if !self.more(b'}')? {
                            break;
                        }
                    }
                }
                Tree::Obj(v)
            }
            _ => Tree::Long(self.long()?),
        })
    }

    /// The value of an attribute or a tag (`CedarValueJson` with no schema).
    fn value(&mut self, depth: u32) -> Result<PValue, EntityLoadError> {
        if depth > MAX_NEST {
            return self.err("value nests too deep");
        }
        match self.peek() {
            Some(b'[') => {
                self.i += 1;
                let mut v = Vec::new();
                if !self.empty(b']') {
                    loop {
                        v.push(self.value(depth + 1)?);
                        if !self.more(b']')? {
                            break;
                        }
                    }
                }
                Ok(PValue::Set(v))
            }
            Some(b'{') => {
                let at = self.i;
                self.i += 1;
                let mut fields = Vec::new();
                if !self.empty(b'}') {
                    loop {
                        let k = self.string()?;
                        self.eat(b':')?;
                        if fields.is_empty()
                            && matches!(&k[..], b"__extn" | b"__entity" | b"__expr")
                        {
                            // An escape if it is the only key.
                            let t = self.tree(depth + 1)?;
                            if self.peek() == Some(b'}') {
                                self.i += 1;
                                if let Some(v) = self.escape(&k, &t, at)? {
                                    return Ok(v);
                                }
                                return Ok(PValue::Record(vec![(k, self.of_tree(t, at)?)]));
                            }
                            fields.push((k, self.of_tree(t, at)?));
                        } else {
                            fields.push((k, self.value(depth + 1)?));
                        }
                        if !self.more(b'}')? {
                            break;
                        }
                    }
                }
                if let Err(m) = sort_fields(&mut fields, false) {
                    self.i = at;
                    return self.err(m);
                }
                Ok(PValue::Record(fields))
            }
            Some(b'n') => self.err("null is not a Cedar value"),
            _ => {
                let at = self.i;
                let t = self.tree(depth)?;
                self.of_tree(t, at)
            }
        }
    }

    /// The value of `{k: t}` if it is an escape (`From<RawCedarValueJson> for
    /// CedarValueJson`); `None` if it is a record.
    fn escape(&self, k: &[u8], t: &Tree, at: usize) -> Result<Option<PValue>, EntityLoadError> {
        let get = |fs: &'_ [(Vec<u8>, Tree)], n: &[u8]| -> Option<usize> {
            fs.iter().position(|(k, _)| k == n)
        };
        let fail = |msg: String| Err(EntityLoadError { offset: at, msg });
        match (k, t) {
            (b"__expr", Tree::Str(_)) => fail("the __expr escape is not supported".into()),
            (b"__entity", Tree::Obj(fs)) if fs.len() >= 2 => {
                match (
                    get(fs, b"type").map(|i| &fs[i].1),
                    get(fs, b"id").map(|i| &fs[i].1),
                ) {
                    (Some(Tree::Str(ty)), Some(Tree::Str(id))) => {
                        let ty = EntityTypeName::parse(utf8_str(ty, at)?);
                        Ok(Some(PValue::Uid(
                            ty.encoded().as_bytes().to_vec(),
                            id.clone(),
                        )))
                    }
                    _ => Ok(None),
                }
            }
            (b"__extn", Tree::Obj(fs)) if fs.len() >= 2 => {
                let Some(Tree::Str(f)) = get(fs, b"fn").map(|i| &fs[i].1) else {
                    return Ok(None);
                };
                let f = utf8_str(f, at)?;
                let args: Vec<&Tree> = if let Some(i) = get(fs, b"arg") {
                    vec![&fs[i].1]
                } else if let Some(Tree::Arr(a)) = get(fs, b"args").map(|i| &fs[i].1) {
                    a.iter().collect()
                } else {
                    return Ok(None);
                };
                Ok(Some(self.ext_tree(f, &args, at)?.pvalue()))
            }
            _ => Ok(None),
        }
    }

    /// The value of the extension call `f(args)`, with JSON arguments.
    fn ext_tree(&self, f: &str, args: &[&Tree], at: usize) -> Result<Ext, EntityLoadError> {
        let fail = |msg: String| EntityLoadError { offset: at, msg };
        let mut xs = Vec::with_capacity(args.len());
        for a in args {
            xs.push(match a {
                Tree::Str(s) => ExtArg::Str(utf8(s.clone(), at)?),
                Tree::Obj(fs) if fs.len() == 1 && fs[0].0 == b"__extn" => match &fs[0].1 {
                    Tree::Obj(inner) => {
                        let g = |n: &[u8]| inner.iter().find(|(k, _)| k == n).map(|(_, v)| v);
                        let Some(Tree::Str(g_f)) = g(b"fn") else {
                            return Err(fail("bad __extn".into()));
                        };
                        let inner_args: Vec<&Tree> = match (g(b"arg"), g(b"args")) {
                            (Some(a), _) => vec![a],
                            (None, Some(Tree::Arr(a))) => a.iter().collect(),
                            _ => return Err(fail("bad __extn".into())),
                        };
                        ExtArg::Ext(self.ext_tree(utf8_str(g_f, at)?, &inner_args, at)?)
                    }
                    _ => return Err(fail("bad __extn".into())),
                },
                _ => return Err(fail(format!("{f}: bad argument"))),
            });
        }
        ext_call(f, xs).map_err(fail)
    }

    /// The Cedar value of a JSON tree (as [`Json::value`]).
    fn of_tree(&self, t: Tree, at: usize) -> Result<PValue, EntityLoadError> {
        let fail = |msg: &str| {
            Err(EntityLoadError {
                offset: at,
                msg: msg.into(),
            })
        };
        Ok(match t {
            Tree::Null => return fail("null is not a Cedar value"),
            Tree::Bool(b) => PValue::Bool(b),
            Tree::Long(n) => PValue::Long(n),
            Tree::Str(s) => PValue::Str(s),
            Tree::Arr(v) => PValue::Set(
                v.into_iter()
                    .map(|t| self.of_tree(t, at))
                    .collect::<Result<_, _>>()?,
            ),
            Tree::Obj(fs) => {
                if fs.len() == 1
                    && let Some(v) = self.escape(&fs[0].0, &fs[0].1, at)?
                {
                    return Ok(v);
                }
                let mut out = Vec::with_capacity(fs.len());
                for (k, v) in fs {
                    out.push((k, self.of_tree(v, at)?));
                }
                if let Err(m) = sort_fields(&mut out, false) {
                    return fail(&m);
                }
                PValue::Record(out)
            }
        })
    }

    /// A UID: `{"type", "id"}` or `{"__entity": {"type", "id"}}`; its key
    /// (`uid_key_bytes` of the encoded type name and the id), appended to
    /// `out` without building the JSON object.
    fn uid_into(&mut self, out: &mut Vec<u8>) -> Result<(), EntityLoadError> {
        let at = self.i;
        let (mut ty, mut id, mut k) = std::mem::take(&mut self.scratch);
        let r = self.uid_fields(&mut ty, &mut id, &mut k, true);
        let ok = r.as_ref().is_ok_and(|&b| b);
        if !ok {
            r?;
            self.i = at;
            return self.err("expected an entity UID");
        }
        let at = out.len();
        out.extend_from_slice(&[0; 4]);
        encode_type(&ty, out);
        let n = (out.len() - at - 4) as u32;
        out[at..at + 4].copy_from_slice(&n.to_le_bytes());
        out.extend_from_slice(&(id.len() as u32).to_le_bytes());
        out.extend_from_slice(&id);
        self.scratch = (ty, id, k);
        Ok(())
    }

    /// The fields of a UID object into `ty` and `id`; whether they are exactly
    /// `type` and `id` (both strings), or, if `escape`, one `__entity` field
    /// whose object is.
    fn uid_fields(
        &mut self,
        ty: &mut Vec<u8>,
        id: &mut Vec<u8>,
        k: &mut Vec<u8>,
        escape: bool,
    ) -> Result<bool, EntityLoadError> {
        self.eat(b'{')?;
        if self.empty(b'}') {
            return Ok(false);
        }
        let (mut t, mut d, mut e, mut n) = (false, false, false, 0);
        loop {
            k.clear();
            self.string_into(k)?;
            self.eat(b':')?;
            n += 1;
            match &k[..] {
                b"type" if !t && self.peek() == Some(b'"') => {
                    ty.clear();
                    self.string_into(ty)?;
                    t = true;
                }
                b"id" if !d && self.peek() == Some(b'"') => {
                    id.clear();
                    self.string_into(id)?;
                    d = true;
                }
                b"__entity" if escape && !e => {
                    if !self.uid_fields(ty, id, k, false)? {
                        return Ok(false);
                    }
                    e = true;
                }
                _ => return Ok(false),
            }
            if !self.more(b'}')? {
                break;
            }
        }
        Ok(if e { n == 1 } else { t && d && n == 2 })
    }

    /// An object of attributes or tags.
    fn record(&mut self, out: &mut Vec<(Vec<u8>, PValue)>) -> Result<(), EntityLoadError> {
        out.clear();
        let at = self.i;
        self.eat(b'{')?;
        if !self.empty(b'}') {
            loop {
                let k = self.string()?;
                self.eat(b':')?;
                out.push((k, self.value(1)?));
                if !self.more(b'}')? {
                    break;
                }
            }
        }
        if let Err(m) = sort_fields(out, false) {
            self.i = at;
            return self.err(m);
        }
        Ok(())
    }

    fn entities(&mut self) -> Result<UncheckedStore, EntityLoadError> {
        let mut b = StoreBuilder::new();
        let (mut attrs, mut tags) = (Vec::new(), Vec::new());
        self.eat(b'[')?;
        if !self.empty(b']') {
            loop {
                let at = self.i;
                self.eat(b'{')?;
                attrs.clear();
                tags.clear();
                let mut seen = [false; 4];
                if !self.empty(b'}') {
                    loop {
                        let k = self.string_utf8()?;
                        self.eat(b':')?;
                        let slot = match k.as_str() {
                            "uid" => 0,
                            "attrs" => 1,
                            "parents" => 2,
                            "tags" => 3,
                            _ => return self.err(format!("unknown entity field {k:?}")),
                        };
                        if seen[slot] {
                            return self.err(format!("duplicate entity field {k:?}"));
                        }
                        seen[slot] = true;
                        match slot {
                            0 => {
                                self.uid_into(&mut b.ekeys)?;
                                b.end_key();
                            }
                            1 => self.record(&mut attrs)?,
                            2 => {
                                self.eat(b'[')?;
                                if !self.empty(b']') {
                                    loop {
                                        self.uid_into(&mut b.pkeys)?;
                                        b.end_parent();
                                        if !self.more(b']')? {
                                            break;
                                        }
                                    }
                                }
                            }
                            _ => self.record(&mut tags)?,
                        }
                        if !self.more(b'}')? {
                            break;
                        }
                    }
                }
                if !seen[0] {
                    self.i = at;
                    return self.err("entity without uid");
                }
                if let Err(e) = b.end_entity(&attrs, &tags) {
                    self.i = at;
                    return self.err(e.to_string());
                }
                if !self.more(b']')? {
                    break;
                }
            }
        }
        if self.peek().is_some() {
            return self.err("trailing characters");
        }
        b.finish().map_err(|e| EntityLoadError {
            offset: self.i,
            msg: e.to_string(),
        })
    }
}

impl UncheckedStore {
    /// The store of entities in Cedar's entity JSON format, read as
    /// cedar-policy's `Entities::from_json_str` reads it with no schema (see
    /// the module documentation). Not covered by the proofs.
    pub fn from_json(json: &str) -> Result<UncheckedStore, EntityLoadError> {
        Json {
            b: json.as_bytes(),
            i: 0,
            scratch: Default::default(),
        }
        .entities()
    }

    /// The store of the protobuf `Entities` message of cedar-policy
    /// (`Entities::encode` of `cedar_policy::proto::traits::Protobuf`), by the
    /// kernel's `load_entities`, whose specification is cedar-spec's decoder
    /// (`spec/CedarxProto/Entities.lean`), then `build_index`. Its result holds
    /// the entities that decoder returns on the same bytes
    /// (`CedarxProofs.ProtoLoad.load_entities_correct`).
    pub fn from_protobuf(bytes: &[u8]) -> Result<UncheckedStore, EntityLoadError> {
        let (seg, fe) = cedarx_kernel::load_entities(bytes).map_err(|e| {
            let (offset, msg) = proto_error(e, bytes.len(), "entity attributes or tags");
            EntityLoadError { offset, msg }
        })?;
        UncheckedStore::from_loaded(seg, fe).map_err(|e| EntityLoadError {
            offset: bytes.len(),
            msg: e.to_string(),
        })
    }
}

/// The byte offset and the message of a kernel protobuf loader error on an input of `len` bytes;
/// `packing` names what the packer was packing when it failed.
pub(crate) fn proto_error(
    e: cedarx_kernel::ProtoError,
    len: usize,
    packing: &str,
) -> (usize, String) {
    use cedarx_kernel::ProtoError as E;
    match e {
        E::Truncated(p) => (p, "a field runs past its message".to_string()),
        E::Varint(p) => (p, "varint too long".to_string()),
        E::WireType(p) => (p, "unexpected wire type".to_string()),
        E::Length(p) => (p, "length of 2^31 bytes or more".to_string()),
        E::Repeated(p) => (p, "singular field repeated".to_string()),
        E::Missing(p) => (p, "required field missing".to_string()),
        E::MapField(p) => (p, "map entry field other than key and value".to_string()),
        E::Utf8(p) => (p, "string is not UTF-8".to_string()),
        E::Bool(p) => (p, "boolean other than 0 and 1".to_string()),
        E::NotValue(p) => (p, "expression is not a value".to_string()),
        E::Duplicate(p) => (p, "duplicate attribute or field name".to_string()),
        E::Ext(p) => (p, "bad extension value".to_string()),
        E::TooDeep(p) => (p, "value nests too deep".to_string()),
        E::TooLarge => (len, "input too large".to_string()),
        E::Layout(p, x) => (p, format!("{packing}: {x:?}")),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn json_errors() {
        for bad in [
            "",
            "[",
            r#"[{"uid": {"type": "A", "id": "a"}, "attrs": {"x": 1.5}, "parents": []}]"#,
            r#"[{"uid": {"type": "A", "id": "a"}, "attrs": {"x": null}, "parents": []}]"#,
            r#"[{"uid": {"type": "A", "id": "a"}, "attrs": {"x": 1, "x": 2}, "parents": []}]"#,
            r#"[{"uid": {"type": "A", "id": "a"}, "bad": 1}]"#,
            r#"[{"attrs": {}}]"#,
        ] {
            assert!(UncheckedStore::from_json(bad).is_err(), "{bad}");
        }
        let s = UncheckedStore::from_json(r#" [ ] "#).unwrap();
        assert!(s.is_empty());
    }
}
