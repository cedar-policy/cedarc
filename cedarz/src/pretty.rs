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

//! Terms and outcomes as Cedar-like text, for reading the leaves of a run.
//!
//! - A hole is `?{name}`, with the names the caller gives its holes.
//! - The reads of the store are Cedar expressions (`e.a`, `e has a`,
//!   `e.getTag(t)`, `e in f`); `exists(e)` is "the entity `e` exists", and
//!   `raises(e, Err)` is "evaluating `e` raises `Err`".
//! - A decimal, datetime or duration literal is printed as Cedar writes it
//!   (`decimal("1.5")`), from the tag of its cell.

use std::collections::HashMap;

use cedarx_kernel::exec::addr_of;
use cedarx_kernel::{
    Cell, PatElem, TAG_BOOL, TAG_DEC, TAG_DT, TAG_DUR, TAG_INT, TAG_IP, TAG_REC, TAG_SET, TAG_STR,
    TAG_UID, ip_fields, off, status_error,
};
use cedarz_kernel::term::{Node, SOp, TRUE, Terms};

use crate::term::Segs;

pub struct Pretty<'a, I> {
    pub terms: &'a Terms<I>,
    pub segs: Segs<'a>,
    /// The name of hole `n`.
    pub holes: &'a [String],
    /// The subterms printed as `$n` (see [`Pretty::share`]).
    pub shared: HashMap<u32, usize>,
}

// Precedence levels, lowest first.
const P_ITE: u8 = 0;
const P_OR: u8 = 1;
const P_AND: u8 = 2;
const P_REL: u8 = 3;
const P_ADD: u8 = 4;
const P_MUL: u8 = 5;
const P_UN: u8 = 6;
const P_ATOM: u8 = 7;

fn paren(s: String, own: u8, need: u8) -> String {
    if own < need { format!("({s})") } else { s }
}

fn pattern(p: &[PatElem]) -> String {
    let mut s = String::from("\"");
    for e in p {
        match e {
            PatElem::Star => s.push('*'),
            PatElem::Char(c) => {
                let c = char::from_u32(*c).unwrap_or('?');
                if c == '*' || c == '"' || c == '\\' {
                    s.push('\\');
                }
                s.push(c);
            }
        }
    }
    s.push('"');
    s
}

fn utf8(b: &[u8]) -> String {
    String::from_utf8_lossy(b).to_string()
}

/// Days since 1970-01-01 to (year, month, day) (Hinnant's `civil_from_days`).
fn civil(z: i64) -> (i64, u32, u32) {
    let z = z + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z.rem_euclid(146_097);
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = (doy - (153 * mp + 2) / 5 + 1) as u32;
    let m = if mp < 10 { mp + 3 } else { mp - 9 } as u32;
    let y = yoe + era * 400 + if m <= 2 { 1 } else { 0 };
    (y, m, d)
}

fn datetime(ms: i64) -> String {
    let day = ms.div_euclid(86_400_000);
    let t = ms.rem_euclid(86_400_000);
    let (y, m, d) = civil(day);
    if t == 0 {
        return format!("datetime(\"{y:04}-{m:02}-{d:02}\")");
    }
    let (h, mi, s, f) = (t / 3_600_000, t / 60_000 % 60, t / 1000 % 60, t % 1000);
    if f == 0 {
        format!("datetime(\"{y:04}-{m:02}-{d:02}T{h:02}:{mi:02}:{s:02}Z\")")
    } else {
        format!("datetime(\"{y:04}-{m:02}-{d:02}T{h:02}:{mi:02}:{s:02}.{f:03}Z\")")
    }
}

fn duration(ms: i64) -> String {
    if ms == 0 {
        return "duration(\"0ms\")".to_string();
    }
    let mut s = String::new();
    if ms < 0 {
        s.push('-');
    }
    let mut r = ms.unsigned_abs();
    for (unit, n) in [
        ("d", 86_400_000u64),
        ("h", 3_600_000),
        ("m", 60_000),
        ("s", 1000),
        ("ms", 1),
    ] {
        if r >= n {
            s.push_str(&format!("{}{unit}", r / n));
            r %= n;
        }
    }
    format!("duration(\"{s}\")")
}

fn decimal(v: i64) -> String {
    let sign = if v < 0 { "-" } else { "" };
    let a = v.unsigned_abs();
    let frac = format!("{:04}", a % 10_000);
    let frac = frac.trim_end_matches('0');
    let frac = if frac.is_empty() { "0" } else { frac };
    format!("decimal(\"{sign}{}.{frac}\")", a / 10_000)
}

fn ip(s: &Segs, c: Cell) -> String {
    let a = addr_of(c);
    let (v6, prefix, hi, lo) = ip_fields(s.seg(a), off(a));
    let addr = ((hi as u128) << 64) | lo as u128;
    let (txt, full) = if v6 {
        (std::net::Ipv6Addr::from(addr).to_string(), 128)
    } else {
        (std::net::Ipv4Addr::from(addr as u32).to_string(), 32)
    };
    if prefix == full {
        format!("ip(\"{txt}\")")
    } else {
        format!("ip(\"{txt}/{prefix}\")")
    }
}

/// Returns the name of an error status (2 to 7).
pub fn status_name(s: u64) -> String {
    match u8::try_from(s).ok().and_then(status_error) {
        Some(e) => format!("{e:?}"),
        None => format!("status {s}"),
    }
}

impl<'a, I> Pretty<'a, I> {
    pub fn new(terms: &'a Terms<I>, segs: Segs<'a>, holes: &'a [String]) -> Self {
        Pretty {
            terms,
            segs,
            holes,
            shared: HashMap::new(),
        }
    }
}

/// The children of a node that are printed with it.
fn children(n: &Node) -> Vec<u32> {
    match n {
        Node::Lit(_) | Node::Hole(_) | Node::Uidh(..) | Node::Orec(..) => Vec::new(),
        Node::Record(fs) => fs.iter().map(|f| f.1).collect(),
        Node::Set(ts) | Node::App(_, ts) | Node::Fails(_, ts, _) => ts.clone(),
        Node::Ite(c, a, b) => vec![*c, *a, *b],
        Node::Not(a) => vec![*a],
        Node::And(a, b) | Node::Or(a, b) => vec![*a, *b],
    }
}

impl<I> Pretty<'_, I> {
    fn node(&self, x: u32) -> Option<&Node> {
        self.terms.nodes.get(x as usize)
    }

    /// Names the subterms of `roots` that occur more than once and whose text is longer than `min`
    /// characters, so that they are printed once, as `$n = …`, and referred to as `$n`. Returns the
    /// names and the terms, in the order in which they are defined (a definition only refers to
    /// earlier names).
    pub fn share(&mut self, roots: &[u32], min: usize) -> Vec<(usize, u32)> {
        let mut count: HashMap<u32, usize> = HashMap::new();
        let mut todo: Vec<u32> = Vec::new();
        for &r in roots {
            *count.entry(r).or_default() += 1;
            todo.push(r);
        }
        let mut seen = std::collections::HashSet::new();
        while let Some(x) = todo.pop() {
            if !seen.insert(x) {
                continue;
            }
            if let Some(n) = self.node(x) {
                for c in children(n) {
                    *count.entry(c).or_default() += 1;
                    todo.push(c);
                }
            }
        }
        // Children have smaller ids than their parents.
        let mut cands: Vec<u32> = count
            .iter()
            .filter(|&(&x, &k)| k > 1 && self.node(x).is_some_and(|n| !children(n).is_empty()))
            .map(|(&x, _)| x)
            .collect();
        cands.sort();
        let mut out = Vec::new();
        for x in cands {
            if self.at_node(x, P_ITE).len() > min {
                let k = self.shared.len() + 1;
                self.shared.insert(x, k);
                out.push((k, x));
            }
        }
        out
    }

    /// Formats the definition of a shared term, `$n = …`.
    pub fn definition(&self, k: usize, x: u32) -> String {
        format!("${k} = {}", self.at_node(x, P_ITE))
    }

    fn hole_name(&self, n: u32) -> String {
        match self.holes.get(n as usize) {
            Some(s) => format!("?{{{s}}}"),
            None => format!("?{n}"),
        }
    }

    /// Formats a cell as a Cedar value.
    pub fn cell(&self, c: Cell) -> String {
        let s = &self.segs;
        match c.tag {
            TAG_BOOL => format!("{}", c.pay != 0),
            TAG_INT => format!("{}", c.pay as i64),
            TAG_DEC => decimal(c.pay as i64),
            TAG_DT => datetime(c.pay as i64),
            TAG_DUR => duration(c.pay as i64),
            TAG_STR => format!("{:?}", utf8(&s.str_bytes(addr_of(c)))),
            TAG_UID => {
                let key = s.uid_key(addr_of(c));
                let tl = u32::from_le_bytes(key[0..4].try_into().unwrap_or([0; 4])) as usize;
                // The encoded type (`EntityTypeName::encoded`) ends each
                // namespace component with `:/`; Cedar writes `::`.
                let ty = utf8(key.get(4..4 + tl).unwrap_or(&[])).replace(":/", "::");
                let eid = utf8(key.get(8 + tl..).unwrap_or(&[]));
                format!("{ty}::{eid:?}")
            }
            TAG_SET => {
                let es: Vec<_> = s
                    .set_elems(addr_of(c))
                    .into_iter()
                    .map(|e| self.cell(e))
                    .collect();
                format!("[{}]", es.join(", "))
            }
            TAG_REC => {
                let fs: Vec<_> = s
                    .rec_fields(addr_of(c))
                    .into_iter()
                    .map(|(f, v)| format!("{}: {}", utf8(&f), self.cell(v)))
                    .collect();
                format!("{{{}}}", fs.join(", "))
            }
            TAG_IP => ip(s, c),
            t => format!("<tag {t}>"),
        }
    }

    /// `x` as text, at precedence `need`.
    fn at(&self, x: u32, need: u8) -> String {
        match self.shared.get(&x) {
            Some(n) => format!("${n}"),
            None => self.at_node(x, need),
        }
    }

    /// `x` as text, without its own name if it is shared.
    fn at_node(&self, x: u32, need: u8) -> String {
        let Some(n) = self.node(x) else {
            return format!("<bad id {x}>");
        };
        match n {
            Node::Lit(c) => self.cell(*c),
            Node::Hole(h) | Node::Uidh(h, _) | Node::Orec(h, _) => self.hole_name(*h),
            Node::Record(fs) => {
                let fs: Vec<_> = fs
                    .iter()
                    .map(|(f, u)| format!("{}: {}", utf8(f), self.at(*u, P_ITE)))
                    .collect();
                format!("{{{}}}", fs.join(", "))
            }
            Node::Set(ts) => {
                let ts: Vec<_> = ts.iter().map(|u| self.at(*u, P_ITE)).collect();
                format!("[{}]", ts.join(", "))
            }
            Node::App(o, ts) => self.app(o, ts, need),
            Node::Fails(o, ts, e) => format!("raises({}, {e:?})", self.app(o, ts, P_ITE)),
            Node::Ite(c, a, b) => paren(
                format!(
                    "if {} then {} else {}",
                    self.at(*c, P_ITE),
                    self.at(*a, P_ITE),
                    self.at(*b, P_ITE)
                ),
                P_ITE,
                need,
            ),
            Node::Not(a) => paren(format!("!{}", self.at(*a, P_UN)), P_UN, need),
            Node::And(a, b) => paren(
                format!("{} && {}", self.at(*a, P_AND), self.at(*b, P_AND)),
                P_AND,
                need,
            ),
            Node::Or(a, b) => paren(
                format!("{} || {}", self.at(*a, P_OR), self.at(*b, P_OR)),
                P_OR,
                need,
            ),
        }
    }

    fn app(&self, o: &SOp, ts: &[u32], need: u8) -> String {
        let arg = |i: usize, p: u8| match ts.get(i) {
            Some(&u) => self.at(u, p),
            None => "<missing>".to_string(),
        };
        let infix = |op: &str, own: u8, l: u8, r: u8| {
            paren(format!("{} {op} {}", arg(0, l), arg(1, r)), own, need)
        };
        let method = |m: &str| {
            let args: Vec<_> = (1..ts.len()).map(|i| arg(i, P_ITE)).collect();
            format!("{}.{m}({})", arg(0, P_ATOM), args.join(", "))
        };
        match o {
            SOp::Not => paren(format!("!{}", arg(0, P_UN)), P_UN, need),
            SOp::Neg => paren(format!("-{}", arg(0, P_UN)), P_UN, need),
            SOp::IsEmpty => method("isEmpty"),
            SOp::IsType(t) => paren(format!("{} is {}", arg(0, P_ADD), utf8(t)), P_REL, need),
            SOp::Like(p) => paren(
                format!("{} like {}", arg(0, P_ADD), pattern(p)),
                P_REL,
                need,
            ),
            SOp::Eq => infix("==", P_REL, P_ADD, P_ADD),
            SOp::Lt => infix("<", P_REL, P_ADD, P_ADD),
            SOp::Le => infix("<=", P_REL, P_ADD, P_ADD),
            SOp::Add => infix("+", P_ADD, P_ADD, P_MUL),
            SOp::Sub => infix("-", P_ADD, P_ADD, P_MUL),
            SOp::Mul => infix("*", P_MUL, P_MUL, P_UN),
            SOp::In => infix("in", P_REL, P_ADD, P_ADD),
            SOp::Contains => method("contains"),
            SOp::ContainsAll => method("containsAll"),
            SOp::ContainsAny => method("containsAny"),
            SOp::HasTag => method("hasTag"),
            SOp::GetTag => method("getTag"),
            SOp::GetAttr(a) => format!("{}.{}", arg(0, P_ATOM), utf8(a)),
            SOp::HasAttr(a) => paren(format!("{} has {}", arg(0, P_ADD), utf8(a)), P_REL, need),
            SOp::Exists => format!("exists({})", arg(0, P_ITE)),
            SOp::DtOffset => method("offset"),
            SOp::DtSince => method("durationSince"),
            SOp::DecLt => method("lessThan"),
            SOp::DecLe => method("lessThanOrEqual"),
            SOp::DecGt => method("greaterThan"),
            SOp::DecGe => method("greaterThanOrEqual"),
            SOp::DurMs => method("toMilliseconds"),
            SOp::DurSecs => method("toSeconds"),
            SOp::DurMins => method("toMinutes"),
            SOp::DurHours => method("toHours"),
            SOp::DurDays => method("toDays"),
            SOp::DtTime => method("toTime"),
            SOp::DtDate => method("toDate"),
            SOp::IpV4 => method("isIpv4"),
            SOp::IpV6 => method("isIpv6"),
            SOp::IpLoopback => method("isLoopback"),
            SOp::IpMulticast => method("isMulticast"),
            SOp::IpRange(_) => method("isInRange"),
        }
    }

    /// Formats a term as text.
    pub fn term(&self, x: u32) -> String {
        self.at(x, P_ITE)
    }

    /// Formats a guard as text.
    pub fn guard(&self, x: u32) -> String {
        if x == TRUE {
            "true".to_string()
        } else {
            self.term(x)
        }
    }

    /// Formats a result slot as text. For the decision program, 1 is `ALLOW` and 0 `DENY`; for the
    /// full program, 0 and 1 are `false` and `true`, and 2 to 7 the errors. An `ite` of slot values
    /// is `if c then a else b`.
    pub fn slot(&self, x: u32, decision: bool) -> String {
        match self.node(x) {
            Some(Node::Lit(c)) if c.tag == TAG_INT => match (decision, c.pay) {
                (true, 1) => "ALLOW".to_string(),
                (true, 0) => "DENY".to_string(),
                (false, 0) => "false".to_string(),
                (false, 1) => "true".to_string(),
                (_, s) => format!("error {}", status_name(s)),
            },
            Some(Node::Ite(c, a, b)) => format!(
                "if {} then {} else {}",
                self.term(*c),
                self.slot_at(*a, decision),
                self.slot_at(*b, decision)
            ),
            _ => self.term(x),
        }
    }

    fn slot_at(&self, x: u32, decision: bool) -> String {
        match self.node(x) {
            Some(Node::Ite(..)) => format!("({})", self.slot(x, decision)),
            _ => self.slot(x, decision),
        }
    }
}
