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

//! The kernel's values in the text format of `spec/Cli/CedarcDump.lean` (described in its
//! header), for the differential tests against the Lean cedarc.

use cedarc_kernel::err::Err;
use cedarc_kernel::ir::Code;
use cedarc_kernel::types::*;

fn str(o: &mut String, s: &[u8]) {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    o.push('x');
    for b in s {
        o.push(HEX[(b >> 4) as usize] as char);
        o.push(HEX[(b & 15) as usize] as char);
    }
}

fn list<T>(o: &mut String, xs: &[T], f: impl Fn(&mut String, &T)) {
    o.push('[');
    for (i, x) in xs.iter().enumerate() {
        if i > 0 {
            o.push(' ');
        }
        f(o, x);
    }
    o.push(']');
}

fn bool(o: &mut String, b: bool) {
    o.push_str(if b { "true" } else { "false" });
}

fn name(o: &mut String, n: &Name) {
    o.push_str("(name ");
    str(o, &n.id);
    o.push(' ');
    list(o, &n.path, |o, s| str(o, s));
    o.push(')');
}

fn uid(o: &mut String, u: &Uid) {
    o.push_str("(uid ");
    name(o, &u.ty);
    o.push(' ');
    str(o, &u.eid);
    o.push(')');
}

fn prim(o: &mut String, p: &Prim) {
    match p {
        Prim::Bool(b) => {
            o.push_str("(bool ");
            bool(o, *b);
        }
        Prim::Int(i) => o.push_str(&format!("(int {i}")),
        Prim::Str(s) => {
            o.push_str("(string ");
            str(o, s);
        }
        Prim::Uid(u) => {
            o.push_str("(entityUID ");
            uid(o, u);
        }
    }
    o.push(')');
}

fn var(o: &mut String, v: &RequestVar) {
    o.push_str(match v {
        RequestVar::Principal => "principal",
        RequestVar::Action => "action",
        RequestVar::Resource => "resource",
        RequestVar::Context => "context",
    });
}

fn unary_op(o: &mut String, op: &UnaryOp) {
    match op {
        UnaryOp::Not => o.push_str("not"),
        UnaryOp::Neg => o.push_str("neg"),
        UnaryOp::IsEmpty => o.push_str("isEmpty"),
        UnaryOp::Like(p) => {
            o.push_str("(like ");
            list(o, p, |o, e| match e {
                LikePatElem::Star => o.push_str("star"),
                LikePatElem::JustChar(c) => o.push_str(&format!("(justChar {c})")),
            });
            o.push(')');
        }
        UnaryOp::Is(n) => {
            o.push_str("(is ");
            name(o, n);
            o.push(')');
        }
    }
}

fn binary_op(o: &mut String, op: &BinaryOp) {
    o.push_str(match op {
        BinaryOp::Eq => "eq",
        BinaryOp::Mem => "mem",
        BinaryOp::HasTag => "hasTag",
        BinaryOp::GetTag => "getTag",
        BinaryOp::Less => "less",
        BinaryOp::LessEq => "lessEq",
        BinaryOp::Add => "add",
        BinaryOp::Sub => "sub",
        BinaryOp::Mul => "mul",
        BinaryOp::Contains => "contains",
        BinaryOp::ContainsAll => "containsAll",
        BinaryOp::ContainsAny => "containsAny",
    });
}

fn ext_fun(o: &mut String, f: &ExtFun) {
    o.push_str(match f {
        ExtFun::Decimal => "decimal",
        ExtFun::LessThan => "lessThan",
        ExtFun::LessThanOrEqual => "lessThanOrEqual",
        ExtFun::GreaterThan => "greaterThan",
        ExtFun::GreaterThanOrEqual => "greaterThanOrEqual",
        ExtFun::Ip => "ip",
        ExtFun::IsIpv4 => "isIpv4",
        ExtFun::IsIpv6 => "isIpv6",
        ExtFun::IsLoopback => "isLoopback",
        ExtFun::IsMulticast => "isMulticast",
        ExtFun::IsInRange => "isInRange",
        ExtFun::Datetime => "datetime",
        ExtFun::Duration => "duration",
        ExtFun::Offset => "offset",
        ExtFun::DurationSince => "durationSince",
        ExtFun::ToDate => "toDate",
        ExtFun::ToTime => "toTime",
        ExtFun::ToMilliseconds => "toMilliseconds",
        ExtFun::ToSeconds => "toSeconds",
        ExtFun::ToMinutes => "toMinutes",
        ExtFun::ToHours => "toHours",
        ExtFun::ToDays => "toDays",
    });
}

fn expr(o: &mut String, e: &Expr) {
    match e {
        Expr::Lit(p) => {
            o.push_str("(lit ");
            prim(o, p);
        }
        Expr::Var(v) => {
            o.push_str("(var ");
            var(o, v);
        }
        Expr::Ite(a, b, c) => {
            o.push_str("(ite ");
            expr(o, a);
            o.push(' ');
            expr(o, b);
            o.push(' ');
            expr(o, c);
        }
        Expr::And(a, b) => {
            o.push_str("(and ");
            expr(o, a);
            o.push(' ');
            expr(o, b);
        }
        Expr::Or(a, b) => {
            o.push_str("(or ");
            expr(o, a);
            o.push(' ');
            expr(o, b);
        }
        Expr::UnaryApp(op, a) => {
            o.push_str("(unaryApp ");
            unary_op(o, op);
            o.push(' ');
            expr(o, a);
        }
        Expr::BinaryApp(op, a, b) => {
            o.push_str("(binaryApp ");
            binary_op(o, op);
            o.push(' ');
            expr(o, a);
            o.push(' ');
            expr(o, b);
        }
        Expr::GetAttr(a, s) => {
            o.push_str("(getAttr ");
            expr(o, a);
            o.push(' ');
            str(o, s);
        }
        Expr::HasAttr(a, s) => {
            o.push_str("(hasAttr ");
            expr(o, a);
            o.push(' ');
            str(o, s);
        }
        Expr::ExtHasAttr(a, s, ss) => {
            o.push_str("(extHasAttr ");
            expr(o, a);
            o.push(' ');
            str(o, s);
            o.push(' ');
            list(o, ss, |o, s| str(o, s));
        }
        Expr::Set(xs) => {
            o.push_str("(set ");
            list(o, xs, expr);
        }
        Expr::Record(axs) => {
            o.push_str("(record ");
            list(o, axs, |o, (a, x)| {
                o.push('(');
                str(o, a);
                o.push(' ');
                expr(o, x);
                o.push(')');
            });
        }
        Expr::Call(f, xs) => {
            o.push_str("(call ");
            ext_fun(o, f);
            o.push(' ');
            list(o, xs, expr);
        }
    }
    o.push(')');
}

fn cty(o: &mut String, t: &CedarType) {
    match t {
        CedarType::Bool(b) => o.push_str(match b {
            BoolType::AnyBool => "(bool anyBool)",
            BoolType::TT => "(bool tt)",
            BoolType::FF => "(bool ff)",
        }),
        CedarType::Int => o.push_str("int"),
        CedarType::Str => o.push_str("string"),
        CedarType::Entity(n) => {
            o.push_str("(entity ");
            name(o, n);
            o.push(')');
        }
        CedarType::Set(t) => {
            o.push_str("(set ");
            cty(o, t);
            o.push(')');
        }
        CedarType::Record(fs) => {
            o.push_str("(record ");
            list(o, fs, |o, f| {
                o.push('(');
                str(o, &f.attr);
                o.push_str(if f.required {
                    " required "
                } else {
                    " optional "
                });
                cty(o, &f.ty);
                o.push(')');
            });
            o.push(')');
        }
        CedarType::Ext(x) => o.push_str(match x {
            ExtType::IpAddr => "(ext ipAddr)",
            ExtType::Decimal => "(ext decimal)",
            ExtType::Datetime => "(ext datetime)",
            ExtType::Duration => "(ext duration)",
        }),
    }
}

fn read(o: &mut String, r: &Read) {
    o.push('(');
    expr(o, &r.e);
    o.push(' ');
    str(o, &r.a);
    o.push(')');
}

fn ann(o: &mut String, a: &Ann) {
    match a {
        Ann::Dead => o.push_str("dead"),
        Ann::Error => o.push_str("error"),
        Ann::Typed(s) => {
            o.push_str("(slim ");
            cty(o, &s.ty);
            o.push(' ');
            bool(o, s.safe);
            o.push(' ');
            match &s.reads {
                None => o.push_str("none"),
                Some(rs) => {
                    o.push_str("(some ");
                    list(o, rs, read);
                    o.push(')');
                }
            }
            o.push(' ');
            list(o, &s.guards, read);
            o.push(')');
        }
    }
}

fn mexpr(o: &mut String, m: &MTypedExpr) {
    let anns = match m {
        MTypedExpr::Lit(p, a) => {
            o.push_str("(lit ");
            prim(o, p);
            a
        }
        MTypedExpr::Var(v, a) => {
            o.push_str("(var ");
            var(o, v);
            a
        }
        MTypedExpr::Ite(x, y, z, a) => {
            o.push_str("(ite ");
            mexpr(o, x);
            o.push(' ');
            mexpr(o, y);
            o.push(' ');
            mexpr(o, z);
            a
        }
        MTypedExpr::And(x, y, a) => {
            o.push_str("(and ");
            mexpr(o, x);
            o.push(' ');
            mexpr(o, y);
            a
        }
        MTypedExpr::Or(x, y, a) => {
            o.push_str("(or ");
            mexpr(o, x);
            o.push(' ');
            mexpr(o, y);
            a
        }
        MTypedExpr::UnaryApp(op, x, a) => {
            o.push_str("(unaryApp ");
            unary_op(o, op);
            o.push(' ');
            mexpr(o, x);
            a
        }
        MTypedExpr::BinaryApp(op, x, y, a) => {
            o.push_str("(binaryApp ");
            binary_op(o, op);
            o.push(' ');
            mexpr(o, x);
            o.push(' ');
            mexpr(o, y);
            a
        }
        MTypedExpr::GetAttr(x, s, a) => {
            o.push_str("(getAttr ");
            mexpr(o, x);
            o.push(' ');
            str(o, s);
            a
        }
        MTypedExpr::HasAttr(x, s, a) => {
            o.push_str("(hasAttr ");
            mexpr(o, x);
            o.push(' ');
            str(o, s);
            a
        }
        MTypedExpr::ExtHasAttr(x, s, ss, a) => {
            o.push_str("(extHasAttr ");
            mexpr(o, x);
            o.push(' ');
            str(o, s);
            o.push(' ');
            list(o, ss, |o, s| str(o, s));
            a
        }
        MTypedExpr::Set(xs, a) => {
            o.push_str("(set ");
            list(o, xs, mexpr);
            a
        }
        MTypedExpr::Record(axs, a) => {
            o.push_str("(record ");
            list(o, axs, |o, (s, x)| {
                o.push('(');
                str(o, s);
                o.push(' ');
                mexpr(o, x);
                o.push(')');
            });
            a
        }
        MTypedExpr::Call(f, xs, a) => {
            o.push_str("(call ");
            ext_fun(o, f);
            o.push(' ');
            list(o, xs, mexpr);
            a
        }
    };
    o.push(' ');
    list(o, anns, ann);
    o.push(')');
}

/// Formats a result of `type_policies` as `cedarc-dump --typing` prints it.
pub fn typing(r: &Result<Vec<MTypedExpr>, Err>) -> String {
    match r {
        Err(_) => "error\n".to_string(),
        Ok(ms) => {
            let mut o = String::from("ok\n");
            for m in ms {
                mexpr(&mut o, m);
                o.push('\n');
            }
            o
        }
    }
}

fn code(o: &mut String, c: &Code) {
    match c {
        Code::Expr(m) => {
            o.push_str("(expr ");
            mexpr(o, m);
        }
        Code::ActionEq(u) => {
            o.push_str("(actionEq ");
            uid(o, u);
        }
        Code::UidIn(v, us, t, e) => {
            o.push_str("(uidIn ");
            var(o, v);
            o.push(' ');
            list(o, us, uid);
            o.push(' ');
            code(o, t);
            o.push(' ');
            code(o, e);
        }
        Code::TypeIs(v, n, t, e) => {
            o.push_str("(typeIs ");
            var(o, v);
            o.push(' ');
            name(o, n);
            o.push(' ');
            code(o, t);
            o.push(' ');
            code(o, e);
        }
        Code::Lit(b) => {
            o.push_str("(lit ");
            bool(o, *b);
        }
        Code::Pick(d) => o.push_str(&format!("(pick {d}")),
        Code::SetRes(k) => o.push_str(&format!("(setRes {k}")),
        Code::SetErr(k) => o.push_str(&format!("(setErr {k}")),
        Code::Seq(a, b) | Code::Cond(a, b) | Code::Handle(a, b) => {
            o.push_str(match c {
                Code::Seq(..) => "(seq ",
                Code::Cond(..) => "(cond ",
                _ => "(handle ",
            });
            code(o, a);
            o.push(' ');
            code(o, b);
        }
        Code::Guard(m, t) => {
            o.push_str("(guard ");
            mexpr(o, m);
            o.push(' ');
            code(o, t);
        }
        Code::Halt => return o.push_str("halt"),
        Code::Skip => return o.push_str("skip"),
    }
    o.push(')');
}

/// Formats the IR `c`, with `nres` result slots and the ids and effects `ps` of the policies, as
/// `cedarc-dump --ir` prints it.
pub fn ir(nres: usize, ps: &[(Vec<u8>, Effect)], c: &Code) -> String {
    let mut o = format!("ok\nnres {nres}\npolicies ");
    list(&mut o, ps, |o, (id, e)| {
        o.push('(');
        str(o, id);
        o.push_str(match e {
            Effect::Permit => " permit)",
            Effect::Forbid => " forbid)",
        });
    });
    o.push_str("\ncode ");
    code(&mut o, c);
    o.push('\n');
    o
}
