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

//! A reader of the `--ir` and `--schema-id` output of `cedarc-dump`
//! (`spec/Cli/CedarcDump.lean`, format in its header) into kernel values, for the
//! differential tests of the assembler and encoder. Test code only: it panics on input not
//! in the format.

#![allow(dead_code)]

use cedarc_kernel::ir::Code;
use cedarc_kernel::types::*;
use std::rc::Rc;

/// The `--ir` output: the number of result slots, the id and effect of each policy, the code.
pub struct Ir {
    pub nres: usize,
    pub policies: Vec<(Vec<u8>, Effect)>,
    pub code: Code,
}

/// The `--ir` output `s`; `None` if it is `error` (`typePolicies` failed).
pub fn read_ir(s: &str) -> Option<Ir> {
    if s == "error\n" {
        return None;
    }
    let mut p = P {
        s: s.as_bytes(),
        i: 0,
    };
    p.lit("ok\nnres ");
    let nres = p.num() as usize;
    p.lit("\npolicies ");
    let policies = p.list(|p| {
        p.lit("(");
        let id = p.str();
        p.lit(" ");
        let e = match p.atom() {
            b"permit" => Effect::Permit,
            b"forbid" => Effect::Forbid,
            a => p.bad(a),
        };
        p.lit(")");
        (id, e)
    });
    p.lit("\ncode ");
    let code = p.code();
    p.lit("\n");
    assert_eq!(p.i, p.s.len(), "trailing input");
    Some(Ir {
        nres,
        policies,
        code,
    })
}

/// The `--schema-id` output `s`: 32 bytes.
pub fn read_schema_id(s: &str) -> Vec<u8> {
    let h = s.strip_suffix('\n').expect("newline");
    assert_eq!(h.len(), 64, "schema id {h:?}");
    (0..32)
        .map(|i| u8::from_str_radix(&h[2 * i..2 * i + 2], 16).unwrap())
        .collect()
}

struct P<'a> {
    s: &'a [u8],
    i: usize,
}

impl<'a> P<'a> {
    fn bad(&self, a: &[u8]) -> ! {
        panic!(
            "unexpected {:?} at byte {}",
            String::from_utf8_lossy(a),
            self.i
        )
    }

    fn lit(&mut self, t: &str) {
        let t = t.as_bytes();
        if !self.s[self.i..].starts_with(t) {
            let end = (self.i + 40).min(self.s.len());
            self.bad(&self.s[self.i..end]);
        }
        self.i += t.len();
    }

    fn peek(&self) -> u8 {
        self.s[self.i]
    }

    /// An atom: the bytes up to a space, `)`, `]` or a newline.
    fn atom(&mut self) -> &'a [u8] {
        let j = self.i;
        while self.i < self.s.len() && !b" )]\n".contains(&self.s[self.i]) {
            self.i += 1;
        }
        &self.s[j..self.i]
    }

    /// `(` and the tag of a node.
    fn tag(&mut self) -> Vec<u8> {
        self.lit("(");
        let t = self.atom().to_vec();
        if self.peek() == b' ' {
            self.i += 1;
        }
        t
    }

    fn num(&mut self) -> i128 {
        let a = self.atom();
        std::str::from_utf8(a)
            .unwrap()
            .parse()
            .unwrap_or_else(|_| self.bad(a))
    }

    fn bool(&mut self) -> bool {
        match self.atom() {
            b"true" => true,
            b"false" => false,
            a => self.bad(a),
        }
    }

    fn str(&mut self) -> Vec<u8> {
        let a = self.atom();
        assert!(
            a.first() == Some(&b'x') && a.len() % 2 == 1,
            "string {:?}",
            String::from_utf8_lossy(a)
        );
        let h = &a[1..];
        (0..h.len() / 2)
            .map(|k| {
                u8::from_str_radix(std::str::from_utf8(&h[2 * k..2 * k + 2]).unwrap(), 16).unwrap()
            })
            .collect()
    }

    fn list<T>(&mut self, mut f: impl FnMut(&mut Self) -> T) -> Vec<T> {
        self.lit("[");
        let mut out = Vec::new();
        if self.peek() != b']' {
            out.push(f(self));
            while self.peek() == b' ' {
                self.i += 1;
                out.push(f(self));
            }
        }
        self.lit("]");
        out
    }

    fn sp(&mut self) {
        self.lit(" ");
    }

    fn name(&mut self) -> Name {
        self.lit("(name ");
        let id = self.str();
        self.sp();
        let path = self.list(|p| p.str());
        self.lit(")");
        Name {
            id: Rc::new(id),
            path: Rc::new(path),
        }
    }

    fn uid(&mut self) -> Uid {
        self.lit("(uid ");
        let ty = self.name();
        self.sp();
        let eid = self.str();
        self.lit(")");
        Uid {
            ty,
            eid: Rc::new(eid),
        }
    }

    fn prim(&mut self) -> Prim {
        let p = match self.tag().as_slice() {
            b"bool" => Prim::Bool(self.bool()),
            b"int" => Prim::Int(self.num() as i64),
            b"string" => Prim::Str(Rc::new(self.str())),
            b"entityUID" => Prim::Uid(self.uid()),
            a => self.bad(a),
        };
        self.lit(")");
        p
    }

    fn var(&mut self) -> RequestVar {
        match self.atom() {
            b"principal" => RequestVar::Principal,
            b"action" => RequestVar::Action,
            b"resource" => RequestVar::Resource,
            b"context" => RequestVar::Context,
            a => self.bad(a),
        }
    }

    fn unary_op(&mut self) -> UnaryOp {
        if self.peek() != b'(' {
            return match self.atom() {
                b"not" => UnaryOp::Not,
                b"neg" => UnaryOp::Neg,
                b"isEmpty" => UnaryOp::IsEmpty,
                a => self.bad(a),
            };
        }
        let op = match self.tag().as_slice() {
            b"like" => UnaryOp::Like(self.list(|p| {
                if p.peek() == b'(' {
                    p.lit("(justChar ");
                    let c = p.num() as u32;
                    p.lit(")");
                    LikePatElem::JustChar(c)
                } else {
                    p.lit("star");
                    LikePatElem::Star
                }
            })),
            b"is" => UnaryOp::Is(self.name()),
            a => self.bad(a),
        };
        self.lit(")");
        op
    }

    fn binary_op(&mut self) -> BinaryOp {
        match self.atom() {
            b"eq" => BinaryOp::Eq,
            b"mem" => BinaryOp::Mem,
            b"hasTag" => BinaryOp::HasTag,
            b"getTag" => BinaryOp::GetTag,
            b"less" => BinaryOp::Less,
            b"lessEq" => BinaryOp::LessEq,
            b"add" => BinaryOp::Add,
            b"sub" => BinaryOp::Sub,
            b"mul" => BinaryOp::Mul,
            b"contains" => BinaryOp::Contains,
            b"containsAll" => BinaryOp::ContainsAll,
            b"containsAny" => BinaryOp::ContainsAny,
            a => self.bad(a),
        }
    }

    fn ext_fun(&mut self) -> ExtFun {
        match self.atom() {
            b"decimal" => ExtFun::Decimal,
            b"lessThan" => ExtFun::LessThan,
            b"lessThanOrEqual" => ExtFun::LessThanOrEqual,
            b"greaterThan" => ExtFun::GreaterThan,
            b"greaterThanOrEqual" => ExtFun::GreaterThanOrEqual,
            b"ip" => ExtFun::Ip,
            b"isIpv4" => ExtFun::IsIpv4,
            b"isIpv6" => ExtFun::IsIpv6,
            b"isLoopback" => ExtFun::IsLoopback,
            b"isMulticast" => ExtFun::IsMulticast,
            b"isInRange" => ExtFun::IsInRange,
            b"datetime" => ExtFun::Datetime,
            b"duration" => ExtFun::Duration,
            b"offset" => ExtFun::Offset,
            b"durationSince" => ExtFun::DurationSince,
            b"toDate" => ExtFun::ToDate,
            b"toTime" => ExtFun::ToTime,
            b"toMilliseconds" => ExtFun::ToMilliseconds,
            b"toSeconds" => ExtFun::ToSeconds,
            b"toMinutes" => ExtFun::ToMinutes,
            b"toHours" => ExtFun::ToHours,
            b"toDays" => ExtFun::ToDays,
            a => self.bad(a),
        }
    }

    fn bx_expr(&mut self) -> std::rc::Rc<Expr> {
        std::rc::Rc::new(self.expr())
    }

    fn expr(&mut self) -> Expr {
        let e = match self.tag().as_slice() {
            b"lit" => Expr::Lit(self.prim()),
            b"var" => Expr::Var(self.var()),
            b"ite" => {
                let a = self.bx_expr();
                self.sp();
                let b = self.bx_expr();
                self.sp();
                Expr::Ite(a, b, self.bx_expr())
            }
            b"and" => {
                let a = self.bx_expr();
                self.sp();
                Expr::And(a, self.bx_expr())
            }
            b"or" => {
                let a = self.bx_expr();
                self.sp();
                Expr::Or(a, self.bx_expr())
            }
            b"unaryApp" => {
                let op = self.unary_op();
                self.sp();
                Expr::UnaryApp(op, self.bx_expr())
            }
            b"binaryApp" => {
                let op = self.binary_op();
                self.sp();
                let a = self.bx_expr();
                self.sp();
                Expr::BinaryApp(op, a, self.bx_expr())
            }
            b"getAttr" => {
                let a = self.bx_expr();
                self.sp();
                Expr::GetAttr(a, self.str())
            }
            b"hasAttr" => {
                let a = self.bx_expr();
                self.sp();
                Expr::HasAttr(a, self.str())
            }
            b"extHasAttr" => {
                let a = self.bx_expr();
                self.sp();
                let s = self.str();
                self.sp();
                Expr::ExtHasAttr(a, s, self.list(|p| p.str()))
            }
            b"set" => Expr::Set(self.list(|p| p.expr())),
            b"record" => Expr::Record(self.list(|p| {
                p.lit("(");
                let a = p.str();
                p.sp();
                let x = p.expr();
                p.lit(")");
                (a, x)
            })),
            b"call" => {
                let f = self.ext_fun();
                self.sp();
                Expr::Call(f, self.list(|p| p.expr()))
            }
            a => self.bad(a),
        };
        self.lit(")");
        e
    }

    fn cty(&mut self) -> CedarType {
        if self.peek() != b'(' {
            return match self.atom() {
                b"int" => CedarType::Int,
                b"string" => CedarType::Str,
                a => self.bad(a),
            };
        }
        let t = match self.tag().as_slice() {
            b"bool" => CedarType::Bool(match self.atom() {
                b"anyBool" => BoolType::AnyBool,
                b"tt" => BoolType::TT,
                b"ff" => BoolType::FF,
                a => self.bad(a),
            }),
            b"entity" => CedarType::Entity(self.name()),
            b"set" => CedarType::Set(Box::new(self.cty())),
            b"record" => CedarType::Record(Rc::new(self.list(|p| {
                p.lit("(");
                let attr = p.str();
                p.sp();
                let required = match p.atom() {
                    b"required" => true,
                    b"optional" => false,
                    a => p.bad(a),
                };
                p.sp();
                let ty = p.cty();
                p.lit(")");
                Field { attr, required, ty }
            }))),
            b"ext" => CedarType::Ext(match self.atom() {
                b"ipAddr" => ExtType::IpAddr,
                b"decimal" => ExtType::Decimal,
                b"datetime" => ExtType::Datetime,
                b"duration" => ExtType::Duration,
                a => self.bad(a),
            }),
            a => self.bad(a),
        };
        self.lit(")");
        t
    }

    fn read(&mut self) -> Read {
        self.lit("(");
        let e = self.expr();
        self.sp();
        let a = self.str();
        self.lit(")");
        Read { e, a }
    }

    fn ann(&mut self) -> Ann {
        if self.peek() != b'(' {
            return match self.atom() {
                b"dead" => Ann::Dead,
                b"error" => Ann::Error,
                a => self.bad(a),
            };
        }
        self.lit("(slim ");
        let ty = self.cty();
        self.sp();
        let safe = self.bool();
        self.sp();
        let reads = if self.peek() == b'(' {
            self.lit("(some ");
            let rs = self.list(|p| p.read());
            self.lit(")");
            Some(rs)
        } else {
            self.lit("none");
            None
        };
        self.sp();
        let guards = self.list(|p| p.read());
        self.lit(")");
        Ann::Typed(std::rc::Rc::new(Slim {
            ty,
            safe,
            reads,
            guards,
        }))
    }

    fn bx(&mut self) -> Box<MTypedExpr> {
        Box::new(self.mexpr())
    }

    /// The `anns` of a node, after its other arguments, and the closing `)`.
    fn anns(&mut self) -> Vec<Ann> {
        self.sp();
        let a = self.list(|p| p.ann());
        self.lit(")");
        a
    }

    fn mexpr(&mut self) -> MTypedExpr {
        match self.tag().as_slice() {
            b"lit" => {
                let p = self.prim();
                MTypedExpr::Lit(p, self.anns())
            }
            b"var" => {
                let v = self.var();
                MTypedExpr::Var(v, self.anns())
            }
            b"ite" => {
                let a = self.bx();
                self.sp();
                let b = self.bx();
                self.sp();
                let c = self.bx();
                MTypedExpr::Ite(a, b, c, self.anns())
            }
            b"and" => {
                let a = self.bx();
                self.sp();
                let b = self.bx();
                MTypedExpr::And(a, b, self.anns())
            }
            b"or" => {
                let a = self.bx();
                self.sp();
                let b = self.bx();
                MTypedExpr::Or(a, b, self.anns())
            }
            b"unaryApp" => {
                let op = self.unary_op();
                self.sp();
                let a = self.bx();
                MTypedExpr::UnaryApp(op, a, self.anns())
            }
            b"binaryApp" => {
                let op = self.binary_op();
                self.sp();
                let a = self.bx();
                self.sp();
                let b = self.bx();
                MTypedExpr::BinaryApp(op, a, b, self.anns())
            }
            b"getAttr" => {
                let a = self.bx();
                self.sp();
                let s = self.str();
                MTypedExpr::GetAttr(a, s, self.anns())
            }
            b"hasAttr" => {
                let a = self.bx();
                self.sp();
                let s = self.str();
                MTypedExpr::HasAttr(a, s, self.anns())
            }
            b"extHasAttr" => {
                let a = self.bx();
                self.sp();
                let s = self.str();
                self.sp();
                let ss = self.list(|p| p.str());
                MTypedExpr::ExtHasAttr(a, s, ss, self.anns())
            }
            b"set" => {
                let xs = self.list(|p| p.mexpr());
                MTypedExpr::Set(xs, self.anns())
            }
            b"record" => {
                let axs = self.list(|p| {
                    p.lit("(");
                    let a = p.str();
                    p.sp();
                    let x = p.mexpr();
                    p.lit(")");
                    (a, x)
                });
                MTypedExpr::Record(axs, self.anns())
            }
            b"call" => {
                let f = self.ext_fun();
                self.sp();
                let xs = self.list(|p| p.mexpr());
                MTypedExpr::Call(f, xs, self.anns())
            }
            a => self.bad(a),
        }
    }

    fn bc(&mut self) -> Box<Code> {
        Box::new(self.code())
    }

    /// Two codes separated by a space.
    fn two(&mut self) -> (Box<Code>, Box<Code>) {
        let a = self.bc();
        self.sp();
        (a, self.bc())
    }

    fn code(&mut self) -> Code {
        if self.peek() != b'(' {
            return match self.atom() {
                b"halt" => Code::Halt,
                b"skip" => Code::Skip,
                a => self.bad(a),
            };
        }
        let c = match self.tag().as_slice() {
            b"expr" => Code::Expr(Rc::new(self.mexpr())),
            b"actionEq" => Code::ActionEq(self.uid()),
            b"uidIn" => {
                let v = self.var();
                self.sp();
                let us = self.list(|p| p.uid());
                self.sp();
                let (t, e) = self.two();
                Code::UidIn(v, us, t, e)
            }
            b"typeIs" => {
                let v = self.var();
                self.sp();
                let n = self.name();
                self.sp();
                let (t, e) = self.two();
                Code::TypeIs(v, n, t, e)
            }
            b"lit" => Code::Lit(self.bool()),
            b"pick" => Code::Pick(self.num() as usize),
            b"setRes" => Code::SetRes(self.num() as usize),
            b"setErr" => Code::SetErr(self.num() as usize),
            b"seq" => {
                let (a, b) = self.two();
                Code::Seq(a, b)
            }
            b"cond" => {
                let (a, b) = self.two();
                Code::Cond(a, b)
            }
            b"handle" => {
                let (a, b) = self.two();
                Code::Handle(a, b)
            }
            b"guard" => {
                let m = self.mexpr();
                self.sp();
                Code::Guard(Rc::new(m), self.bc())
            }
            a => self.bad(a),
        };
        self.lit(")");
        c
    }
}
