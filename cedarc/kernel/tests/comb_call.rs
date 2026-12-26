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

//! The combinators: `typeOfConstructor`, `typeOfIsInRange`, `typeOfCall`, `litStr`
//! and `safeCall`, with the slim annotation of the call.

use cedarc_kernel::comb_call::*;
use cedarc_kernel::eq::*;
use cedarc_kernel::types::*;
use std::rc::Rc;

fn s(x: &str) -> Vec<u8> {
    x.as_bytes().to_vec()
}

fn str_lit(x: &str) -> Expr {
    Expr::Lit(Prim::Str(Rc::new(s(x))))
}

fn read(a: &str) -> Read {
    Read {
        e: Expr::Var(RequestVar::Principal),
        a: s(a),
    }
}

fn arg(ty: CedarType, safe: bool, reads: Option<Vec<Read>>, e: Expr) -> Out {
    Out::Typed(
        Rc::new(Slim {
            ty,
            safe,
            reads,
            guards: Vec::new(),
        }),
        e,
        Vec::new(),
    )
}

fn ext(e: ExtType) -> Out {
    arg(
        CedarType::Ext(e),
        true,
        Some(Vec::new()),
        Expr::Var(RequestVar::Context),
    )
}

fn lit_arg(x: &str) -> Out {
    arg(CedarType::Str, true, Some(Vec::new()), str_lit(x))
}

/// The slim annotation and capability count of a typed result.
fn typed(o: &Out) -> (&Slim, &Expr, usize) {
    match o {
        Out::Typed(sl, e, c) => (sl, e, c.len()),
        _ => panic!("not typed"),
    }
}

const ANY: CedarType = CedarType::Bool(BoolType::AnyBool);

#[test]
fn constructors() {
    let cases: Vec<(ExtFun, &str, bool, CedarType)> = vec![
        (
            ExtFun::Decimal,
            "1.2345",
            true,
            CedarType::Ext(ExtType::Decimal),
        ),
        (
            ExtFun::Decimal,
            "1.23456",
            false,
            CedarType::Ext(ExtType::Decimal),
        ),
        (
            ExtFun::Ip,
            "10.0.0.0/8",
            true,
            CedarType::Ext(ExtType::IpAddr),
        ),
        (
            ExtFun::Ip,
            "10.0.0.256",
            false,
            CedarType::Ext(ExtType::IpAddr),
        ),
        (
            ExtFun::Datetime,
            "2024-02-29T12:00:00Z",
            true,
            CedarType::Ext(ExtType::Datetime),
        ),
        (
            ExtFun::Datetime,
            "2023-02-29",
            false,
            CedarType::Ext(ExtType::Datetime),
        ),
        (
            ExtFun::Duration,
            "1h30m",
            true,
            CedarType::Ext(ExtType::Duration),
        ),
        (
            ExtFun::Duration,
            "1x",
            false,
            CedarType::Ext(ExtType::Duration),
        ),
    ];
    for (f, x, ok, ty) in cases {
        let xs = vec![str_lit(x)];
        assert_eq!(type_of_constructor(&f, &xs), ok, "{x}");
        assert_eq!(safe_call(&f, &xs), ok, "{x}");
        let o = type_of_call(&f, &vec![lit_arg(x)], &xs);
        if ok {
            let (sl, e, n) = typed(&o);
            assert!(cty_eq(&sl.ty, &ty) && sl.safe && n == 0);
            assert!(sl.reads.as_ref().is_some_and(|r| r.is_empty()) && sl.guards.is_empty());
            assert!(expr_eq(e, &Expr::Call(f, vec![str_lit(x)])));
        } else {
            assert!(matches!(o, Out::Error));
        }
    }
    // A constructor needs exactly one string literal.
    let v = Expr::Var(RequestVar::Context);
    assert!(!type_of_constructor(
        &ExtFun::Decimal,
        &vec![Expr::Var(RequestVar::Context)]
    ));
    assert!(!type_of_constructor(
        &ExtFun::Decimal,
        &vec![str_lit("1.0"), str_lit("1.0")]
    ));
    assert!(!type_of_constructor(&ExtFun::Decimal, &Vec::new()));
    assert!(!type_of_constructor(
        &ExtFun::LessThan,
        &vec![str_lit("1.0")]
    ));
    assert!(lit_str(&vec![str_lit("a")]) == Some(s("a")));
    assert!(lit_str(&vec![v]).is_none());
    assert!(lit_str(&vec![str_lit("a"), str_lit("b")]).is_none());
    // The type of the argument does not matter to the constructor, only its expression.
    let o = type_of_call(
        &ExtFun::Ip,
        &vec![ext(ExtType::Decimal)],
        &vec![str_lit("::1")],
    );
    let (sl, _, _) = typed(&o);
    assert!(cty_eq(&sl.ty, &CedarType::Ext(ExtType::IpAddr)));
    // `safeCall` reads the typed arguments, not the source: here the typed argument is no
    // literal, so the call is not safe and has no reads.
    assert!(!sl.safe && sl.reads.is_none());
}

#[test]
fn methods() {
    use ExtType::*;
    let x = Expr::Var(RequestVar::Context);
    let none: Vec<Expr> = Vec::new();
    let cases: Vec<(ExtFun, Vec<ExtType>, CedarType, bool)> = vec![
        (ExtFun::LessThan, vec![Decimal, Decimal], ANY, true),
        (ExtFun::LessThanOrEqual, vec![Decimal, Decimal], ANY, true),
        (ExtFun::GreaterThan, vec![Decimal, Decimal], ANY, true),
        (
            ExtFun::GreaterThanOrEqual,
            vec![Decimal, Decimal],
            ANY,
            true,
        ),
        (ExtFun::IsIpv4, vec![IpAddr], ANY, true),
        (ExtFun::IsIpv6, vec![IpAddr], ANY, true),
        (ExtFun::IsLoopback, vec![IpAddr], ANY, true),
        (ExtFun::IsMulticast, vec![IpAddr], ANY, true),
        (ExtFun::IsInRange, vec![IpAddr, IpAddr], ANY, true),
        (ExtFun::IsInRange, vec![IpAddr, IpAddr, IpAddr], ANY, true),
        (
            ExtFun::Offset,
            vec![Datetime, Duration],
            CedarType::Ext(Datetime),
            false,
        ),
        (
            ExtFun::DurationSince,
            vec![Datetime, Datetime],
            CedarType::Ext(Duration),
            false,
        ),
        (
            ExtFun::ToDate,
            vec![Datetime],
            CedarType::Ext(Datetime),
            false,
        ),
        (
            ExtFun::ToTime,
            vec![Datetime],
            CedarType::Ext(Duration),
            true,
        ),
        (ExtFun::ToMilliseconds, vec![Duration], CedarType::Int, true),
        (ExtFun::ToSeconds, vec![Duration], CedarType::Int, true),
        (ExtFun::ToMinutes, vec![Duration], CedarType::Int, true),
        (ExtFun::ToHours, vec![Duration], CedarType::Int, true),
        (ExtFun::ToDays, vec![Duration], CedarType::Int, true),
    ];
    for (f, args, ty, safe) in cases {
        let rs: Vec<Out> = args.into_iter().map(ext).collect();
        let o = type_of_call(&f, &rs, &none);
        let (sl, e, n) = typed(&o);
        assert!(cty_eq(&sl.ty, &ty) && n == 0 && sl.guards.is_empty());
        assert_eq!(sl.safe, safe);
        assert_eq!(sl.reads.is_some(), safe);
        match e {
            Expr::Call(g, es) => assert!(ext_fun_eq(g, &f) && es.len() == rs.len()),
            _ => panic!(),
        }
    }
    // Wrong argument types or counts.
    let bad: Vec<(ExtFun, Vec<ExtType>)> = vec![
        (ExtFun::LessThan, vec![Decimal]),
        (ExtFun::LessThan, vec![Decimal, IpAddr]),
        (ExtFun::LessThan, vec![Decimal, Decimal, Decimal]),
        (ExtFun::IsIpv4, vec![Decimal]),
        (ExtFun::IsIpv4, vec![IpAddr, IpAddr]),
        (ExtFun::IsInRange, vec![IpAddr]),
        (ExtFun::IsInRange, vec![IpAddr, Decimal]),
        (ExtFun::IsInRange, vec![IpAddr, IpAddr, Decimal]),
        (ExtFun::IsInRange, vec![Decimal, IpAddr]),
        (ExtFun::Offset, vec![Datetime, Datetime]),
        (ExtFun::DurationSince, vec![Duration, Datetime]),
        (ExtFun::ToDate, vec![Duration]),
        (ExtFun::ToDays, vec![Datetime]),
        (ExtFun::ToDays, vec![]),
    ];
    for (f, args) in bad {
        let rs: Vec<Out> = args.into_iter().map(ext).collect();
        assert!(matches!(type_of_call(&f, &rs, &none), Out::Error));
    }
    assert!(!type_of_is_in_range(&Vec::new()));
    // An argument that is not typed is an error.
    assert!(matches!(
        type_of_call(&ExtFun::IsIpv4, &vec![Out::Error], &none),
        Out::Error
    ));
    assert!(matches!(
        type_of_call(&ExtFun::IsIpv4, &vec![Out::Dead], &none),
        Out::Error
    ));
    assert!(matches!(
        type_of_call(&ExtFun::Decimal, &vec![Out::Error], &vec![str_lit("1.0")]),
        Out::Error
    ));
    // A non-extension type is not an extension type.
    let int = arg(CedarType::Int, true, Some(Vec::new()), x);
    assert!(matches!(
        type_of_call(&ExtFun::ToDays, &vec![int], &none),
        Out::Error
    ));
}

#[test]
fn slim() {
    // A safe call is safe if its arguments are, and its reads are theirs in order.
    let a = arg(
        CedarType::Ext(ExtType::Decimal),
        true,
        Some(vec![read("a")]),
        Expr::Var(RequestVar::Context),
    );
    let b = arg(
        CedarType::Ext(ExtType::Decimal),
        false,
        Some(vec![read("b")]),
        Expr::Var(RequestVar::Principal),
    );
    let o = type_of_call(&ExtFun::LessThan, &vec![a, b], &Vec::new());
    let (sl, e, _) = typed(&o);
    assert!(!sl.safe);
    let r = sl.reads.as_ref().unwrap();
    assert!(r.len() == 2 && r[0].a == s("a") && r[1].a == s("b"));
    match e {
        Expr::Call(_, es) => assert!(
            expr_eq(&es[0], &Expr::Var(RequestVar::Context))
                && expr_eq(&es[1], &Expr::Var(RequestVar::Principal))
        ),
        _ => panic!(),
    }
    // An argument with undefined reads makes the reads undefined.
    let a = arg(
        CedarType::Ext(ExtType::IpAddr),
        true,
        None,
        Expr::Var(RequestVar::Context),
    );
    let o = type_of_call(&ExtFun::IsIpv4, &vec![a], &Vec::new());
    let (sl, _, _) = typed(&o);
    assert!(sl.safe && sl.reads.is_none());
    assert!(safe_call(&ExtFun::ToDays, &Vec::new()) && !safe_call(&ExtFun::Offset, &Vec::new()));
}
