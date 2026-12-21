// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Code that nests deeply.

use base::SourceFile;
use syntax::{ItemKind, Walk};

const DEPTH: usize = 100_000;

/// Less than `DEPTH`, since finding every item by its handle is quadratic in the depth.
const MODULES: usize = 2_000;

fn nested(open: &str, inner: &str, close: &str, depth: usize) -> String {
    format!("{}{inner}{}", open.repeat(depth), close.repeat(depth))
}

fn in_modules(item: &str, depth: usize) -> String {
    nested("mod a {", item, "} struct B;", depth)
}

fn in_chain(first: &str) -> String {
    format!("fn f() {{ {first}{} }}", " + a".repeat(DEPTH))
}

/// Nests each pair of texts between `before` and `after`. That parses, unless its middle or end is wrong.
fn check_in_body(before: &str, after: &str, forms: &[(&str, &str)]) {
    for &(open, close) in forms {
        let text = format!("{{ {before}{}{after} }}", nested(open, "a", close, DEPTH));
        assert!(syntax::parse_body(&text).is_ok(), "{open}a{close}");

        let wrong = format!("{{ {before}{}{after} }}", nested(open, "=>", close, DEPTH));
        assert!(syntax::parse_body(&wrong).is_err(), "{open}=>{close}");

        let unclosed = format!("{{ {before}{}", nested(open, "a", close, DEPTH));
        assert!(syntax::parse_body(&unclosed).is_err(), "{open}a{close}");
    }
}

#[test]
fn expressions_nest() {
    check_in_body(
        "",
        "",
        &[
            ("-", ""),
            ("!", ""),
            ("*", ""),
            ("&", ""),
            ("&mut ", ""),
            ("return ", ""),
            ("break ", ""),
            ("a = ", ""),
            ("a + ", ""),
            ("|a| ", ""),
            ("", ".a"),
            ("", ".a()"),
            ("", "?"),
            ("", "()"),
            ("", "[0]"),
            ("", " as a"),
            ("(", ")"),
            ("(", ",)"),
            ("[", "]"),
            ("[", "; 1]"),
            ("{", "}"),
            ("{ let a = ", "; }"),
            ("f(", ")"),
            ("a.f(", ")"),
            ("a[", "]"),
            ("S { a: ", " }"),
            ("a + (", ")"),
            ("(a..", ")"),
            ("if ", " {}"),
            ("if a {", "}"),
            ("if a {} else {", "}"),
            ("match ", " {}"),
            ("match a { a => ", " }"),
            ("match a { a if ", " => a }"),
            ("while ", " {}"),
            ("while a {", "}"),
            ("for a in a {", "}"),
            ("loop {", "}"),
            ("unsafe {", "}"),
            ("let a = a else {", "};"),
            ("f::<{", "}>"),
        ],
    );
    check_in_body("if ", " {}", &[("a {} else if ", "")]);
}

#[test]
fn types_nest() {
    check_in_body(
        "let a: ",
        ";",
        &[
            ("&", ""),
            ("*const ", ""),
            ("[", "]"),
            ("[", "; 1]"),
            ("(", ")"),
            ("(", ",)"),
            ("A<", ">"),
            ("A<B = ", ">"),
            ("<", ">::A"),
            ("<a as A<", ">>::A"),
            ("fn(", ")"),
            ("fn() -> ", ""),
            ("dyn A<", ">"),
            ("impl Fn(", ")"),
            ("impl Fn() -> ", ""),
            ("impl Fn<l>(", ")"),
            ("[a; a as ", "]"),
        ],
    );
}

#[test]
fn patterns_nest() {
    check_in_body(
        "let ",
        " = a;",
        &[
            ("&", ""),
            ("a @ ", ""),
            ("(", ")"),
            ("(", ",)"),
            ("[", "]"),
            ("A(", ")"),
            ("A { a: ", " }"),
            ("(a | ", ")"),
        ],
    );
}

#[test]
fn items_nest() {
    for text in [
        in_modules("", DEPTH),
        nested("impl A {", "", "}", DEPTH),
        nested("trait A {", "", "}", DEPTH),
        format!("use {};", nested("a::{", "a", "}", DEPTH)),
        format!("use {};", nested("a::", "a", "", DEPTH)),
    ] {
        assert!(syntax::parse_file(&text).errors().is_empty());
    }
    assert_eq!(
        syntax::parse_file(&in_modules("=>", DEPTH)).errors().len(),
        1
    );
    assert!(
        !syntax::parse_file(&"mod a {".repeat(DEPTH))
            .errors()
            .is_empty()
    );
}

#[test]
fn a_broken_item_is_parsed_once() {
    for part in [
        "impl A<[B; x as ",
        "impl A<[B; || requires { {- } -} } {} as\n",
    ] {
        assert_eq!(syntax::parse_file(&part.repeat(DEPTH)).errors().len(), 1);
    }
}

fn is_same(left: String, right: String) -> bool {
    syntax::is_same_program(
        &SourceFile::new(left).expect("it is small"),
        &SourceFile::new(right).expect("it is small"),
    )
}

#[test]
fn programs_are_compared_to_the_bottom() {
    assert!(is_same(
        in_modules("fn f() {a}", DEPTH),
        in_modules("fn f() { a }", DEPTH)
    ));
    assert!(!is_same(
        in_modules("fn f() {a}", DEPTH),
        in_modules("fn f() {b}", DEPTH)
    ));
    assert!(is_same(in_chain("a"), in_chain(" a")));
    assert!(!is_same(in_chain("a"), in_chain("b")));
}

/// How many modules each item is in. It checks that items come in order, and that handles find them.
fn depths_in(text: &str) -> Vec<usize> {
    let file = syntax::parse_file(text);
    let (mut walk, mut depths, mut earlier) = (Walk::new(file.items(), 0), Vec::new(), None);
    while let Some(item) = walk.next() {
        let (depth, start): (usize, _) = (*walk.context(), Some(item.span().start()));
        assert!(earlier < start);
        assert_eq!(
            file.find_item(item.handle()).map(|it| it.span().start()),
            start
        );
        earlier = start;
        depths.push(depth);

        if let ItemKind::Module {
            items: Some(inner),
            ..
        } = item.kind()
        {
            walk.enter(inner, depth.saturating_add(1));
        }
    }
    depths
}

#[test]
fn a_walk_meets_each_item_in_order_and_its_handle_finds_it() {
    let expected: Vec<usize> = (0..MODULES + 1).chain((0..MODULES).rev()).collect();
    assert_eq!(depths_in(&in_modules("fn f();", MODULES)), expected);
}

#[test]
fn brackets_nest_without_limit() {
    let (open, close) = ("(".repeat(1_000_000), ")".repeat(1_000_000));
    assert!(syntax::parse_body(&format!("{{ {open}a{close} }}")).is_ok());
    assert!(syntax::parse_body(&format!("{{ let {open}a{close}: {open}A{close}; }}")).is_ok());
}
