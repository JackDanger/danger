// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::show::{Parts, show};
use syntax::{Pattern, PatternKind, StatementKind, Type, TypeKind};

fn pattern_parts(whole: Pattern<'_>) -> Parts {
    match whole.kind() {
        PatternKind::Macro { path, .. } => ("Macro", [Some(path.span()), None, None]),
        PatternKind::Wildcard => ("Wildcard", [None, None, None]),
        PatternKind::Rest => ("Rest", [None, None, None]),
        PatternKind::Path(path) => ("Path", [Some(path.span()), None, None]),
        PatternKind::Binding { name, .. } => ("Binding", [Some(name.span()), None, None]),
        PatternKind::At { binding, pattern } => {
            ("At", [Some(binding.span()), Some(pattern.span()), None])
        }
        PatternKind::Literal { literal, .. } => ("Literal", [Some(literal.span()), None, None]),
        PatternKind::Range { start, end, .. } => (
            "Range",
            [start.map(|it| it.span()), end.map(|it| it.span()), None],
        ),
        PatternKind::Reference { target, .. } => ("Reference", [Some(target.span()), None, None]),
        PatternKind::Tuple(items) => (
            "Tuple",
            [Some(items.get(0).expect("it is there").span()), None, None],
        ),
        PatternKind::Slice(items) => (
            "Slice",
            [Some(items.get(1).expect("it is there").span()), None, None],
        ),
        PatternKind::Or(items) => (
            "Or",
            [Some(items.get(1).expect("it is there").span()), None, None],
        ),
        PatternKind::Variant { path, fields } => (
            "Variant",
            [
                Some(path.span()),
                Some(fields.get(0).expect("it is there").span()),
                None,
            ],
        ),
        PatternKind::Struct { path, fields, .. } => (
            "Struct",
            [
                Some(path.span()),
                Some(fields.get(0).expect("it is there").name().span()),
                Some(fields.get(0).expect("it is there").pattern().span()),
            ],
        ),
    }
}

fn type_parts(whole: Type<'_>) -> Parts {
    match whole.kind() {
        TypeKind::Path(path) => (
            "Path",
            [
                Some(path.segments().get(0).expect("it is there").name().span()),
                None,
                None,
            ],
        ),
        TypeKind::Reference { target, .. } => ("Reference", [Some(target.span()), None, None]),
        TypeKind::Pointer { target, .. } => ("Pointer", [Some(target.span()), None, None]),
        TypeKind::Slice(element) => ("Slice", [Some(element.span()), None, None]),
        TypeKind::Array { element, .. } => ("Array", [Some(element.span()), None, None]),
        TypeKind::Tuple(items) => (
            "Tuple",
            [Some(items.get(0).expect("it is there").span()), None, None],
        ),
        TypeKind::Fn { inputs, output, .. } => (
            "Fn",
            [
                Some(inputs.get(0).expect("it is there").span()),
                Some(output.expect("it has a result").span()),
                None,
            ],
        ),
        TypeKind::Dyn(_) => ("Dyn", [None, None, None]),
        TypeKind::Impl(_) => ("Impl", [None, None, None]),
        TypeKind::Macro { path, .. } => ("Macro", [Some(path.span()), None, None]),
        TypeKind::Never => ("Never", [None, None, None]),
        TypeKind::Inferred => ("Inferred", [None, None, None]),
    }
}

fn check(source: &str, expected: &str) {
    let text = format!("{{ let {source} = a; }}");
    let body = syntax::parse_body(&text).expect("it parses");
    let StatementKind::Let { pattern, ty, .. } = body
        .block()
        .statements()
        .get(0)
        .expect("it is there")
        .kind()
    else {
        panic!("it isn't a let")
    };
    let parts = match ty {
        Some(written) => type_parts(written),
        None => pattern_parts(pattern),
    };
    assert_eq!(show(&text, parts), expected);
}

#[test]
fn patterns() {
    check("(a)", "Path [a]");
    check("pin mut a", "Binding [a]");
    check("ref a @ -1..=B", "At [ref a] [-1..=B]");
    check("b'a'..=b'z'", "Range [b'a'] [b'z']");
    check("&&mut a", "Reference [&mut a]");
    check("(..)", "Tuple [..]");
    check("[a, b @ ..]", "Slice [b @ ..]");
    check("A | B(_)", "Or [B(_)]");
    check("A::B(c, ..)", "Variant [A::B] [c]");
    check("S { mut a, .. }", "Struct [S] [a] [mut a]");
    check("S { a: _ }", "Struct [S] [a] [_]");
}

#[test]
fn types() {
    check("_: <<A as B>::C>::D<'a, 4, E = F>", "Path [D]");
    check("_: &&'a pin mut A", "Reference [&'a pin mut A]");
    check("_: *mut [A]", "Pointer [[A]]");
    check("_: &impl A<B = impl C>", "Reference [impl A<B = impl C>]");
    check("_: [A; N]", "Array [A]");
    check("_: (A,)", "Tuple [A]");
    check("_: for<'a> unsafe fn(&'a A) -> !", "Fn [&'a A] [!]");
    check("_: dyn Fn(A) -> B + Send + 'a", "Dyn");
}
