// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Paths in the body of `f`.

use crate::fixture::{app, core, id, resolve_source};
use expecting::ExpectInItems;
use resolve::{BodyScope, Error, Source, Value};
use syntax::{ExprKind, ItemKind};
use types::proved::Inference;

const ITEMS: &str = "
    enum E<T> { A, B(T) }
    type Alias = E<u8>;
    type Unit = other::P;
    struct S<T> { x: T }
    impl S<u8> { fn m() {} }
    impl S<u16> { fn m() {} }

    trait Near { fn m(); fn n(); }
    impl<T> Near for S<T> { fn m() {} fn n() {} }
    impl Near for u8 { fn m() {} fn n() {} }
    mod other {
        pub trait Far { fn n(); }
        pub trait Sub: Far {}
        impl<T> Far for super::S<T> { fn n() {} }
        pub struct P;
        impl P { fn private() {} }
    }

    fn f<T: other::Sub>() {}
    struct f {}
";

fn value(text: &str) -> Result<String, Error> {
    let source = format!("const C: () = {text};");
    let file = syntax::parse_file(&source);
    let ItemKind::Const {
        value: Some(value),
        ..
    } = file.items().get(0).expect("it is there").kind()
    else {
        panic!("the constant parses");
    };

    let definitions = app(ITEMS);
    named(&definitions, value)
}

fn named<'a>(
    definitions: &'a resolve::Definitions,
    value: syntax::Expr<'a>,
) -> Result<String, Error> {
    let mut types = Inference::new();
    let mut scope = BodyScope::new(definitions, id("app::f"), &mut types).expect(
        "the item is there",
    );
    let resolved = match value.kind() {
        ExprKind::Path(path) => scope.resolve_value(&mut types, &mut Vec::new(), path),
        ExprKind::Struct { path, .. } => scope.resolve_braced(&mut types, &mut Vec::new(), path),
        _ => panic!("the text isn't a path"),
    };

    Ok(match resolved.map_err(|(_, error)| error)? {
        Value::ConstParameter(_) => String::from("a const parameter"),
        Value::Item(item, _arguments) => String::from(
            definitions.items().get(item).path().as_str(),
        ),
        Value::Constructor(_, variant) => format!("variant {variant}"),
    })
}

fn path_in<'a>(file: &'a syntax::File<'a>) -> syntax::Path<'a> {
    let ItemKind::Const {
        value: Some(value),
        ..
    } = file.items().get(0).expect("it is there").kind()
    else {
        panic!("the constant parses");
    };
    let ExprKind::Path(path) = value.kind() else {
        panic!("it is a path");
    };
    path
}

/// Whether the path resolves in a function's body, and what that reads.
fn search<'a>(
    definitions: &'a resolve::Definitions,
    function: &str,
    path: syntax::Path<'a>,
) -> (bool, Vec<base::ItemId>) {
    let mut types = Inference::new();
    let mut scope = BodyScope::new(definitions, id(function), &mut types).expect(
        "the item is there",
    );
    scope.record_reads(Vec::new());
    let is_found = scope
        .resolve_value(&mut types, &mut Vec::new(), path)
        .is_ok();
    (is_found, scope.take_reads().expect("they are recorded"))
}

#[test]
fn an_edit_adds_a_member_among_many_impls() {
    let mut before = String::from("struct C; fn f() {}");
    for index in 0..40u32 {
        before.push_str(&format!("impl C {{ fn f{index}() {{}} }}"));
    }
    let after = before.replace("fn f7() {}", "fn f7() {} fn new() {}");
    let (old_file, new_file) = (
        crate::fixture::parsed(&before),
        crate::fixture::parsed(&after),
    );
    assert_adds_new(
        Source::new(id("app"), &old_file),
        Source::new(id("app"), &new_file),
    );
}

fn assert_adds_new<'s>(old: Source<'s>, new: Source<'s>) {
    let call = syntax::parse_file("const X: () = C::new;");
    let mut resolved = resolve_source("app", old, &[core()]);
    let (was_found, reads) = search(&resolved.definitions, "app::f", path_in(&call));

    let located = crate::edits::spans(&resolved.locations);
    let (changes, _locations) = resolved
        .definitions
        .update_functions(old, &located, new)
        .expect("it updates in place");
    assert!(resolved.definitions.close(&pool::Pool::new(1)).is_ok());
    assert!(!was_found && changes.touches(&reads));
    assert!(search(&resolved.definitions, "app::f", path_in(&call)).0);
}

#[test]
fn one_of_many_globs_brings_a_trait() {
    let mut text = String::from(
        "mod t { pub trait T { fn m() {} } impl T for u8 {} } pub use t::*;",
    );
    for index in 0..70u32 {
        text.push_str(&format!(
            "mod m{index} {{ use super::*; fn f{index}() {{}} }}"
        ));
    }
    let call = syntax::parse_file("const X: () = u8::m;");
    let (shown, hidden) = (
        app(&text),
        app(&text.replace("fn f7()", "struct T; fn f7()")),
    );
    let (is_found, reads) = search(&shown, "app::m7::f7", path_in(&call));

    assert!(is_found && !search(&hidden, "app::m7::f7", path_in(&call)).0);
    assert!(resolve::Changes::between(&shown, &hidden).touches(&reads));
}

fn assert_value(text: &str, expected: Result<&str, Error>) {
    assert_eq!(
        (text, value(text)),
        (text, expected.map(|name| String::from(name)))
    );
}

#[test]
fn constructors() {
    assert_value("Alias::B::<u8>", Err(Error::WrongArguments));
    assert_value("E::<u8>::A::<u8>", Err(Error::WrongArguments));
    assert_value("Unit", Err(Error::ExpectedValue));
    assert_value("E::B", Ok("variant 1"));
    assert_value("E::A::<u8>", Ok("variant 0"));
    assert_value("Alias::B", Ok("variant 1"));
    assert_value("S", Err(Error::ExpectedValue));
    assert_value("S {}", Ok("variant 0"));
    assert_value("f {}", Ok("variant 0"));
    assert_value("f", Ok("app::f"));
    assert_value("E", Err(Error::ExpectedValue));
}

#[test]
fn an_inherent_member_comes_before_a_traits() {
    assert_value("S::<u16>::m", Ok("app::impl-S-u16::m"));
    assert_value("S::<bool>::m", Ok("app::Near::m"));
    assert_value("S::m", Err(Error::AmbiguousName));
    assert_value("other::P::private", Err(Error::Private));
}

#[test]
fn a_trait_has_to_be_in_scope_or_a_bound() {
    assert_value("S::n", Ok("app::Near::n"));
    assert_value("u8::n", Ok("app::Near::n"));
    assert_value("T::n", Ok("app::other::Far::n"));
    assert_value("<S<u8> as other::Far>::n", Ok("app::other::Far::n"));
    assert_value("bool::n", Err(Error::UnknownMember));
    assert_value("missing::n", Err(Error::UnknownName));
}
