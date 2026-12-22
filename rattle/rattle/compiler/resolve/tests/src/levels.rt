// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The levels in headers.

use crate::fixture::{accepted, app, core, id, show, show_level};
use expecting::ExpectInItems;
use resolve::Interface;

const ITEMS: &str = "
    struct S<level m, T>(T);
    type Alias<level n, T> = S<{ max(n, 1) }, T>;
    trait Tr<level l, level m> logic l { type Out; }
    impl<level l, level n, T> Tr<l, n> for S<{ n + 1 }, T> where l >= n + 1 { type Out = S<n, T>; }
    trait By { type Out; }
    impl<level n, F: FnOnce<n>()> By for (F,) { type Out = S<n, u8>; }
";

fn assert_type(text: &str, path: &str, expected: &str) {
    let definitions = app(&format!("{ITEMS}{text}"));
    let items = definitions.items();
    let shown = show(items, items.get(id(path)), items.signature(id(path)).ty());
    assert_eq!(shown.as_str(), expected);
}

#[test]
fn types_keep_their_levels() {
    assert_type(
        "fn f<level l, level a>(x: S<{ max(l, max(a, 0) + 2) }, fn<a>()>, y: S<l, u8>)
         where l >= a + 2, logic l {}",
        "app::f",
        "fn<Unit, S<l+0|m0+2, fn<m0+0, Unit>>, S<Int(U8)>>",
    );
    assert_type(
        "fn f<level a>(x: Alias<2, for<'x> fn(&'x S<a, u8>)>, y: Box<dyn FnOnce<a>()>) {}",
        "app::f",
        "fn<Unit, S<2, fn<Unit, Shared<'0.0, S<m0+0, Int(U8)>>>>, \
            BoxDyn<Dyn<Static, FnOnce<m0+0, Unit, Binding(1)<Unit>>>>>",
    );
    assert_type(
        "impl<level a> S<a, u8> { fn g<level b>(self, x: S<b, Self>) {} }",
        "app::impl-S-u8::g",
        "fn<Unit, S<m0+0, Int(U8)>, S<m1+0, S<m0+0, Int(U8)>>>",
    );
}

#[test]
fn an_impl_gets_its_levels_from_what_it_matches() {
    assert_type(
        "fn f(x: <S<5, u8> as Tr<_, 4>>::Out) {}",
        "app::f",
        "fn<Unit, S<4, Int(U8)>>",
    );
    assert_type(
        "fn f<level a, level b, F: FnOnce<b>()>(x: <(F,) as By>::Out) {}",
        "app::f",
        "fn<Unit, S<m1+0, Int(U8)>>",
    );
}

#[test]
fn a_returned_type_has_its_functions_levels() {
    assert_type(
        "fn f<level a>() -> impl FnOnce<a>() {}",
        "app::f",
        "fn<returned-type<m0+0>>",
    );
    assert_type("async fn f<level a>() {}", "app::f", "fn<future<m0+0>>");
}

#[test]
fn the_logic_is_above_each_further_level() {
    let definitions = app(
        "struct B;
         impl<level a> B where a >= 1 {
             fn f<level l, level b>() where b >= a + 1, l >= { b + 1 }, logic l {}
         }",
    );
    let generics = definitions.items().get(id("app::impl-B::f")).generics();
    assert_eq!(show_level(generics.least_level()).as_str(), "m0+0|m1+1");

    let mut shown = Vec::new();
    for level in generics.levels() {
        shown.push((level.binder(), show_level(level.least())));
    }
    assert!(
        shown
            == vec![
                (id("app::impl-B"), String::from("1")),
                (id("app::impl-B::f"), String::from("m0+1")),
            ],
    );
}

#[test]
fn a_level_shows_in_an_interface() {
    let library = |text: &str| Interface::new(&accepted("a", text, &[core()]), &pool::Pool::new(1));
    let low = library("pub struct S<level m>(u8, pub fn<m>());");
    assert!(Interface::from_bytes(low.to_bytes()).is_ok_and(|it| it.is_same(&low)));
    assert!(!low.is_same(&library("pub struct S<level m>(u8, pub fn());")));
}
