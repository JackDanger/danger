// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The types in signatures. A function's type lists its result first.

use crate::fixture::{app, id, show};
use expecting::ExpectInItems;
use types::{Lifetime, Outlives};

fn assert_type(text: &str, path: &str, expected: &str) {
    let definitions = app(text);
    let items = definitions.items();
    let shown = show(items, items.get(id(path)), items.signature(id(path)).ty());
    assert_eq!(shown.as_str(), expected);
}

#[test]
fn elided_lifetimes() {
    assert_type(
        "fn f(x: &bool) -> &bool {}",
        "app::f",
        "fn<Shared<'0, Bool>, Shared<'0, Bool>>",
    );
    assert_type(
        "struct S; impl S { fn f(&self, x: &bool) -> &bool {} }",
        "app::impl-S::f",
        "fn<Shared<'0, Bool>, Shared<'0, S>, Shared<'1, Bool>>",
    );
    assert_type(
        "fn f(g: fn(&bool) -> &bool) {}",
        "app::f",
        "fn<Unit, fn<Shared<'0.0, Bool>, Shared<'0.0, Bool>>>",
    );
}

#[test]
fn an_alias_does_not_capture_a_lifetime() {
    assert_type(
        "type A<T> = fn(&bool, T); fn f(g: for<'a> fn(A<&'a bool>)) {}",
        "app::f",
        "fn<Unit, fn<Unit, fn<Unit, Shared<'0.0, Bool>, Shared<'1.0, Bool>>>>",
    );
}

#[test]
fn a_search_that_needs_itself_ends() {
    app("trait Foo { type X; } trait Tr { type A<'a>: Foo where Self::A<'a>: Send; }");
    app(
        "
        trait X { fn x(&self); }
        trait Top { type T; }
        trait Mid: Top { type M<'a>; }
        trait Sub: Mid {}
        impl<T: X> Top for T { type T = bool; }
        impl<T: X> Mid for T { type M<'a> = bool; }
        struct W<T>(T);
        impl<T: X> W<T> { fn f(x: &<T as Top>::T) where T: Sub {} }
    ",
    );
}

fn assert_deep_type(text: &str, leaf: &str, named: &str, expected: &str) {
    let deep = format!("{}{leaf}{}", "W<".repeat(200), ">".repeat(200));
    assert_type(
        &format!("struct W<T>(*const T); {text} fn f() -> <{deep} as A>::{named} {{}}"),
        "app::f",
        expected,
    );
}

#[test]
fn a_search_that_shrinks_has_no_depth() {
    assert_deep_type(
        "
        trait A { type X; }
        impl A for bool { type X = bool; }
        impl<T: A> A for W<T> { type X = T::X; }
    ",
        "bool",
        "X",
        "fn<Bool>",
    );
    assert_deep_type(
        "
        trait A { type X<'a, U>; }
        impl A for bool { type X<'a, U> = &'a U; }
        impl<T: A> A for W<T> { type X<'a, U> = T::X<'a, U>; }
    ",
        "bool",
        "X<'static, bool>",
        "fn<Shared<Static, Bool>>",
    );
    assert_deep_type(
        "
        trait A { type X; }
        trait B { type Y; }
        impl A for bool { type X = bool; }
        impl B for bool { type Y = bool; }
        impl<T: A + B> A for W<T> { type X = T::X; }
        impl<T: B> B for W<T> { type Y = T::Y; }
    ",
        "bool",
        "X",
        "fn<Bool>",
    );
    assert_deep_type(
        "
        trait A { type X; }
        trait B { type Y; }
        impl B for bool { type Y = bool; }
        impl<T: B> A for T { type X = T::Y; }
        impl<T: A> B for W<T> { type Y = T::X; }
    ",
        "bool",
        "X",
        "fn<Bool>",
    );
    assert_deep_type(
        "
        trait A { type X; }
        trait B { type Y; }
        struct V<T>(*const T);
        impl A for bool { type X = bool; }
        impl<T> A for W<T> where V<T>: B { type X = <V<T> as B>::Y; }
        impl<T: A> B for V<T> { type Y = T::X; }
    ",
        "bool",
        "X",
        "fn<Bool>",
    );
    assert_deep_type(
        "
        trait A { type X; }
        trait B { type Y; }
        struct V<T>(*const T);
        impl A for bool { type X = bool; }
        impl<T: A> A for W<T> { type X = <V<T> as B>::Y; }
        impl<T: A> B for V<T> { type Y = T::X; }
    ",
        "bool",
        "X",
        "fn<Bool>",
    );
    assert_deep_type(
        "
        trait A { type X; }
        impl A for bool { type X = bool; }
        impl<T: A> A for W<W<T>> { type X = T::X; }
    ",
        &format!("{}bool{}", "W<".repeat(200), ">".repeat(200)),
        "X",
        "fn<Bool>",
    );
}

#[test]
fn an_alias_is_measured_without_the_witnesses_that_it_drops() {
    let deep = format!("{}bool{}", "W<".repeat(200), ">".repeat(200));
    let text = "
        trait A { type X; }
        struct W<T>(*const T);
        impl A for bool { type X = bool; }
        impl<T: A> A for W<T> { type X = T::X; }
        type N<T: A> = T::X;
    ";
    assert_type(
        &format!("{text} fn f() -> N<{deep}> {{}}"),
        "app::f",
        "fn<Bool>",
    );
}

#[test]
fn a_deep_type_may_have_bound_lifetimes() {
    let text = "
        trait A { type X; }
        impl A for fn(&bool) { type X = bool; }
        impl<'a> A for &'a bool { type X = &'a bool; }
        impl<T: A> A for W<T> { type X = T::X; }
    ";
    assert_deep_type(text, "fn(&bool)", "X", "fn<Bool>");

    let deep = format!("{}&'a bool{}", "W<".repeat(200), ">".repeat(200));
    let function = format!("for<'a> fn(&'a bool, <{deep} as A>::X)");
    assert_type(
        &format!("struct W<T>(*const T); {text} fn f(g: {function}) {{}}"),
        "app::f",
        "fn<Unit, fn<Unit, Shared<'0.0, Bool>, Shared<'0.0, Bool>>>",
    );
}

#[test]
fn a_projection_that_remains_may_have_a_deep_witness() {
    let deep = format!("{}bool{}", "W<".repeat(200), ">".repeat(200));
    let text = "
        trait S { type X; }
        trait A: S { type Y; }
        struct W<T>(*const T);
        impl S for bool { type X = bool; }
        impl A for bool { type Y = bool; }
        impl<T: A> S for W<T> { type X = T::Y; }
        impl<T: A> A for W<T> { type Y = T::X; }
    ";
    app(&format!("{text} fn f() -> <{deep} as A>::Y {{}}"));
}

#[test]
fn a_chain_of_different_impls_has_no_depth() {
    let mut traits = String::from("trait L0 { type X; } impl L0 for bool { type X = bool; }");
    let mut structs = String::from("trait M {} struct S0; impl M for S0 {}");
    for below in 0..200 {
        let next = below + 1;
        traits.push_str(&format!(
            "trait L{next} {{ type X; }} impl<T: L{below}> L{next} for T {{ type X = T::X; }}"
        ));
        structs.push_str(&format!(
            "struct S{next}; impl M for S{next} where S{below}: M {{}}"
        ));
    }

    traits.push_str("fn f() -> <bool as L200>::X {}");
    assert_type(&traits, "app::f", "fn<Bool>");
    structs.push_str("trait A { type X; } impl<T: M> A for T { type X = bool; }");
    structs.push_str("fn f() -> <S200 as A>::X {}");
    assert_type(&structs, "app::f", "fn<Bool>");
}

#[test]
fn an_impl_that_needs_itself_is_passed_over() {
    assert_type(
        "
        trait A { type X; }
        struct S;
        impl<T: A> A for T { type X = bool; }
        fn f() -> <S as A>::X where S: A {}
    ",
        "app::f",
        "fn<Part(1)<w0>>",
    );
}

#[test]
fn slices_and_objects_are_structs() {
    assert_type(
        "fn f(x: &[bool]) {}",
        "app::f",
        "fn<Unit, RefSlice<'0, Bool>>",
    );
    assert_type(
        "fn f(x: Box<dyn Send + FnOnce(&bool)>) {}",
        "app::f",
        "fn<Unit, BoxDyn<Dyn<Static, FnOnce<Tuple<Shared<'0.0, Bool>>, Binding(1)<Unit>>, Send>>>",
    );
}

#[test]
fn associated_types() {
    assert_type(
        "fn f<F: Future>() -> F::Output {}",
        "app::f",
        "fn<Part(1)<w1>>",
    );
    assert_type(
        "fn f<F: Future<Output = bool>>() -> F::Output {}",
        "app::f",
        "fn<Bool>",
    );
    assert_type(
        "trait Sub: Future {} fn f<F: Sub>() -> F::Output {}",
        "app::f",
        "fn<Part(1)<Part(1)<w1>>>",
    );
    assert_type(
        "trait Sub: Future {} fn f<F: Sub<Output = bool>>() -> F::Output {}",
        "app::f",
        "fn<Bool>",
    );
    assert_type(
        "fn f<G: FnOnce(F::Output), F: Future>() -> G::Output {}",
        "app::f",
        "fn<Unit>",
    );
    assert_type(
        "trait A { type X: Future; } fn f<T: A>() -> <T::X as Future>::Output {}",
        "app::f",
        "fn<Part(1)<Part(2)<w1>>>",
    );
}

#[test]
fn an_impls_associated_type_is_normal_at_its_arguments() {
    assert_type(
        "trait Lend { type Of<T>; } struct Plain; impl Lend for Plain { type Of<T> = T; }
         trait Gives { type Out; } struct Through<F>(F);
         impl<F: Lend> Gives for Through<F> { type Out = F::Of<bool>; }
         fn f() -> <Through<Plain> as Gives>::Out {}",
        "app::f",
        "fn<Bool>",
    );
}

#[test]
fn an_impls_type_may_be_that_of_another_impl() {
    assert_type(
        "trait A { type X; } impl A for bool { type X = !; } impl<T: A> A for (T,) { type X = T::X; }
         type Of<T: A> = T::X; fn f(x: Of<((bool,),)>) -> <(bool,) as A>::X {}",
        "app::f",
        "fn<Never, Never>",
    );
}

#[test]
fn a_blanket_impls_type_meets_a_binding_or_another_impl() {
    let traits = "trait A { type X; } trait B { type Y; } impl A for bool { type X = !; }
        impl<T: A> B for T { type Y = <T as A>::X; }";
    assert_type(
        &format!("{traits} fn f<G: A<X = bool>>() -> <G as B>::Y {{}}"),
        "app::f",
        "fn<Bool>",
    );
    assert_type(
        &format!("{traits} fn f() -> <bool as B>::Y {{}}"),
        "app::f",
        "fn<Never>",
    );
}

#[test]
fn a_bound_type_has_its_impls_associated_type() {
    assert_type(
        "trait Lend { type Of<T>; } struct Plain; impl Lend for Plain { type Of<T> = T; }
         trait Gives { type Out; } struct Through<F>(F);
         impl<F: Lend> Gives for Through<F> { type Out = F::Of<bool>; }
         trait Holds { type Held: Gives; }
         fn f<H: Holds<Held = Through<Plain>>>() -> <H::Held as Gives>::Out {}",
        "app::f",
        "fn<Bool>",
    );
}

#[test]
fn an_impl_gives_a_supertraits_associated_type() {
    assert_type(
        "trait B: A { fn f() -> Self::X; } impl B for bool { fn f() -> Self::X {} }
         trait A { type X; } impl A for bool { type X = !; }",
        "app::impl-B-for-bool::f",
        "fn<Never>",
    );
}

#[test]
fn a_type_takes_the_witnesses_that_its_fields_may_need() {
    assert_type(
        "struct S<F: Future + Drop>(F::Output); fn f<F: Drop + Future>(s: S<F>) {}",
        "app::f",
        "fn<Unit, S<F, w2>>",
    );
    assert_type(
        "fn f(s: S<(bool,)>) {} struct S<T: A>(T::X); trait A { type X; }
         impl<T> A for (T,) { type X = T; }",
        "app::f",
        "fn<Unit, S<Tuple<Bool>, impl-A-for-T<Bool>>>",
    );
}

#[test]
fn an_async_function_returns_its_future() {
    assert_type(
        "async fn f<T>(x: &T) -> &T {}",
        "app::f",
        "fn<future<'0, T>, Shared<'0, T>>",
    );
    assert_type(
        "async fn f<T>(x: &T) -> &T {}",
        "app::f::future::impl-Future::poll",
        "fn<Shared<'0, T>, Pinned<'1, future<'0, T>>>",
    );
}

#[test]
fn imports_may_go_through_each_other() {
    assert_type(
        "use b::T; mod b { pub use super::a::{self, S as T}; } pub mod a { pub struct S; }
         const N: usize = 3; fn f(x: [T; N], y: b::a::S) {}",
        "app::f",
        "fn<Unit, Array<S, Number(3)>, S>",
    );
}

fn implied(text: &str) -> Vec<Outlives> {
    app(text)
        .items()
        .get(id("app::f"))
        .generics()
        .outlives()
        .to_vec()
}

#[test]
fn a_signature_implies_bounds_on_its_lifetimes() {
    let (longer, shorter) = (Lifetime::Declared(1), Lifetime::Declared(0));
    let expected = vec![Outlives::Lifetime { longer, shorter }];
    assert_eq!(implied("fn f(x: &mut &mut u8) {}"), expected);
    assert_eq!(
        implied("struct R<'a, T>(&'a T); fn f(x: R<&u8>) {}"),
        expected
    );
    assert!(implied("fn f<'a, 'b>(x: &'a u8, g: fn(&'a &'b u8)) {}").is_empty());
}

fn future_is_drop(text: &str) -> bool {
    app(text)
        .items()
        .find(id("app::f::future::impl-Drop"))
        .is_some()
}

#[test]
fn a_future_is_linear_if_a_parameter_is_or_it_says_so() {
    assert!(future_is_drop(
        "async fn f<T: Drop, U>(x: Box<T>, y: &mut U, z: T) {}"
    ));
    assert!(!future_is_drop("async fn f<T>(x: Box<T>) {}"));
    assert!(!future_is_drop("async fn f<T: Drop>(pin x: T) {}"));
    assert!(!future_is_drop("#[linear] async fn f() {}"));
}

fn inlined(ty: &str, value: &str) -> Option<u64> {
    let definitions = app(&format!("const C: {ty} = {value};"));
    definitions.items().get(id("app::C")).literal()
}

#[test]
fn literals_and_arithmetic_on_them_are_inlined() {
    assert_eq!(inlined("f64", "3f64"), Some(0x4008_0000_0000_0000));
    assert_eq!(inlined("usize", "4 * 1024"), Some(4096));
    assert_eq!(inlined("i8", "-128"), Some(0x80));
    assert_eq!(inlined("i8", "-7 / 2"), Some(0xfd));
    assert_eq!(inlined("i8", "-7 >> 1"), Some(0xfc));
}

#[test]
fn a_constant_that_overflows_is_not_inlined() {
    assert_eq!(inlined("u8", "255 + 1 - 1"), None);
    assert_eq!(inlined("u8", "0 << 8"), None);
    assert_eq!(inlined("i8", "-128 % -1"), None);
}

#[test]
fn a_word_that_differs_at_32_bits_is_not_inlined() {
    assert_eq!(inlined("usize", "(3 << 31) >> 31"), None);
    assert_eq!(inlined("isize", "(1 << 31) >> 31"), None);
    assert_eq!(inlined("usize", "0 << 32"), None);

    assert_eq!(inlined("usize", "(3 << 30) >> 30"), Some(3));
    assert_eq!(inlined("usize", "1 << 40"), Some(1 << 40));
    assert_eq!(inlined("u64", "(3 << 31) >> 31"), Some(3));
}

#[test]
fn elision_ignores_the_lifetimes_of_a_bound() {
    app("trait T<'a> {} fn f(x: &Box<dyn for<'a> T<'a>>) -> &bool {}");
}

#[test]
fn an_impls_bound_names_self() {
    app("trait T {} struct S<X>(X); impl<X> S<X> where Self: T {}");
}
