// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What is inferred from the fields of a type `S`.

use crate::fixture::{app, id, show};
use expecting::ExpectInItems;
use types::{DropUse, Parameter, Variance};

/// The conditions of a rule, or the bounds of a derived impl, if there is either.
fn assert_marker(text: &str, marker: &str, expected: Option<&str>) {
    let definitions = app(text);
    let rule = definitions
        .items()
        .definition(id("app::S"))
        .marker_conditions(id(&format!("core::{marker}")));
    if let Some(conditions) = rule {
        let mut bounds = String::new();
        for &(index, needed) in conditions {
            bounds.push_str(&format!(
                "{}<{index}>",
                definitions.items().get(needed).name()
            ));
        }
        return assert_eq!(Some(bounds.as_str()), expected);
    }

    let Some(item) = definitions
        .items()
        .find(id(&format!("app::S::impl-{marker}")))
    else {
        return assert_eq!(expected, None);
    };

    let mut bounds = String::new();
    for parameter in item.generics().parameters() {
        if let Parameter::Witness(bound) = parameter {
            bounds.push_str(&show(definitions.items(), item, *bound));
        }
    }
    assert_eq!(Some(bounds.as_str()), expected);
}

fn behind_an_impl_for(bound: &str) -> String {
    format!(
        "trait Tr {{ type A; }} impl Tr for u16 {{ type A = u16; }}
        struct W<T: Tr>(*mut T); unsafe impl<T: {bound}> Send for W<T> {{}}
        struct S(W<u16>);"
    )
}

#[test]
fn a_marker_impls_bindings_count() {
    assert_marker(&behind_an_impl_for("Tr"), "Send", Some(""));
    assert_marker(
        &behind_an_impl_for("Tr<A = u8>"),
        "Send",
        Some("Send<W<Int(U16), impl-Tr-for-u16>>"),
    );
}

#[test]
fn markers() {
    assert_marker("struct S<T>(T, Box<S<T>>);", "Send", Some("Send<0>"));
    assert_marker("struct S<'a, T>(&'a T);", "Send", Some("Sync<0>"));
    assert_marker(
        "struct S<F: Future>(F::Output);",
        "Send",
        Some("Future<F>Send<Part(1)<w1>>"),
    );
    assert_marker("struct S(Box<dyn FnOnce(&S) + Send>);", "Send", Some(""));
    assert_marker("struct S(Box<dyn FnOnce(&S)>);", "Send", None);
    assert_marker("struct S(core::UnsafeCell<bool>);", "Sync", None);
    assert_marker(
        "struct R(Box<S>, *mut bool); struct S(Box<R>);",
        "Send",
        None,
    );
    assert_marker("struct R; impl !Send for R {} struct S(R);", "Send", None);
    assert_marker(
        "struct R<T>(*mut T); unsafe impl Send for R<u8> {} struct S(R<bool>);",
        "Send",
        Some("Send<R<Bool>>"),
    );
}

fn has_ghost_parameters(member: &str) -> bool {
    let definitions = app(&format!("struct S; impl core::Owns for S {{ {member} }}"));
    definitions
        .items()
        .definition(id("app::S"))
        .has_ghost_parameters()
}

#[test]
fn ghost_parameters() {
    assert!(has_ghost_parameters("ghost is_ready: { Bool };"));
    assert!(!has_ghost_parameters(
        "ghost is_ready: { Bool } = { true };"
    ));
}

#[test]
fn variances() {
    let definitions = app(
        "struct S<'a, A, B, C, D>(&'a A, R<B>, fn(C), fn(&D)); struct R<T>(*mut T);",
    );
    let expected = [
        Variance::Covariant,
        Variance::Covariant,
        Variance::Invariant,
        Variance::Contravariant,
        Variance::Invariant,
    ];
    assert_eq!(
        definitions.items().definition(id("app::S")).variances(),
        expected.as_slice()
    );
}

#[test]
fn drop_uses() {
    let definitions = app(
        "struct S<'a, 'b, T>(Box<&'a bool>, G<'b>, Box<T>); struct G<'a>(&'a bool);
         impl Drop for G<'_> { fn drop(&mut self) {} }",
    );
    let expected = [DropUse::Ignores, DropUse::Uses, DropUse::Drops];
    assert_eq!(
        definitions.items().definition(id("app::S")).drop_uses(),
        expected.as_slice()
    );
}

#[test]
fn outlives() {
    let definitions = app("struct S<'a, 'b, T>(R<'a, &'b T>); struct R<'a, T>(&'a [T]);");
    assert_eq!(
        definitions
            .items()
            .get(id("app::S"))
            .generics()
            .outlives()
            .len(),
        3
    );
}
