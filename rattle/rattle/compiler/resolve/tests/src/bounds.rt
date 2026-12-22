// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No bound is accepted and then ignored.

use crate::fixture::{app, core, resolve};
use resolve::{Error, ImplError};

const TRAITS: &str = "trait A { type X; } trait B<T> {}";

fn assert_accepted(text: &str) {
    app(&format!("{TRAITS} {text}"));
}

fn assert_refused(text: &str, expected: Error) {
    let (_definitions, errors) = resolve("app", &format!("{TRAITS} {text}"), &[core()]);
    assert_eq!(
        (text, errors.first().map(|it| it.error)),
        (text, Some(expected))
    );
}

#[test]
fn on_aliases() {
    assert_accepted("type Y<T: A + B<Later>> = T::X; struct Later;");
    assert_refused("type Y<T: B<Absent>> = T;", Error::UnknownName);
    assert_refused("type Y where Absent: B<u8> = u8;", Error::UnknownName);
    assert_refused("type Y: A = u8;", Error::MisplacedBound);
    assert_refused(
        "impl A for u8 { type X: B<u8> = u8; }",
        Error::MisplacedBound,
    );
}

#[test]
fn on_negative_impls() {
    assert_accepted("struct S<T: A + B<u8>>(T::X); impl<T: B<u8>> !Send for S<T> where T: A {}");
    for text in [
        "struct S<T>(T); impl<T: A> !Send for S<T> {}",
        "struct S; impl !Send for S where u8: B<u8> {}",
        "struct S<T>(T); impl !Send for S<u8> {}",
        "struct S<T, U>(T, U); impl<T> !Send for S<T, T> {}",
        "struct S<'a>(&'a u8); impl !Send for S<'static> {}",
        "struct S<T>(T); impl<T: 'static> !Send for S<T> {}",
        "struct S<T: A>(T::X); impl<T: A<X = u8>> !Send for S<T> {}",
    ] {
        assert_refused(text, Error::Impl(ImplError::ConditionalNegativeImpl));
    }
}

#[test]
fn only_a_parameter_can_have_none() {
    assert_accepted("fn f<T>() where T: {}");
    assert_refused("fn f() where Absent: {}", Error::MissingBound);
}
