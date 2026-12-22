// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type that holds a keyed one is covariant, though the key's impl has the lifetime too.

use core::marker::Model;

trait Parse {
    ghost parser: { ℕ → Self };
    ghost shape: { ℕ };
}

#[keyed_by(Parse)]
#[derive(Drop)]
struct One<'a, T: Parse> {
    held: Option<&'a T>,
    bits: u8,
    ghost fits: { bits ≤ T-Parse.shape },
}

impl<'a, T: Parse> Model for One<'a, T> {
    ghost Value = { T };
    ghost given: { ℕ → T } = { T-Parse.parser };
    ghost One = { λ held bits parser. elim held [ Some it ↦ it.now | None ↦ parser bits ] };
}

impl<'a, T: Parse> One<'a, T> {
    fn new(it: &'a T) -> Self
        ensures { result ≡ it.now }
    {
        One { held: Some(it), bits: 0 }
    }
}

impl Parse for u8 {
    ghost parser = { λ bits. bits };
    ghost shape = { 9 };
}

#[derive(Drop)]
struct Term<'a> {
    index: One<'a, u8>,
}

impl<'a> Parse for Term<'a> {
    ghost parser = { λ bits. record { index = bits } };
    ghost shape = { 7 };
}

#[derive(Drop)]
struct Generics<'a> {
    terms: One<'a, Term<'a>>,
}

#[derive(Drop)]
struct Function<'a> {
    generics: Generics<'a>,
    variables: One<'a, u8>,
}

fn narrowed<'a: 'b, 'b>(it: Generics<'a>) -> Generics<'b>
    ensures { result ≡ it }
{
    it
}

fn with_variables<'a>(function: Function<'a>, variables: &'a u8) -> Function<'a>
    ensures { result.generics ≡ function.generics }
{
    Function { generics: function.generics, variables: One::new(variables) }
}

fn mixes_in_a_local(function: Function<'_>) {
    let local = 1;
    let mixed = Function { generics: function.generics, variables: One::new(&local) };
    with_variables(mixed, &local);
}

trait Source {
    type Item;
}

impl<'a> Source for &'a u8 {
    type Item = &'a u16;
}

/// It is invariant in `U`, which only its bound decides. So its holders are too.
struct Yields<S: Source<Item = U>, U>(S);
struct Bytes<'a>(Yields<&'a u8, &'a u16>);
struct Peeked<S: Source<Item = U>, U>(Yields<S, U>, U);

fn main() -> u8 {
    let index = 2;
    let term = Term { index: One::new(&index) };
    let generics = narrowed(Generics { terms: One::new(&term) });
    mixes_in_a_local(Function { generics, variables: One::new(&index) });
    0
}
