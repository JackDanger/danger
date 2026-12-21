// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bound on a trait's parameter has its impl's members, if the type is known.

use crate::{Base, Reads, through_a_parameter};

#[derive(Drop)]
pub struct Three;

impl Base for Three {
    ghost value = { λ _. 3 };

    fn get(&self) -> u8 {
        3
    }
}

impl Reads<Three> for bool {
    fn read(&self, _base: &Three) -> u8 {
        3
    }
}

pub fn at_a_known_type<R: Reads<Three>>(reader: &R, base: &Three) -> u8
    ensures { result ≡ 3 }
{
    through_a_parameter(reader, base)
}

pub fn said_again<R: Reads<Three>>(reader: &R, base: &Three) -> u8
where
    Three: Base,
{
    through_a_parameter(reader, base) & at_a_known_type(reader, base)
}

pub fn with_impls(base: &Three) -> u8 {
    at_a_known_type(&true, base) & said_again(&true, base)
}

pub trait Finds<K: Ord> {
    ghost count: { ℕ };
}

fn finds<K: Ord, Q: Finds<K>>(_key: &K, _query: &Q) {}

/// It has no contracts of its own.
pub trait Store<K: Ord> {
    type Query: Finds<K>;

    fn has(&self, key: &K, query: &Self::Query) {
        finds(key, query)
    }
}

pub fn through_a_member<S: Store<u8>>(query: &S::Query) {
    finds(&0u8, query)
}

pub trait Typed {
    type Output;
}

impl Typed for Three {
    type Output = u8;
}

pub trait Uses<T: Typed> {
    fn run(&self, typed: &T);
}

impl Uses<Three> for bool {
    fn run(&self, _typed: &Three) {}
}

/// Resolution fixes this witness of `Typed` to the impl, since it decides a type.
pub fn fixed<U: Uses<Three>>(user: &U, typed: &Three) {
    user.run(typed)
}

pub fn calls_fixed(typed: &Three) {
    fixed(&true, typed)
}

pub trait Part<K: Kit> {
    ghost size: { ℕ };
}

pub trait Kit: Part<Self> {
    ghost count: { ℕ };
}

impl Part<Three> for Three {
    ghost size = { 0 };
}

impl Kit for Three {
    ghost count = { 3 };
}

pub trait Builds<K: Kit> {
    ghost cost: { ℕ };
}

/// `Part` leaves out its bound on `K`.
pub fn on_a_cycle<B: Builds<Three>>(_builder: &B) {}

impl Base for fn(u8) {
    ghost value = { λ _. 0 };

    fn get(&self) -> u8 {
        0
    }
}

/// That impl is generic over the pointer's contract, so this bound keeps its own members.
pub fn at_a_pointer<R: Reads<fn(u8)>>(_reader: &R) {}
