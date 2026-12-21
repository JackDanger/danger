// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The set brings its `Key`, and another bound leads to the default `Show`.

trait Key {}

trait Show {}

impl Key for u8 {}

impl Show for u8 {}

impl Key for u8 as Second {}

impl Show for u8 as Second {}

#[derive(Clone, Copy)]
#[keyed_by(Key)]
struct Set<T: Key>(T);

trait Shout: Show {}

impl Shout for u8 {}

fn shout<T: Key + Shout>(_set: &Set<T>) {}

fn by_supertrait(set: &Set<Second>) {
    shout(set)
}

impl<T: Show> Show for Option<T> {}

fn wrap<T: Key>(_set: &Set<T>)
where
    Option<T>: Show,
{}

fn by_larger_type(set: &Set<Second>) {
    wrap(set)
}

trait Source {
    type Item: Show;
}

impl Source for bool {
    type Item = u8;
}

fn fill<T: Key, S: Source<Item = T>>(_set: &Set<T>, _source: &S) {}

fn by_associated_type(set: &Set<Second>) {
    fill(set, &true)
}

trait Sink<T: Show> {}

impl Sink<u8> for bool {}

fn drain<T: Key + Show, S: Sink<T>>(_set: &Set<T>, _sink: &S) {}

fn by_trait_argument(set: &Set<Second>) {
    drain::<Second, bool>(set, &true)
}

impl<T> Show for Vec<T> {}

fn count<T: Key>(_set: &Set<T>)
where
    Vec<T>: Show,
{}

/// This is accepted, since that impl doesn't rest on the element's.
fn by_independent_impl(set: &Set<Second>) {
    count(set)
}
