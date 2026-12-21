// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! No call is written at these impls, which would get the set's `Key` and the default `Show`.

use core::ops::Index;

trait Key {}

trait Show {}

impl Key for u8 {}

impl Show for u8 {}

impl Key for u8 as Second {}

impl Show for u8 as Second {}

#[derive(Clone, Copy)]
#[keyed_by(Key)]
struct Set<T: Key>(T);

trait Look {}

impl<T: Key + Show> Look for Set<T> {}

impl<T: Key + Show> Index<usize> for Set<T> {
    type Output = T;

    fn index(&self, _index: usize) -> &T {
        &self.0
    }
}

impl<T: Key + Show + Default> Default for Set<T> {
    fn default() -> Self {
        Set(T::default())
    }
}

fn indexed(set: &Set<Second>) -> u8 {
    set[0]
}

fn hidden(set: Set<Second>) -> impl Look {
    set
}

#[derive(Default)]
struct Derived(Set<Second>);

trait Stare: Look {}

impl Stare for Set<Second> {}

trait Source {
    type Item: Look;
}

impl Source for bool {
    type Item = Set<Second>;
}

impl Source for char {
    type Item = Set<u8>;
}
