// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl's `&'a T` implies `T: 'a` if a method's own bound fixes `'a`.

trait Each {
    type Item;

    fn each<F: FnOnce(Self::Item) -> u8 + Drop>(&self, work: F) -> u8;
}

trait Count<A> {
    fn count<I: Each<Item = A>>(all: &I) -> u8;

    fn has_none<I: Each<Item = A>>(all: &I) -> bool {
        Self::count(all) == 0
    }
}

struct Counter;

impl<'a, T> Count<&'a T> for Counter {
    fn count<I: Each<Item = &'a T>>(all: &I) -> u8 {
        all.each(|_| 1)
    }
}

fn count_with<A, C: Count<A>, I: Each<Item = A>>(all: &I) -> u8 {
    C::count(all)
}

fn counted<'a, T: 'a, I: Each<Item = &'a T>>(all: &I) -> u8 {
    count_with::<&'a T, Counter, I>(all)
}
