// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds that have no lifetime of their own, passed to a callee that needs one for a borrow.

trait Show {
    fn show(&self) -> u8;

    final fn beside<'a, U: Show + 'a>(&self, other: &'a U) -> u8 {
        other.show()
    }
}

trait Family {
    type Of<T>: Show;

    type Shown<T: Show>: Show;
}

impl Show for u8 {
    fn show(&self) -> u8 {
        *self
    }
}

fn erased<'a, T: Show>(it: &'a T) -> &'a dyn Show {
    it
}

fn of_a_family<F: Family>(it: &F::Of<u8>) -> u8 {
    erased(it).show()
}

fn of_a_bounded_family<F: Family>(it: &F::Shown<u8>) -> u8 {
    erased(it).show()
}

fn in_an_opened_dyn<U: Show + Drop>(it: &dyn Show, other: U) -> u8 {
    it.beside(&other)
}

trait Keyed {
    type Key<'a>: core::hash::Hash;
}

impl Keyed for u8 {
    type Key<'a> = &'a u8;
}

fn takes_keys<K: Keyed>() {}

fn passes_keys<K: Keyed>() {
    takes_keys::<K>();
    takes_keys::<u8>();
}
