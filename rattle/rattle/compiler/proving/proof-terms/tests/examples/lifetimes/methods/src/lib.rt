// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Lifetimes in traits and their methods.

mod fixed;
mod general;

pub trait Choose<'a> {
    fn choose(&self, offered: &'a u8) -> &'a u8;

    fn choose_twice(&self, offered: &'a u8) -> &'a u8 {
        self.choose(self.choose(offered))
    }
}

#[derive(Clone, Copy)]
pub struct Accept;

/// Only the trait has this lifetime.
impl<'a> Choose<'a> for Accept {
    fn choose(&self, offered: &'a u8) -> &'a u8 {
        offered
    }
}

fn by_an_impl() -> u8 {
    let local = 1;
    *Accept.choose_twice(&local)
}

fn by_a_bound<C: for<'unused, 'a> Choose<'a>>(chooser: &C) -> u8 {
    let local = 1;
    *chooser.choose(&local)
}

fn at_one_lifetime<'a, C: Choose<'a>>(chooser: &C, offered: &'a u8) -> &'a u8 {
    chooser.choose(offered)
}

fn at_each_lifetime<C: for<'a> Choose<'a>>(chooser: &C) -> (u8, u8, u8) {
    let local = 1;
    (
        by_a_bound(&Accept),
        by_a_bound(chooser),
        *at_one_lifetime(chooser, &local),
    )
}

pub trait Sink<T>: Clone {
    fn put(&self, item: T);
    fn flush(&self);
}

/// Neither `flush` nor `clone` mentions the lifetime.
fn by_any_method<S: for<'a, 'unused> Sink<&'a u8> + Drop>(sink: &S) {
    let local = 1;
    sink.put(&local);
    sink.clone().flush();
}

pub trait Store {
    fn slot<K>(&mut self, key: &K) -> &mut u8;
}

fn by_a_generic_method<S: Store>(store: &mut S) -> &mut u8 {
    let key = true;
    store.slot(&key)
}
