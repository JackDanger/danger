// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures that outlive a bound of their function, which they don't use.

trait Size {
    fn size(&self) -> u8;
}

trait Source {
    type Item: Size + Drop;

    fn next(&self) -> Self::Item;
}

fn keep<F: Fn() -> u8 + Drop + Unconditional + 'static>(work: F) -> u8 {
    work()
}

fn by_a_number<S: Source>(source: &S) -> u8 {
    let size = source.next().size();
    keep(move || size)
}

fn by_one_of_two<T: Size, U: Size + Drop + 'static>(brief: &T, lasting: U) -> u8 {
    let measure = || brief.size();
    let size = measure();
    keep(move || size ^ lasting.size())
}

// The outer closure needs a bound only through the one that it calls.
fn by_another<T: Size, U: Size + Drop + 'static>(_: &T, lasting: U) -> u8 {
    let inner = move || lasting.size();
    keep(move || inner())
}

// Only the closure's drop needs a bound.
fn by_dropping<T: Size, U: Drop + 'static>(_: &T, held: U) -> u8 {
    keep(move || {
        let _seen = &held;
        0
    })
}

trait Holds<K: Size> {
    fn key(&self) -> &K;
}

impl Size for u8 {
    fn size(&self) -> u8 {
        1
    }
}

fn key_of<K: Size, H: Holds<K>>(holder: &H) -> &K {
    holder.key()
}

// Its `u8: Size` comes with `H`'s bound, and holds for as long as `u8` lives.
fn byte_key<H: Holds<u8>>(holder: &H) -> &u8 {
    key_of::<u8, H>(holder)
}

fn read_key<H: Holds<u8>>(holder: &H) -> u8 {
    *holder.key()
}

trait Visit {
    fn visit<H: Holds<u8>>(&self, holder: &H) -> u8;
}

// A generic method passes on a bound that lends.
impl Visit for u8 {
    fn visit<H: Holds<u8>>(&self, holder: &H) -> u8 {
        read_key(holder)
    }
}

// Its `T` has a lifetime, which the closure's copy of the borrow's ends with.
fn beside_a_borrow<T: Size>(brief: &T) -> &T {
    let size = brief.size();
    keep(move || size);
    brief
}
