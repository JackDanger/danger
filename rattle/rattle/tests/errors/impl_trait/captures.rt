// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

struct Bytes<'s>(&'s [u8]);

impl<'s> Bytes<'s> {
    fn each(&self) -> impl Iterator<Item = u8> + use<'s> {
        self.0.iter().copied()
    }
}

fn outlives_the_receiver(bytes: &[u8]) -> usize {
    let each = Bytes(bytes).each();
    each.count()
}

fn holds_what_it_left_out(bytes: &[u8]) -> impl Iterator<Item = u8> + use<> {
    bytes.iter().copied()
}

fn needs_static<T: 'static>(_: &T) {}

fn learns_nothing_from_it<T>(value: &T) -> impl Copy + use<T> {
    needs_static(value)
}

fn first_twice(mut all: impl DoubleEndedIterator<Item: Copy>) {
    let first = all.next();
    let _both = (first, first);
}

fn misses_the_inner_bound() {
    first_twice(0..1);
    first_twice(vec![String::new()].into_iter());
}
