// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A returned `impl Trait` is a struct with a field like `I::Item`, and that field borrows.

#![dialect(Rust)]

struct Ahead<I: Iterator>(I, Option<I::Item>);

impl<I: Iterator> Iterator for Ahead<I> {
    type Item = I::Item;

    fn next(&mut self) -> Option<I::Item> {
        std::mem::replace(&mut self.1, self.0.next())
    }
}

fn plain(all: &[u8]) -> impl Iterator<Item = &u8> {
    Ahead(all.iter(), None)
}

fn filtered(all: &[u8]) -> impl Iterator<Item = &u8> {
    Ahead(all.iter().rev().filter(|it| **it > 0), None)
}

fn keys<K>(all: &[(K, u8)]) -> impl DoubleEndedIterator<Item = &K> {
    all.iter().map(|(key, _)| key)
}

fn through_another<K>(all: &[(K, u8)]) -> impl Iterator<Item = &K> {
    Ahead(keys(all), None)
}

fn second(all: &[(u8, u8)]) -> Option<&u8> {
    let mut ahead = through_another(all);
    ahead.next();
    ahead.next()
}
