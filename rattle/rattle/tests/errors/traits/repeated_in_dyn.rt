// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A `dyn` can't have two bounds that differ only in their lifetimes.

trait Lend<'a> {
    fn get(&self) -> &'a u8;
}

trait Forever: Lend<'static> {}

trait Both<'a>: Lend<'a> + Forever {}

trait Give<T> {
    fn give(&self) -> T;
}

fn written<'x>(_: &(dyn Lend<'x> + Lend<'static>)) {}

fn in_types<'x>(_: &(dyn Give<&'x u8> + Give<&'static u8>)) {}

fn inherited<'x>(_: &(dyn Forever + Lend<'x>)) {}

fn by_supertraits<'x>(_: &dyn Both<'x>) {}

fn same(_: &(dyn Forever + Lend<'static>)) {}

fn other_types<'x>(_: &(dyn Give<&'x u8> + Give<&'static u16>)) {}

fn main() {}
