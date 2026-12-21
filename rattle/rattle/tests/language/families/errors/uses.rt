// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these is a mistake.

#![dialect(Rust)]

trait Lend {
    type Item<'a> where Self: 'a;

    fn next(&mut self) -> Self::Item<'_>;
}

trait Family {
    type Of<T: Clone>;

    fn wrap<T: Clone>(&self, value: T) -> Self::Of<T>;
}

fn two_at_once<L: Lend>(mut items: L) {
    let _first = items.next();
    items.next();
}

fn two_through_a_dyn(items: &mut dyn for<'a> Lend<Item<'a> = &'a u8>) -> u8 {
    let first = items.next();
    items.next();
    *first
}

fn shorten<'a, 'b: 'a, L: Lend>(item: L::Item<'b>) -> L::Item<'a> {
    item
}

// An impl may ignore `'a`, so the first parameter doesn't imply `'a: 'b`.
fn lengthen<'a, 'b, L: Lend>(_item: &'b L::Item<'a>, byte: &'a u8) -> &'b u8 {
    byte
}

fn dangle<F: Family>(family: &F) -> F::Of<&'static u8> {
    let byte = 1;
    family.wrap(&byte)
}

fn reassign<'a, L: Lend>(items: &mut L, first: L::Item<'a>) -> Box<dyn Any>
where
    L::Item<'a>: 'static,
{
    let mut item = first;
    item = items.next();
    Box::new(item)
}

trait Any {}

impl<T> Any for T {}

fn unmet_clause<F: Family, T>(_wrapped: &F::Of<T>) {}

fn not_given(family: &dyn Family<Of<u8> = u8>) {
    family.wrap(true);
}

struct Cell<T>(T);

impl Lend for Cell<u8> {
    type Item<'a> = &'a u8;

    fn next(&mut self) -> &u8 {
        &self.0
    }
}

fn claim_static(cell: &mut Cell<u8>) -> &mut dyn for<'a> Lend<Item<'a> = &'static u8> {
    cell
}

trait LacksClause {
    type Item<'a>;

    fn get(&self) -> Self::Item<'_>;
}

trait View {
    type At<'a>;
}

impl<T> View for Cell<T> {
    type At<'a> = &'a T;
}

impl<T> View for Option<T> {
    type At<'a> = &'a T where T: 'a;
}

trait Lasting {
    type At<'a>: 'static;
}

impl Lasting for u8 {
    type At<'a> = &'a u8;
}
