// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds of a generic associated type hold only where its `where Self: 'a` does.

pub trait Run: Drop {
    fn run(&self);
}

pub trait Lend {
    type View<'a>: Run
    where
        Self: 'a;

    fn view(&self) -> Self::View<'_>;

    /// Only the trait's signature says that `Self` outlives this.
    fn finish(it: Self::View<'_>) {
        it.run()
    }
}

pub struct View<'a, T>(&'a Option<T>);

impl<T> Drop for View<'_, T> {
    fn drop(&mut self) {}
}

impl<T> Run for View<'_, T> {
    fn run(&self) {}
}

impl<T> Lend for Option<T> {
    type View<'a> = View<'a, T>
    where
        Self: 'a;

    fn view(&self) -> View<'_, T> {
        View(self)
    }
}

fn run_given<L: Lend>(it: L::View<'_>) {
    it.run()
}

fn with_view<L: Lend, F: FnOnce(L::View<'_>) + Unconditional>(lender: &L, work: F) {
    work(lender.view())
}

fn run_all<L: Lend>(lender: &L) {
    lender.view().run();
    run_given::<L>(lender.view());
    L::finish(lender.view());
    with_view(lender, |it| it.run());
}

pub fn at_a_parameter<T>(it: &Option<T>) {
    run_all(it)
}

pub fn at_a_borrow(n: u8) {
    run_all(&Some(&n))
}

/// Such a result is a generic associated type too.
pub trait Returns {
    fn returned(&self) -> impl Run;
}

impl<T> Returns for Option<T> {
    fn returned(&self) -> impl Run {
        View(self)
    }
}

fn run_returned<R: Returns>(it: &R) {
    it.returned().run()
}

pub fn by_a_result<T>(it: &Option<T>) {
    run_returned(it)
}

fn each<L: Lend, F: FnMut(L::View<'_>) + Drop + Unconditional>(lender: &L, mut work: F) {
    work(lender.view())
}

/// An impl meets a bound that is for all of the type's lifetimes.
pub fn by_an_impl<L: Lend, F: FnMut(L::View<'_>) + Unconditional>(lender: &L, work: &mut F) {
    each::<L, &mut F>(lender, work)
}

impl Run for &u8 {
    fn run(&self) {}
}

fn run_view<L: Lend>(lender: &L) {
    lender.view().run()
}

/// A bound that fixes the type has what the type declares only for the call.
pub fn fixed<L: for<'a> Lend<View<'a> = &'a u8>>(lender: &L) {
    run_view(lender)
}

pub trait Wrap {
    type Of<X>: Run;
}

pub fn fixed_to_another<W: Wrap, L: for<'a> Lend<View<'a> = W::Of<&'a u8>>>(lender: &L) {
    run_view(lender)
}
