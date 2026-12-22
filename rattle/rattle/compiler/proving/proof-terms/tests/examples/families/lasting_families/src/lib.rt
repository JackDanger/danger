// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The bounds of a generic associated type hold for as long as its trait's do.

pub trait Run: Drop {
    fn run(&self);

    fn run_with<X>(&self, other: &X);
}

pub trait Lend {
    type View<'a>: Run
    where
        Self: 'a;

    fn view(&self) -> Self::View<'_>;
}

#[derive(Drop)]
pub struct Twice<T>(T);

impl<T: Run> Run for Twice<T> {
    fn run(&self) {
        self.0.run();
        self.0.run()
    }

    fn run_with<X>(&self, other: &X) {
        self.0.run_with(other)
    }
}

impl<L: Lend> Lend for Twice<L> {
    type View<'a> = Twice<L::View<'a>>
    where
        Self: 'a;

    fn view(&self) -> Twice<L::View<'_>> {
        Twice(self.0.view())
    }
}

fn run<L: Lend>(it: &L) {
    it.view().run()
}

/// The wrapper's `view` needs those bounds for as long as `L` lives.
pub fn by_a_wrapper<L: Lend>(it: &Twice<L>) {
    run(it)
}

pub trait Task {
    fn start(&self);
}

impl<L: Lend> Task for Twice<L> {
    fn start(&self) {
        run(&self.0)
    }
}

pub fn kept_by_a_dyn<'a, L: Lend>(it: &'a Twice<L>) -> &'a (dyn Task + 'a) {
    it
}
