// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reborrows of a `&pin mut`, whose referent needn't be `Unpin`.

pub trait Tick {
    ghost rate: { Self → ℕ };

    fn tick(&pin mut self) -> bool
        ensures { rate self.new ≡ rate self.old };
}

pub fn same<T>(clock: &pin mut T) -> &pin mut T
    ensures { result ≡ clock }
{
    clock
}

/// Borrowing the variable puts it in memory, which the result outlasts.
pub fn borrowed<T>(clock: &pin mut T) -> &pin mut T
    ensures { result ≡ clock }
{
    let _seen = &clock;
    clock
}

/// The reference ends with what its last reborrow left.
pub fn twice<T: Tick>(clock: &pin mut T)
    ensures { T-Tick.rate clock.new ≡ T-Tick.rate clock.old }
{
    clock.tick();
    clock.tick();
}

pub fn until_done<T: Tick>(clock: &pin mut T)
    ensures { T-Tick.rate clock.new ≡ T-Tick.rate clock.old }
{
    while clock.tick() {}
}

pub fn run<T: Tick + Drop>(mut clock: T) {
    let pinned = &pin mut clock;
    while pinned.tick() {}
}

pub struct Either<'a, A, B>(&'a pin mut A, &'a pin mut B);

impl<A: Tick, B: Tick> Either<'_, A, B> {
    pub fn tick(&pin mut self) -> bool {
        self.0.tick() || self.1.tick()
    }
}

pub fn in_closure<T: Tick>(clock: &pin mut T) -> bool {
    let mut tick = move || clock.tick();
    tick() && tick()
}

/// Going behind one does need that.
pub fn through_result() -> u8
    ensures { result ≡ 3 }
{
    let mut count = 0;
    let pinned = same(&pin mut count);
    *pinned = 3;
    count
}

pub struct Flagged<F>(pin F, bool);

impl<F: Drop> Drop for Flagged<F> {
    fn drop(&pin mut self) {
        self.1 = false;
    }
}

pub fn read_through_a_shared(it: &&pin mut u8) -> u8
    ensures { result ≡ it.now.old }
{
    **it
}

pub struct Holder<'a, T>(&'a pin mut T);

pub fn see_through_a_field<'a, T>(it: &'a Holder<'_, T>) -> &'a T {
    &*it.0
}
