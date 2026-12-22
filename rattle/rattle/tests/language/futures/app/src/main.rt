// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic future holds its variables itself. This exits with 0, or with the number of the case that failed.

use core::future::Future;
use core::mem::{align_of, size_of};
use core::task::{Context, Poll, Waker};
use tasks::{both, in_turn, later, locate, map, race, swapped};

/// Dropping one appends its digit to a log.
struct Loud(*mut u64, u64);

impl Drop for Loud {
    fn drop(&mut self) {
        unsafe { *self.0 = *self.0 * 10 + self.1 };
    }
}

/// No number has a larger alignment.
#[derive(Drop)]
struct Aligned(u128);

/// Polls the future at most `polls` times, and then drops it.
fn run<F: Future + Drop>(mut polls: u32, mut future: F) -> Option<F::Output> {
    let mut context = Context::from_waker(Waker::noop());
    while polls > 0 {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return Some(output);
        }
        polls -= 1;
    }
    None
}

/// Polls it twice, and gives where it starts and ends.
fn extent<F: Future<Output = ()> + Drop>(mut future: F) -> (usize, usize) {
    let (start, mut context) = (&raw const future as usize, Context::from_waker(Waker::noop()));
    F::poll(&pin mut future, &mut context);
    F::poll(&pin mut future, &mut context);
    (start, start + size_of::<F>())
}

/// Whether the value stays at an aligned address inside the outermost future.
fn is_inside<T: Drop>(value: T) -> bool {
    let mut addresses = [0; 2];
    let (start, end) = extent(map(locate(value, &mut addresses), |()| ()));
    let [before, after] = addresses;
    before == after && before % align_of::<T>() == 0 && start <= before && before + size_of::<T>() <= end
}

fn holds_every_layout() -> bool {
    is_inside(1u8)
        && is_inside([1u64; 100])
        && is_inside(())
        && is_inside([0u128; 0])
        && is_inside(Aligned(1))
        && is_inside(Some((1u8, Aligned(2))))
}

fn borrows_from_its_frame() -> bool {
    matches!(run(2, swapped(1u8, 2u8)), Some((2, 1)))
        && matches!(run(2, swapped(Aligned(3), Aligned(4))), Some((Aligned(4), Aligned(3))))
        && matches!(run(2, swapped((), ())), Some(((), ())))
}

fn awaits_any_future() -> bool {
    let offset = 10;
    let sum = map(both(later(Aligned(1)), later([2u8; 300])), |(small, large)| {
        small.0 + large[299] as u128 + offset
    });
    matches!(run(3, sum), Some(13))
}

#[derive(Drop)]
struct Boxed<F>(Box<F>);

impl<F: Future + Drop> Future for Boxed<F> {
    type Output = F::Output;

    fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<F::Output> {
        let future = &raw const *self.0;
        let pinned = unsafe { core::ptr::read(&raw const future as *const &pin mut F) };
        F::poll(pinned, context)
    }

    fn finish(pin self) {}
}

async fn after<T: Drop>(pauses: u32, value: T) -> T {
    if pauses == 0 {
        return value;
    }
    Boxed(Box::new(after(pauses - 1, later(value).await))).await
}

fn recurses_through_a_box() -> bool {
    run(3, after(3, 7u8)).is_none() && matches!(run(4, after(3, 7u8)), Some(7))
}

/// The order of the drops, if the future is dropped after this many polls.
fn drops_after(polls: u32, is_early: bool) -> u64 {
    let mut digits = 0;
    let log = &raw mut digits;
    run(polls, in_turn(Loud(log, 1), Loud(log, 2), Loud(log, 3), is_early));
    digits
}

fn drops_in_every_state() -> bool {
    let (late, early) = ([123, 321, 231, 231, 231], [123, 321, 123, 123, 123]);
    for polls in 0..5 {
        let index = polls as usize;
        if drops_after(polls, false) != late[index] || drops_after(polls, true) != early[index] {
            return false;
        }
    }
    true
}

/// The same for a race that the second future wins at its second poll.
fn race_after(polls: u32) -> u64 {
    let mut digits = 0;
    let log = &raw mut digits;
    let slow = map(both(later(()), later(Loud(log, 1))), |(_, loud)| loud);
    run(polls, race(slow, later(Loud(log, 2))));
    digits
}

fn cancels_pinned_futures() -> bool {
    race_after(0) == 12 && race_after(1) == 21 && race_after(2) == 12
}

fn main() -> u8 {
    let cases = [
        holds_every_layout(),
        borrows_from_its_frame(),
        awaits_any_future(),
        recurses_through_a_box(),
        drops_in_every_state(),
        cancels_pinned_futures(),
    ];
    for index in 0..cases.len() {
        if !cases[index] {
            return index as u8 + 1;
        }
    }
    0
}
