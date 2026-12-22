// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use core::future::Future;
use core::task::{Context, Poll};
use std::pin::Pin;

// It keeps the trait's defaults, so it promises nothing.
#[derive(Drop)]
struct Ready<T: Copy>(T);

impl<T: Copy> Future for Ready<T> {
    type Output = T;

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<T> {
        Poll::Ready(self.0)
    }

    fn finish(pin self) {}
}

#[derive(Drop)]
struct Clear<'a>(&'a mut u8);

impl Future for Clear<'_> {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        *self.0 = 0;
        Poll::Ready(())
    }

    // Its `&mut` ends in a receiver whose type the body never names.
    fn finish(pin self) {}
}

async fn either<T: Copy>(is_first: bool, first: T, second: Ready<T>) -> T {
    let chosen = if is_first { Ready(first) } else { second };
    chosen.await
}

fn poll_forever(mut future: Ready<u8>, context: &mut Context<'_>) -> u8 {
    loop {
        if let Poll::Ready(0) = future.poll(context) {
            return 0;
        }
    }
}

fn look(_number: &&mut u8) {}

async fn after_a_borrowed_reference(mut number: u8, later: Ready<u8>) {
    let reference = &mut number;
    look(&reference);
    later.await;
}

/// The slice that the pattern goes through is spent by then.
async fn after_a_slice_pattern(numbers: &mut [u8], later: Ready<u8>) {
    if let [first, ..] = numbers {
        *first = 1;
        later.await;
    }
}

struct Lent<'a> {
    number: &'a mut u8,
    name: String,
}

/// What is left of `lent` is saved at each `await`, whether or not its lifetime can last.
async fn after_a_partial_move(mut number: u8, first: Ready<u8>, second: Ready<u8>) {
    let lent = Lent {
        number: &mut number,
        name: String::new(),
    };
    drop(lent.name);
    first.await;
    number = 1;
    second.await;
}

async fn written_through_the_rest(mut number: u8, first: Ready<u8>, second: Ready<u8>) {
    let lent = Lent {
        number: &mut number,
        name: String::new(),
    };
    drop(lent.name);
    first.await;
    *lent.number = 1;
    second.await;
}

async fn moved_after(first: &mut u8, second: &mut u8, later: Ready<u8>) {
    let pair = (&mut *first, second);
    later.await;
    let moved = pair.1;
    *pair.0 = 1;
    *first = 2;
    *moved = 3;
}

/// The loop doesn't mention the reference that the match goes through, so no turn keeps it.
async fn beside_a_loop(mut number: Option<u8>) -> Option<u8> {
    match &mut number {
        Some(found) => *found = 1,
        None => {
            for turn in 0..3u8 {
                Ready(turn).await;
            }
        }
    }
    number
}

/// The parameter isn't in the future's output.
#[derive(Drop)]
struct Route<T> {
    count: u8,
    run: Box<dyn Fn(T) -> Pin<Box<dyn Future<Output = u8> + Drop>> + Drop>,
}

fn count_of<T>(route: &Route<T>) -> u8 {
    route.count
}

async fn takes_a_future(inner: impl Future<Output = u8> + Drop) -> u8 {
    inner.await
}

fn boxes<F: Future<Output = u8> + Drop + 'static>(
    inner: F,
) -> Pin<Box<dyn Future<Output = u8> + Drop>> {
    Box::pin(async move { inner.await })
}

trait Counts {
    fn now(&self) -> u8;

    async fn later(&self) -> u8;
}

impl Counts for u8 {
    fn now(&self) -> u8 {
        *self
    }

    /// The contract of `now` is for whatever this future hides.
    async fn later(&self) -> u8 {
        self.now()
    }
}

async fn calls<'a, F: FnOnce(&'a u8) -> R + Drop, R: Drop>(number: &'a u8, _function: F) {
    let _ = number;
}

fn ignores<F: Future + Drop>(_future: F) {}

fn copied(number: &u8) -> &u8 {
    number
}

/// The pointer binds its lifetime, and the argument's type names one.
fn passes_a_pointer(number: &u8) {
    ignores(calls(number, copied as for<'b> fn(&'b u8) -> &'b u8));
}

/// It is `Send` by the rule of a type that only an impl names.
async fn ignores_non_zero(_value: &core::num::NonZero<u8>) {}

/// `seen` is spent at the `await`, so `T` needn't be `Sync`.
async fn looks_first<T: Drop>(value: T, later: Ready<u8>) {
    let seen = &value;
    let _again = &seen;
    later.await;
}

/// Both pairs have one type, and only `other` is written through.
async fn keeps_a_partly_moved_pair(text: String, outer: &mut u8, later: Ready<u8>) {
    let mut local = 1u8;
    let spent = (text, &mut local);
    let other = (spent.0, outer);
    later.await;
    *other.1 = 1;
}

/// An element has two facts, so they get a name, which the future's type cites.
async fn holds_pairs(pairs: Vec<(u8, u8)>, later: Ready<u8>) {
    later.await;
    drop(pairs);
}

/// The `await` doesn't keep what the `match` took apart, though a loop follows.
async fn awaits_before_a_loop(slot: &mut Option<u8>, again: bool) {
    while again {
        let turns = match slot.as_mut() {
            Some(2) if again => 2,
            Some(_taken) => 1,
            None => 0,
            Some(_never) => Ready(1u8).await,
        };
        for _ in 0..turns {}
    }
}

/// The second `await` keeps `level` for the other arm, so the first has to keep it.
async fn awaits_around_a_loop(levels: (u16, u16), busy: bool, again: bool) -> u16 {
    let mut last = levels.1;
    while again {
        let level = levels.0;
        match busy {
            false => last = level,
            true => {
                Ready(()).await;
                while busy {
                    Ready(()).await;
                }
            }
        }
    }
    last
}
