// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! Stages that take turns on one thread, and a search tree for what comes out.

mod tree;

pub use collections::{List, Output, Random, mix};
use core::cell::UnsafeCell;
use core::future::Future;
use core::task::{Context, Poll, Waker};
pub use tree::Tree;

/// Is pending once.
#[derive(Drop)]
pub struct Yield(bool);

impl Future for Yield {
    type Output = ();

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        Poll::Pending
    }

    fn finish(pin self) {}
}

#[derive(Drop)]
struct Ring<T> {
    slots: List<Option<T>>,
    first: usize,
    len: usize,
    is_closed: bool,
}

/// Holds four items. Its two ends are on one thread.
#[derive(Drop)]
pub struct Pipe<T>(UnsafeCell<Ring<T>>);

impl<T: Copy> Pipe<T> {
    pub fn new() -> Pipe<T> {
        Pipe(UnsafeCell::new(Ring { slots: List::filled(None, 4), first: 0, len: 0, is_closed: false }))
    }

    fn try_send(&self, item: T) -> bool {
        let ring = unsafe { &mut *self.0.get() };
        if ring.len == 4 {
            return false;
        }
        ring.slots.set((ring.first + ring.len) % 4, Some(item));
        ring.len += 1;
        true
    }

    fn try_receive(&self) -> Poll<Option<T>> {
        let ring = unsafe { &mut *self.0.get() };
        if ring.len == 0 {
            return if ring.is_closed { Poll::Ready(None) } else { Poll::Pending };
        }
        let item = ring.slots.get(ring.first);
        ring.first = (ring.first + 1) % 4;
        ring.len -= 1;
        Poll::Ready(item)
    }

    pub fn close(&self) {
        unsafe { (*self.0.get()).is_closed = true };
    }
}

pub async fn send<T: Copy>(pipe: &Pipe<T>, item: T) {
    while !pipe.try_send(item) {
        Yield(false).await;
    }
}

pub async fn receive<T: Copy>(pipe: &Pipe<T>) -> Option<T> {
    loop {
        if let Poll::Ready(item) = pipe.try_receive() {
            return item;
        }
        Yield(false).await;
    }
}

/// Passes on what `step` makes of each item, and counts the items that it drops.
pub async fn stage<A: Copy, B: Copy>(from: &Pipe<A>, to: &Pipe<B>, step: fn(A) -> Option<B>) -> u64 {
    let mut dropped = 0;
    while let Some(item) = receive(from).await {
        match step(item) {
            Some(made) => send(to, made).await,
            None => dropped += 1,
        }
    }
    to.close();
    dropped
}

/// Polls the three in turn until all are ready, and gives their sum and the number of rounds.
pub fn run_three<A, B, C>(mut first: A, mut second: B, mut third: C) -> (u64, u64)
where
    A: Future<Output = u64> + Drop,
    B: Future<Output = u64> + Drop,
    C: Future<Output = u64> + Drop,
{
    let mut context = Context::from_waker(Waker::noop());
    let mut is_done = [false; 3];
    let (mut sum, mut rounds) = (0, 0);
    while !(is_done[0] && is_done[1] && is_done[2]) {
        rounds += 1;
        if !is_done[0] {
            if let Poll::Ready(value) = A::poll(&pin mut first, &mut context) {
                is_done[0] = true;
                sum += value;
            }
        }
        if !is_done[1] {
            if let Poll::Ready(value) = B::poll(&pin mut second, &mut context) {
                is_done[1] = true;
                sum += value;
            }
        }
        if !is_done[2] {
            if let Poll::Ready(value) = C::poll(&pin mut third, &mut context) {
                is_done[2] = true;
                sum += value;
            }
        }
    }
    (sum, rounds)
}
