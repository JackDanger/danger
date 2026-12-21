// Modified by Anthropic, 2026-12-14
// See NOTICE for its origin and license.

//! The variants of a pinned enum that isn't `Unpin`, and replacing a pinned value.

use core::future::Future;
use core::task::{Context, Poll};

#[derive(Drop)]
pub enum Stage<F, T> {
    Waiting(u8, pin F),
    Finished(Option<T>),
    Abandoned,
}

impl<F: Future<Output = T> + Drop, T: Drop> Stage<F, T> {
    /// The future is dropped where it lies, as soon as it finishes.
    fn advance(&pin mut self, context: &mut Context<'_>) -> bool {
        if let Stage::Waiting(polls, future) = self {
            *polls = polls.wrapping_add(1);
            let Poll::Ready(output) = future.poll(context) else {
                return false;
            };
            *self = Stage::Finished(Some(output));
        }
        true
    }

    fn output(&pin mut self) -> Option<T> {
        match *self {
            Stage::Finished(ref mut output) => output.take(),
            _ => None,
        }
    }

    fn is_waiting(&self) -> bool {
        matches!(self, Stage::Waiting(..))
    }

    fn abandon(&pin mut self) {
        if self.is_waiting() {
            *self = Stage::Abandoned;
        }
    }
}

fn run<F: Future<Output = u8> + Drop>(future: F, context: &mut Context<'_>) -> Option<u8> {
    let mut stage = Stage::Waiting(0, future);
    while !stage.advance(context) {}
    stage.output()
}

#[derive(Drop)]
pub enum Either<F, G> {
    Left(pin F),
    Right(pin G),
}

impl<T, F: Future<Output = T> + Drop, G: Future<Output = T> + Drop> Future for Either<F, G> {
    type Output = T;

    fn poll(&pin mut self, context: &mut Context<'_>) -> Poll<T> {
        match self {
            Either::Left(future) => future.poll(context),
            Either::Right(future) => future.poll(context),
        }
    }

    fn finish(pin self) {}
}

#[derive(Drop)]
pub struct Retry<F> {
    pin attempt: F,
}

impl<F: Drop> Retry<F> {
    fn restart(&pin mut self, attempt: F) {
        self.attempt = attempt;
    }
}

fn exchange<T: Unpin>(place: &pin mut T, new: T) -> T {
    core::mem::replace(&mut *place, new)
}

impl<F: Unpin, T> Unpin for Stage<F, T> {}

/// Only the `pin` field has to be `Unpin`.
fn unpinned<F: Unpin, T>(stage: &mut Stage<F, T>) -> Stage<F, T> {
    exchange(&pin mut *stage, Stage::Abandoned)
}

#[derive(Clone, Copy)]
pub enum Copied {
    Pinned(pin u8),
    Plain(bool),
}

#[derive(Drop)]
pub enum Only<F> {
    Variant(pin F, u8),
}

fn project<F>(it: &pin mut Only<F>) -> &pin mut F {
    let Only::Variant(inner, count) = it;
    *count = 1;
    inner
}

pub trait Peek {
    fn is_spent(&self) -> bool;
}

/// The type has no fields to show.
fn renew<F: Peek + Drop>(it: &pin mut F, new: F) {
    if it.is_spent() {
        *it = new;
    }
}

/// No drop unpins these.
fn plain_data<F: Peek + Copy>(it: F, leaves_early: bool) {
    loop {
        let mut copy = it;
        renew(&pin mut copy, it);
        if leaves_early {
            return;
        }
        if it.is_spent() {
            break;
        }
    }
}

fn run_linear<F: Future>(mut future: F, context: &mut Context<'_>) -> F::Output {
    loop {
        if let Poll::Ready(output) = future.poll(context) {
            future.finish();
            return output;
        }
    }
}
