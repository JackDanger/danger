// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A future holds only what it still needs. This exits with 0, or with the number of the case that failed.

use core::future::Future;
use core::mem::size_of;
use core::task::{Context, Poll, Waker};
use tasks::later;

type Buffer = [u8; 1000];

/// Whether it takes at most this many bytes, and gives this output.
fn fits<F: Future<Output = u8> + Drop>(mut future: F, bytes: usize, expected: u8) -> bool {
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return size_of::<F>() <= bytes && output == expected;
        }
    }
}

fn filled(byte: u8) -> Buffer {
    [byte; 1000]
}

fn last(buffer: Buffer) -> u8 {
    buffer[999]
}

async fn forgets_what_is_dead() -> u8 {
    let buffer = filled(1);
    let byte = last(buffer);
    later(2).await + byte
}

/// The buffers pair up, though they come in different orders.
async fn overlaps_branches(is_first: bool) -> u8 {
    if is_first {
        let (small, large) = ([1u8; 40], filled(2));
        later(0).await + small[39] + large[999]
    } else {
        let large = [3u16; 450];
        let small = [4u8; 50];
        later(0).await + large[449] as u8 + small[49]
    }
}

/// Neither buffer has an address.
async fn overlaps_blocks() -> u8 {
    let first = {
        let buffer = filled(1);
        later(0).await + last(buffer)
    };
    let pair = (filled(2), first);
    later(0).await + last(pair.0) + pair.1
}

async fn reuses_a_dead_variables_field() -> u8 {
    let first = (1u8, 0u64, 0u64, 0u64);
    let second = (later(2).await + first.0, 0u64, 0u64, 0u64);
    let third = (later(4).await + second.0, 0u64, 0u64, 0u64);
    let fourth = (later(8).await + third.0, 0u64, 0u64, 0u64);
    later(16).await + fourth.0
}

/// No statement after the `await` mentions `step` or `index`, but the next turn does.
async fn keeps_what_a_loop_needs() -> u8 {
    let (step, index, mut totals) = (last(filled(3)), 1, [0u8; 2]);
    for _ in 0..2u8 {
        for _ in 0..2u8 {
            totals[index] += step;
        }
        later(()).await;
    }
    totals[1]
}

async fn at_once<F: Future + Drop>(future: F) -> F::Output {
    future.await
}

async fn after_a_pause<F: Future + Drop>(future: F) -> F::Output {
    later(()).await;
    future.await
}

/// Each buffer stays in a parameter's field.
async fn reuses_its_parameters(first: Buffer, second: Buffer) -> u8 {
    later(0).await + first[999] * 10 + second[999]
}

async fn holds(buffer: Buffer) -> u8 {
    later(0).await + buffer[999]
}

async fn awaits_a_variable() -> u8 {
    let mut future = holds(filled(5));
    let first = later(0).await + future.await;
    future = holds(filled(6));
    later(first).await + future.await
}

fn in_a_block<F: Future<Output = u8> + Drop>(
    future: F,
    more: u8,
) -> impl Future<Output = u8> + Drop {
    async move { later(0).await + future.await + more }
}

fn main() -> u8 {
    let cases = [
        fits(forgets_what_is_dead(), 40, 3),
        fits(overlaps_branches(true), 1100, 3),
        fits(overlaps_branches(false), 1100, 7),
        fits(overlaps_blocks(), 1100, 3),
        fits(reuses_a_dead_variables_field(), 64, 31),
        fits(keeps_what_a_loop_needs(), 64, 12),
        fits(reuses_its_parameters(filled(1), filled(2)), 2100, 12),
        fits(at_once(at_once(at_once(holds(filled(3))))), 1100, 3),
        fits(after_a_pause(after_a_pause(holds(filled(4)))), 1100, 4),
        fits(awaits_a_variable(), 1100, 11),
        fits(in_a_block(in_a_block(holds(filled(1)), 2), 4), 1150, 7),
    ];
    for index in 0..cases.len() {
        if !cases[index] {
            return index as u8 + 1;
        }
    }
    0
}
