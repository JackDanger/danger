// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Futures that are polled where they already are.

use core::future::Future;

#[derive(Drop)]
pub struct Ticket(u8);

fn spend(_ticket: Ticket) {}

async fn pause() {}

async fn set_later(target: &mut u8) {
    pause().await;
    *target = 1;
}

pub async fn a_parameter<F: Future + Drop>(future: F) -> F::Output {
    pause().await;
    future.await
}

pub async fn on_both_paths(is_slow: bool, target: &mut u8) {
    let future = set_later(target);
    if is_slow {
        pause().await;
        future.await;
    } else {
        future.await;
    }
    *target = 2;
}

pub async fn each_turn(mut is_first: bool) {
    let mut future = pause();
    while is_first {
        pause().await;
        future.await;
        future = pause();
        is_first = false;
    }
}

pub async fn a_capture(target: &mut u8, early: Ticket, late: Ticket, count: u8) -> u8 {
    let future = set_later(target);
    let block = async move {
        spend(early);
        future.await;
        spend(late);
        count
    };
    block.await
}

pub async fn a_capture_later(target: &mut u8, other: &mut u8) {
    let future = set_later(target);
    let block = async {
        pause().await;
        future.await;
        *other = 3;
    };
    block.await;
}
