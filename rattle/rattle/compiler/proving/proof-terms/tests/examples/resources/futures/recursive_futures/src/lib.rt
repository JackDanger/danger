// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async fn` whose body has a future of its own type.

use core::future::Future;
use core::task::{Context, Poll, Waker};

async fn pause() {}

async fn hold<T: Drop>(_: T) {}

fn run<F: Future + Drop>(mut future: F) -> F::Output {
    let mut context = Context::from_waker(Waker::noop());
    loop {
        if let Poll::Ready(output) = F::poll(&pin mut future, &mut context) {
            return output;
        }
    }
}

/// The inner one borrows from the outer one's frame.
pub async fn lends(target: &mut u8, value: u8)
    ensures { target.new ≡ value }
    canceled { target.new ≡ target.old }
{
    let mut copy = 0;
    let _inner = Box::new(lends(&mut copy, 1));
    pause().await;
    *target = value;
}

pub async fn in_another_future<const N: usize>(bytes: [u8; N]) {
    hold(Box::new(in_another_future(bytes))).await
}

pub async fn polls_itself(n: u32) -> u8 {
    if n == 0 {
        return 0;
    }
    pause().await;
    run(polls_itself(n / 2)).wrapping_add(1)
}

#[derive(Drop)]
pub struct Tree {
    children: Vec<Tree>,
}

impl Tree {
    pub async fn from_a_closure(&self) {
        let _all: Vec<_> = self.children.iter().map(|it| it.from_a_closure()).collect();
        pause().await;
    }
}
