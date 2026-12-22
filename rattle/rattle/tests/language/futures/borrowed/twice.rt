// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use std::future::Future;
use std::task::{Context, Poll};

#[derive(Drop)]
struct Once(u8);

impl Future for Once {
    type Output = u8;

    #[partial]
    fn poll(&pin mut self, _: &mut Context<'_>) -> Poll<u8> {
        Poll::Pending
    }

    fn finish(pin self) {}
}

// A reference to a future is one already.
impl<'a> Future for &'a mut Once {
    type Output = u8;

    #[partial]
    fn poll(&pin mut self, _: &mut Context<'_>) -> Poll<u8> {
        Poll::Pending
    }

    fn finish(pin self) {}
}

fn main() -> u8 {
    0
}
