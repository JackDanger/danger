// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Makes futures of a written type and of a future, through a bound.

use core::future;
use core::task::{Context, Poll, Waker};

#[derive(Drop)]
struct Request {
    size: u8,
}

#[derive(Drop)]
struct Reply {
    size: u8,
}

impl IntoFuture for Request {
    type Output = u8;
    type IntoFuture = Reply;

    ghost into_future_gives = { λ request reply. reply.size ≡ request.size };

    fn into_future(self) -> Reply {
        Reply { size: self.size }
    }
}

impl Future for Reply {
    type Output = u8;

    fn poll(&pin mut self, _context: &mut Context<'_>) -> Poll<u8> {
        Poll::Ready(self.size)
    }

    fn finish(pin self) {}
}

fn start<I: IntoFuture>(source: I) -> I::IntoFuture
    ensures { I-IntoFuture.into_future_gives source result }
{
    source.into_future()
}

async fn send(request: Request) -> u8 {
    request.into_future().await
}

#[total]
async fn at_once() -> u8
    ensures { result ≡ 7 }
{
    future::ready(7).await
}

fn main() -> u8
    ensures { result ≡ 42 }
{
    let mut context = Context::from_waker(Waker::noop());
    let mut future = start(send(Request { size: 7 }));
    let Poll::Ready(7) = future.poll(&mut context) else { abort() };

    start(start(Request { size: 42 })).size
}
