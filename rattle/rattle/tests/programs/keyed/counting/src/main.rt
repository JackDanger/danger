// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One thread sends 0, 1 and 2 over a library's channel, and another is proved to receive them in that order.

use channel::{Stream, bounded};
use std::thread;

#[derive(Drop)]
struct Counting;

impl Stream<u8> for Counting {
    ghost allows = { λ position message. message ≡ position };
}

fn main() -> u8
    ensures { result ≡ 12 }
{
    let (mut sender, mut receiver) = bounded::<u8, Counting>(2);
    thread::spawn_detached(move || requires { sender ≡ 0 } {
        sender.send(0);
        sender.send(1);
        sender.send(2);
    });

    let (first, second, third) = (receiver.receive(), receiver.receive(), receiver.receive());
    first * 100 + second * 10 + third
}
