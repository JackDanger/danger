// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One thread sends 0, 1 and 2, and another is proved to receive each once, in that order.

mod channel;

use channel::{Stream, channel};
use std::algebra::Half;
use std::marker::Brand;
use std::thread;

impl Stream<u8> for Brand {
    ghost allows = { λ _ _. ⊤ };
    ghost sent = { 0 };
    ghost received = { 0 };
}

fn run<K: Stream<u8> + Send + 'static>(sent: (Half, Half), received: (Half, Half)) -> u8
    requires counts { specs.Counts K-Stream.allows }
    requires sent { specs.AreNew K-Stream.sent sent }
    requires received { specs.AreNew K-Stream.received received }
    ensures { result ≡ 12 }
{
    let (mut sender, mut receiver) = channel::<u8, K>(sent, received);
    thread::spawn_detached(move ||
        requires { specs.Counts K-Stream.allows × (specs.count sender.sent ≡ 0) }
    {
        sender.send(0);
        sender.send(1);
        sender.send(2);
    });

    let (first, second, third) = (receiver.receive(), receiver.receive(), receiver.receive());
    first * 100 + second * 10 + third
}

/// Its proof picks the brand, from the halves' names.
fn with_names(sent: (Half, Half), received: (Half, Half)) -> u8
    requires { specs.AreNew (sent.0).name sent × specs.AreNew (received.0).name received }
    ensures { result ≡ 12 }
{
    run::<Brand>(sent, received)
}

fn main() -> u8
    ensures { result ≡ 12 }
{
    with_names(Half::pair(), Half::pair())
}
