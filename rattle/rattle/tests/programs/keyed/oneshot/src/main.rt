// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A thread receives only what its channel allows another to send.

mod channel;

use channel::{Promise, Receiver, channel};
use std::thread;

struct Eight;

impl Promise<u8> for Eight {
    ghost allows = { λ it. it ≡ 8 };
}

fn wait<K: Promise<u8>>(receiver: &Receiver<u8, K>) -> u8
    ensures { K-Promise.allows result }
{
    loop {
        if let Some(message) = receiver.try_receive() {
            return message;
        }
    }
}

fn main() -> u8
    ensures { result ≡ 8 }
{
    let (sender, receiver) = channel::<u8, Eight>();
    thread::spawn_detached(move || sender.send(8));
    wait(&receiver)
}
