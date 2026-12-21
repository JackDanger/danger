// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A channel that delivers each message once, in order. Its ends share `K`, which says what each may be.

use std::algebra::Half;
use std::collections::VecDeque;
use std::marker::PhantomData;
use std::sync::{Arc, Mutex};

pub trait Stream<T> {
    /// Of a message's position, and the message.
    ghost allows: { ℕ → T → Type 0 };

    /// The names of the two counts.
    ghost sent: { ℕ };
    ghost received: { ℕ };
}

#[derive_where(Drop)]
#[keyed_by(Stream)]
struct State<T: Drop, K: Stream<T>> {
    queue: VecDeque<T>,
    sent: Half,
    received: Half,
    of: PhantomData<K>,
    ghost names: { (sent.name ≡ K-Stream.sent) × (received.name ≡ K-Stream.received) },
    ghost none_lost: { specs.count sent ≡ specs.count received + length queue },
    ghost in_order: { specs.AreFrom K-Stream.allows (specs.count received) queue },
}

#[derive_where(Drop)]
#[keyed_by(Stream)]
pub struct Sender<T: Drop, K: Stream<T>> {
    shared: Arc<Mutex<State<T, K>>>,
    sent: Half,
    ghost name: { sent.name ≡ K-Stream.sent },
}

#[derive_where(Drop)]
#[keyed_by(Stream)]
pub struct Receiver<T: Drop, K: Stream<T>> {
    shared: Arc<Mutex<State<T, K>>>,
    received: Half,
    ghost name: { received.name ≡ K-Stream.received },
}

pub fn channel<T: Drop, K: Stream<T>>(
    sent: (Half, Half),
    received: (Half, Half),
) -> (Sender<T, K>, Receiver<T, K>)
    requires sent { specs.AreNew K-Stream.sent sent }
    requires received { specs.AreNew K-Stream.received received }
    ensures { (specs.count result.0.sent ≡ 0) × (specs.count result.1.received ≡ 0) }
{
    let ((sent, own_sent), (received, own_received)) = (sent, received);
    let shared = Arc::new(Mutex::new(State { queue: VecDeque::new(), sent, received, of: PhantomData }));
    (Sender { shared: shared.clone(), sent: own_sent }, Receiver { shared, received: own_received })
}

impl<T: Drop, K: Stream<T>> Sender<T, K> {
    pub fn send(&mut self, message: T)
        requires { K-Stream.allows (specs.count self.old.sent) message }
        ensures { specs.count self.new.sent ≡ specs.count self.old.sent + 1 }
    {
        let mut guard = self.shared.lock();
        let state = &mut *guard;
        self.sent.advance(&mut state.sent);
        state.queue.push_back(message);
    }
}

impl<T: Drop, K: Stream<T>> Receiver<T, K> {
    pub fn try_receive(&mut self) -> Option<T>
        ensures { specs.Receives K-Stream.allows (specs.count self.old.received) result (specs.count self.new.received) }
    {
        let mut guard = self.shared.lock();
        let state = &mut *guard;
        let message = state.queue.pop_front();
        if message.is_some() {
            self.received.advance(&mut state.received);
        }
        message
    }

    pub fn receive(&mut self) -> T
        ensures { K-Stream.allows (specs.count self.old.received) result }
        ensures { specs.count self.new.received ≡ specs.count self.old.received + 1 }
    {
        loop {
            if let Some(message) = self.try_receive() {
                return message;
            }
        }
    }
}
