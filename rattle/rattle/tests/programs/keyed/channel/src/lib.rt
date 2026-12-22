// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A bounded channel that delivers each message once, in order. `bounded` returns both ends, and needs no brand.

use std::algebra::Half;
use std::cell::HasKey;
use std::collections::VecDeque;
use std::marker::{Model, PhantomData};
use std::sync::{Arc, Condvar, KeyedMutex};

pub trait Stream<T> {
    /// Of a message's position, and the message.
    ghost allows: { ℕ → T → Type 0 };
}

#[derive(Drop)]
#[keyed_by(Stream)]
struct State<T, K: Stream<T>> {
    queue: VecDeque<T>,
    sent: Half,
    received: Half,
    of: PhantomData<K>,
    ghost none_lost: { specs.count sent ≡ specs.count received + length queue },
    ghost in_order: { specs.AreFrom K-Stream.allows (specs.count received) queue },
}

/// The key is the names of the two counts.
impl<T, K: Stream<T>> HasKey for State<T, K> {
    ghost Key = { ℕ × ℕ };
    ghost key = { λ state. (state.sent.name, state.received.name) };
}

#[derive(Drop)]
#[keyed_by(Stream)]
struct Shared<T, K: Stream<T>> {
    state: KeyedMutex<State<T, K>>,
    changed: Condvar,
    capacity: usize,
}

impl<T: Drop, K: Stream<T>> Shared<T, K> {
    fn wait_while_holding(&self, count: usize) {
        loop {
            let listener = self.changed.listen();
            if self.state.with(|state| state.queue.len()) != count {
                return;
            }
            listener.wait();
        }
    }
}

/// A contract sees how many messages it has sent.
#[derive(Drop)]
#[keyed_by(Stream)]
pub struct Sender<T, K: Stream<T>> {
    shared: Arc<Shared<T, K>>,
    sent: Half,
    ghost name: { sent.name ≡ shared.state.first.sent.name },
}

impl<T, K: Stream<T>> Model for Sender<T, K> {
    ghost Value = { ℕ };
    ghost Sender = { λ _ sent. specs.count sent };
}

/// A contract sees how many messages it has received.
#[derive(Drop)]
#[keyed_by(Stream)]
pub struct Receiver<T, K: Stream<T>> {
    shared: Arc<Shared<T, K>>,
    received: Half,
    ghost name: { received.name ≡ shared.state.first.received.name },
}

impl<T, K: Stream<T>> Model for Receiver<T, K> {
    ghost Value = { ℕ };
    ghost Receiver = { λ _ received. specs.count received };
}

/// With a capacity of 0, `send` waits forever.
pub fn bounded<T: Drop, K: Stream<T>>(capacity: usize) -> (Sender<T, K>, Receiver<T, K>)
    ensures { (result.0 ≡ 0) × (result.1 ≡ 0) }
{
    let ((sent, own_sent), (received, own_received)) = (Half::pair(), Half::pair());
    let state = KeyedMutex::new(State { queue: VecDeque::new(), sent, received, of: PhantomData });
    let shared = Arc::new(Shared { state, changed: Condvar::new(), capacity });
    (Sender { shared: shared.clone(), sent: own_sent }, Receiver { shared, received: own_received })
}

impl<T: Drop, K: Stream<T>> Sender<T, K> {
    pub fn send(&mut self, message: T)
        requires { K-Stream.allows self.old message }
        ensures { self.new ≡ self.old + 1 }
    {
        let (shared, sent) = (&*self.shared, &mut self.sent);
        shared.wait_while_holding(shared.capacity);
        shared.state.with(move |state|
            requires { (state.old.sent.name ≡ sent.old.name) × K-Stream.allows (specs.count sent.old) message }
            ensures key { (state.new.sent.name ≡ state.old.sent.name) × (state.new.received ≡ state.old.received) }
            ensures own { (sent.new.name ≡ sent.old.name) × (specs.count sent.new ≡ specs.count sent.old + 1) }
        {
            sent.advance(&mut state.sent);
            state.queue.push_back(message);
        });
        shared.changed.notify_all();
    }
}

impl<T: Drop, K: Stream<T>> Receiver<T, K> {
    pub fn try_receive(&mut self) -> Option<T>
        ensures { specs.Receives K-Stream.allows self.old result self.new }
    {
        let (shared, received) = (&*self.shared, &mut self.received);
        let message = shared.state.with(move |state|
            requires { state.old.received.name ≡ received.old.name }
            ensures key { (state.new.sent ≡ state.old.sent) × (state.new.received.name ≡ state.old.received.name) }
            ensures name { received.new.name ≡ received.old.name }
            ensures gives {
                specs.Receives K-Stream.allows (specs.count received.old) result (specs.count received.new)
            }
        {
            let own = received;
            let message = state.queue.pop_front();
            if message.is_some() {
                own.advance(&mut state.received);
            }
            message
        });
        shared.changed.notify_all();
        message
    }

    pub fn receive(&mut self) -> T
        ensures { K-Stream.allows self.old result }
        ensures { self.new ≡ self.old + 1 }
    {
        loop {
            self.shared.wait_while_holding(0);
            if let Some(message) = self.try_receive() {
                return message;
            }
        }
    }
}
