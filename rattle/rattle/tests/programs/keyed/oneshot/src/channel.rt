// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A channel for one message. Its two ends share `K`, which says what the message may be.

use std::marker::PhantomData;
use std::sync::{Arc, Mutex};

pub trait Promise<T> {
    ghost allows: { T → Type 0 };
}

#[derive_where(Drop)]
#[keyed_by(Promise)]
struct State<T: Drop, K: Promise<T>> {
    message: Option<T>,
    of: PhantomData<K>,
    ghost is_allowed: { elim message [ Some it ↦ K-Promise.allows it | None ↦ ⊤ ] },
}

#[derive_where(Drop)]
#[keyed_by(Promise)]
pub struct Sender<T: Drop, K: Promise<T>>(Arc<Mutex<State<T, K>>>);

#[derive_where(Drop)]
#[keyed_by(Promise)]
pub struct Receiver<T: Drop, K: Promise<T>>(Arc<Mutex<State<T, K>>>);

pub fn channel<T: Drop, K: Promise<T>>() -> (Sender<T, K>, Receiver<T, K>) {
    let shared = Arc::new(Mutex::new(State { message: None, of: PhantomData }));
    (Sender(shared.clone()), Receiver(shared))
}

impl<T: Drop, K: Promise<T>> Sender<T, K> {
    pub fn send(self, message: T)
        requires { K-Promise.allows message }
    {
        self.0.lock().message = Some(message);
    }
}

impl<T: Drop, K: Promise<T>> Receiver<T, K> {
    pub fn try_receive(&self) -> Option<T>
        ensures { elim result [ Some it ↦ K-Promise.allows it | None ↦ ⊤ ] }
    {
        self.0.lock().message.take()
    }
}
