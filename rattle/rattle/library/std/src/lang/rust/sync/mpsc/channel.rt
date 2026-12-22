// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a channel's ends share. Nothing drops a message or wakes a thread while it holds the lock.

use core::mem;
use core::sync::atomic::AtomicUsize;
use core::sync::atomic::Ordering::{AcqRel, Acquire};
use crate::collections::VecDeque;
use crate::sync::{Arc, Mutex};
use super::signal::Signal;
use super::{SendError, TrySendError};

pub(super) const UNBOUNDED: usize = usize::MAX;

const WANTED: usize = 1;

#[derive(Drop)]
pub(super) struct Channel<T> {
    state: Mutex<State<T>>,
    bound: usize,
    /// Twice the length of the receiver's batch, which counts toward the bound. A sender that blocks adds `WANTED`.
    batched: AtomicUsize,
    /// It tells a waiting receiver of a message, or that the last sender is gone.
    pub(super) arrivals: Signal,
}

#[derive(Drop)]
struct State<T> {
    messages: VecDeque<T>,
    /// The batch is no longer than this, so a sender seldom has to read `batched`.
    batch_limit: usize,
    /// The senders that found no room, oldest first.
    blocked: VecDeque<Arc<Blocked<T>>>,
    senders: usize,
    has_receiver: bool,
    is_receiver_waiting: bool,
}

impl<T: Drop> State<T> {
    /// Takes the first blocked sender's message in. The caller releases that sender.
    #[partial]
    fn admit(&mut self) -> Option<Arc<Blocked<T>>> {
        let sender = self.blocked.pop_front()?;
        if let Some(message) = sender.message.exchange(None) {
            self.messages.push_back(message);
        }
        Some(sender)
    }
}

/// A sender that waits. If its message is still here when it wakes, the receiver is gone.
#[derive(Drop)]
struct Blocked<T> {
    message: Mutex<Option<T>>,
    released: Signal,
}

impl<T> Blocked<T> {
    fn release(&self) {
        if self.released.advance() {
            self.released.wake();
        }
    }
}

/// Why there is no message.
#[derive(Drop)]
pub(super) enum Missing {
    /// It has the count of `arrivals`, to wait on.
    ForNow(u32),
    ForGood,
}

impl<T> Channel<T> {
    pub(super) fn new(bound: usize) -> Channel<T> {
        let state = State {
            messages: VecDeque::new(),
            batch_limit: 0,
            blocked: VecDeque::new(),
            senders: 1,
            has_receiver: true,
            is_receiver_waiting: false,
        };
        Channel { state: Mutex::new(state), bound, batched: AtomicUsize::new(0), arrivals: Signal::new() }
    }

    /// A waiting receiver is room for one message, even with a bound of 0.
    #[inline]
    fn has_room(&self, state: &mut State<T>) -> bool {
        let left = self.bound.saturating_sub(state.messages.len());
        if left <= state.batch_limit {
            state.batch_limit = self.batched.load(Acquire) / 2;
        }
        left > state.batch_limit || state.is_receiver_waiting
    }

    /// Returns whether the receiver has to be woken.
    #[inline]
    fn tell_receiver(&self, state: &mut State<T>) -> bool {
        mem::replace(&mut state.is_receiver_waiting, false) && self.arrivals.advance()
    }

    #[partial]
    pub(super) fn add_sender(&self) {
        // Each sender also owns an `Arc`, whose count would be full first.
        let mut state = self.state.lock();
        state.senders = state.senders.wrapping_add(1);
    }

    #[partial]
    pub(super) fn remove_sender(&self) {
        let has_to_wake = {
            let mut state = self.state.lock();
            state.senders = state.senders.wrapping_sub(1);
            state.senders == 0 && self.tell_receiver(&mut *state)
        };
        if has_to_wake {
            self.arrivals.wake();
        }
    }
}

impl<T: Drop> Channel<T> {
    #[partial]
    pub(super) fn try_send(&self, message: T) -> Result<(), TrySendError<T>> {
        let has_to_wake = {
            let mut state = self.state.lock();
            if !state.has_receiver {
                return Err(TrySendError::Disconnected(message));
            }
            if !self.has_room(&mut *state) {
                return Err(TrySendError::Full(message));
            }
            state.messages.push_back(message);
            self.tell_receiver(&mut *state)
        };
        if has_to_wake {
            self.arrivals.wake();
        }
        Ok(())
    }

    #[inline]
    #[partial]
    pub(super) fn send(&self, message: T) -> Result<(), SendError<T>> {
        let mut unsent = message;
        loop {
            match self.try_send(unsent) {
                Ok(()) => return Ok(()),
                Err(TrySendError::Disconnected(message)) => return Err(SendError(message)),
                Err(TrySendError::Full(message)) => match self.block(message) {
                    Some(message) => unsent = message,
                    None => return Ok(()),
                },
            }
        }
    }

    /// Waits for the receiver to take the message. It comes back if the channel has room by now, or no receiver.
    #[inline(never)]
    #[partial]
    fn block(&self, message: T) -> Option<T> {
        let sender = Arc::new(Blocked { message: Mutex::new(Some(message)), released: Signal::new() });
        let has_to_wait = {
            let mut state = self.state.lock();
            self.batched.fetch_or(WANTED, AcqRel);
            let is_full = state.has_receiver && !self.has_room(&mut *state);
            if is_full {
                state.blocked.push_back(sender.clone());
            }
            is_full
        };
        if has_to_wait {
            sender.released.wait(0);
        }
        sender.message.exchange(None)
    }

    /// The oldest message. Only the receiver calls it, with its batch.
    #[inline]
    #[partial]
    pub(super) fn take(&self, batch: &mut VecDeque<T>, will_wait: bool) -> Result<T, Missing> {
        let Some(message) = batch.pop_front() else {
            return self.refill(batch, will_wait);
        };
        if self.bound != UNBOUNDED && self.batched.fetch_sub(2, AcqRel) & WANTED != 0 {
            self.offer_room();
        }
        Ok(message)
    }

    #[partial]
    fn offer_room(&self) {
        let admitted = {
            let mut state = self.state.lock();
            let admitted = if self.has_room(&mut *state) { state.admit() } else { None };
            if state.blocked.is_empty() {
                self.batched.fetch_and(!WANTED, AcqRel);
            }
            admitted
        };
        if let Some(sender) = admitted {
            sender.release();
        }
    }

    /// Returns the oldest message, and trades the later ones for `batch`, which is empty.
    #[partial]
    fn refill(&self, batch: &mut VecDeque<T>, will_wait: bool) -> Result<T, Missing> {
        let (message, admitted) = {
            let mut guard = self.state.lock();
            let state = &mut *guard;

            // Taking a message makes room for the first blocked sender's, unless it was over the bound.
            let admitted = if state.messages.len() <= self.bound { state.admit() } else { None };
            let Some(message) = state.messages.pop_front() else {
                state.is_receiver_waiting = will_wait;
                return Err(if state.senders == 0 { Missing::ForGood } else { Missing::ForNow(self.arrivals.count()) });
            };
            if !state.messages.is_empty() {
                mem::swap(batch, &mut state.messages);
                if self.bound != UNBOUNDED {
                    state.batch_limit = batch.len();
                    self.batched.fetch_add(batch.len().wrapping_mul(2), AcqRel);
                }
            }
            (message, admitted)
        };
        if let Some(sender) = admitted {
            sender.release();
        }
        Ok(message)
    }

    /// Fails every blocked and later send, and returns the messages that are left.
    #[partial]
    pub(super) fn remove_receiver(&self) -> VecDeque<T> {
        let (messages, mut blocked) = {
            let mut state = self.state.lock();
            state.has_receiver = false;
            (mem::take(&mut state.messages), mem::take(&mut state.blocked))
        };
        while let Some(sender) = blocked.pop_front() {
            sender.release();
        }
        messages
    }
}
