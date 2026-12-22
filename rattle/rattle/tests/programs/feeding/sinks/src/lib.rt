// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generic method whose clause names its own bound's ghost members, as a hash's does.

#![total]

pub trait Sink {
    ghost after: { Self → ℕ → Self };

    fn put(&mut self, byte: u8)
        ensures { self.new ≡ after self.old byte };
}

pub trait Feed {
    /// What feeding it does to a sink.
    ghost into: { (S : Type 0) → (S → ℕ → S) → Self → S → S };

    fn feed<S: Sink>(&self, sink: &mut S)
        ensures { sink.new ≡ into S S-Sink.after self.now sink.old };

    /// A total default counts `feed` among what it assumes.
    fn feed_byte(&self, sink: &mut u8) {
        self.feed(sink)
    }

    ghost repeats: { Bool } = { true };

    /// This total default is proved at that member's default.
    fn feed_again<S: Sink>(&self, sink: &mut S)
        ensures { sink.new ≡ cond repeats (into S S-Sink.after self.now sink.old) sink.old }
    {
        self.feed(sink)
    }
}

impl Feed for u8 {
    ghost into = { λ _ after it sink. after sink it };

    fn feed<S: Sink>(&self, sink: &mut S) {
        sink.put(*self)
    }

    ghost repeats = { false };

    fn feed_again<S: Sink>(&self, _sink: &mut S) {}
}

#[derive(Drop)]
pub struct Both<A, B> {
    pub first: A,
    pub second: B,
}

impl<A: Feed, B: Feed> Feed for Both<A, B> {
    ghost into = {
        λ S after it sink. B-Feed.into S after it.second (A-Feed.into S after it.first sink)
    };

    fn feed<S: Sink>(&self, sink: &mut S) {
        self.first.feed(sink);
        self.second.feed(sink)
    }
}

/// It keeps the last byte.
impl Sink for u8 {
    ghost after = { λ _ byte. byte };

    fn put(&mut self, byte: u8) {
        *self = byte;
    }
}

pub fn last<T: Feed>(it: &T) -> u8
    ensures { result ≡ T-Feed.into ℕ (λ _ byte. byte) it.now 0 }
{
    let mut sink = 0u8;
    it.feed(&mut sink);
    sink
}

pub fn again<T: Feed>(it: &T, sink: &mut u8) {
    it.feed_again(sink)
}

pub fn both_again(sink: &mut u8) {
    let both = Both { first: 1u8, second: 2u8 };
    both.feed_again(sink);
    again(&both, sink)
}

/// Its law cites a supertrait's member.
pub trait Readable: Sink {
    ghost shown: { Self → ℕ };
    ghost shows_last: { (sink : Self) (byte : ℕ) → shown (Self-Sink.after sink byte) ≡ byte };

    fn read(&self) -> u8
        ensures { result ≡ shown self.now };
}

impl Readable for u8 {
    ghost shown = { λ it. it };
    ghost shows_last = { λ _ _. refl };

    fn read(&self) -> u8 {
        *self
    }
}

pub trait Relay {
    fn relay<R: Readable, S: Sink>(&self, from: &R, to: &mut S)
        ensures { to.new ≡ S-Sink.after to.old (R-Readable.shown from.now) };
}

impl Relay for () {
    fn relay<R: Readable, S: Sink>(&self, from: &R, to: &mut S) {
        to.put(from.read())
    }
}

pub fn relayed<T: Relay>(by: &T, byte: u8) -> u8
    ensures { result ≡ byte }
{
    let mut to = 0u8;
    by.relay(&byte, &mut to);
    to
}
