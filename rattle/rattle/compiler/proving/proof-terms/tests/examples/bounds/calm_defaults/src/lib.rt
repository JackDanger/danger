// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Default bodies and generic methods that never panic, though they may run forever.

#![never_panics]

pub trait Sink {
    fn put(&mut self, byte: u8);

    fn fill(&mut self) {
        loop {
            self.put(0);
        }
    }
}

pub trait Encode {
    fn encode<S: Sink>(&self, sink: &mut S);

    fn repeat<S: Sink>(&self, sink: &mut S) {
        loop {
            self.encode(sink);
        }
    }
}

impl Sink for u8 {
    fn put(&mut self, byte: u8) {
        *self = byte;
    }
}

impl Encode for u8 {
    fn encode<S: Sink>(&self, sink: &mut S) {
        sink.put(*self)
    }
}

pub fn through_bound<E: Encode>(it: &E, sink: &mut u8) {
    it.repeat(sink)
}

pub fn at_impls(sink: &mut u8) {
    through_bound(&1u8, sink);
    sink.fill()
}
