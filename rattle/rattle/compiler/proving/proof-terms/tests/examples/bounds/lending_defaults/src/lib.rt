// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl inherits a default of a trait that lends from `self`. Its own bound doesn't lend.

pub trait Source {
    fn read(&mut self) -> u8;
}

pub trait Buffered: Source {
    fn fill(&mut self) -> &u8;

    fn peek(&mut self) -> u8 {
        *self.fill()
    }
}

#[derive(Drop)]
pub struct Buffer<S> {
    inner: S,
    byte: u8,
}

impl<S: Source> Source for Buffer<S> {
    fn read(&mut self) -> u8 {
        self.inner.read()
    }
}

impl<S: Source> Buffered for Buffer<S> {
    fn fill(&mut self) -> &u8 {
        self.byte = self.inner.read();
        &self.byte
    }
}
