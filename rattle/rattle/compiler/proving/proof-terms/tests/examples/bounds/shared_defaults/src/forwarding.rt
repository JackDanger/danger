// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An impl for a reference inherits one default, while another returns `Self` and so needs `S: 'a`.

pub trait Source {
    fn read(&mut self) -> u8;

    fn skip(&mut self) {
        self.read();
    }

    fn take(self, limit: u8) -> (Self, u8) {
        (self, limit)
    }
}

impl<S: Source> Source for &mut S {
    fn read(&mut self) -> u8 {
        (**self).read()
    }
}

pub fn second<S: Source + Drop>(mut source: S) -> u8 {
    source.skip();
    source.take(1).0.read()
}

pub fn fourth<S: Source>(source: &mut S) -> u8 {
    second(&mut *source);
    second(source)
}
