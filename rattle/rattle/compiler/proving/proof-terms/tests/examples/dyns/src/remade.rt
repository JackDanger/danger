// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a `dyn` of a hidden type.

pub trait Digit: Drop {
    fn twin(&self) -> Self;

    fn digit(&self) -> u8
        ensures { result < 10 };
}

pub fn again(it: Box<dyn Digit>) -> Box<dyn Digit> {
    Box::new(it.twin())
}

pub trait Finish: Drop {
    fn finish(self) -> u8;
}

#[derive(Drop)]
pub struct Last<T>(T);

impl<T: Digit> Finish for Last<T> {
    fn finish(self) -> u8 {
        self.0.digit()
    }
}

pub fn wrap(it: Box<dyn Digit>) -> Box<dyn Finish> {
    Box::new(Last(it.twin()))
}
