// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opening a `dyn` whose methods mention it.

pub trait State: Drop {
    fn next(self: Box<Self>) -> Box<dyn State>;

    fn twin(&self) -> Self;

    fn number(&self) -> u8;
}

#[derive(Drop)]
pub struct Done(u8);

impl State for Done {
    fn next(self: Box<Self>) -> Box<dyn State> {
        self
    }

    fn twin(&self) -> Done {
        Done(self.0)
    }

    fn number(&self) -> u8 {
        self.0
    }
}

pub fn advance(state: Box<dyn State>) -> Box<dyn State> {
    let next = state.next();
    Box::new(next.twin())
}
