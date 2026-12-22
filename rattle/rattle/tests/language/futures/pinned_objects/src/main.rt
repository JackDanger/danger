// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&pin mut dyn` is reborrowed as a `&mut dyn` is.

#![dialect(Rust)]

use std::pin::Pin;

trait Counter {
    fn bump(&pin mut self) -> &u8;
    fn count(&self) -> u8;
}

struct Fixed(u8);

impl !Unpin for Fixed {}

impl Counter for Fixed {
    fn bump(&pin mut self) -> &u8 {
        self.0 += 1;
        &self.0
    }

    fn count(&self) -> u8 {
        self.0
    }
}

fn thrice<'a>(counter: &'a pin mut dyn Counter) -> &'a u8 {
    counter.bump();
    Counter::bump(&pin mut *counter);
    counter.bump()
}

fn main() {
    let mut local = Fixed(0);
    let counter: Pin<&mut dyn Counter> = &pin mut local;
    assert_eq!(*thrice(counter), 3);
    let shared: &dyn Counter = counter;
    assert_eq!(shared.count(), 3);

    let mut boxed: Pin<Box<dyn Counter>> = Box::pin(Fixed(10));
    thrice(boxed.as_mut());
    assert_eq!(boxed.as_mut().count(), 13);
}
