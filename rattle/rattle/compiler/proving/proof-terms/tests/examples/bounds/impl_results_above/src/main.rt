// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Uses another crate's impls whose methods return opaque types, so the link has to supply each pick.

#![dialect(Rust)]

use impl_results::{Counted, Digits, Next, Source, Tagged, Wrapper, first, passed_on, through};

trait Named: Digits {
    fn letter(&self) -> u8;
}

impl Named for Tagged<bool> {
    fn letter(&self) -> u8 {
        b'a'
    }
}

fn first_half<N: Named>(named: &N) -> Option<u8> {
    named.letter();
    named.halves().next()
}

async fn from_a_byte(byte: u8) -> u8 {
    byte.get().await
}

fn main() {
    let octal = Tagged(true, 8);
    let _ = (first(&octal), first_half(&octal));
    let _ = (octal.nonzero().next(), 3u8.indexes().next());
    let _future = from_a_byte(1);

    let byte = 4u8;
    let _ = passed_on(&byte).next();

    let wrapped = Wrapper(Wrapper(2u8));
    let _futures = (wrapped.peek(), through(&wrapped));
}
