// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's method that returns an `impl Trait` and takes no lifetime, through a bound whose type has to last.

pub trait Make {
    fn make() -> impl Clone + Drop;
}

impl Make for u8 {
    fn make() -> impl Clone + Drop {
        1u8
    }
}

fn beside<'a, M: Make>(maker: &'a M) -> &'a M {
    drop(M::make());
    maker
}

async fn later<M: Make>() {
    drop(M::make())
}

pub async fn both(byte: &u8) -> u8 {
    later::<u8>().await;
    *beside(byte)
}
