// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A caller can't meet `M: Make` with a named impl, whose `Out` isn't the one that `T` gives.

trait Make {
    type Out;
}

trait Gives {
    type Maker: Make;
}

fn gives<T: Gives<Maker = M>, M: Make>(it: T) -> impl Gives<Maker = M> {
    it
}

impl Make for u8 {
    type Out = u8;
}

impl Make for u8 as Wide {
    type Out = u64;
}

impl Gives for bool {
    type Maker = u8;
}

mod named {
    use super::{Wide, gives};

    fn call() -> ! {
        let _given = gives::<bool, u8>(true);
        loop {}
    }
}

// These are fine.

fn by_default() -> ! {
    let _given = gives(true);
    loop {}
}

fn by_its_own<T: Gives>(it: T) -> impl Gives<Maker = T::Maker> {
    it
}
