// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A table that is filled on first use, proved from `Memo`'s contracts, and a test of a race.

#![targets("x86_64-linux")]
#![total]
#![dialect(Rust)]

#[cfg(test)]
mod tests;

use memo::{Memo, Suits};

#[derive(Drop)]
pub struct Halved {
    whole: u32,
    half: Memo<u32, Half>,
    ghost is_its_own: { half ≡ whole },
}

#[derive(Drop)]
struct Half {
    number: u32,
}

impl Suits<u32> for Half {
    ghost suits = { λ whole it. it.number ≡ whole / 2 };
}

impl Halved {
    pub fn new(whole: u32) -> Self
        ensures { result.whole ≡ whole }
    {
        Halved {
            whole,
            half: Memo::new(&whole),
        }
    }

    pub fn half(&self) -> &u32
        ensures { result.now ≡ self.now.whole / 2 }
    {
        let half = match self.half.get() {
            Some(half) => half,
            None => self.half.fill(Half {
                number: self.whole / 2,
            }),
        };
        &half.number
    }
}
