// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each receiver's type is decided only after the call, which would miss its inherent method.

struct Coin;

impl Coin {
    fn value(&self) {}
    fn flip(&mut self) {}
}

trait Priced {
    fn value(&self) {}
    fn flip(&mut self) {}
}

impl Priced for Coin {}

fn shared(coin: &Coin) {
    let mut last: Option<&_> = None;
    if let Some(seen) = last {
        seen.value();
    }
    last = Some(coin);
}

fn unique(coin: &mut Coin) {
    let mut last: Option<&mut _> = None;
    if let Some(seen) = last {
        seen.flip();
    }
    last = Some(coin);
}
