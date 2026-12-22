// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A written `ref` keeps a `let`'s temporary, unless it is under a `&`. A call keeps none, even if it
//! is built in, and nor does `[x; 1]`. The status is 0 if so.

#![dialect(Rust)]

use core::cell::Cell;
use core::ops::Deref;

struct Guard<'a> {
    pair: &'a (u8, u8),
    drops: &'a Cell<u8>,
}

impl Drop for Guard<'_> {
    fn drop(&mut self) {
        self.drops.set(self.drops.get() + 1)
    }
}

fn guard<'a>(pair: &'a (u8, u8), drops: &'a Cell<u8>) -> Guard<'a> {
    Guard { pair, drops }
}

fn main() -> u8 {
    let (pair, drops) = ((1, 2), Cell::new(0));

    let (ref _kept, _) = guard(&pair, &drops).pair;
    let after_ref = drops.get();

    let (_by_default, _) = guard(&pair, &drops).pair;
    let &(ref _pointed_to, _) = guard(&pair, &drops).pair;
    let _called = (&guard(&pair, &drops)).deref();
    let _repeated = [&guard(&pair, &drops); 1];
    (after_ref != 0 || drops.get() != 4) as u8
}
