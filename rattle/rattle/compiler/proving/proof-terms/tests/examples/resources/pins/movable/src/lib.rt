// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value whose type is `Unpin` can still move after it has been pinned.

#[derive(Drop)]
pub struct Counter(pub u8);

impl Counter {
    pub fn set(&pin mut self, count: u8)
        ensures { self.new.field-0 ≡ count }
    {
        self.0 = count;
    }

    pub fn clear(&mut self)
        ensures { self.new.field-0 ≡ 0 }
    {
        self.0 = 0;
    }
}

pub fn moved(mut counter: Counter) -> Counter
    ensures { result.field-0 ≡ 3 }
{
    counter.set(3);
    counter
}

pub fn lent(mut counter: Counter) -> u8
    ensures { result ≡ 0 }
{
    counter.set(3);
    counter.clear();
    counter.0
}

pub fn declared(counter: Counter) -> Counter
    ensures { result.field-0 ≡ 3 }
{
    let pin mut pinned = counter;
    pinned.set(3);
    pinned
}

pub fn with_its_owner(mut pair: (Counter, u8)) -> (Counter, u8) {
    pair.0.set(3);
    pair
}

/// One that isn't can still end with no drop.
pub fn ended() {
    let mut fixed = core::marker::PhantomPinned;
    let _pinned = &pin mut fixed;
}
