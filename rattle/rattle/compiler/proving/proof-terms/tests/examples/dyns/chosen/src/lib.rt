// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Opens a `dyn` whose ghost members are its caller's choice.

pub trait Sink<T> {
    type Error;

    ghost held: { Self → Option ℕ } = { λ _. None };

    fn put(&mut self, item: T) -> Result<(), Self::Error>;

    final fn relay(&mut self, item: T) -> Result<(), Self::Error> {
        self.put(item)
    }
}

pub fn relayed(sink: &mut dyn Sink<u8, Error = u16>) -> Result<(), u16> {
    sink.relay(1)
}

pub trait Bounded {
    ghost limit: { ℕ };

    fn get(&self) -> u8
        ensures { result ≤ limit };

    final fn again(&self) -> u8
        ensures { result ≤ Self-Bounded.limit }
    {
        self.get()
    }
}

pub fn keeps_the_members(it: &dyn Bounded) -> u8
    ensures { result ≤ dyn-Bounded.limit }
{
    it.again()
}
