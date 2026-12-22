// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Definitions that use the heap and have closures. This crate also defines the allocator, below `std`.

#[unsafe(defines(declares::open))]
fn open(boxed: Box<u8>) -> u8 {
    let moved = boxed;
    *moved
}

#[unsafe(defines(declares::on_a_thread))]
fn on_a_thread() -> u8 {
    std::thread::spawn(|| {}).join();
    1
}

/// The closure names the declared function's ghost parameter.
#[unsafe(defines(declares::next))]
fn next(value: u8) -> u8 {
    let step = |from: u8|
        requires { from < limit × limit ≤ 100 }
        ensures { result ≤ limit }
    {
        from + 1
    };
    step(value)
}

#[unsafe(defines(declares::wrap))]
fn wrap(value: u8) -> Box<u8> {
    Box::new(value)
}

fn main() -> u8
    ensures { result ≡ 6 }
{
    calls::both()
}
