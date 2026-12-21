// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A claim names a fact about the log between two calls.

fn step()
    always io { ⊤ }
    ensures io { length io.new ≡ length io.old + 1 }
{
    panic!()
}

pub fn twice()
    always io { ⊤ }
    ensures io { length io.new ≡ length io.old + 2 }
{
    prove! { io.now ≡ io.old };
    step();
    prove! { length io.now ≡ length io.old + 1 };
    step()
}

pub fn hidden_by_a_variable(n: u8) -> u8
    always io { ⊤ }
{
    let io = n;
    prove! { io ≡ args.n };
    io
}
