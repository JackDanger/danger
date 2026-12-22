// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

unsafe extern "Rattle" {
    pub safe fn open(boxed: Box<u8>) -> u8
        ensures { result ≡ boxed };

    pub safe fn on_a_thread() -> u8
        ensures { result ≡ 1 };

    #[total]
    pub safe fn next(value: u8) -> u8
        ghost limit: { ℕ }
        requires { value < limit × limit ≤ 100 }
        ensures { result ≤ limit };

    /// A total function that allocates needs the allocator alive.
    #[never_panics]
    pub safe fn wrap<level l>(value: u8) -> Box<u8>
        logic l
        total_if { AreAlive [ specs.extern-Held-stage {l} ] this-call }
        ensures { result ≡ value };
}

#[total]
pub fn five() -> Box<u8>
    ensures { result ≡ 5 }
{
    wrap(5)
}
