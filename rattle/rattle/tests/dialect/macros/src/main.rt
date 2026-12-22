// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a macro writes has its caller's settings, unless it writes a module that picks others.

writers::with_own_dialect!(written);

mod ported {
    #![dialect(Rust)]

    writers::discarder!(discard);

    pub fn wrap(value: u32) -> u8 {
        discard(Box::new(value));
        writers::low_byte!(value)
    }
}

fn main() -> u8 {
    written::saturate(300.0) - ported::wrap(300)
}
