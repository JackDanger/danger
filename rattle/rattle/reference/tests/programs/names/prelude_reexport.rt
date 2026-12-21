// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 0

pub mod a {
    pub(crate) mod b {
        pub use crate::a::Some;
    }

    pub use Some as Some;
    use b::*;
}

fn main() -> u8 { 0 }
