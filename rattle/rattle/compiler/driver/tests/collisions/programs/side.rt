// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A dependency that knows nothing of `low`.

#![dialect(Rust)]

pub struct Wide(pub u128, pub u8);

struct Narrow(u8, u16);

trait Weigh {
    fn weight(&self) -> u8;
}

impl Weigh for Narrow {
    fn weight(&self) -> u8 {
        self.0 + EXTRA
    }
}

static EXTRA: u8 = 60;

fn weigh_any<T: Weigh>(value: T) -> u8 {
    value.weight()
}

pub fn weighed() -> Wide {
    Wide(0, weigh_any(Narrow(3, 4)))
}

pub mod corner {
    pub mod core {
        pub mod cmp {
            pub fn min(_: u8, _: u8) -> u8 {
                9
            }
        }
    }

    pub const DEPTH: u8 = 7;
}

#[macro_export]
macro_rules! thrice {
    ($it:expr) => {
        3 * $it
    };
}
