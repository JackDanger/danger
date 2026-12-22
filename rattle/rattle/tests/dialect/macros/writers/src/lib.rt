// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Macros from each dialect, for the other to call.

#[macro_export]
macro_rules! low_byte {
    ($value:expr) => { $value as u8 };
}

/// Its output would be refused in this module, which can't drop a `T`.
#[macro_export]
macro_rules! discarder {
    ($name:ident) => {
        fn $name<T>(_value: T) {}
    };
}

mod ported {
    #![dialect(Rust)]

    #[macro_export]
    macro_rules! with_own_dialect {
        ($name:ident) => {
            mod $name {
                #![dialect(Rust)]

                pub fn saturate(value: f64) -> u8 {
                    value as u8
                }
            }
        };
    }
}
