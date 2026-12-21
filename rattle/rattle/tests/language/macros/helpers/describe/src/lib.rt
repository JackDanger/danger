// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#[macro_export]
#[macro_derive(attributes(base, code))]
macro_rules! Coded {
    derive() (#[base = $base:literal] enum $name:ident { $($(#[doc = $doc:literal])* #[code($code:expr)] $variant:ident,)* }) => {
        impl $name {
            fn code(&self) -> u8 {
                match self { $($name::$variant => $base ^ $code,)* }
            }

            fn doc(&self) -> &'static str {
                match self { $($name::$variant => concat!($($doc),*),)* }
            }
        }
    };
    derive() (struct $name:ident(#[code] $ty:ty);) => {
        impl $name {
            fn code(&self) -> $ty {
                self.0
            }
        }
    };
}
