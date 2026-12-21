// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A macro that writes items and another macro, and a derive.

pub trait Weigh {
    fn weigh(&self) -> u8;
}

impl Weigh for u8 {
    fn weigh(&self) -> u8 {
        *self
    }
}

impl<T: Weigh> Weigh for Box<T> {
    fn weigh(&self) -> u8 {
        T::weigh(&**self)
    }
}

pub fn unit() -> u8 {
    1
}

/// Writes a scale, and a macro that weighs things on it. The caller passes a `$` for that macro to use.
#[macro_export]
macro_rules! scale {
    ($d:tt $scale:ident, $weigh:ident, |$weight:ident| $reading:expr) => {
        #[derive(Clone, Copy)]
        pub struct $scale;

        impl $scale {
            pub fn read($weight: u8) -> u8 {
                let total = $crate::unit();
                $reading * 2 + total
            }
        }

        #[macro_export]
        macro_rules! $weigh {
            ($d($d thing:expr),*) => {{
                // The caller may spell these two the same.
                let mut total = 0;
                let $weight = $crate::unit();
                $d(total += $crate::Weigh::weigh(&$d thing) + $weight;)*
                $scale::read(total)
            }};
        }
    };
}

#[macro_export]
macro_rules! Weigh {
    derive() ($visibility:vis enum $name:ident<$($parameter:ident),*> {
        $($variant:ident { $($field:ident: $type:ty),* },)*
    }) => {
        impl<$($parameter: $crate::Weigh),*> $crate::Weigh for $name<$($parameter),*> {
            fn weigh(&self) -> u8 {
                let total = $crate::unit();
                match self {
                    $($name::$variant { $($field),* } => $crate::sum!(total $(, <$type as $crate::Weigh>::weigh($field))*),)*
                }
            }
        }
    };
}

#[macro_export]
macro_rules! sum {
    () => { 0 };
    ($first:expr $(, $rest:expr)*) => { $first + $crate::sum!($($rest),*) };
}
