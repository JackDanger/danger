// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Macros that write contracts.

pub trait Ranked {
    ghost AtMost: { Self → Self → Type 0 };

    fn smaller(self, other: Self) -> Self
        ensures { AtMost result other };
}

macro_rules! ranked {
    ($at_most:path: $($integer:ident in $module:ident),*) => {$(
        impl Ranked for $integer {
            ghost AtMost = { $at_most };

            #[total]
            fn smaller(self, other: Self) -> Self {
                if self <= other { self } else { other }
            }
        }

        pub mod $module {
            #[total]
            pub fn larger(first: $integer, second: $integer) -> $integer
                ensures first { $at_most first result }
                ensures second { $at_most second result }
            {
                if first <= second { second } else { first }
            }

            pub fn capped(value: $integer, cap: $integer) -> $integer
                ensures { $at_most result cap }
            {
                if value <= cap { value } else { cap }
            }
        }
    )*};
}

ranked!(specs::Order::Unsigned: u8 in a, u16 in b, u32 in c, u64 in d, u128 in e, usize in f);
ranked!(specs::Order::Signed: i8 in g, i16 in h, i32 in i, i64 in j, i128 in k, isize in l);

macro_rules! one {
    () => { 1 };
}

macro_rules! counters {
    ($($name:ident: $integer:ty, $limit:literal, $is_wide:literal;)*) => {$(
        pub struct $name {
            count: $integer,
            ghost in_range: { count ≤ $limit },
        }

        impl $name {
            pub const STEP: $integer = one!();

            pub fn bump(&mut self)
                requires { self.old.count < $limit }
                ensures { self.new.count ≡ self.old.count + 1 }
            {
                self.count += one!();
            }

            pub fn is_wide() -> bool
                ensures { result ≡ $is_wide }
            {
                $is_wide
            }
        }
    )*};
}

counters! {
    Small: u8, 200, false;
    Large: u128, 0xffff_ffff_ffff_ffff_ffff, true;
}
