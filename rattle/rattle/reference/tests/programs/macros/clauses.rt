// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 8

macro_rules! counters {
    ($($name:ident: $integer:ty, $limit:literal)*) => {$(
        #[total]
        fn $name(count: $integer) -> $integer
            requires { count < $limit }
            ensures {
                -- It doesn't wrap.
                (λ count' {unused}. result ≡ count' + 1) count {tt}
            }
        {
            count + 1
        }
    )*};
}

counters! {
    next_small: u8, 255
    next_large: u16, 65535
}

fn main() -> u8 { next_small(2) + next_large(4) as u8 }
