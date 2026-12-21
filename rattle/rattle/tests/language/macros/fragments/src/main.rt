// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tokens keep their marks and their fragments, wherever they are parsed again.

macro_rules! Count {
    derive() (struct $name:ident { $($field:ident: $type:ty,)* }) => {
        impl $name {
            fn fields() -> u8 {
                0 $(+ { let $field: $type = 1; $field })*
            }
        }
    };
}

#[derive(Count)]
struct Ordered {
    low: u8,
    ghost in_order: { low ≤ high },
    high: u8,
}

macro_rules! last_of {
    ($others:pat, $tuple:expr, $leave:expr) => {{
        let ($others, last) = $tuple;
        loop {
            $leave
        }
        last
    }};
}

macro_rules! define_first {
    ($other:ident, $slice:ty) => {
        fn first(all: &$slice) -> u8 {
            fn pick(x: u8, $other: u8) -> u8 {
                x
            }
            pick(all[0], 100) + [0u8; { let x = 3; let $other = 100; x }].len() as u8
        }
    };
}

define_first!(x, [u8]);

macro_rules! count_to {
    ($end:block) => {{
        let mut count = 0u8;
        for _ in 0u8..$end {
            count += 1;
        }
        count
    }};
}

macro_rules! items {
    ($($item:item)*) => { $($item)* };
}

items! {
    fn ten() -> u8 { 10 }

    mod spec {
        pub fn ten() -> u8 { super::ten() }
    }
}

macro_rules! after_visibility {
    ($visibility:vis 'a) => { 20 };
    ($($other:tt)*) => { 0 };
}

macro_rules! type_or_value {
    ($type:ty) => { 0 };
    ($value:expr) => { $value };
}

macro_rules! is_whole {
    ($pattern:pat) => { 1 };
    ($($other:tt)*) => { 0 };
}

macro_rules! with_end {
    ($start:pat) => { is_whole!($start 5) };
}

fn same<T>(value: T) -> T {
    value
}

fn main() -> u8 {
    let others = count_to!({ 3 })
        + spec::ten()
        + after_visibility!('a)
        + type_or_value!(same::<u8>(5));
    Ordered::fields() + last_of!(.., (1u8, 2u8, 3u8), break) + first(&[4]) + with_end!(..) + others
}
