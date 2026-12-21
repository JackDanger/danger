// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each kind of fragment, where the grammar takes it. It returns the number of the first wrong value.

mod shapes {
    pub const LOW: i8 = -3;

    pub trait Sides {
        fn sides(&self) -> u8 {
            4
        }
    }
}

struct Count<const N: usize>;

impl<const N: usize> Count<N> {
    fn get() -> usize {
        N
    }
}

macro_rules! nothing {
    () => {};
}

macro_rules! declare {
    ($imported:path, $derived:path, $hint:path, $type:ty, $body:block) => {
        use $imported as Bound;

        #[derive(Clone, $derived)]
        struct Wrapper<T>(T);

        impl $imported for $type {}

        #[$hint]
        fn seven<T: $imported + Copy>(shape: T) -> u8 where T: Clone $body
    };
}

declare!(shapes::Sides, Copy, inline, Wrapper<u8>, { 7 });

macro_rules! declare_more {
    ($type:ty, $number:expr) => {
        struct Pinned(pin $type);

        fn counted() -> usize {
            fn inner() -> Option<&'static Count<$number>> {
                None
            }
            8
        }
    };
}

declare_more!(u8, { 3 });

macro_rules! wrapped {
    ($constructor:path, $callback:path) => {{
        $callback! {}
        $constructor(5)
    }};
}

macro_rules! is_small {
    ($value:expr, $type:ty) => { $value as $type < 4 };
}

macro_rules! is_between {
    ($value:expr, $low:expr, $high:literal) => { match $value { $low..=$high => true, _ => false } };
}

macro_rules! count {
    ($number:expr) => { Count::<$number>::get() };
}

macro_rules! after_statement {
    ($statement:expr) => {{ $statement (6u8) }};
}

macro_rules! same {
    ($($token:tt)*) => {{ $($token)* }};
}

fn main() -> u8 {
    let are_right = [
        seven(Wrapper(1u8)) == 7,
        Bound::sides(&wrapped!(Wrapper<u8>, nothing)) == 4,
        is_small!(3u32, u8),
        is_between!(-2i8, shapes::LOW, -1),
        count!({ 1 + 2 }) == 3,
        counted() == 8,
        after_statement!(if true {}) == 6,
        // The parser cuts `>>=`, `&&` and `0.0`.
        same!(let it: Wrapper<Wrapper<u8>>= Wrapper(Wrapper(3)); **&&it.0.0) == 3,
    ];

    let mut index: u8 = 0;
    while (index as usize) < are_right.len() {
        if !are_right[index as usize] {
            return index + 1;
        }
        index += 1;
    }
    0
}
