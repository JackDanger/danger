// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small forms that the compiler's own source uses. It exits with 0.

mod counter {
    #[derive(Clone, Copy)]
    #[must_use]
    pub struct Counter(usize);

    impl Counter {
        pub fn get(self) -> usize {
            self.0
        }
    }

    // A child module sees the private field.
    mod making {
        impl super::Counter {
            #[cold]
            pub fn new(start: usize) -> Self {
                Self(start)
            }
        }
    }
}

mod adding {
    use crate::counter::Counter;

    impl Counter {
        #[must_use = "this leaves the counter as it was"]
        pub fn plus<T: Copy, const N: usize>(self, _: T) -> Counter {
            Counter::new(self.get() + N)
        }

        pub fn plus_twice<const N: usize>(self) -> Counter {
            self.plus::<u8, N>(0).plus::<_, N>(true)
        }
    }
}

const STEP: usize = 10;

// A derive's name isn't a variant's.
#[derive(Clone, Copy)]
enum Use {
    Copy,
}

use Use::*;

// Each value points to the first one's string.
const WORDS: [&str; 1] = ["word"];
const BORROWED: &[&str] = &WORDS;
const FIRST: &str = BORROWED[0];
const LETTER: u8 = FIRST.as_bytes()[1];

fn main() -> u8 {
    if LETTER != b'o' || 7.5 % 2.0 != 1.5 {
        return 4;
    }

    let (mut pair, last);
    ((pair, last),) = (((1u8, 2u8), Copy),);
    (pair.0, pair.1) = (pair.1, pair.0);
    if !matches!((pair, last), ((2, 1), Copy)) {
        return 3;
    }

    let counter = counter::Counter::new(1).plus_twice::<STEP>().plus_twice::<{ STEP * 10 }>();
    let total = Some(counter.plus_twice::<1000>().get());

    if matches!(total, None | Some(0..=2220)) {
        return 1;
    }
    if matches!(total, Some(sum) if sum == 2221,) { 0 } else { 2 }
}
