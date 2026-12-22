// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A mark or a limit counts an iterator's own `nth`, wherever that is called.

mod source {
    #[derive(Drop)]
    pub struct Ones;

    impl Iterator for Ones {
        type Item = u8;

        #[total]
        fn next(&mut self) -> Option<u8> {
            Some(1)
        }

        #[total]
        fn nth(&mut self, index: usize) -> Option<u8> {
            Some(1)
        }
    }
}

mod reading {
    use crate::source::Ones;

    #[derive(Drop)]
    struct Third(Option<u8>);

    impl FromIterator<u8> for Third {
        fn from_iter<I>(items: I) -> Third
        where
            I: IntoIterator<Item = u8> + Drop,
            I::IntoIter: Drop,
        {
            Third(items.into_iter().nth(2))
        }
    }

    #[total]
    pub fn by_skipping() -> Option<u8> {
        Ones.skip(2).next()
    }

    pub fn by_collecting() -> Option<u8> {
        let third: Third = Ones.collect();
        third.0
    }
}

fn main() {
    assert!(reading::by_skipping() == Some(1) && reading::by_collecting() == Some(1));
}
