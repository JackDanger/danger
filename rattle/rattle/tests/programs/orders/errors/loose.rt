// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these would give one type two orders.

#![dialect(Rust)]

mod tight {
    use std::lang::rust::native::PartialEq;

    #[derive(PartialEq)]
    pub struct Key(pub u8);

    impl std::cmp::PartialEq for Key {
        fn eq(&self, _other: &Key) -> bool {
            true
        }
    }

    // This is accepted, since it never compares two keys.
    impl std::cmp::PartialEq<u8> for Key {
        fn eq(&self, other: &u8) -> bool {
            self.0 == *other
        }
    }
}

impl Ord for u8 as Down {
    fn cmp(&self, other: &u8) -> std::cmp::Ordering {
        other.cmp(self)
    }
}

mod down {
    use super::Down;

    fn greater(a: u8, b: u8) -> u8 {
        a.max(b)
    }
}
