// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each of these would hide a name from the check for mixed impls.

pub trait Count {}

pub impl Count for u8 as Two {}

impl<T: Count> Count for Option<T> {}

mod imported {
    use super::{Count, Two};

    pub trait Recount: Count {}

    impl Recount for Option<u8> {}

    pub trait Source {
        type Made: Count;
    }

    pub impl Source for bool as OfTwo {
        type Made = u8;
    }

    pub trait Family {
        type Member<T>: Count;
    }

    impl Family for bool {
        type Member<T> = u8;
    }
}
