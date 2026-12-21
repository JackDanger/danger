// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut` compares what it points to, as a `&` does.

use crate::cmp::Ordering;

impl<A: PartialEq> PartialEq for &mut A {
    fn eq(&self, other: &Self) -> bool {
        A::eq(&**self, &**other)
    }
}

impl<A: Eq> Eq for &mut A {}

impl<A: PartialOrd> PartialOrd for &mut A {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        A::partial_cmp(&**self, &**other)
    }
}

impl<A: Ord> Ord for &mut A {
    fn cmp(&self, other: &Self) -> Ordering {
        A::cmp(&**self, &**other)
    }
}
