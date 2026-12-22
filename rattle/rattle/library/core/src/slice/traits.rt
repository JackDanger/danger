// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `&mut [T]` is compared and hashed as a `&[T]` is.

use crate::cmp::Ordering;
use crate::hash::{Hash, Hasher};

impl<T: PartialEq> PartialEq for &mut [T] {
    fn eq(&self, other: &Self) -> bool {
        PartialEq::eq(&&**self, &&**other)
    }
}

impl<T: Eq> Eq for &mut [T] {}

impl<T: PartialOrd> PartialOrd for &mut [T] {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        PartialOrd::partial_cmp(&&**self, &&**other)
    }
}

impl<T: Ord> Ord for &mut [T] {
    fn cmp(&self, other: &Self) -> Ordering {
        Ord::cmp(&&**self, &&**other)
    }
}

impl<T: Hash> Hash for &mut [T] {
    ghost hash = { λ x. specs.hash.slice T-Hash.is_byte T-Hash.hash x.old };

    fn hash<H: Hasher>(&self, state: &mut H) {
        Hash::hash(&&**self, state);
    }
}
