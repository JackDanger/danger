// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Raw pointers compare and hash by their addresses.

use crate::cmp::Ordering;
use crate::hash::{Hash, Hasher};
use crate::ptr::NonNull;

macro_rules! by_address {
    ($($pointer:ty: $address:ident),*) => {$(
        impl<T> PartialEq for $pointer {
            ghost eq = { λ x y. specs.cmp.is_eq (specs.cmp.nat_cmp x.address y.address) };

            #[inline]
            fn eq(&self, other: &Self) -> bool {
                (*self).$address().eq(&(*other).$address())
            }
        }

        impl<T> Eq for $pointer {}

        impl<T> PartialOrd for $pointer {
            ghost partial_cmp = { λ x y. Some (specs.cmp.nat_cmp x.address y.address) };

            #[inline]
            fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
                (*self).$address().partial_cmp(&(*other).$address())
            }
        }

        impl<T> Ord for $pointer {
            ghost cmp = { λ x y. specs.cmp.nat_cmp x.address y.address };

            #[inline]
            fn cmp(&self, other: &Self) -> Ordering {
                (*self).$address().cmp(&(*other).$address())
            }
        }

        impl<T> Hash for $pointer {
            ghost hash = { λ x. specs.hash.unsigned 8 x.address };

            fn hash<H: Hasher>(&self, state: &mut H) {
                usize::hash(&(*self).$address(), state);
            }
        }
    )*};
}

by_address!(*const T: addr, *mut T: addr, NonNull<T>: address);
