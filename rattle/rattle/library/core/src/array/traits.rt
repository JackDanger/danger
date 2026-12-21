// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making, hashing and indexing arrays.

use crate::array::from_fn;
use crate::hash::{Hash, Hasher};
use crate::ops::{Index, IndexMut};
use crate::slice::{checked_index, checked_index_mut, read_array};

impl<T> Default for [T; 0] {
    ghost is_default = { λ it. it ≡ [] };

    fn default() -> [T; 0] {
        []
    }
}

macro_rules! default_by_element {
    ($($length:literal)*) => {$(
        impl<T: Default> Default for [T; $length] {
            ghost is_default = { specs.array.All T-Default.is_default };

            fn default() -> Self {
                defaults()
            }
        }
    )*};
}

default_by_element!(1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28 29 30 31 32);

fn defaults<T: Default, const N: usize>() -> [T; N]
    ensures { specs.array.All T-Default.is_default result }
{
    from_fn(|_| -> T ensures { T-Default.is_default result } { T::default() })
}

/// The slice's length isn't the array's.
#[derive(Clone, Copy)]
pub struct TryFromSliceError(());

impl<'a, T: Copy, const N: usize> TryFrom<&'a [T]> for [T; N] {
    type Error = TryFromSliceError;

    ghost try_from_gives = {
        λ items result. elim result [ Ok it ↦ (it ≡ items.now) × (length it ≡ N) | Err _ ↦ length items.now ≢ N ]
    };

    fn try_from(items: &'a [T]) -> Result<[T; N], TryFromSliceError> {
        if items.len() == N { Ok(read_array(items)) } else { Err(TryFromSliceError(())) }
    }
}

impl<'a, T: Copy, const N: usize> TryFrom<&'a mut [T]> for [T; N] {
    type Error = TryFromSliceError;

    ghost try_from_gives = {
        λ items result.
            (items.new ≡ items.old)
            × elim result [ Ok it ↦ (it ≡ items.old) × (length it ≡ N) | Err _ ↦ length items.old ≢ N ]
    };

    fn try_from(items: &'a mut [T]) -> Result<[T; N], TryFromSliceError> {
        TryFrom::<&[T]>::try_from(&*items)
    }
}

impl<'a, T, const N: usize> TryFrom<&'a [T]> for &'a [T; N] {
    type Error = TryFromSliceError;

    ghost try_from_gives = {
        λ items result. elim result [ Ok it ↦ (it.now ≡ items.now) × (length it.now ≡ N) | Err _ ↦ length items.now ≢ N ]
    };

    #[inline]
    fn try_from(items: &'a [T]) -> Result<&'a [T; N], TryFromSliceError> {
        items.as_array().ok_or(TryFromSliceError(()))
    }
}

impl<'a, T, const N: usize> TryFrom<&'a mut [T]> for &'a mut [T; N] {
    type Error = TryFromSliceError;

    ghost try_from_gives = {
        λ items result. elim result [
          | Ok it ↦ (it.old ≡ items.old) × (length it.old ≡ N)
          | Err _ ↦ (length items.old ≢ N) × (items.new ≡ items.old)
        ]
    };

    #[inline]
    fn try_from(items: &'a mut [T]) -> Result<&'a mut [T; N], TryFromSliceError> {
        items.as_mut_array().ok_or(TryFromSliceError(()))
    }
}

impl<T: Hash, const N: usize> Hash for [T; N] {
    ghost hash = { λ x. specs.hash.slice T-Hash.is_byte T-Hash.hash x };

    fn hash<H: Hasher>(&self, state: &mut H) {
        self.as_slice().hash(state);
    }
}

// ---- These only meet bounds. `array[index]` is built in.

impl<T, const N: usize> Index<usize> for [T; N] {
    type Output = T;

    #[partial]
    fn index(&self, index: usize) -> &T {
        checked_index(self, index)
    }
}

impl<T, const N: usize> IndexMut<usize> for [T; N] {
    #[partial]
    fn index_mut(&mut self, index: usize) -> &mut T {
        checked_index_mut(self, index)
    }
}
