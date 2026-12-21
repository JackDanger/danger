// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The witness that tells one type from all others. The compiler picks `HASH`, `A` and `N`.

use super::name::{Template, write_constant, write_template};
use crate::hash::{Hash, Hasher};
use crate::intrinsics;
use crate::marker::Owns;
use crate::ptr::NonNull;

/// A `T: Any` brings its functions into scope, so they have names that no program would use.
#[lang = "spelled"]
pub trait Spelled: 'static {
    /// Types that differ only in a named impl share one.
    fn spelled_fingerprint() -> usize;

    /// Writes as much as fits, from `at` on, and gives where the whole would end.
    fn spelled_name(out: &mut [u8], at: usize) -> usize;
}

/// `N` is `T`'s name, with a hole for each of the arguments in `A`. They part the types that MIR merges, such
/// as `usize` and `u64`, or any two `dyn`s.
impl<T: 'static, const HASH: usize, A: Arguments, N: Template> Spelled for T {
    #[inline]
    fn spelled_fingerprint() -> usize {
        mix(A::fingerprint(), HASH)
    }

    #[partial]
    fn spelled_name(out: &mut [u8], at: usize) -> usize {
        write_template::<N, A>(out, at)
    }
}

pub trait Arguments {
    fn fingerprint() -> usize;

    /// Writes the one with this index, which fills this kind of hole.
    fn write(index: usize, hole: u8, out: &mut [u8], at: usize) -> usize;
}

impl Arguments for () {
    #[inline]
    fn fingerprint() -> usize {
        0
    }

    fn write(_index: usize, _hole: u8, _out: &mut [u8], at: usize) -> usize {
        at
    }
}

impl<T: Spelled, Rest: Arguments> Arguments for (T, Rest) {
    #[inline]
    fn fingerprint() -> usize {
        mix(Rest::fingerprint(), T::spelled_fingerprint())
    }

    #[partial]
    fn write(index: usize, hole: u8, out: &mut [u8], at: usize) -> usize {
        if index == 0 { T::spelled_name(out, at) } else { Rest::write(index.wrapping_sub(1), hole, out, at) }
    }
}

impl<const N: usize, Rest: Arguments> Arguments for ([(); N], (), Rest) {
    #[inline]
    fn fingerprint() -> usize {
        mix(Rest::fingerprint(), N)
    }

    #[partial]
    fn write(index: usize, hole: u8, out: &mut [u8], at: usize) -> usize {
        if index == 0 {
            write_constant(N, hole, out, at)
        } else {
            Rest::write(index.wrapping_sub(1), hole, out, at)
        }
    }
}

#[inline]
fn mix(earlier: usize, next: usize) -> usize {
    (earlier.rotate_left(23) ^ next).wrapping_mul(0x9e37_79b9)
}

/// The only trait whose witnesses MIR compares. The logic has its id, as `any_trait_id`.
pub trait Identity {}

impl<T: Spelled> Identity for T {}

/// The table of a type's `Identity`.
pub struct IdTable {
    table: NonNull<()>,
}

unsafe impl Owns for IdTable {
    ghost Value = { specs.type_id.Id };
    ghost decode = { λ _. specs.type_id.id_in };
    ghost definition = { specs.any.id_definition Self-mir };
}

impl Copy for IdTable {}

unsafe impl Send for IdTable {}

unsafe impl Sync for IdTable {}

impl IdTable {
    #[inline]
    pub(super) fn of<T: Spelled>() -> IdTable {
        IdTable { table: intrinsics::table_of::<T>() }
    }

    #[inline]
    fn is_same(self, other: IdTable) -> bool
        ensures { result ≡ specs.type_id.is_same self other }
    {
        unsafe { intrinsics::is_same(self.table, other.table) }
    }

    #[inline]
    pub(super) fn pointer(self) -> NonNull<()> {
        self.table
    }
}

impl PartialEq for IdTable {
    ghost eq = { specs.type_id.is_same };

    #[inline]
    fn eq(&self, other: &IdTable) -> bool {
        self.is_same(*other)
    }
}

impl Eq for IdTable {}

/// MIR doesn't promise that a table has one address, so there is nothing here to hash.
impl Hash for IdTable {
    ghost hash = { λ _ state. state };

    #[inline]
    fn hash<H: Hasher>(&self, _state: &mut H) {}
}
