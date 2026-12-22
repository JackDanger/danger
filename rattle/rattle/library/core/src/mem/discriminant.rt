// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

use crate::hash::{Hash, Hasher};
use crate::marker::PhantomData;
use crate::process::abort;

/// The compiler finds its impl only for an enum. No program can name it.
#[lang = "is_enum"]
pub unsafe trait IsEnum {}

unsafe impl<T> IsEnum for T {}

/// The type has to be an enum where this is called, so not a type parameter.
pub const fn discriminant<T: IsEnum>(_value: &T) -> Discriminant<T>
    panics_only_if { ⊤ }
{
    // The compiler reads the variant at each call, so this never runs.
    abort()
}

/// Which variant of the enum `T` a value has.
pub struct Discriminant<T> {
    /// The variant's discriminant, in two's complement.
    pub(crate) bits: u64,
    // It is always `Send` and `Sync`.
    pub(crate) of: PhantomData<fn() -> *const T>,
}

impl<T> Discriminant<T> {
    /// For `Debug`.
    #[inline]
    pub fn to_bits(self) -> u64
        ensures { result ≡ self.bits }
    {
        self.bits
    }
}

impl<T> Copy for Discriminant<T> {}

impl<T> PartialEq for Discriminant<T> {
    ghost eq = { λ x y. specs.cmp.is_eq (specs.cmp.nat_cmp x.bits y.bits) };

    #[inline]
    fn eq(&self, other: &Self) -> bool {
        self.bits == other.bits
    }
}

impl<T> Eq for Discriminant<T> {}

impl<T> Hash for Discriminant<T> {
    ghost hash = { λ x. specs.hash.unsigned 8 x.bits };

    fn hash<H: Hasher>(&self, state: &mut H) {
        state.write_u64(self.bits);
    }
}
