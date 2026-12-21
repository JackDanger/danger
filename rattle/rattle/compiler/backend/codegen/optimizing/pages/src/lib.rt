// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tables of zeros, each in pages of its own that take memory only once they are touched.

ghost { from Rattle.core.specs use Ends, Model, fact };
ghost { from Rattle.core.specs.Unsafe.Zeroed use zero_value_as };
ghost { from RattleLemmas.Options use IfSome };

/// A page costs no memory until it is written. The trial tells whether there are addresses enough.
///
/// Zeros have to be a valid `X`.
pub unsafe fn zeroed<X: Drop + 'static>(len: usize) -> Option<&'static mut X>
    ghost model: { Model }
    ghost value: { X }
    requires* { zero_value_as X-name model }
    requires* { fact ((ends : Ends) → X-decode ends model ≡ value) }
    ensures { IfSome result λ it. it.old ≡ value }
{
    Vec::<u8>::new().try_reserve_exact(len).ok()?;
    let zeros: Vec<X> = unsafe { Vec::one_zeroed() };
    zeros.leak().first_mut()
}
