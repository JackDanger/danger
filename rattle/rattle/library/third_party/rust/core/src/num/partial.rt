// Modified by Anthropic, 2026-12-14

//! The methods of floats that may panic.

use crate::num::MaybeNan;

macro_rules! floats {
    ($($T:ty),*) => {$(
        impl $T {
            /// A NaN stays one.
            #[inline]
            pub const fn clamp(self, least: $T, greatest: $T) -> $T
                ensures value { result ≡ specs.cmp.clamped specs.cmp.float_cmp self least greatest }
                ensures ordered { specs.cmp.is_le (specs.cmp.float_cmp least greatest) ≡ true }
                panics_only_if { specs.cmp.is_le (specs.cmp.float_cmp least greatest) ≡ false }
            {
                if !(least <= greatest) {
                    crate::panicking::abort("min > max");
                }

                if self < least {
                    least
                } else if self > greatest {
                    greatest
                } else {
                    self
                }
            }
        }
    )*};
}

floats!(f32, f64, MaybeNan<f32>, MaybeNan<f64>);
