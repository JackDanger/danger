// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Helpers that are given the greatest number, so that their clauses name no width.

use super::each_signed;
use crate::intrinsics::wrapping_mul;

macro_rules! within {
    ($($T:ident, $Unsigned:ident, $at:path, $least:literal, $width:expr, $most:expr;)*) => {$(
        impl $T {
            #[inline]
            pub(crate) const fn can_divide(self, other: $T, most: $T) -> bool
                requires { pos 0 <ℤ most × specs.int.Within most self }
                ensures fits {
                    specs.int.TrueIf result
                      (¬ (other ≡ pos 0) × specs.int.Within most (specs.int.quotient self other))
                }
                ensures operands {
                    specs.int.TrueIf result
                      (¬ (other ≡ pos 0)
                        × ¬ ((self ≡ specs.int.negated most -ℤ pos 1) × (other ≡ specs.int.negated (pos 1))))
                }
            {
                other != 0 && (self >= -most || other != -1)
            }

            /// Itself or 0, with no branch, for a condition that is hard to predict.
            #[inline]
            pub(crate) const fn only_if(self, condition: bool) -> $T
                ensures { result ≡ cond condition self (pos 0) }
            {
                wrapping_mul(self, condition as $T)
            }

            #[inline]
            pub(crate) const fn or_end(exact: Option<$T>, is_negative: bool, most: $T) -> $T
                requires { pos 0 ≤ℤ most }
                ensures {
                    result ≡ elim exact [
                      | Some it ↦ it
                      | None ↦ cond is_negative (specs.int.negated most -ℤ pos 1) most
                    ]
                }
            {
                match exact {
                    Some(it) => it,
                    None => if is_negative { -1 - most } else { most },
                }
            }
        }
    )*};
}

each_signed!(within);
