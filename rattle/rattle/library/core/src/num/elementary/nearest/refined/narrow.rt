// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds the nearest `f32` from a guess of 64 bits.

use super::search::{Function, mark};
use crate::intrinsics::{choose_bits, min};
use crate::num::MaybeNan;
use crate::num::elementary::narrow::narrow;
use crate::num::elementary::nearest::marks::{INFINITE, SHORT, SMALL};

impl Function {
    #[inline(never)]
    pub(in crate::num::elementary) fn refine_narrow(self, x: f64, guess: f64) -> f32
        requires held { specs.refined.IsHeld self × specs.roots.IsNarrow x }
        requires near { specs.elementary.Near64 (specs.refined.outcome self x) guess }
        ensures { specs.elementary.AlmostNearest32 (specs.refined.outcome self x) result }
    {
        if self.is_odd() && mark(x) < SMALL {
            return narrow(x);
        }
        if guess.is_nan() || !self.is_open(mark(x)) {
            return narrow(guess);
        }
        if narrows_clearly(guess) {
            return narrow(guess);
        }
        let size = narrow(f64::from_bits(self.search_narrow(x, mark(guess)) / 2));
        size.copysign(if guess.is_sign_negative() { -1.0 } else { 1.0 })
    }

    /// The mark of an `f64` that narrows as the value's size does.
    fn search_narrow(self, x: f64, guess: u64) -> u64
        requires { specs.refined.IsAsked self x }
        ensures { specs.narrowing.NarrowsAlike (specs.refined.answer self x) result }
    {
        let mut start = min(guess, INFINITE - 1) / SHORT * SHORT;
        while start + SHORT < INFINITE && self.exceeds(x, start + SHORT).unwrap_or(true) {
            start += SHORT;
        }
        while start > 0 {
            let Some(is_past) = self.exceeds(x, start) else {
                return start
            };
            if is_past {
                return start + 2;
            }
            start -= SHORT;
        }
        2
    }
}

/// Whether all that is within a part in 2^50 of the guess narrows alike.
#[inline]
fn narrows_clearly(guess: f64) -> bool
    ensures { result ≡ true → specs.narrowing.NarrowsClearly guess }
{
    let size = MaybeNan::new(guess.abs());
    let below = narrow(choose_bits(size * 0.9999999999999991));
    let above = narrow(choose_bits(size * 1.0000000000000009));
    below.to_bits() == above.to_bits()
}
