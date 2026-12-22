// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions that give the nearest float, where their namesakes may miss it by one. Four in `refined` promise a
//! little less.
//!
//! Within its range, an estimate in floats decides all but about one case in 4,000, or one in 650 for `exp_nearest`.
//! For the rest, `search` compares the value with the points halfway between floats. The arcsine and the arccosine
//! try the quicker bounds of `sines` first. `angle`, `refined` and `roots` have searches of their own.

pub(super) mod angle;
mod arc;
mod curve;
mod estimate;
mod limbs;
mod marks;
pub(super) mod refined;
pub(super) mod roots;
mod rough;
mod search;
mod series;
mod sines;
mod unwind;

use self::curve::Curve;
use self::estimate::{LOOSE, TIGHT};
use super::common::is_normal;
use super::log;
use crate::intrinsics::choose_bits;
use crate::num::MaybeNan;

/// 2^-54 and 2^-28, the values of `Curve::bend`.
const TINY: f64 = 5.551115123125783e-17;
const SMALL: f64 = 3.725290298461914e-9;

const BELOW_ONE: f64 = 0.9999999999999999;

/// Returns the nearest float, if this estimate is enough to tell.
macro_rules! return_if_clear {
    ($estimate:expr, $margin:expr) => {
        let sum = $estimate;
        if estimate::is_clear(sum, $margin) {
            return choose_bits(sum.high);
        }
    };
}

/// The same for two bounds, each already rounded.
macro_rules! return_if_alike {
    ($bounds:expr) => {
        let (first, second) = $bounds;
        if first == second {
            return choose_bits(first);
        }
    };
}

impl f64 {
    /// The float nearest to `e^self`, which `exp` may miss by one.
    ///
    /// In each `_nearest` method but the two roots, a value very near halfway between two floats takes far longer: up
    /// to tens of microseconds as a rule, and about a millisecond at the worst that we know.
    pub fn exp_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.exp self) result }
    {
        if self.abs() < 690.0 {
            return_if_clear!(estimate::exp(MaybeNan::new(self)), LOOSE);
        }
        search::exp(self)
    }

    /// The float nearest to the logarithm.
    pub fn ln_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.ln self) result }
    {
        let bits = self.to_bits();
        if is_normal(bits) {
            return_if_clear!(log::evaluate_wide(log::reduce(bits, 1023.0)), TIGHT);
        }
        search::ln(self)
    }

    /// The float nearest to `e^self - 1`.
    pub fn exp_m1_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.exp_m1 self) result }
    {
        if self.abs() > TINY && self > -40.0 && self < 690.0 {
            return_if_clear!(estimate::exp_m1(MaybeNan::new(self)), TIGHT);
        }
        search::through_zero(Curve::ExpM1, false, self, self.exp_m1())
    }

    /// The float nearest to `ln(1 + self)`.
    pub fn ln_1p_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.ln_1p self) result }
    {
        if self.abs() > 1e-10 && self > -BELOW_ONE && self < 1e300 {
            return_if_clear!(estimate::ln_1p(MaybeNan::new(self)), TIGHT);
        }
        if self.abs() > TINY && self.abs() < 1e-10 {
            return_if_clear!(estimate::small_ln_1p(MaybeNan::new(self)), TIGHT);
        }
        search::through_zero(Curve::ExpM1, true, self, self.ln_1p())
    }

    /// The float nearest to the hyperbolic tangent.
    pub fn tanh_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.tanh self) result }
    {
        if self.abs() > SMALL && self.abs() < 20.0 {
            return_if_clear!(estimate::tanh(MaybeNan::new(self)), TIGHT);
        }
        search::through_zero(Curve::Tanh, false, self, self.tanh())
    }

    /// The float nearest to the inverse of the hyperbolic tangent.
    pub fn atanh_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.atanh self) result }
    {
        if self.abs() > SMALL && self.abs() < BELOW_ONE {
            return_if_clear!(estimate::atanh(MaybeNan::new(self)), TIGHT);
        }
        search::through_zero(Curve::Tanh, true, self, self.atanh())
    }

    /// The float nearest to the arcsine.
    pub fn asin_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.asin self) result }
    {
        return_if_alike!(sines::asin(self));
        if self.abs() > SMALL && self.abs() < BELOW_ONE {
            return_if_clear!(arc::asin(MaybeNan::new(self)), TIGHT);
        }
        search::through_zero(Curve::Sin, true, self, self.asin())
    }

    /// The float nearest to the arccosine.
    pub fn acos_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.acos self) result }
    {
        return_if_alike!(sines::acos(self));
        if self.abs() > 1e-19 && self.abs() < BELOW_ONE {
            return_if_clear!(arc::acos(MaybeNan::new(self)), TIGHT);
        }
        search::acos(self)
    }

    /// The float nearest to the arctangent.
    pub fn atan_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.atan self) result }
    {
        if self.abs() > SMALL && self.abs() < 1e19 {
            return_if_clear!(arc::atan(MaybeNan::new(self)), TIGHT);
        }
        search::through_zero(Curve::Tan, true, self, self.atan())
    }

    /// The float nearest to the angle of the point `(other, self)`.
    ///
    /// It often takes microseconds if a side is subnormal.
    pub fn atan2_nearest(self, other: f64) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.atan2 self other) result }
    {
        angle::atan2(self, other)
    }

    /// The float nearest to the cube root.
    pub fn cbrt_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.cbrt self) result }
    {
        roots::cbrt(self)
    }

    /// The float nearest to `sqrt(self^2 + other^2)`, or the even one at a tie.
    pub fn hypot_nearest(self, other: f64) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.hypot self other) result }
    {
        roots::hypot(self, other)
    }
}
