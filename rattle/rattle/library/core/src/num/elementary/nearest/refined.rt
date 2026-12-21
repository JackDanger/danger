// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! More functions that give the nearest float. An estimate in floats decides nearly every case, and `search` the rest.
//!
//! `powf`, `sin`, `cos` and `tan` have no last stage, so they would take a value within a part in 2^1000 of a tie for
//! that tie. No argument is known to come so near without being on it, but we have no proof that none does.

mod compare;
mod estimate;
mod far;
mod fraction;
mod gap;
mod last;
mod narrow;
mod scaled;
pub(in crate::num::elementary) mod search;

use self::search::Function;

impl f64 {
    /// The float nearest to `self^exponent`, but that a value within a part in 2^1000 of a tie may count as that tie.
    ///
    /// The same holds of each `_almost_nearest` method.
    pub fn powf_almost_nearest(self, exponent: f64) -> f64
        ensures { specs.elementary.AlmostNearest64 (specs.elementary.powf self exponent) result }
    {
        if let Some(nearest) = estimate::powf(self, exponent) {
            return nearest;
        }
        Function::Power(self).refine(exponent, self.powf(exponent))
    }

    /// The float nearest to `2^self`.
    pub fn exp2_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.exp2 self) result }
    {
        if let Some(nearest) = estimate::exp2(self) {
            return nearest;
        }
        Function::Exp2.refine(self, self.exp2())
    }

    /// The float nearest to the logarithm to base 2.
    pub fn log2_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.log2 self) result }
    {
        if let Some(nearest) = estimate::log2(self) {
            return nearest;
        }
        Function::Log2.refine(self, self.log2())
    }

    /// The float nearest to the logarithm to base 10.
    pub fn log10_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.log10 self) result }
    {
        if let Some(nearest) = estimate::log10(self) {
            return nearest;
        }
        Function::Log10.refine(self, self.log10())
    }

    /// The float nearest to the hyperbolic sine.
    pub fn sinh_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.sinh self) result }
    {
        if let Some(nearest) = estimate::sinh(self) {
            return nearest;
        }
        Function::Sinh.refine(self, self.sinh())
    }

    /// The float nearest to the hyperbolic cosine.
    pub fn cosh_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.cosh self) result }
    {
        if let Some(nearest) = estimate::cosh(self) {
            return nearest;
        }
        Function::Cosh.refine(self, self.cosh())
    }

    /// The float nearest to the inverse of the hyperbolic sine.
    pub fn asinh_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.asinh self) result }
    {
        if let Some(nearest) = estimate::asinh(self) {
            return nearest;
        }
        Function::Asinh.refine(self, self.asinh())
    }

    /// The float nearest to the inverse of the hyperbolic cosine.
    pub fn acosh_nearest(self) -> f64
        ensures { specs.elementary.Nearest64 (specs.elementary.acosh self) result }
    {
        if let Some(nearest) = estimate::acosh(self) {
            return nearest;
        }
        Function::Acosh.refine(self, self.acosh())
    }

    /// The float nearest to the sine, all but certainly.
    pub fn sin_almost_nearest(self) -> f64
        ensures { specs.elementary.AlmostNearest64 (specs.elementary.sin self) result }
    {
        if let Some(nearest) = estimate::sin(self) {
            return nearest;
        }
        Function::Sin.refine(self, self.sin())
    }

    /// The float nearest to the cosine, all but certainly.
    pub fn cos_almost_nearest(self) -> f64
        ensures { specs.elementary.AlmostNearest64 (specs.elementary.cos self) result }
    {
        if let Some(nearest) = estimate::cos(self) {
            return nearest;
        }
        Function::Cos.refine(self, self.cos())
    }

    /// The float nearest to the tangent, all but certainly.
    pub fn tan_almost_nearest(self) -> f64
        ensures { specs.elementary.AlmostNearest64 (specs.elementary.tan self) result }
    {
        if let Some(nearest) = estimate::tan(self) {
            return nearest;
        }
        Function::Tan.refine(self, self.tan())
    }
}
