// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The polynomials of each width.

use super::vector::Vector;
use crate::simd::{LaneCount, Simd, SupportedLaneCount};

pub(super) trait Fitted: Vector {
    /// `(e^r - 1 - r) / r^2`, up to `ln(2) / 2` in size.
    fn exp_curve(self) -> Self
        ensures { specs.vectors.OfEach Self-Vector.it specs.faithful_model.exp_curve self result };

    /// `(2^r - 1 - r * ln(2)) / r^2`, up to 1/2 in size.
    fn exp2_curve(self) -> Self
        ensures { specs.vectors.OfEach Self-Vector.it specs.faithful_model.exp2_curve self result };

    /// `(atanh(s) - s) / s^3`, from `s^2`.
    fn atanh_curve(self) -> Self
        ensures { specs.vectors.OfEach Self-Vector.it specs.faithful_model.atanh_curve self result };

    /// `(3 * atanh(s) - 3 * s - s^3) / s^5`, from `s^2`.
    fn atanh_tail(self) -> Self
        ensures { specs.vectors.OfEach Self-Vector.it specs.faithful_model.atanh_tail self result };

    /// `(sin(r) - r) / r^3 + 1/8`, from `r^2`.
    fn sine_curve(self) -> Self
        ensures { specs.vectors.OfEach Self-Vector.it specs.faithful_model.sine_curve self result };

    /// `(tanh(r) - r) / r^3`, from `r^2`.
    fn tanh_curve(self) -> Self
        ensures { specs.vectors.OfEach Self-Vector.it specs.faithful_model.tanh_curve self result };
}

/// Horner's rule, with the lowest term first. A term in braces is a vector already.
macro_rules! horner {
    ($x:expr; $last:block) => { $last };
    ($x:expr; $last:literal) => { Self::splat($last) };
    ($x:expr; $first:block, $($later:tt)+) => { $x.mul_add(horner!($x; $($later)+), $first) };
    ($x:expr; $first:literal, $($later:tt)+) => { $x.mul_add(horner!($x; $($later)+), Self::splat($first)) };
}

/// The same two terms at a time, which halves the longest chain.
macro_rules! by_pairs {
    ($x:expr; $($even:literal, $odd:literal),+) => {{
        let square = $x * $x;
        horner!(square; $({ horner!($x; $even, $odd) }),+)
    }};
}

impl<const N: usize> Fitted for Simd<f32, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline(always)]
    fn exp_curve(self) -> Self {
        horner!(self; 0.5, 0.16666518, 0.041666437, 0.008368953, 0.0013937494)
    }

    #[inline(always)]
    fn exp2_curve(self) -> Self {
        horner!(self; 0.24022654, 0.05550358, 0.009617733, 0.0013391643, 0.00015548967)
    }

    #[inline(always)]
    fn atanh_curve(self) -> Self {
        horner!(self; 0.33333388, 0.19988792, 0.14935404)
    }

    #[inline(always)]
    fn atanh_tail(self) -> Self {
        horner!(self; 0.6000023, 0.42820644, 0.35129085)
    }

    #[inline(always)]
    fn sine_curve(self) -> Self {
        horner!(self; -0.041666567, 0.008333, -0.0001980515, 2.5966044e-6)
    }

    #[inline(always)]
    fn tanh_curve(self) -> Self {
        horner!(self; -0.33333322, 0.13331154, -0.05272045)
    }
}

impl<const N: usize> Fitted for Simd<f64, N>
where
    LaneCount<N>: SupportedLaneCount,
{
    #[inline(always)]
    fn exp_curve(self) -> Self {
        by_pairs!(self;
            0.5000000000000013, 0.16666666666666685, 0.04166666666651172, 0.008333333333315478,
            0.001388888894782, 0.0001984126990050978, 2.480148922141746e-5, 2.755723066422926e-6,
            2.7631508631557556e-7, 2.5113488669146828e-8
        )
    }

    #[inline(always)]
    fn exp2_curve(self) -> Self {
        by_pairs!(self;
            0.24022650695910133, 0.055504108664822985, 0.009618129107593347, 0.0013333558146149643,
            0.0001540353045805712, 1.5252734052156998e-5, 1.3215434827874996e-6, 1.0177979042852422e-7,
            7.073858317879337e-9, 4.466543561798688e-10
        )
    }

    #[inline(always)]
    fn atanh_curve(self) -> Self {
        horner!(self;
            0.3333333333333367, 0.1999999999970839, 0.1428571437099551, 0.11111099304321922,
            0.09091781347127743, 0.07657043958879768, 0.07397806342157268
        )
    }

    #[inline(always)]
    fn atanh_tail(self) -> Self {
        horner!(self;
            0.6000000000000338, 0.4285714285514949, 0.3333333377985036, 0.27272676554219116,
            0.2308013582154302, 0.1988523083020877, 0.19794453434329143
        )
    }

    #[inline(always)]
    fn sine_curve(self) -> Self {
        horner!(self;
            -0.04166666666666665, 0.00833333333333314, -0.00019841269841190684, 2.7557319208102686e-6,
            -2.5052106606880957e-8, 1.6058926884092414e-10, -7.642670687724871e-13, 2.7179201917912595e-15
        )
    }

    #[inline(always)]
    fn tanh_curve(self) -> Self {
        horner!(self;
            -0.3333333333333249, 0.13333333332784886, -0.05396825278361025, 0.021869370812943736,
            -0.00885731151703807, 0.003444866296344167
        )
    }
}
