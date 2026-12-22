// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The methods of `f32`. Each gives what that of `f64` does, rounded once more.
//!
//! It first takes a short path, from one of the modules below. As a rule that gives an estimate, which nearly always
//! decides the result. Otherwise it calls the method of `f64`. That stays a call, since it would take the
//! registers of a loop.

mod arc;
mod cube;
mod exp;
mod log;
mod octave;
mod power;
mod refined;
mod trig;

use super::double::bits_of_number;
use super::exact::Real;
use super::nearest::angle::narrow_atan2;
use super::nearest::roots::narrow_hypot;
use crate::intrinsics::{choose_bits, rounding_cast};
use crate::num::MaybeNan;

/// An estimate that decides nothing, since it is halfway between two of `f32`'s numbers.
const UNCLEAR: Real = 1.0000000596046448;

#[inline]
fn widen(x: f32) -> f64
    ensures { specs.f64.forget_nan_bits result ≡ specs.f64.forget_nan_bits x }
{
    choose_bits(rounding_cast::<f32, MaybeNan<f64>>(x))
}

#[inline]
pub(super) fn narrow(x: f64) -> f32
    ensures { specs.f64.forget_nan_bits result ≡ specs.f64.narrowed x }
{
    choose_bits(rounding_cast::<f64, MaybeNan<f32>>(x))
}

/// Whether `x` is below the limit in size. Comparing their bits takes fewer instructions than comparing floats.
#[inline]
fn is_below(x: f32, limit: f32) -> bool
    ensures { specs.narrow_model.IsBelow x limit result }
{
    x.to_bits() << 1 < limit.to_bits() << 1
}

/// Whether all that is nearer than a part in 2^35 to the estimate rounds to the same `f32`, if that is normal.
/// It is so if the digits that are cut off are far from halfway.
#[inline]
fn is_clear(estimate: Real) -> bool
    ensures { specs.f64.NotNan estimate → result ≡ specs.narrow_model.is_clear estimate }
{
    bits_of_number(estimate).wrapping_add(0x1004_0000) & 0x1ff8_0000 != 0
}

#[inline]
fn nearest(estimate: Real) -> f32
    ensures { specs.f64.forget_nan_bits result ≡ specs.f64.narrowed estimate }
{
    narrow(choose_bits(estimate))
}

/// Returns the `f32` nearest to a value, if this estimate of it is enough to tell.
macro_rules! return_if_clear {
    ($estimate:expr) => {
        let estimate = $estimate;
        if is_clear(estimate) {
            return nearest(estimate);
        }
    };
}

/// For a short path that has a test of its own.
macro_rules! return_if_found {
    ($found:expr) => {
        if let Some(found) = $found {
            return found;
        }
    };
}

macro_rules! unary {
    ($settle:ident; $($family:ident::$name:ident, $by_f64:ident: $outcome:path, $model:path;)*) => {
        $(
            #[inline(never)]
            fn $by_f64(x: f32) -> f32
                ensures near { specs.elementary.Near32 ( $outcome x) result }
                ensures same {
                    specs.f64.NotNan x
                    → specs.f64.forget_nan_bits result ≡ specs.f64.narrowed ( $model x)
                }
            {
                narrow(widen(x).$name())
            }
        )*

        impl f32 {$(
            pub fn $name(self) -> f32
                ensures near { specs.elementary.Near32 ( $outcome self) result }
                ensures same {
                    specs.f64.NotNan self
                    → specs.f64.forget_nan_bits result ≡ specs.f64.narrowed ( $model self)
                }
            {
                $settle!($family::$name(self));
                $by_f64(self)
            }
        )*}
    };
}

unary! {
    return_if_clear;
    exp::exp_m1, exp_m1_by_f64: specs::Numbers::Elementary::exp_m1, specs::Numbers::Elementary::Models::Exp::exp_m1;
    exp::sinh, sinh_by_f64: specs::Numbers::Elementary::sinh, specs::Numbers::Elementary::Models::Exp::sinh;
    exp::cosh, cosh_by_f64: specs::Numbers::Elementary::cosh, specs::Numbers::Elementary::Models::Exp::cosh;
    exp::tanh, tanh_by_f64: specs::Numbers::Elementary::tanh, specs::Numbers::Elementary::Models::Exp::tanh;
    log::ln, ln_by_f64: specs::Numbers::Elementary::ln, specs::Numbers::Elementary::Models::Log::ln64;
    log::log2, log2_by_f64: specs::Numbers::Elementary::log2, specs::Numbers::Elementary::Models::Log::log2;
    log::log10, log10_by_f64: specs::Numbers::Elementary::log10, specs::Numbers::Elementary::Models::Log::log10;
    log::ln_1p, ln_1p_by_f64: specs::Numbers::Elementary::ln_1p, specs::Numbers::Elementary::Models::Log::ln_1p;
    log::asinh, asinh_by_f64: specs::Numbers::Elementary::asinh, specs::Numbers::Elementary::Models::Log::asinh;
    log::acosh, acosh_by_f64: specs::Numbers::Elementary::acosh, specs::Numbers::Elementary::Models::Log::acosh;
    log::atanh, atanh_by_f64: specs::Numbers::Elementary::atanh, specs::Numbers::Elementary::Models::Log::atanh;
    trig::sin, sin_by_f64: specs::Numbers::Elementary::sin, specs::Numbers::Elementary::Models::Trig::sin;
    trig::cos, cos_by_f64: specs::Numbers::Elementary::cos, specs::Numbers::Elementary::Models::Trig::cos;
    trig::tan, tan_by_f64: specs::Numbers::Elementary::tan, specs::Numbers::Elementary::Models::Trig::tan;
    arc::asin, asin_by_f64: specs::Numbers::Elementary::asin, specs::Numbers::Elementary::Models::Arc::asin;
    arc::acos, acos_by_f64: specs::Numbers::Elementary::acos, specs::Numbers::Elementary::Models::Arc::acos;
    arc::atan, atan_by_f64: specs::Numbers::Elementary::atan, specs::Numbers::Elementary::Models::Arc::atan;
    cube::cbrt, cbrt_by_f64: specs::Numbers::Elementary::cbrt, specs::Numbers::Elementary::Models::Power::cbrt;
}

unary! {
    return_if_found;
    exp::exp, exp_by_f64: specs::Numbers::Elementary::exp, specs::Numbers::Elementary::Models::Exp::exp64;
    exp::exp2, exp2_by_f64: specs::Numbers::Elementary::exp2, specs::Numbers::Elementary::Models::Exp::exp2;
}

macro_rules! binary {
    ($($family:ident::$name:ident, $by_f64:ident: $outcome:path, $model:path;)*) => {
        $(
            #[inline(never)]
            fn $by_f64(x: f32, y: f32) -> f32
                ensures near { specs.elementary.Near32 ( $outcome x y) result }
                ensures same {
                    specs.f64.NotNan x
                    → specs.f64.NotNan y
                    → specs.f64.forget_nan_bits result ≡ specs.f64.narrowed ( $model x y)
                }
            {
                narrow(widen(x).$name(widen(y)))
            }
        )*

        impl f32 {$(
            pub fn $name(self, other: f32) -> f32
                ensures near { specs.elementary.Near32 ( $outcome self other) result }
                ensures same {
                    specs.f64.NotNan self
                    → specs.f64.NotNan other
                    → specs.f64.forget_nan_bits result ≡ specs.f64.narrowed ( $model self other)
                }
            {
                return_if_clear!($family::$name(self, other));
                $by_f64(self, other)
            }
        )*}
    };
}

binary! {
    arc::atan2, atan2_by_f64: specs::Numbers::Elementary::atan2, specs::Numbers::Elementary::Models::Arc::atan2;
    power::hypot, hypot_by_f64: specs::Numbers::Elementary::hypot, specs::Numbers::Elementary::Models::Power::hypot;
}

#[inline(never)]
fn any_power(x: f32, y: f32) -> f32
    ensures near { specs.elementary.Near32 (specs.elementary.powf x y) result }
    ensures same {
        specs.f64.NotNan x
        → specs.f64.NotNan y
        → specs.f64.forget_nan_bits result ≡ specs.f64.narrowed (specs.power_model.powf x y)
    }
{
    return_if_clear!(power::negative_power(x, y));
    narrow(widen(x).powf(widen(y)))
}

impl f32 {
    pub fn powf(self, other: f32) -> f32
        ensures near { specs.elementary.Near32 (specs.elementary.powf self other) result }
        ensures same {
            specs.f64.NotNan self
            → specs.f64.NotNan other
            → specs.f64.forget_nan_bits result ≡ specs.f64.narrowed (specs.power_model.powf self other)
        }
    {
        return_if_clear!(power::powf(self, other));
        any_power(self, other)
    }

    pub fn sin_cos(self) -> (f32, f32)
        ensures sine { specs.elementary.Near32 (specs.elementary.sin self) result.0 }
        ensures cosine { specs.elementary.Near32 (specs.elementary.cos self) result.1 }
        ensures same_sine {
            specs.f64.NotNan self
            → specs.f64.forget_nan_bits result.0 ≡ specs.f64.narrowed (specs.trig_model.sin self)
        }
        ensures same_cosine {
            specs.f64.NotNan self
            → specs.f64.forget_nan_bits result.1 ≡ specs.f64.narrowed (specs.trig_model.cos self)
        }
    {
        let (sine, cosine) = trig::sin_cos(self);
        if is_clear(sine) && is_clear(cosine) {
            return (nearest(sine), nearest(cosine));
        }
        (sin_by_f64(self), cos_by_f64(self))
    }

    /// The float nearest to the angle, which `atan2` may miss by one.
    pub fn atan2_nearest(self, other: f32) -> f32
        ensures { specs.elementary.Nearest32 (specs.elementary.atan2 self other) result }
    {
        return_if_clear!(arc::atan2(self, other));
        narrow_atan2(widen(self), widen(other))
    }

    /// The float nearest to the diagonal, which `hypot` may miss by one.
    pub fn hypot_nearest(self, other: f32) -> f32
        ensures { specs.elementary.Nearest32 (specs.elementary.hypot self other) result }
    {
        return_if_clear!(power::hypot(self, other));
        narrow_hypot(widen(self), widen(other))
    }

    pub fn log(self, base: f32) -> f32
        ensures { specs.elementary.IsLog32 self base result }
        ensures near { specs.stepwise.NearLog32 self base result }
    {
        choose_bits(rounding_cast::<f32, MaybeNan<f32>>(self.ln()) / rounding_cast(base.ln()))
    }
}
