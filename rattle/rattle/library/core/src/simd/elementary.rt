// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! More elementary functions of vectors than `StdFloat` has.

use crate::num::elementary::lanes::{estimates, of_narrow, two};
use crate::simd::{LaneCount, Simd, SupportedLaneCount};

ghost {
  from Rattle.core.specs.Numbers.Elementary.Lanes use AllNear, AllSame, BothNear, BothSame, Format
};

/// Each lane gets what the function of one float gives, but for a NaN's bits. Lanes of `f64` go one at a time.
pub trait Elementary {
    ghost format: { Format };
    ghost lanes: { Self → List specs.simd.Float };

    fn exp_m1(self) -> Self
        ensures near { AllNear format specs.elementary.exp_m1 (lanes self) (lanes result) }
        ensures same { AllSame format specs.exp_model.exp_m1 (lanes self) (lanes result) };

    fn sinh(self) -> Self
        ensures near { AllNear format specs.elementary.sinh (lanes self) (lanes result) }
        ensures same { AllSame format specs.exp_model.sinh (lanes self) (lanes result) };

    fn cosh(self) -> Self
        ensures near { AllNear format specs.elementary.cosh (lanes self) (lanes result) }
        ensures same { AllSame format specs.exp_model.cosh (lanes self) (lanes result) };

    fn tanh(self) -> Self
        ensures near { AllNear format specs.elementary.tanh (lanes self) (lanes result) }
        ensures same { AllSame format specs.exp_model.tanh (lanes self) (lanes result) };

    fn ln_1p(self) -> Self
        ensures near { AllNear format specs.elementary.ln_1p (lanes self) (lanes result) }
        ensures same { AllSame format specs.log_model.ln_1p (lanes self) (lanes result) };

    fn asinh(self) -> Self
        ensures near { AllNear format specs.elementary.asinh (lanes self) (lanes result) }
        ensures same { AllSame format specs.log_model.asinh (lanes self) (lanes result) };

    fn acosh(self) -> Self
        ensures near { AllNear format specs.elementary.acosh (lanes self) (lanes result) }
        ensures same { AllSame format specs.log_model.acosh (lanes self) (lanes result) };

    fn atanh(self) -> Self
        ensures near { AllNear format specs.elementary.atanh (lanes self) (lanes result) }
        ensures same { AllSame format specs.log_model.atanh (lanes self) (lanes result) };

    fn cbrt(self) -> Self
        ensures near { AllNear format specs.elementary.cbrt (lanes self) (lanes result) }
        ensures same { AllSame format specs.power_model.cbrt (lanes self) (lanes result) };

    fn tan(self) -> Self
        ensures near { AllNear format specs.elementary.tan (lanes self) (lanes result) }
        ensures same { AllSame format specs.trig_model.tan (lanes self) (lanes result) };

    fn asin(self) -> Self
        ensures near { AllNear format specs.elementary.asin (lanes self) (lanes result) }
        ensures same { AllSame format specs.arc_model.asin (lanes self) (lanes result) };

    fn acos(self) -> Self
        ensures near { AllNear format specs.elementary.acos (lanes self) (lanes result) }
        ensures same { AllSame format specs.arc_model.acos (lanes self) (lanes result) };

    fn atan(self) -> Self
        ensures near { AllNear format specs.elementary.atan (lanes self) (lanes result) }
        ensures same { AllSame format specs.arc_model.atan (lanes self) (lanes result) };

    fn powf(self, other: Self) -> Self
        ensures near { BothNear format specs.elementary.powf (lanes self) (lanes other) (lanes result) }
        ensures same { BothSame format specs.power_model.powf (lanes self) (lanes other) (lanes result) };

    fn hypot(self, other: Self) -> Self
        ensures near { BothNear format specs.elementary.hypot (lanes self) (lanes other) (lanes result) }
        ensures same { BothSame format specs.power_model.hypot (lanes self) (lanes other) (lanes result) };

    fn atan2(self, other: Self) -> Self
        ensures near { BothNear format specs.elementary.atan2 (lanes self) (lanes other) (lanes result) }
        ensures same { BothSame format specs.arc_model.atan2 (lanes self) (lanes other) (lanes result) };
}

macro_rules! methods {
    ($($one:ident $One:ident),*; $($two:ident $Two:ident),*) => {
        impl<const N: usize> Elementary for Simd<f32, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost format = { specs.lanes.binary32 };
            ghost lanes = { λ vector. vector };

            $(
                #[inline(always)]
                fn $one(self) -> Self {
                    of_narrow::<estimates::$One, N>(self)
                }
            )*

            $(
                #[inline(always)]
                fn $two(self, other: Self) -> Self {
                    two::of_narrow::<two::$Two, N>(self, other)
                }
            )*
        }

        impl<const N: usize> Elementary for Simd<f64, N>
        where
            LaneCount<N>: SupportedLaneCount,
        {
            ghost format = { specs.lanes.binary64 };
            ghost lanes = { λ vector. vector };

            $(
                #[inline(always)]
                fn $one(self) -> Self {
                    estimates::of_wide::<estimates::$One, N>(self)
                }
            )*

            $(
                #[inline(always)]
                fn $two(self, other: Self) -> Self {
                    two::of_wide::<two::$Two, N>(self, other)
                }
            )*
        }
    };
}

methods! {
    exp_m1 ExpM1, sinh Sinh, cosh Cosh, tanh Tanh, ln_1p Ln1p, asinh Asinh, acosh Acosh, atanh Atanh, cbrt Cbrt,
    tan Tan, asin Asin, acos Acos, atan Atan;
    powf Powf, hypot Hypot, atan2 Atan2
}
