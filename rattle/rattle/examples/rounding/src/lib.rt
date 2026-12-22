// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Elementary functions that give the nearest `f32`.
//!
//! Each is core's method, with a new result at the few arguments where that misses.

#![total]

/// As a call, it keeps `mend` a branch, which its caller needn't wait for.
#[cold]
#[inline(never)]
fn listed(bits: u32) -> f32
    ensures { result ≡ specs.listed bits }
{
    f32::from_bits(bits)
}

/// `near`, unless the argument has the bits `at`.
#[inline(always)]
fn mend(x: f32, near: f32, at: u32, nearest: u32) -> f32
    ensures { result ≡ specs.mend x near at nearest }
{
    if x.to_bits() == at {
        listed(nearest)
    } else {
        near
    }
}

#[inline]
pub fn exp(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.exp x) result }
{
    x.exp()
}

#[inline]
pub fn exp2(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.exp2 x) result }
{
    let y = x.exp2();
    let y = mend(x, y, 0x3b42_9d37, 0x3f80_4385);
    mend(x, y, 0xbcf3_a937, 0x3f7a_c6b1)
}

#[inline]
pub fn exp_m1(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.exp_m1 x) result }
{
    x.exp_m1()
}

#[inline]
pub fn ln(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.ln x) result }
{
    let y = x.ln();
    let y = mend(x, y, 0x3c41_3d3a, 0xc08e_158f);
    let y = mend(x, y, 0x4117_8feb, 0x400f_e5e7);
    let y = mend(x, y, 0x4c5d_65a5, 0x418f_034b);
    let y = mend(x, y, 0x65d8_90d3, 0x4254_d1f9);
    mend(x, y, 0x6f31_a8ec, 0x4284_5a89)
}

#[inline]
pub fn log2(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.log2 x) result }
{
    x.log2()
}

#[inline]
pub fn log10(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.log10 x) result }
{
    let y = x.log10();
    mend(x, y, 0x0efe_ee7a, 0xc1e9_9d23)
}

#[inline]
pub fn ln_1p(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.ln_1p x) result }
{
    let y = x.ln_1p();
    let y = mend(x, y, 0x3540_0003, 0x353f_ffff);
    let y = mend(x, y, 0x3710_001b, 0x370f_fff3);
    let y = mend(x, y, 0x3efd_81ad, 0x3ecd_eee1);
    let y = mend(x, y, 0x4107_8feb, 0x400f_e5e7);
    let y = mend(x, y, 0x65d8_90d3, 0x4254_d1f9);
    let y = mend(x, y, 0x6f31_a8ec, 0x4284_5a89);
    let y = mend(x, y, 0xb53f_fffd, 0xb540_0001);
    let y = mend(x, y, 0xb70f_ffe5, 0xb710_000d);
    mend(x, y, 0xbb0e_c8c4, 0xbb0e_f0a5)
}

#[inline]
pub fn sinh(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.sinh x) result }
{
    let y = x.sinh();
    let y = mend(x, y, 0x3a12_85ff, 0x3a12_85ff);
    mend(x, y, 0xba12_85ff, 0xba12_85ff)
}

#[inline]
pub fn cosh(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.cosh x) result }
{
    x.cosh()
}

#[inline]
pub fn tanh(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.tanh x) result }
{
    x.tanh()
}

#[inline]
pub fn asinh(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.asinh x) result }
{
    let y = x.asinh();
    let y = mend(x, y, 0x4bdd_65a5, 0x418f_034b);
    let y = mend(x, y, 0x6558_90d3, 0x4254_d1f9);
    let y = mend(x, y, 0x6eb1_a8ec, 0x4284_5a89);
    let y = mend(x, y, 0xcbdd_65a5, 0xc18f_034b);
    let y = mend(x, y, 0xe558_90d3, 0xc254_d1f9);
    mend(x, y, 0xeeb1_a8ec, 0xc284_5a89)
}

#[inline]
pub fn acosh(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.acosh x) result }
{
    let y = x.acosh();
    let y = mend(x, y, 0x6558_90d3, 0x4254_d1f9);
    mend(x, y, 0x6eb1_a8ec, 0x4284_5a89)
}

#[inline]
pub fn atanh(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.atanh x) result }
{
    x.atanh()
}

#[inline]
pub fn asin(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.asin x) result }
{
    x.asin()
}

#[inline]
pub fn acos(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.acos x) result }
{
    let y = x.acos();
    let y = mend(x, y, 0x3288_85a3, 0x3fc9_0fdb);
    mend(x, y, 0x3982_6222, 0x3fc9_07b5)
}

#[inline]
pub fn atan(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.atan x) result }
{
    let y = x.atan();
    let y = mend(x, y, 0x3d8d_6b23, 0x3d8d_31c3);
    mend(x, y, 0xbd8d_6b23, 0xbd8d_31c3)
}

#[inline]
pub fn cbrt(x: f32) -> f32
    ensures { specs.Nearest (specs.elementary.cbrt x) result }
{
    x.cbrt()
}

#[inline]
pub fn sin(x: f32) -> f32
    requires { specs.IsSmallAngle x }
    ensures { specs.Nearest (specs.elementary.sin x) result }
{
    x.sin()
}

#[inline]
pub fn cos(x: f32) -> f32
    requires { specs.IsSmallAngle x }
    ensures { specs.Nearest (specs.elementary.cos x) result }
{
    x.cos()
}

#[inline]
pub fn tan(x: f32) -> f32
    requires { specs.IsSmallAngle x }
    ensures { specs.Nearest (specs.elementary.tan x) result }
{
    x.tan()
}
