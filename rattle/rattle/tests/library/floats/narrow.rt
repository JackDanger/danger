// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions of an `f32` at the ends of their short ways.
#![dialect(Rust)]

macro_rules! agree {
    ($x:ident: $($name:ident($($y:expr)?)),*) => {$(
        let (narrow, wide) = ($x.$name($($y)?), ($x as f64).$name($($y)?) as f32);
        assert!(narrow.to_bits() == wide.to_bits() || narrow.is_nan() && wide.is_nan());
    )*};
}

/// Each function gives what that of `f64` does, rounded once more.
fn compare(x: f32) {
    agree!(x: exp(), exp2(), exp_m1(), sinh(), cosh(), tanh());
    agree!(x: ln(), log2(), log10(), ln_1p(), asinh(), acosh(), atanh());
    agree!(x: sin(), cos(), tan(), asin(), acos(), atan(), atan2(-0.75));
    agree!(x: cbrt(), hypot(0.0), hypot(0.75), hypot(1.0 / 0.0));
    agree!(x: powf(2.5), powf(-3.0), powf(2.0), powf(0.0), powf(1e-45), powf(1e8), powf(1.0 / 0.0));

    let (sine, cosine) = x.sin_cos();
    assert!(sine.to_bits() == x.sin().to_bits() || !x.is_finite());
    assert!(cosine.to_bits() == x.cos().to_bits() || !x.is_finite());
}

fn main() {
    let sizes = [
        0.0, 1e-45, 3e-45, 1.1754942e-38, 1.1754944e-38, 1e-30, 1e-19, 3.7252903e-9, 0.001, 0.5,
        1.0, 1.5707964, 3.1415927, 4.712389, 6.2831855, 100.0, 12345.678, 999999940.0, 1e9,
        1000000060.0, 3.4028235e38,
    ];
    for size in sizes {
        for x in [size, -size] {
            let x: f32 = x;
            println!("{:08x} {:08x} {:08x}", x.to_bits(), x.sin().to_bits(), x.cos().to_bits());
            compare(x);
        }
    }
    for size in [
        0.0, 1e-45, 1e-30, 0.0027, 0.5, 1.0, 10.0, 84.99999, 85.0, 88.7, 89.0, 104.0, 122.99999,
        123.0, 150.0,
    ] {
        for x in [size, -size] {
            let x: f32 = x;
            println!("{:08x} {:08x} {:08x}", x.to_bits(), x.exp().to_bits(), x.exp2().to_bits());
            compare(x);
        }
    }
    for size in [
        5.9604645e-8, 0.24999999, 0.25, 0.49999997, 0.78599995, 0.786, 0.99999994, 1.0000001,
        86.99999, 87.0, 106.0, 125.0, 152.0, 1999999.9, 2e6, 252.89821,
    ] {
        compare(size);
        compare(-size);
    }
    for x in [f32::INFINITY, f32::NEG_INFINITY, f32::NAN] {
        compare(x);
        println!("{} {}", x.sin().is_nan(), x.cos().is_nan());
    }
    ties();
}

/// In each of these, the nearest `f64` is halfway between two of `f32`'s numbers.
fn ties() {
    let (x, y): (f32, f32) = (6666935.5, 1825.7787);
    println!("{:08x} {:08x}", x.hypot(y).to_bits(), x.hypot_nearest(y).to_bits());
    for (y, x) in [
        (-1929890.0, 5313167.0),
        (51275.547, -11413377.0),
        (4e-45, 2.0),
    ] {
        let y: f32 = y;
        println!("{:08x} {:08x}", y.atan2(x).to_bits(), y.atan2_nearest(x).to_bits());
    }
}
