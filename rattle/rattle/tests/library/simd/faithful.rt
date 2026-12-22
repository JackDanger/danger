// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each `_faithful` method gives the scalar's result or its neighbor, and the same at any number of lanes.

#![dialect(Rust)]

use std::hint::black_box;
use std::simd::Simd;

/// The ends of each range, angles next to a zero, and sizes at which a product underflows.
const EDGES: [f64; 22] = [
    0.0,
    5e-324,
    1e-160,
    1e-45,
    1e-20,
    0.25,
    0.7071067811865476,
    1.0,
    1.4142135623730951,
    1.5707963267948966,
    3.141592653589793,
    45.553093477052,
    86.5,
    125.0,
    252.89820861816406,
    707.0,
    1021.0,
    32768.0,
    1e9,
    3e38,
    f64::INFINITY,
    f64::NAN,
];

macro_rules! checks {
    ($($name:ident: $T:ident $N:literal;)*) => {$(
        fn $name() {
            let mut arguments: Vec<$T> = (1..=104).map(|it| it as $T * 0.0997).collect();
            for edge in EDGES {
                let x = edge as $T;
                arguments.extend([x, -x, x * (1.0 + $T::EPSILON), x * (1.0 - $T::EPSILON)]);
            }

            for lanes in arguments.windows($N).step_by($N / 2) {
                let x = black_box(Simd::<$T, $N>::from_slice(lanes));
                near! { x: exp_faithful exp, exp2_faithful exp2, ln_faithful ln, log2_faithful log2 }
                near! { x: log10_faithful log10, sin_faithful sin, cos_faithful cos, tanh_faithful tanh }

                for y in [x.reverse(), Simd::splat(-2.2), Simd::splat(240.0)] {
                    let found = x.powf_faithful(y);
                    for lane in 0..$N {
                        let alone = Simd::from_array([x[lane]]).powf_faithful(Simd::from_array([y[lane]]))[0];
                        agree!(found[lane], alone, x[lane].powf(y[lane]));
                    }
                }
            }

            // A value that is a float comes out exactly.
            let all = |x: $T| black_box(Simd::<$T, $N>::splat(x));
            assert!(all(0.0).exp_faithful() == all(1.0) && all(0.0).cos_faithful() == all(1.0));
            assert!(all(10.0).exp2_faithful() == all(1024.0) && all(0.125).log2_faithful() == all(-3.0));
            assert!(all(1000.0).log10_faithful() == all(3.0) && all(9.0).powf_faithful(all(1.5)) == all(27.0));

            // The contract would also allow the float below 1.
            assert!(all(19.5).tanh_faithful() == all(1.0) && all(-1e30).tanh_faithful() == all(-1.0));
        }
    )*};
}

macro_rules! near {
    ($x:ident: $($method:ident $scalar:ident),*) => {$(
        for (x, found) in $x.to_array().into_iter().zip($x.$method().to_array()) {
            agree!(found, Simd::from_array([x]).$method()[0], x.$scalar());
        }
    )*};
}

macro_rules! agree {
    ($found:expr, $alone:expr, $scalar:expr) => {
        let (found, alone, scalar) = ($found, $alone, $scalar);
        if scalar.is_nan() {
            assert!(found.is_nan() && alone.is_nan());
        } else {
            assert!(found.to_bits().abs_diff(scalar.to_bits()) <= 1 && found.to_bits() == alone.to_bits());
        }
    };
}

checks! {
    singles: f32 8;
    most_singles: f32 64;
    doubles: f64 4;
}

fn main() {
    singles();
    most_singles();
    doubles();
}
