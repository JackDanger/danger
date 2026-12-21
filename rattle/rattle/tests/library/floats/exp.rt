// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

/// A NaN may have any bits.
fn show(double: f64, single: f32) {
    if double.is_nan() && single.is_nan() {
        print!("NaN ");
    } else {
        print!("{:x}/{:x} ", double.to_bits(), single.to_bits());
    }
}

const SPECIAL: [f64; 7] = [0.0, -0.0, 1.0, -1.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN];

macro_rules! one {
    ($name:ident: $($x:expr),*) => {
        for x in SPECIAL.into_iter().chain([$($x),*]) {
            show(x.$name(), (x as f32).$name());
        }
        println!();
    };
}

macro_rules! two {
    ($name:ident: $(($x:expr, $y:expr)),*) => {
        for x in SPECIAL {
            for y in SPECIAL.into_iter().chain([0.5, -2.0, 3.0, -3.0]) {
                show(x.$name(y), (x as f32).$name(y as f32));
            }
            println!();
        }
        for (x, y) in [$(($x, $y)),*] {
            show(f64::$name(x, y), f32::$name(x as f32, y as f32));
        }
        println!();
    };
}

fn main() {
    one!(exp: 1.0, -1.0, 0.001, 709.5, -700.0);
    one!(exp2: 0.5, 10.0, -1074.0, 1023.5);
    one!(exp_m1: 1e-10, 0.3, -2.0, 50.0);
    one!(ln: 2.0, 0.999, 1e-310, 1e300);
    one!(log2: 3.0, 0.7, 1024.0);
    one!(log10: 2.0, 1000.0, 1e-5);
    one!(ln_1p: 1e-10, 0.4, -0.9, 1e20);
    one!(cbrt: 2.0, -27.0, 1e-310);
    one!(sinh: 1e-5, 1.0, -710.0);
    one!(cosh: 0.1, -3.0, 710.0);
    one!(tanh: 1e-5, 0.5, -19.0);
    one!(asinh: 1e-5, -2.0, 1e300);
    one!(acosh: 1.0000001, 2.0, 1e300);
    one!(atanh: 1e-5, 0.5, -0.9999999951270759);
    two!(powf: (2.0, 0.5), (-2.0, 0.5), (-3.0, 5.0), (10.0, -5.0), (1.25, 3000.0), (2.0, -1074.0), (2.0, 1024.0));
    two!(hypot: (3.0, -4.0), (1e300, 1e300), (3e-320, 4e-320), (1.0, 1e-9), (0.1, 0.2));

    show(8f64.log(2.0), 8f32.log(2.0));
    for exponent in [0, 1, 7, -2, i32::MAX, i32::MIN] {
        show((-1.5f64).powi(exponent), (-1.5f32).powi(exponent));
    }
    println!();
}
