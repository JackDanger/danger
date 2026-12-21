// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    // Ties, carries and zeros.
    for x in [0.0, 0.5, 1.5, 2.5, 0.125, 0.375, 9.995, 99.5, 1e-30] {
        println!("{x:.0} {x:.2} {x:.0e} {x:.1e} {:.30E}", x as f32);
    }

    // On either side of the most digits that a word holds.
    for x in [8.1, 0.1, 1e23, 2.5e21, 1e300, 1e-300, 5e-324, f64::MAX] {
        println!("{x:.0e} {x:.17e} {x:.18e} {x:.19e} {x:.40e}");
    }

    // Ties past a word, and the float with the most digits.
    let unit = 1.0 / (1u64 << 60) as f64;
    println!("{:.59} {:.59}", unit, 3.0 * unit);
    println!("{:.770e}", f64::from_bits(0x1f_ffff_ffff_ffff));
    println!("{:.1}", f64::MAX);
}
