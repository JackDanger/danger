// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    // Each side of 64 bits.
    for n in [u64::MAX as u128, 1 << 64, u128::MAX] {
        println!("{n} {n:x} {n:X} {n:o} {}", (n as i128).wrapping_neg());
    }
    println!("{} {:x} {}", i64::MIN, i64::MIN, i128::MIN);

    // The ends of the range, exact products, and neighbors that are a tie away.
    for x in [5e-324, f64::MIN_POSITIVE, f64::MAX, 0.5, 0.3, 1e22, 1e23, 9007199254740994.0] {
        println!("{x:e} {:?}", x as f32);
    }

    // Ties, and then products that are too small and too large to estimate.
    println!("{:.0} {:.0} {:.2} {:.2} {:.1}", 0.5, 1.5, 0.125, 0.375, 0.35);
    println!("{:.2} {:.2} {:.25}", 1e-30, 1e22, 0.1);

    println!("{:?} {:?}", "", "plain \"and\"\t\\ é'");
}
