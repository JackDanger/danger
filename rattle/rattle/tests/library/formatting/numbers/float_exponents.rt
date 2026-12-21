// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    // Ties, values beside them, carries, and the ends of the range.
    for x in [2.5, 3.5, 0.125, 0.375, 1250.0, 1350.0, 9.5, 9.995, 99.5, 1e22, 1e23, 2.5e40, 0.15, 5e-324, f64::MAX] {
        println!("{x:.0e} {x:.1e} {x:.2E} {x:.15e} {x:.16e}");
    }
    println!("{:.1e} {:.0e} {:.7e} {:10.2e}", 0.0, -4.5f32, f32::MIN_POSITIVE, 1e40);
}
