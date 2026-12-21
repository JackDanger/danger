// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn main() {
    for x in [
        0u64,
        1,
        9,
        10,
        15,
        25,
        101,
        125,
        135,
        150,
        1250,
        1251,
        999,
        9995,
        99950,
        1_000_000,
        u64::MAX,
    ] {
        println!("{x:e} {x:E} {x:.0e} {x:.1e} {x:.2e} {x:.5e} [{x:10e}] [{x:<10e}] [{x:010e}] [{x:^+12.1e}]");
    }
    for x in [2500u32, 25_000, 25_001, 995] {
        println!("{x:.0e} {x:.1e} {x:+010.2e}");
    }
    println!("{:.0e} {:.40e} {:.0e} {:.40e}", u128::MAX, u128::MAX, i128::MIN, i128::MIN);
    for x in [-1i8, i8::MIN, -120, i8::MAX] {
        println!("{x:e} {x:.0e} {x:.1E} [{x:08.1e}]");
    }
    println!("{:e} {:e} {:.3e} {:.37e} {:.38e}", u128::MAX, i128::MIN, u128::MAX, u128::MAX, u128::MAX);
    println!("{:.40e} {:e} {:e} {:.1e}", 10u128.pow(38), usize::MAX as u16, -70_000isize, 2_450_000_000u32);
}
