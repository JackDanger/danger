// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

fn next(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

/// It checks that the text is read back, and adds it to a sum.
fn add(sum: &mut u64, text: String, reads_back: bool) {
    assert!(reads_back, "{text}");
    for byte in text.bytes() {
        *sum = sum.wrapping_mul(0x100_0000_01b3) ^ byte as u64;
    }
}

fn double(sum: &mut u64, value: f64) {
    let text = format!("{value}");
    let reads_back = value.is_nan() || text.parse::<f64>().map(f64::to_bits) == Ok(value.to_bits());
    add(
        sum,
        format!("{text} {value:?} {value:e} {value:>30}"),
        reads_back,
    );
}

fn single(sum: &mut u64, value: f32) {
    let text = format!("{value}");
    let reads_back = value.is_nan() || text.parse::<f32>().map(f32::to_bits) == Ok(value.to_bits());
    add(
        sum,
        format!("{text} {value:?} {value:E} {value:+}"),
        reads_back,
    );
}

fn main() {
    let (mut state, mut sum) = (0x2545_f491_4f6c_dd1d, 0);
    for _ in 0..3000 {
        let bits = next(&mut state);
        double(&mut sum, f64::from_bits(bits));
        double(&mut sum, (bits % 10_000_000) as f64 / 1000.0);
        double(&mut sum, (bits >> (bits % 64)) as f64);
        single(&mut sum, f32::from_bits(bits as u32));
    }
    println!("any bits {sum:x}");

    for field in 0..2047u64 {
        for fraction in [0, 1, (1 << 52) - 1] {
            double(&mut sum, f64::from_bits(field << 52 | fraction));
        }
    }
    for field in 0..255u32 {
        for fraction in [0, 1, 2, (1 << 23) - 1] {
            single(&mut sum, f32::from_bits(field << 23 | fraction));
        }
    }
    println!("powers of two {sum:x}");

    for power in -330..310 {
        for digit in [1, 5, 9] {
            double(&mut sum, format!("{digit}e{power}").parse().unwrap());
            single(&mut sum, format!("{digit}e{power}").parse().unwrap());
        }
    }
    println!("powers of ten {sum:x}");

    println!("{} {} {} {} {} {}", 0.0, -0.0, 0.1, f64::NAN, f64::NEG_INFINITY, f32::INFINITY);
    println!("{} {} {} {}", 5e-324, 9007199254740993.0, 1e23, 2f32.powi(-44));
    println!("{} {} {}", f32::MAX, f32::MIN_POSITIVE, 0.3f32 as f64);
}
