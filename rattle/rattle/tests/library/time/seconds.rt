// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Floats of seconds to and from a `Duration`.

#![dialect(Rust)]

use std::time::Duration;

fn report(label: &str, inputs: &[f64]) {
    print!("{label}:");
    for &input in inputs {
        match Duration::try_from_secs_f64(input) {
            Ok(span) => print!(" {}+{}", span.as_secs(), span.subsec_nanos()),
            Err(reason) => print!(" [{reason}]"),
        }
    }
    println!();
}

/// A positive float between the floats next to it.
fn with_neighbors(middle: f64) -> [f64; 3] {
    [
        f64::from_bits(middle.to_bits() - 1),
        middle,
        f64::from_bits(middle.to_bits() + 1),
    ]
}

fn two_to(exponent: i64) -> f64 {
    f64::from_bits(((1023 + exponent) as u64) << 52)
}

fn edges() {
    report("nothing", &[0.0, -0.0, f64::from_bits(1), 3e-200, 7e-12]);
    report("a tenth", &with_neighbors(1e-10));
    report("a half", &with_neighbors(5e-10));
    report("one and a half", &with_neighbors(1.5e-9));
    report(
        "ties",
        &[
            13.0 / 1024.0,
            15.0 / 1024.0,
            1021.0 / 1024.0,
            1023.0 / 1024.0,
        ],
    );
    report(
        "ties with seconds",
        &[
            6.0 + 9.0 / 1024.0,
            6.0 + 11.0 / 1024.0,
            70_001.0 + 513.0 / 1024.0,
        ],
    );
    report("beside a tie", &with_neighbors(88.0 + 21.0 / 1024.0));
    report("2^-11", &with_neighbors(two_to(-11)));
    report(
        "carries",
        &[0.999_999_999_51, 41.999_999_999_7, 1.0 - f64::EPSILON / 2.0],
    );
    report("no carry", &[0.999_999_999_49, 41.999_999_999_3]);
    report("2^52", &with_neighbors(two_to(52)));
    report("2^64", &with_neighbors(two_to(64)));
    report(
        "refused",
        &[
            -f64::from_bits(1),
            -2e-30,
            f64::NAN,
            f64::INFINITY,
            f64::NEG_INFINITY,
        ],
    );
}

struct Bits(u64);

impl Bits {
    /// The high halves of two steps.
    fn draw(&mut self) -> u64 {
        let mut word = 0;
        for _ in 0..2 {
            self.0 = self
                .0
                .wrapping_mul(0x5DEE_CE66_D1B5_4A33)
                .wrapping_add(0x9F);
            word = word << 32 | self.0 >> 32;
        }
        word
    }
}

/// From 2^-40 up to 2^68. Every other float keeps at most 12 bits of its mantissa, so that ties come up: they are
/// the odd numbers of 1024ths.
fn sweep() {
    let (mut bits, mut digest, mut refused, mut ties) = (Bits(2_718), 0_u64, 0, 0);
    for round in 0..6_000 {
        let exponent = 1023 - 40 + bits.draw() % 108;
        let dropped = if round % 2 == 0 {
            0
        } else {
            40 + bits.draw() % 13
        };
        let input = f64::from_bits(exponent << 52 | bits.draw() >> 12 >> dropped << dropped);
        let (secs, nanos) = match Duration::try_from_secs_f64(input) {
            Ok(span) => (span.as_secs(), span.subsec_nanos()),
            Err(_) => {
                refused += 1;
                (u64::MAX, u32::MAX)
            }
        };
        if (input * 512.0).fract() == 0.5 {
            ties += 1;
        }
        digest = (digest.rotate_left(9) ^ secs)
            .wrapping_mul(1_000_003)
            .wrapping_add(u64::from(nanos));
    }
    println!("sweep: {digest:016x}, {refused} refused, {ties} ties");
}

fn scaling() {
    let lap = Duration::new(83, 407_116_259);
    println!("by f64: {:?} {:?}", lap.mul_f64(0.3), lap.div_f64(0.7));
    println!("by f32: {:?} {:?}", lap.mul_f32(0.3), lap.div_f32(0.7));
    println!("floats: {} {}", lap.as_secs_f64(), lap.as_secs_f32());
    println!("ratio: {}", lap.div_duration_f32(Duration::new(11, 13)));
}

fn sums() {
    let laps =
        vec![Duration::new(2, 640_000_000), Duration::new(0, 359_999_999), Duration::new(9, 3)];
    let total: Duration = laps.iter().sum();
    println!("total: {total:?}");
    println!("past the end: {:?}", Duration::MAX.checked_add(Duration::from_nanos(1)));
    println!("by a carry: {:?}", Duration::new(u64::MAX, 600_000_000).checked_add(Duration::from_millis(400)));
    println!("with a carry: {:?}", laps[0].checked_add(laps[0]));
}

fn main() {
    edges();
    sweep();
    scaling();
    sums();
}
