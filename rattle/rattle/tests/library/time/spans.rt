// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

use std::sync::Mutex;
use std::time::Duration;

const SHORT: Duration = Duration::from_millis(1_500);
const LONG: Duration = Duration::new(3, 2_500_000_000);

/// This crate has no proofs, and needs none for these first values.
static BUDGET: (Duration, Mutex<Duration>) = (LONG, Mutex::new(Duration::ZERO));

fn is_spent() -> bool {
    BUDGET.0 <= *BUDGET.1.lock().unwrap()
}

fn main() {
    println!("{SHORT:?} {LONG:?} {:?} {:?} {:?}", Duration::ZERO, Duration::MAX, Duration::from_nanos(1_234));
    println!("{SHORT:.0?} {:.0?} {:.0?} {SHORT:*^+12.3?}", Duration::from_micros(2_500), Duration::MAX);
    println!("{} {} {}", LONG.as_millis(), Duration::MAX.as_nanos(), LONG.subsec_micros());

    let mut total = LONG - SHORT + SHORT * 3;
    total /= 7;
    println!("{total:?} {:?} {}", [SHORT, LONG].iter().sum::<Duration>(), SHORT < LONG);
    println!("{:?} {:?} {:?}", Duration::MAX.checked_add(SHORT), SHORT.saturating_sub(LONG), SHORT.abs_diff(LONG));

    for secs in [2.7, 1.0 / 1024.0, 0.999_999_999_9, 1e19, 1e20, -1.0] {
        match Duration::try_from_secs_f64(secs) {
            Ok(duration) => println!("{duration:?} {}", duration.as_secs_f64()),
            Err(error) => println!("{error}"),
        }
    }
}
