// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tag that was just set and is tested again leads where it should, whatever the backend knows.

#[derive(Clone, Copy)]
enum Step {
    Skip,
    Add(u32),
    Twice(u32, u8),
    Stop,
}

fn step(x: u32) -> Step {
    if x % 7 == 0 {
        Step::Skip
    } else if x % 5 == 0 {
        Step::Twice(x, (x % 3) as u8)
    } else if x > 90 {
        Step::Stop
    } else {
        Step::Add(x ^ 3)
    }
}

/// Each arm leaves in its own way: on, back to the head, or out.
fn walk(start: u32) -> u32 {
    let (mut x, mut sum) = (start, 0u32);
    loop {
        x += 1;
        match step(x) {
            Step::Skip => continue,
            Step::Add(more) => sum += more,
            Step::Twice(more, extra) => sum += 2 * more + extra as u32,
            Step::Stop => break,
        }
        sum ^= x;
    }
    sum
}

fn narrow(x: u64) -> Result<u8, i16> {
    let word = u32::try_from(x).map_err(|_| -1i16)?;
    let half = u16::try_from(word).map_err(|_| -2i16)?;
    half.checked_sub(40)
        .and_then(|rest| u8::try_from(rest).ok())
        .ok_or((half / 2) as i16)
}

fn nested(x: u8) -> u32 {
    let outer = if x & 1 == 0 {
        Some(x.checked_sub(100))
    } else {
        None
    };
    match outer {
        Some(Some(rest)) => rest as u32,
        Some(None) => 1000 + x as u32,
        None => 2000,
    }
}

/// The flag is tested twice, and is read after both tests.
fn flags(x: u32) -> u32 {
    let is_small = if x < 10 { true } else { x % 9 == 0 };
    let first = if is_small { x + 1 } else { x * 2 };
    let second = if is_small { 5 } else { first / 3 };
    first + second + is_small as u32
}

/// A value from before the loop is read in each round.
fn kept(limit: u32) -> u32 {
    let bound = if limit > 4 { Some(limit * 3) } else { None };
    let mut sum = 0;
    for round in 0..6 {
        sum += bound.map_or(round, |it| it + round);
    }
    sum
}

fn main() {
    for start in [0, 6, 34, 89, 90, 97] {
        print!("{} ", walk(start));
    }
    println!();
    for x in [
        0,
        39,
        40,
        295,
        296,
        65535,
        65536,
        u32::MAX as u64,
        1 << 32,
        u64::MAX,
    ] {
        match narrow(x) {
            Ok(byte) => print!("ok {byte} "),
            Err(code) => print!("err {code} "),
        }
    }
    println!();
    for x in [0, 1, 98, 99, 100, 254, 255] {
        print!("{} ", nested(x));
    }
    println!();
    for x in [0, 9, 10, 18, 19, 1000] {
        print!("{} {} ", flags(x), kept(x));
    }
    println!();
    let (low, high) = ([1u32, 2, 3], [10u32, 20]);
    for skip in 0..6 {
        let sum: u32 = low.iter().chain(high.iter()).skip(skip).step_by(2).sum();
        print!("{sum} ");
    }
    println!();
}
