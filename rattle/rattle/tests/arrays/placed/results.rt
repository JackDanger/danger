// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Large results that are built where the caller wants them, by every way out of a function.

#[derive(Drop)]
struct Record {
    count: u32,
    bytes: [u8; 300],
}

#[derive(Drop)]
struct Pair {
    left: Record,
    right: u64,
}

#[inline(never)]
fn new(count: u32) -> Record {
    Record {
        count,
        bytes: [count as u8; 300],
    }
}

#[inline(never)]
fn many(a: u32, b: u32, c: u32, d: u32, e: u32, f: u32, g: u32, h: u32) -> Record {
    new(a + b + c + d + e + f + g + h)
}

#[inline(never)]
fn touch(record: &mut Record) {
    record.bytes[5] = 77;
}

#[inline(never)]
fn check(fails: bool) -> Result<(), u32> {
    if fails { Err(9) } else { Ok(()) }
}

#[inline(never)]
fn by_calls(choice: u32) -> Record {
    if choice == 0 {
        return new(1);
    }
    if choice == 1 {
        return many(1, 2, 3, 4, 5, 6, 7, 8);
    }
    new(3)
}

#[inline(never)]
fn by_arms(choice: u32) -> Record {
    match choice {
        0 => new(4),
        1 => Record {
            count: 5,
            bytes: [6; 300],
        },
        _ => {
            let mut record = new(7);
            touch(&mut record);
            record
        }
    }
}

#[inline(never)]
fn early_or_late(fails: bool) -> Result<Record, u32> {
    let mut record = new(8);
    check(false)?;
    touch(&mut record);
    check(fails)?;
    Ok(record)
}

#[inline(never)]
fn from_itself(record: Record) -> Record {
    let Record { count, bytes } = record;
    Record {
        count: count + 1,
        bytes,
    }
}

/// The argument may share its place with the result, which is written first.
#[inline(never)]
fn before_reading(old: Record) -> Record {
    let result = if old.count > 1000 { new(0) } else { new(20) };
    println!("{} {}", old.count, old.bytes[299]);
    result
}

#[inline(never)]
fn left_of(pair: Pair) -> Record {
    pair.left
}

#[inline(never)]
fn behind(array: &[u64; 40]) -> [u64; 40] {
    *array
}

#[inline(never)]
fn in_a_loop(turns: u32) -> [u32; 50] {
    let mut turn = 0;
    loop {
        let mut array = [turn; 50];
        array[1] = 100;
        if turn == turns {
            break array;
        }
        turn += 1;
    }
}

fn show(record: &Record) {
    println!("{} {} {}", record.count, record.bytes[5], record.bytes[299]);
}

fn main() {
    for choice in 0..3 {
        show(&by_calls(choice));
        show(&by_arms(choice));
    }
    for fails in [false, true] {
        match early_or_late(fails) {
            Ok(record) => show(&record),
            Err(code) => println!("{code}"),
        }
    }

    let mut record = new(10);
    record = from_itself(record);
    show(&record);
    record = before_reading(record);
    show(&record);
    show(&left_of(Pair {
        left: new(12),
        right: 13,
    }));
    println!("{}", behind(&[14; 40])[39]);
    let array = in_a_loop(2);
    println!("{} {}", array[1], array[49]);
}
