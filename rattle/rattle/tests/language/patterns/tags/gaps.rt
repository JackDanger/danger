// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

#![dialect(Rust)]

// Matches on enums with many variants whose tags don't count up.

#[derive(Clone, Copy, PartialEq, Debug)]
enum Code {
    A = -300,
    B = 7,
    C = 8,
    D = 9,
    E = 10,
    F = 11,
    G = 12,
    H = 1000,
    I = -1,
    J = 30000,
    K = 0,
    L = 5,
}

#[repr(u8)]
enum Packet<T> {
    Empty = 200,
    One(T) = 3,
    Two(T, T) = 90,
    Byte(u8) = 1,
    A = 10,
    B = 20,
    C = 30,
    D = 40,
    E = 50,
    F = 255,
}

#[derive(Clone, Copy)]
enum Plain {
    First,
    Second,
    Third,
}

const CODES: [Code; 12] = [
    Code::A,
    Code::B,
    Code::C,
    Code::D,
    Code::E,
    Code::F,
    Code::G,
    Code::H,
    Code::I,
    Code::J,
    Code::K,
    Code::L,
];

#[inline(never)]
fn position(code: Code) -> u32 {
    match code {
        Code::A => 0,
        Code::B => 1,
        Code::C => 2,
        Code::D => 3,
        Code::E => 4,
        Code::F => 5,
        Code::G => 6,
        Code::H => 7,
        Code::I => 8,
        Code::J => 9,
        Code::K => 10,
        Code::L => 11,
    }
}

#[inline(never)]
fn group(code: &Code) -> char {
    match *code {
        Code::A | Code::I => 'n',
        Code::K => 'z',
        Code::H | Code::J => 'l',
        _ => 's',
    }
}

// Other enums are matched before, around and inside the match.
#[inline(never)]
fn mixed(plain: Plain, code: Code, extra: Option<&Code>) -> u32 {
    let start = match plain {
        Plain::First => 100,
        Plain::Second => 200,
        Plain::Third => 300,
    };
    match plain {
        Plain::Second => match code {
            Code::J => start + 1,
            Code::L => match extra {
                Some(Code::A) => start + 2,
                Some(_) => start + 3,
                None => start + 4,
            },
            _ => start + 5,
        },
        _ => start + position(code),
    }
}

#[inline(never)]
fn weight<T: Copy + Into<u64>>(packet: &Packet<T>) -> u64 {
    match packet {
        Packet::Empty => 0,
        Packet::One(only) => (*only).into(),
        Packet::Two(first, second) => (*first).into() + (*second).into(),
        Packet::Byte(byte) => *byte as u64,
        Packet::A | Packet::F => 1000,
        _ => 2000,
    }
}

#[inline(never)]
fn length(packet: Packet<String>) -> usize {
    match packet {
        Packet::One(only) => only.len(),
        Packet::Two(first, second) => first.len() + second.len(),
        Packet::E => 50,
        _ => 0,
    }
}

fn packets<T: Copy>(first: T, second: T) -> [Packet<T>; 10] {
    [
        Packet::Empty,
        Packet::One(first),
        Packet::Two(first, second),
        Packet::Byte(9),
        Packet::A,
        Packet::B,
        Packet::C,
        Packet::D,
        Packet::E,
        Packet::F,
    ]
}

fn main() {
    println!("{:?}", CODES.map(position));
    println!("{:?}", CODES.map(|code| code as i32));
    println!("{}", CODES.iter().map(group).collect::<String>());
    println!("{:?}", CODES);

    let mut equal = 0;
    for left in CODES {
        for right in CODES {
            if left == right {
                equal += 1 + position(left);
            }
        }
    }
    println!("{equal}");

    for plain in [Plain::First, Plain::Second, Plain::Third] {
        println!("{:?}", CODES.map(|code| mixed(plain, code, None)));
    }
    println!(
        "{} {}",
        mixed(Plain::Second, Code::L, Some(&Code::A)),
        mixed(Plain::Second, Code::L, Some(&Code::K))
    );

    println!("{:?}", packets(4u8, 5).iter().map(weight).collect::<Vec<_>>());
    println!("{:?}", packets(70000u32, 1).iter().map(weight).collect::<Vec<_>>());
    println!(
        "{} {} {} {}",
        length(Packet::One("one".to_string())),
        length(Packet::Two("two".to_string(), "three".to_string())),
        length(Packet::E),
        length(Packet::F)
    );
}
