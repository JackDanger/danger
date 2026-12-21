// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

static EVERY_BYTE: &[u8; 256] = include_bytes!("data/every_byte.bin");
const EMPTY: &[u8] = include_bytes!("data/empty.bin");

fn checksum(bytes: &[u8]) -> u32 {
    bytes.iter().fold(0u32, |sum, byte| sum.wrapping_mul(31).wrapping_add(*byte as u32))
}

fn main() {
    let source = include_bytes!("main.rs");
    let text = include_str!("main.rs");
    println!("{} {} {}", EVERY_BYTE.len(), EVERY_BYTE[0], EVERY_BYTE[255]);
    println!("{}", checksum(EVERY_BYTE));
    println!("{}", EVERY_BYTE.iter().enumerate().all(|(index, byte)| index == *byte as usize));
    println!("{}", EMPTY.is_empty());
    println!("{}", source == text.as_bytes());
    println!("{}", &source[..2] == b"//");
}
