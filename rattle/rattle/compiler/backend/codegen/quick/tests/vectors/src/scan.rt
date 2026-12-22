// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Looks for vector instructions in machine code, in either encoding.

/// An opcode after `0F`, `0F 38` or `0F 3A`.
#[derive(Clone, Copy)]
enum Opcode {
    Short(u8),
    Long(u8),
    Longer(u8),
}

const LOADS: [Opcode; 2] = [Opcode::Short(0x6F), Opcode::Short(0x10)];

const STORES: [Opcode; 2] = [Opcode::Short(0x7F), Opcode::Short(0x11)];

/// A broadcast, or a shuffle of bytes or of larger lanes.
const BROADCASTS: [Opcode; 4] = [
    Opcode::Long(0x78),
    Opcode::Long(0x7A),
    Opcode::Long(0x00),
    Opcode::Short(0x70),
];

const COMPARES: [Opcode; 1] = [Opcode::Short(0x74)];

const SIGNS: [Opcode; 1] = [Opcode::Short(0xD7)];

const SUMS: [Opcode; 1] = [Opcode::Short(0xF6)];

/// Between a general register and a lane.
const HALVES: [Opcode; 2] = [Opcode::Longer(0x16), Opcode::Longer(0x22)];

const MOST_BYTES: usize = 64;

/// Prints whether the code is what a probe should be.
pub fn report(name: &str, code: &[u8]) {
    eprintln!("{} has {} bytes", name, code.len());
    println!("{} loads a vector: {}", name, has_any(code, &LOADS));
    println!("{} broadcasts: {}", name, has_any(code, &BROADCASTS));
    println!("{} compares bytes: {}", name, has_any(code, &COMPARES));
    println!("{} takes signs: {}", name, has_any(code, &SIGNS));
    println!("{} sums bytes: {}", name, has_any(code, &SUMS));
    println!("{} stores a vector: {}", name, has_any(code, &STORES));
    println!("{} moves halves: {}", name, has_any(code, &HALVES));
    println!("{} is short: {}", name, code.len() <= MOST_BYTES);
}

fn has_any(code: &[u8], opcodes: &[Opcode]) -> bool {
    for start in 0..code.len() {
        for &opcode in opcodes {
            if starts_with(&code[start..], opcode) {
                return true;
            }
        }
    }
    false
}

fn starts_with(code: &[u8], opcode: Opcode) -> bool {
    let (map, wanted) = match opcode {
        Opcode::Short(byte) => (1, byte),
        Opcode::Long(byte) => (2, byte),
        Opcode::Longer(byte) => (3, byte),
    };
    if code.len() < 4 {
        return false;
    }
    match code[0] {
        0x0F if map == 1 => code[1] == wanted,
        0x0F if map == 2 => code[1] == 0x38 && code[2] == wanted,
        0x0F => code[1] == 0x3A && code[2] == wanted,
        0xC5 => map == 1 && code[2] == wanted,
        0xC4 => code[1] & 0x1F == map && code[3] == wanted,
        _ => false,
    }
}
