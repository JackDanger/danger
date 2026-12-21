// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Just enough of an ELF reader.

pub fn section_header(file: &[u8], index: usize) -> Vec<u8> {
    let table = number(file, 40, 8);
    range(file, table.saturating_add(index.saturating_mul(64)), 64)
}

pub fn section(file: &[u8], index: usize) -> Vec<u8> {
    let header = section_header(file, index);
    range(file, number(&header, 24, 8), number(&header, 32, 8))
}

pub fn section_name(file: &[u8], index: usize) -> String {
    let names = section(file, number(file, 62, 2));
    string(&names, number(&section_header(file, index), 0, 4))
}

/// The alignment of the first loaded segment.
pub fn load_alignment(file: &[u8]) -> usize {
    number(file, 64 + 56 + 48, 8)
}

pub fn range(bytes: &[u8], start: usize, len: usize) -> Vec<u8> {
    let end = start.saturating_add(len);
    bytes.get(start..end).expect("the range is inside").to_vec()
}

/// A little-endian number.
pub fn number(bytes: &[u8], start: usize, len: usize) -> usize {
    let mut value = 0usize;
    for byte in range(bytes, start, len).iter().rev() {
        value = value.wrapping_mul(256) | *byte as usize;
    }
    value
}

pub fn string(table: &[u8], start: usize) -> String {
    let mut text = String::new();
    for byte in table.get(start..).expect("the name is inside") {
        if *byte == 0 {
            break;
        }
        text.push(*byte as char);
    }
    text
}
