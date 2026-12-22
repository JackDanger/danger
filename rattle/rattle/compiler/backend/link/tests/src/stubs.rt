// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What code looks like in an executable that is too large for 32-bit distances.

use crate::programs::{define, link_on, object_of, returns, symbol};
use crate::reader::{number, range, section, section_header};
use object::{Code, Contents, Field, Relocation};

const TEXT: usize = 8;

const BSS: usize = 10;

const R12: u8 = 12;

/// The code refers to a function after it, and to a static after this many zeros.
fn executable(zeros: u64) -> Vec<u8> {
    let bytes = vec![
        0xE8, 0, 0, 0, 0, // call next
        0x4C, 0x8D, 0x25, 0, 0, 0, 0, // lea r12, next
        0xE9, 0, 0, 0, 0, // jmp last
        0x4C, 0x8D, 0x25, 0, 0, 0, 0, // lea r12, last
    ];
    let relocations = vec![
        Relocation::new(1, Field::Near, symbol("next")),
        Relocation::new(5, Field::Address(R12), symbol("next")),
        Relocation::new(13, Field::Near, symbol("last")),
        Relocation::new(17, Field::Address(R12), symbol("last")),
    ];
    let code = Code::checked(&bytes, relocations).expect("the relocations are inside");

    let definitions = vec![
        define("first", Contents::Code(code)),
        define("next", returns()),
        define("zeros", Contents::Zeroed(zeros, 1)),
        define("last", Contents::Zeroed(1, 1)),
    ];
    link_on(1, vec![object_of(definitions)]).expect("the program links")
}

fn address(file: &[u8], section: usize) -> usize {
    number(&section_header(file, section), 16, 8)
}

/// The address that the stub at this offset computes, if it is ahead.
fn target(file: &[u8], stub: usize) -> usize {
    let code = range(&section(file, TEXT), stub, 27);
    let nearby = address(file, TEXT).wrapping_add(stub).wrapping_add(7);

    nearby
        .wrapping_add(number(&code, 3, 4))
        .wrapping_add(number(&code, 17, 4).wrapping_mul(1 << 31))
}

#[test]
fn a_small_executable_has_no_stubs() {
    let text = section(&executable(1 << 30), TEXT);
    let expected: &[u8] = &[
        0xE8, 27, 0, 0, 0, // call next
        0x4C, 0x8D, 0x25, 20, 0, 0, 0, // lea r12, next
        0xE9, 0xEF, 0x1F, 0, 0x40, // jmp last
        0x4C, 0x8D, 0x25, 0xE8, 0x1F, 0, 0x40, // lea r12, last
        0xCC,
    ];
    assert_eq!(range(&text, 0, 25), expected);
}

#[test]
fn only_a_reference_that_is_too_far_uses_its_stub() {
    let file = executable(1 << 39);
    let text = section(&file, TEXT);
    let expected: &[u8] = &[
        0xE8, 155, 0, 0, 0, // call next
        0x4C, 0x8D, 0x25, 148, 0, 0, 0, // lea r12, next
        0xE9, 68, 0, 0, 0, // jmp to the third stub
        0xE9, 92, 0, 0, 0, 0, 0, // jmp to the fourth stub
    ];
    assert_eq!(range(&text, 0, 24), expected);

    let last = address(&file, BSS).wrapping_add(1 << 39);
    assert_eq!(target(&file, 85), last);
    assert_eq!(target(&file, 114), last);

    // `jmp rax`, then `lea r12`, and at the end a jump back to offset 24.
    assert_eq!(range(&text, 112, 5), [0xFF, 0xE0, 0x4C, 0x8D, 0x25]);
    assert_eq!(range(&text, 141, 5), [0xE9, 0x86, 0xFF, 0xFF, 0xFF]);
}
