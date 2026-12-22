// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Each of these is a mistake.

#[derive(Clone, Copy, PartialEq, Eq)]
struct Real(f64);

#[derive(Clone, Copy)]
struct Opaque;

#[derive(Clone, Copy, PartialEq)]
struct Holder(Opaque);

fn reference_and_value(left: &u8, right: u8) -> bool {
    left == right
}

fn unique_and_shared(left: &mut u8, right: &u8) -> bool {
    left < right
}

fn elements_and_reference(left: &[u8], right: &[u8]) -> bool {
    *left == right
}

fn nothing_known() -> bool {
    None == None
}

fn two_element_types(left: [u8; 1], right: &[u16]) -> bool {
    left == right
}

fn text_and_bytes(left: &str, right: [u8; 1]) -> bool {
    left == right
}

fn ordered_across_forms(left: [u8; 1], right: &[u8]) -> bool {
    left < right
}
