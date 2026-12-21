// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Total functions that put an adapter after a filter, or copy inside a slice, with no proof by hand.
#![total]

fn doubled(bytes: &[u8]) -> u16 {
    bytes
        .iter()
        .filter(|byte| **byte > 1)
        .map(|byte| *byte as u16 * 2)
        .fold(0, |so_far, it| so_far | it)
}

fn has_seven(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .filter(|byte| **byte > 1)
        .copied()
        .any(|byte| byte == 7)
}

fn has_clone(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .filter(|byte| **byte > 1)
        .cloned()
        .any(|byte| byte == 7)
}

fn seven_is_second(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .filter(|byte| **byte > 1)
        .enumerate()
        .any(|it| it.0 == 1 && *it.1 == 7)
}

fn starts_small(bytes: &[u8]) -> bool {
    bytes
        .iter()
        .filter(|byte| **byte > 1)
        .take_while(|byte| **byte < 5)
        .all(|byte| *byte == 4)
}

fn by_reference(bytes: &[u8]) -> bool {
    let mut large = bytes.iter().filter(|byte| **byte > 1);
    large.by_ref().inspect(|_| ()).any(|byte| *byte == 4)
}

fn halves(bytes: &[u8]) -> Option<u8> {
    bytes
        .iter()
        .filter_map(|byte| byte.checked_sub(1))
        .map_while(|byte| byte.checked_sub(3))
        .max()
}

fn after_first(bytes: &[u8]) -> u8 {
    let mut seen = 0;
    for byte in bytes.iter().skip(1) {
        seen |= *byte;
    }
    seen
}

fn placed(bytes: &[u8]) -> usize {
    let mut seen = 0;
    for (index, _) in bytes.iter().enumerate().skip(2) {
        seen |= index;
    }
    seen
}

fn before_last(bytes: &[u8]) -> u8 {
    let mut seen = 0;
    for byte in bytes.iter().rev().skip(1) {
        seen |= *byte;
    }
    seen
}

fn later_bytes(text: &str) -> u8 {
    let mut seen = 0;
    for byte in text.bytes().skip(2) {
        seen |= byte;
    }
    seen
}

fn later_chars(text: &str) -> u32 {
    let mut seen = 0;
    for character in text.chars().skip(1) {
        seen |= character as u32;
    }
    seen
}

fn clear_after_first(bytes: &mut [u8]) {
    for byte in bytes.iter_mut().skip(1) {
        *byte = 0;
    }
}

fn has_later_seven(bytes: &[u8]) -> bool {
    bytes.iter().copied().skip(1).any(|byte| byte == 7)
}

fn second_to_last(bytes: &[u8]) -> Option<u8> {
    bytes.iter().rev().map(|byte| *byte).nth(1)
}

fn skips(bytes: &mut [u8]) -> bool {
    let are_right = after_first(bytes) == 7
        && placed(bytes) == 2
        && before_last(bytes) == 4
        && has_later_seven(bytes)
        && matches!(second_to_last(bytes), Some(0))
        && later_bytes("éa") == b'a'
        && later_chars("éa") == 'a' as u32;
    clear_after_first(bytes);
    are_right && after_first(bytes) == 0
}

fn copied_forward(bytes: &mut [u8])
    requires { length bytes.old ≡ 3 }
    ensures { length bytes.new ≡ 3 }
{
    bytes.copy_within(..2, 1);
}

fn main() -> u8 {
    let mut bytes = [4, 0, 7];
    let is_right = doubled(&bytes) == 14
        && has_seven(&bytes)
        && has_clone(&bytes)
        && seven_is_second(&bytes)
        && starts_small(&bytes)
        && by_reference(&bytes)
        && matches!(halves(&bytes), Some(3))
        && skips(&mut [4, 0, 7]);
    copied_forward(&mut bytes);
    if is_right && matches!(bytes, [4, 4, 0]) {
        0
    } else {
        1
    }
}
