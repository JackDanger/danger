// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 59

#![dialect(Rust)]

const TABLE: [u8; 3] = [10, 20, 30];

fn is_hex(text: &[u8]) -> bool {
    matches!(
        text,
        [
            b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F',
            b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F',
            b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F',
            b'0'..=b'9' | b'a'..=b'f' | b'A'..=b'F',
        ]
    )
}

fn moved(pair: (Option<u8>, Option<Box<u8>>)) -> u8 {
    match pair {
        (None | Some(1 | 2), Some(it)) => *it,
        _ => 0,
    }
}

fn main() -> u8 {
    let mut sum = is_hex(b"1aF9") as u8 + 100 * is_hex(b"12ag") as u8;
    sum += moved((Some(2), Some(Box::new(2)))) + moved((None, Some(Box::new(4))));
    sum += moved((Some(3), Some(Box::new(100))));
    for _ in 0..2 {
        let own = &mut TABLE[0];
        *own += 1;
        sum += *own;
    }
    sum + TABLE[2]
}
