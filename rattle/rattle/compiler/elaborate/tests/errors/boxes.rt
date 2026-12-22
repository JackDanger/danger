// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// A function is refused exactly if its name starts with `bad`.

type Pair = Box<(Box<u8>, u8)>;

fn bad_raw_pointer(pair: Pair) -> u8 {
    let raw = &raw const pair.1;
    drop(pair.0);
    unsafe { *raw }
}

fn bad_old_value(mut pair: Pair, next: fn(u8) -> Pair) {
    drop(pair.0);
    loop {
        pair = next(pair.1);
    }
}

fn bad_borrowed(mut pair: Pair, other: Pair) -> u8 {
    drop(pair.0);
    let rest = &pair.1;
    pair = other;
    *rest
}

fn only_a_bound(mut bytes: [u8; 1]) -> u8 {
    let lent = &mut bytes;
    let _ = bytes[0];
    lent[0]
}

fn bad_moved_array(boxes: [Box<u8>; 1]) {
    drop(boxes);
    let _ = boxes[0];
}
