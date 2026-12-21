// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

type Seventeen = (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8);

type EndsInPair = (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, (u8, u8));

fn other_length(all: EndsInPair) -> (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) {
    all
}

fn no_such_field(all: Seventeen) -> u8 {
    all.17
}

fn too_few(all: Seventeen) {
    let (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _) = all;
}

fn last_is_generic<T>(last: T) -> (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, T) {
    (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, (last,))
}

struct Linear;

fn not_clone(all: (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, Linear)) -> Linear {
    Clone::clone(&all).17
}

unsafe fn risky(_a0: u8, _a1: u8, _a2: u8, _a3: u8, _a4: u8, _a5: u8, _a6: u8, _a7: u8, _a8: u8, _a9: u8, _a10: u8, _a11: u8, _a12: u8, _a13: u8, _a14: u8, _a15: u8, _a16: u8) {}

fn stays_unsafe() {
    let named = risky;
    named(0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16);
}

fn other_parameters(f: fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, (u8, u8))) -> fn(u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) {
    f
}
