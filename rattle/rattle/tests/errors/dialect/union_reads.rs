// Copyright 2026 Jack Danger
// SPDX-License-Identifier: Apache-2.0

#[derive(Clone, Copy)]
union Kept {
    small: u8,
    large: u32,
}

fn main() {
    let mut kept = Kept { large: 1 };
    kept.large = 2;
    let read = kept.large;
    let both = Kept { small: 1, large: 2 };
    let raw = &raw const kept.small;
    let Kept { small } = kept;
    let Kept { large: _ } = kept;
    let Kept { small: _, large: _ } = kept;
    let Kept { .. } = kept;
    let _ = (read, both, raw, small);
}
