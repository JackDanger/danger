// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 25

const SQUARES: &[u8; 8] = &{
    let (mut all, mut index) = ([0; 8], 0);
    while index < 8 {
        all[index] = (index * index) as u8;
        index += 1;
    }
    all
};

fn main() -> u8 {
    let (first, second) = (SQUARES, SQUARES);
    first[3] + second[4]
}
