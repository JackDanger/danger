// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A value needs only the statics that it reads.

struct Node {
    weight: u32,
    next: &'static Node,
    other_weight: &'static u32,
}

static FIRST: Node = Node {
    weight: 1 + 2,
    next: &SECOND,
    other_weight: &SECOND.weight,
};

static SECOND: Node = Node {
    weight: FIRST.weight * 2,
    next: &FIRST,
    other_weight: &FIRST.weight,
};

const fn pick(reads: bool) -> u32 {
    if reads { *POINTER + 1 } else { 5 }
}

static POINTER: &u32 = &EARLY;
static EARLY: u32 = pick(false);
static LATE: u32 = pick(true);

static SPELLED: usize = initial(spelled());

const fn initial(word: &str) -> usize {
    match word.as_bytes() {
        [first, _rest @ ..] => (*first - b'a') as usize,
        [] => spelled().len(),
    }
}

/// The strings in its lengths have the same id as its own.
const fn spelled() -> &'static str {
    let _: ([u8; 2], [u8; 5]) = ([0; initial("cat")], [0; initial("fox")]);
    "hen"
}

static WIDTH: usize = 3;

fn row() -> [u8; WIDTH] {
    [0; WIDTH]
}

pub fn check() -> bool {
    FIRST.next.next.weight == 3
        && *FIRST.other_weight == 6
        && LATE == 6
        && SPELLED == 7
        && row().len() == 3
}
