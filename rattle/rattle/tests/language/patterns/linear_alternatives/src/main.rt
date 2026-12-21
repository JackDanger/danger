// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `|` that binds is tested once, even where its pattern uses a linear value up. So it leaves no goal.

struct Entry {
    row: (u8, u8, u8),
}

enum Slot {
    Full((u8, u8, u8)),
    Empty,
}

fn in_an_arm(entry: Entry) -> u8 {
    match entry {
        Entry {
            row: (1, it, _) | (_, 9, it),
        } => it,
        Entry { row: _ } => 0,
    }
}

fn in_a_let(entry: Entry) -> u8 {
    let Entry {
        row: (1, it, _) | (_, _, it),
    } = entry;
    it
}

fn in_a_variant(slot: Slot) -> u8 {
    match slot {
        Slot::Full((1, it, _) | (_, 9, it)) => it,
        Slot::Full(_) => 1,
        Slot::Empty => 0,
    }
}

fn in_a_condition(slot: Slot) -> u8 {
    if let Slot::Full((1, it, _) | (_, _, it)) = slot {
        it
    } else {
        0
    }
}

fn check(holds: bool) {
    if !holds {
        abort();
    }
}

fn main() {
    check(in_an_arm(Entry { row: (1, 2, 3) }) == 2);
    check(in_an_arm(Entry { row: (2, 9, 3) }) == 3);
    check(in_an_arm(Entry { row: (2, 2, 3) }) == 0);
    check(in_a_let(Entry { row: (2, 4, 5) }) == 5);
    check(in_a_variant(Slot::Full((2, 9, 6))) == 6);
    check(in_a_variant(Slot::Full((2, 2, 6))) == 1);
    check(in_a_condition(Slot::Full((1, 7, 8))) == 7);
    check(in_a_condition(Slot::Full((2, 7, 8))) == 8);
    check(in_a_condition(Slot::Empty) == 0);
}
