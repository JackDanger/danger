// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Const parameters that aren't lengths, and lengths that aren't written out.

#![dialect(Rust)]

struct Clock<const HOURS: u32 = 12>(u32);

impl<const HOURS: u32> Clock<HOURS> {
    fn after(&self, hours: u32) -> u32 {
        (self.0 + hours) % HOURS
    }

    fn in_zone<const OFFSET: i8>(&self) -> i64 {
        self.0 as i64 + offset::<{ OFFSET }>()
    }
}

fn offset<const OFFSET: i8>() -> i64 {
    OFFSET as i64
}

const WEST: i8 = -8;

struct Door<const IS_OPEN: bool>;

impl<const IS_OPEN: bool> Door<IS_OPEN> {
    fn is_open(&self) -> bool {
        IS_OPEN
    }
}

impl Door<false> {
    fn open(self) -> Door<{ 1 < 2 }> {
        Door
    }
}

type Board<const ROWS: usize = { 2 * 4 }, const COLUMNS: usize = ROWS> = [[u8; COLUMNS]; ROWS];

struct Week {
    days: [u8; Self::LENGTH],
}

impl Week {
    const LENGTH: usize = 7;
}

fn main() -> u8 {
    let clock: Clock = Clock(5);
    if clock.after(9) != 2 || clock.in_zone::<WEST>() != -3 || offset::<-128>() != -128 {
        return 1;
    }
    if Door::<false>.is_open() || !Door.open().is_open() {
        return 2;
    }

    let (chess, small): (Board, Board<3>) = ([[0; _]; _], [[0; _]; _]);
    if chess[0].len() != 8 || small[0].len() != 3 {
        return 3;
    }

    let week = Week { days: [4; _] };
    week.days[6] - 4
}
