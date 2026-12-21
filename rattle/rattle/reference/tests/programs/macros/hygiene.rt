// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//= returns 50

fn unit() -> u8 { 1 }

macro_rules! twice {
    ($e:expr) => {{ let total = 2; total * $e + unit() }};
}

macro_rules! until {
    ($body:block) => { 'outer: loop { $body; break 'outer; } };
}

#[derive(Clone, Copy)]
struct Pair { total: u8, other: u8 }

macro_rules! pair {
    ($name:ident) => {{ let total = 7; let Pair { total, other } = Pair { total, other: $name }; total + other }};
}

fn main() -> u8 {
    let (total, unit) = (5, 9);
    let mut rounds = 0;
    'outer: while rounds < 3 {
        rounds += 1;
        until!({ if rounds == 2 { break 'outer; } });
    }
    twice!(twice!(total + 1)) + unit + rounds + pair!(total)
}
