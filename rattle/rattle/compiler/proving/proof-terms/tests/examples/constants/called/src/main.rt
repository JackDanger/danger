// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Closures and functions that statics lend as a `dyn Fn`.

#![dialect(Rust)]

fn double(value: u32) -> u32 {
    value.wrapping_mul(2)
}

static STEPS: [&(dyn Fn(u32) -> u32 + Sync); 2] = [&|value| value.wrapping_add(1), &double];

struct Rule {
    pick: &'static (dyn for<'a> Fn(&'a str, &'a str) -> &'a str + Sync),
}

static LONGER: Rule = Rule {
    pick: &|a, b| if a.len() > b.len() { a } else { b },
};

static START: Option<&(dyn Fn() -> u32 + Sync)> = Some(&|| 9);

fn is_whole(letter: char, number: f64, byte: Option<&u8>) -> bool {
    letter == 'a' && number > 0.5 && byte.is_some()
}

static MIXED: &(dyn Fn(char, f64, Option<&u8>) -> bool + Sync) = &is_whole;

fn main() -> u8 {
    let mut total = match START {
        Some(start) => start(),
        None => 0,
    };
    for step in &STEPS {
        total = step(total);
    }
    let length = (LONGER.pick)("one", "seven").len() as u32;
    let bonus = if MIXED('a', 1.0, Some(&0)) { 3 } else { 0 };
    total.wrapping_add(length).wrapping_add(bonus) as u8
}
