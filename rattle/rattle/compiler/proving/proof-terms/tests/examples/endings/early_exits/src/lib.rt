// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ways into a join, of which only some have lent a field of a value that holds a reference.

#[derive(Clone, Copy)]
pub struct Holder<'a> {
    inner: &'a u8,
    count: usize,
}

fn look(_count: &usize) {}

pub fn of_a_struct(first: bool, second: bool) -> u8 {
    'block: {
        let byte = 1;
        let holder = Holder {
            inner: &byte,
            count: 0,
        };
        if first {
            break 'block 1;
        }
        look(&holder.count);
        if second {
            break 'block 2;
        }
        3
    }
}

pub fn of_a_tuple(byte: u8, first: bool, second: bool) -> u8 {
    loop {
        let pair = (&byte, 0);
        if first {
            break 1;
        }
        look(&pair.1);
        if second {
            break 2;
        }
    }
}

pub fn in_a_branch(looks: bool) -> u8 {
    let byte = 0;
    let holder = Holder {
        inner: &byte,
        count: 0,
    };
    if looks {
        look(&holder.count);
    }
    byte
}

pub fn in_the_other_branch(mut byte: u8, looks: bool) -> u8 {
    let pair = (&mut byte, 0);
    if looks {
        *pair.0 = 1;
    } else {
        look(&pair.1);
    }
    byte
}

pub fn in_a_loop(turns: usize) -> u8 {
    let byte = 0;
    let holder = Holder {
        inner: &byte,
        count: 0,
    };
    for turn in 0..turns {
        if turn == 1 {
            look(&holder.count);
        }
    }
    byte
}

pub fn as_a_branch_value(own: bool) -> u8 {
    let (byte, count) = (0, 1);
    let holder = Holder {
        inner: &byte,
        count: 0,
    };
    look(if own { &count } else { &holder.count });
    byte
}

pub fn as_a_match_value(which: u8) -> u8 {
    let (byte, count) = (0, 1);
    let first = Holder {
        inner: &byte,
        count: 0,
    };
    let second = Holder {
        inner: &byte,
        count: 2,
    };
    look(match which {
        0 => &count,
        1 => &first.count,
        _ => &second.count,
    });
    byte
}

pub fn as_a_block_value(one: u8, other: u8, own: bool) -> u8 {
    let (triple, count) = ((&one, &other, 0), 1);
    let seen = 'block: {
        if own {
            break 'block &count;
        }
        &triple.2
    };
    look(seen);
    one
}
