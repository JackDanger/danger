// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A tree in a few bytes for each node. All that is proved of `unpack` is that it makes the same tree each time, in any heap.
use crate::prelude::*;
use store::{Heap, mk};

pub struct Packed {
    /// the trees that are there at the start
    pub given: Vec<T>,
    /// numbers, as the wire writes them: see `step`
    pub code: Vec<u8>,
}

struct Work {
    made: Vec<T>,
    /// of the next node
    kids: Vec<T>,
    aux: u64,
}

fn numbers(code: &Vec<u8>) -> Vec<u64> {
    let (mut out, mut at) = (Vec::with_capacity(code.len()), 0);
    while at < code.len() {
        out.push(crate::wire::uint(code, &mut at));
    }
    out
}

/// A kid by its place from the end or from the start, a kid that is a variable, a half of the aux, or the tag, which ends the node.
#[inline(always)]
fn step(h: &mut Heap, w: &mut Work, n: u64) {
    if n % 4 == 0 {
        w.kids.push(w.made[w.made.len() - (n / 4) as usize]);
    } else if n % 4 == 1 {
        w.kids.push(w.made[(n / 4) as usize]);
    } else if n % 4 == 2 {
        let kids: [T; 0] = [];
        w.kids.push(mk(h, BVAR, n / 4, &kids));
    } else if n % 8 == 7 {
        w.aux = w.aux * PAIR + n / 8;
    } else {
        w.made.push(mk(h, (n / 8) as u8, w.aux, &w.kids));
        w.kids.truncate(0);
        w.aux = 0;
    }
}

fn start(given: &Vec<T>) -> Work {
    let (mut made, mut i) = (Vec::with_capacity(4 * given.len()), 0);
    while i < given.len() {
        made.push(given[i]);
        i += 1;
    }
    Work {
        made,
        kids: Vec::with_capacity(16),
        aux: 0,
    }
}

/// The tree is the kid that is left over.
pub fn unpack(h: &mut Heap, p: &Packed) -> T {
    let (all, mut w, mut i) = (numbers(&p.code), start(&p.given), 0);
    while i < all.len() {
        step(h, &mut w, all[i]);
        i += 1;
    }
    w.kids[0]
}
