// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors that are put together from the lanes of others, one lane at a time.

use crate::harness::{Group, Subject};
use crate::writer::{BYTE, WORD};
use mir::BinaryOp::Add;
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{IntTy, List, Rvalue, Ty, VectorOp};

/// The lanes of the second source count from `count`.
fn pick(group: &mut Group, lane: Ty, size: u32, count: u32, places: &[u32]) {
    let mut s = Subject::new();
    let (from, to) = (s.w.array(lane, count), s.w.array(lane, 16 / size));
    let mut sources = Vec::new();
    for offset in [0, 32] {
        let loaded = s.w.load_lanes(s.data, offset, lane, count);
        let doubled = s.w.lanes(Add(Wrapping), lane, count, loaded, loaded);
        sources.push(s.w.vector(from, VectorOp::ToArray(doubled)));
    }
    let mut lanes = Vec::new();
    for &place in places {
        let source = sources[(place / count) as usize];
        lanes.push(s.w.compute(lane, Rvalue::Extract(source, 0, place % count)));
    }
    let made = s.w.compute(to, Rvalue::Construct(to, 0, List::new(&lanes)));
    let room = s.w.open_storage();
    s.w.store(Copy(room), 0, to, made);
    let whole = s.w.load_lanes(Copy(room), 0, lane, 16 / size);
    let other = s.w.load_lanes(s.data, 64, lane, 16 / size);
    let sum = s.w.lanes(Add(Wrapping), lane, 16 / size, whole, other);
    s.w.store_lanes(s.data, 96, lane, 16 / size, sum);
    s.w.close_storage(room, to);
    group.add(&format!("{} {:?}", size, places), s, Constant(WORD, 0));
}

fn shuffle(group: &mut Group, lane: Ty, count: u32, picks: &[u32]) {
    let mut s = Subject::new();
    let a = s.w.load_lanes(s.data, 0, lane, count);
    let b = s.w.load_lanes(s.data, 32, lane, count);
    let simd = s.w.simd(lane, count);
    let made = s.w.vector(simd, VectorOp::Shuffle(a, b, List::new(picks)));
    s.w.store_lanes(s.data, 64, lane, count, made);
    group.add(&format!("shuffle {:?}", picks), s, Constant(WORD, 0));
}

/// Each half of both, either first, and with one lane out of turn.
fn add_shuffles(group: &mut Group, lane: Ty, count: u32) {
    for start in [0, count / 2] {
        for (even, odd) in [(0, count), (count, 0)] {
            let mut picks = Vec::new();
            for index in 0..count {
                picks.push(start + index / 2 + if index % 2 == 0 { even } else { odd });
            }
            shuffle(group, lane, count, &picks);
            picks[count as usize - 1] = 0;
            shuffle(group, lane, count, &picks);
        }
    }
}

fn add_signs(group: &mut Group, lane: Ty, count: u32) {
    let mut s = Subject::new();
    let lanes = s.w.load_lanes(s.data, 8, lane, count);
    let signs = s.w.bitmask(lanes);
    group.add(&format!("signs of {}", count), s, signs);
}

pub fn add_to(group: &mut Group) {
    let lanes = [BYTE, Ty::Int(IntTy::U16), Ty::Int(IntTy::U32), WORD];
    for (lane, size) in lanes.into_iter().zip([1, 2, 4, 8]) {
        let all = 16 / size;
        add_shuffles(group, lane, all);
        add_shuffles(group, lane, 2 * all);
        add_signs(group, lane, 4 * all);
        // From vectors and from words, from two and from one, and with one lane out of turn.
        for (count, start) in [(all, 0), (all, all / 2), (all / 2, 0)] {
            for second in [count, 0] {
                let mut places = Vec::new();
                for index in 0..all {
                    places.push(index % 2 * second + start + index / 2);
                }
                pick(group, lane, size, count, &places);
                places[all as usize - 1] = 0;
                pick(group, lane, size, count, &places);
            }
        }
    }
    for order in [[3, 2, 1, 0], [1, 1, 1, 1], [2, 3, 0, 1], [0, 3, 3, 5]] {
        pick(group, lanes[2], 4, 4, &order);
    }
    shuffle(group, lanes[2], 4, &[3, 0, 5, 6]);
    shuffle(group, lanes[2], 8, &[1, 3, 9, 11, 4, 6, 12, 14]);
    pick(group, lanes[2], 4, 2, &[1, 0, 0, 1]);
    pick(group, lanes[1], 2, 8, &[6, 7, 0, 1, 2, 3, 2, 3]);
    pick(group, lanes[1], 2, 8, &[1, 2, 3, 4, 5, 6, 7, 0]);
}
