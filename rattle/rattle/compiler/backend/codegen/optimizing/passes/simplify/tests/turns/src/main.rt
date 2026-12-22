// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What leaves the turns of a loop, in Mid written by hand.

mod first_turns;
mod handed_on;
mod held_words;
mod kept_tests;
mod lines;
mod narrow_counters;
mod over_calls;
mod pushed_through;

use ids::Label;
use mid::{Func, Term};
use mid_func::lanes;
use mid_func::regs::{edge, edges};
use o3_passes::Tables;
use refusal::Outcome;
use simplify::{Effort, simplify};

fn simplifies(t: &mut Tables) -> bool {
    passes(t, false)
}

fn passes(t: &mut Tables, vectorizes: bool) -> bool {
    passes_with(t, true, vectorizes)
}

/// Whether every step passed its check.
fn passes_with(t: &mut Tables, unrolls: bool, vectorizes: bool) -> bool {
    let effort = Effort {
        unrolls,
        vectorizes,
        parts_exits: false,
        unroll_growth: 0,
    };
    let outcome = simplify(
        t.function,
        t.middle.spare,
        t.middle.saved,
        t.middle.simplify,
        t.equations,
        effort,
        lanes::NONE,
    );
    matches!(outcome, Outcome::Ok)
}

/// Whether a way leads from the block back to it, by blocks that are not `seen`.
fn goes_round(f: &Func, block: Label, mut seen: Vec<bool>) -> bool {
    let mut left = vec![block];
    while let Some(from) = left.pop() {
        let term = &f.blocks[from.id as usize].term;
        for nth in 0..edges(term) {
            let to = edge(f, term, nth);
            if to.id == block.id {
                return true;
            }
            if !seen[to.id as usize] {
                seen[to.id as usize] = true;
                left.push(to);
            }
        }
    }
    false
}

fn is_in_loop(f: &Func, block: Label) -> bool {
    goes_round(f, block, vec![false; f.nblocks])
}

/// How many blocks of loops end in such a way.
fn loop_ends(f: &Func, counts: fn(&Term) -> bool) -> u32 {
    let mut count = 0;
    for b in 0..f.nblocks {
        let is_counted = counts(&f.blocks[b].term) && is_in_loop(f, Label { id: b as u32 });
        count += is_counted as u32;
    }
    count
}

fn report(name: &str, holds: bool) {
    println!("{}: {}", if holds { "ok" } else { "FAILED" }, name);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        kept_tests::all(&mut tables.passes);
        held_words::all(&mut tables.passes);
        first_turns::all(&mut tables.passes);
        narrow_counters::all(&mut tables.passes);
        over_calls::all(&mut tables.passes);
        pushed_through::all(&mut tables.passes);
        handed_on::all(&mut tables.passes);
    }
}
