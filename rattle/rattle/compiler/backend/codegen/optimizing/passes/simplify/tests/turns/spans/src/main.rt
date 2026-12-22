// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A search through a loop passes over what the loop's exits lead to, in Mid written by hand.

use ids::{Class, Label};
use machine::Width;
use mid::{Cond, Func, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use o3_passes::Tables;

fn branch(f: &mut Func, from: Label, yes: Label, no: Label) {
    let (cond, w, lhs, rhs) = (
        Cond::Eq,
        Width::W64,
        reg(Reg { id: 0 }),
        imm(from.id as u64),
    );
    let test = Test::Int { cond, w, lhs, rhs };
    build::start(f, from);
    build::end(f, from, Term::Branch { test, yes, no });
}

fn jump(f: &mut Func, from: Label, to: Label) {
    build::start(f, from);
    build::end(f, from, Term::Jump { to });
}

/// Loops in a row, each of a head that may leave and a latch, which comes after all later loops in
/// the order. With `round`, one more loop holds them all. Returns the first head.
fn write(f: &mut Func, loops: u32, round: bool) -> Label {
    build::clear(f);
    let param = build::fresh(f, Class::Int);
    build::push_result(f, param);
    f.params = support::run::from(0, 1);
    let [entry, outer, first] = [0; 3].map(|_| build::label(f));
    jump(f, entry, outer);
    jump(f, outer, first);
    let mut head = first;
    for _ in 0..loops {
        let [latch, next] = [0; 2].map(|_| build::label(f));
        branch(f, head, next, latch);
        jump(f, latch, head);
        head = next;
    }
    let end = build::label(f);
    if round {
        branch(f, head, outer, end);
    } else {
        jump(f, head, end);
    }
    build::start(f, end);
    let values = support::run::EMPTY;
    build::end(f, end, Term::Return { values });
    first
}

fn report(t: &Tables, name: &str, head: Label) {
    let a = &t.middle.simplify.analyses;
    let first = a.graph.rank[head.id as usize] as usize;
    let end = a.loops.end(&a.graph, head);
    let (mut row, mut blocks) = (first, 0);
    while row < end {
        blocks += 1;
        row = a.next_in(head, row);
    }
    let (mut row, mut seen) = (first, 0);
    while row < end {
        seen += 1;
        let is_in = a.loops.contains(&a.graph, head, a.graph.order[row]);
        row = if is_in { row + 1 } else { a.spans.past(row) };
    }
    println!("{}: {} rows, {} blocks, {} looked at", name, end - first, blocks, seen);
}

fn main() {
    if let Some(mut tables) = o3_worker::zeroed::tables() {
        let t = &mut tables.passes;
        let first = write(t.function, 1000, false);
        t.middle.simplify.analyses.update(t.function);
        report(t, "the first of 1,000 loops", first);
        let first = write(t.function, 1000, true);
        t.middle.simplify.analyses.update(t.function);
        report(t, "the first of 1,000 loops in another", first);
        report(t, "the loop round them", Label { id: 1 });
    }
}
