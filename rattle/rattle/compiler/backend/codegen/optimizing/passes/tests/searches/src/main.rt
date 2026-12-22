// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A short search loses the test of a second end, and a loop that stores keeps it.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const ITEMS: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const OTHER_END: Reg = Reg { id: 2 };

const COUNT: Reg = Reg { id: 3 };

const ITEM: Reg = Reg { id: 4 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn while_below(lhs: Reg, rhs: Reg, on: u32) -> Term {
    let test = Test::Int {
        cond: Cond::Uge,
        w: Width::W64,
        lhs: reg(lhs),
        rhs: reg(rhs),
    };
    let (yes, no) = (Label { id: 4 }, Label { id: on });
    Term::Branch { test, yes, no }
}

/// Counts the items below the end. With `marks`, it writes over each.
fn searches(marks: bool) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 5];
    graph.results = vec![ITEMS, END, OTHER_END];
    graph.parameters = between(0, 3);
    graph.locations = [7, 6, 2].iter().map(|&n| At::Gpr { n }).collect();
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 3),
        results: EMPTY,
        leaves: false,
    });
    let (w, base) = (Width::W64, Base::Reg { reg: ITEMS });
    let at = |index| Addr {
        base,
        index,
        disp: 0,
    };
    let addr = at(Index::Scaled {
        reg: COUNT,
        scale: Scale::X8,
    });
    let (dst, src) = (COUNT, reg(COUNT));
    graph.instructions = vec![
        Inst::Move {
            dst,
            src: Operand::Imm { bits: 0 },
        },
        Inst::Load { w, dst: ITEM, addr },
        if marks {
            Inst::Store { w, addr, src }
        } else {
            Inst::Nop
        },
        Inst::Bin {
            op: BinOp::Add,
            s: Size::S64,
            dst,
            lhs: src,
            rhs: Operand::Imm { bits: 1 },
        },
        Inst::Store {
            w,
            addr: at(Index::None),
            src,
        },
    ];
    for (insts, term) in [
        (
            between(0, 1),
            Term::Jump {
                to: Label { id: 1 },
            },
        ),
        (EMPTY, while_below(COUNT, OTHER_END, 2)),
        (between(1, 2), while_below(ITEM, END, 3)),
        (between(2, 4), while_below(COUNT, END, 1)),
        (between(4, 5), Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

/// Whether a block that loads leads straight to another that does.
fn show(name: &str, graph: &Graph, tables: &mut Tables) {
    let is_ok = run(graph, Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let loads = |b: Label| {
        let insts = f.blocks[b.id as usize].insts;
        let rows = &f.insts[insts.first as usize..(insts.first + insts.len) as usize];
        rows.iter().any(|inst| matches!(inst, Inst::Load { .. }))
    };
    let follows = (0..f.nblocks as u32).any(|id| match f.blocks[id as usize].term {
        Term::Branch { yes, no, .. } => loads(Label { id }) && (loads(yes) || loads(no)),
        _ => false,
    });
    println!("{}: {}, no test between {}", name, is_ok, follows);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    show("a search", &searches(false), &mut all.passes);
    show("one that stores", &searches(true), &mut all.passes);
}
