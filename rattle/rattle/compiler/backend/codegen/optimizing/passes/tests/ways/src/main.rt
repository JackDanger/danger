// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop with many tests of its counter loses them all, up to a limit.

use ids::{At, Class, Label};
use machine::{Scale, Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, Tables, run};

const ITEMS: Reg = Reg { id: 0 };

const ENDS: Reg = Reg { id: 1 };

const COUNT: Reg = Reg { id: 2 };

const ITEM: Reg = Reg { id: 3 };

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn add(dst: Reg, bits: u64) -> Inst {
    Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst,
        lhs: reg(dst),
        rhs: Operand::Imm { bits },
    }
}

/// Adds to each item, once the counter has passed this many tests.
fn tested(tests: u32) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 4 + tests as usize];
    graph.results = vec![ITEMS, ENDS];
    graph.parameters = between(0, 2);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }];
    graph.callees.push(Callee {
        target: Target::Code,
        parameters: between(0, 2),
        results: EMPTY,
        leaves: false,
    });
    let w = Width::W64;
    for k in 0..tests {
        let addr = Addr {
            base: Base::Reg { reg: ENDS },
            index: Index::None,
            disp: 8 * k as i32,
        };
        let dst = Reg { id: 4 + k };
        graph.instructions.push(Inst::Load { w, dst, addr });
    }
    let src = Operand::Imm { bits: 0 };
    graph.instructions.push(Inst::Move { dst: COUNT, src });
    let addr = Addr {
        base: Base::Reg { reg: ITEMS },
        index: Index::Scaled {
            reg: COUNT,
            scale: Scale::X8,
        },
        disp: 0,
    };
    let (dst, src) = (ITEM, reg(ITEM));
    graph.instructions.push(Inst::Load { w, dst, addr });
    graph.instructions.push(add(ITEM, 5));
    graph.instructions.push(Inst::Store { w, addr, src });
    graph.instructions.push(add(COUNT, 1));
    let (first, before) = (Label { id: 1 }, tests as usize + 1);
    let term = Term::Jump { to: first };
    let insts = between(0, before);
    graph.blocks.push(Block { insts, term });
    for k in 0..tests {
        let test = Test::Int {
            cond: Cond::Ult,
            w,
            lhs: reg(COUNT),
            rhs: reg(Reg { id: 4 + k }),
        };
        let (yes, no) = (Label { id: k + 2 }, Label { id: tests + 2 });
        let (insts, term) = (EMPTY, Term::Branch { test, yes, no });
        graph.blocks.push(Block { insts, term });
    }
    let insts = between(before, before + 4);
    graph.blocks.push(Block { insts, term });
    let (insts, term) = (EMPTY, Term::Return { values: EMPTY });
    graph.blocks.push(Block { insts, term });
    graph
}

fn show(tests: u32, tables: &mut Tables) {
    let is_ok = run(&tested(tests), Options::usual(), tables).is_ok();
    let f = &tables.middle.spare;
    let on_lanes = |inst: &Inst| matches!(inst, Inst::Lanes { .. });
    let is_wide = f.insts[..f.ninsts].iter().any(on_lanes);
    println!("{} tests: {}, wide {}", tests, is_ok, is_wide);
}

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    for tests in [8, 30, 44] {
        show(tests, &mut all.passes);
    }
}
