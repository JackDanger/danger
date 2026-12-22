// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop up to and with its last number keeps one test a turn.

use ids::{At, Class, Label, Run};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Func, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, run};

const PLACE: Reg = Reg { id: 0 };

const END: Reg = Reg { id: 1 };

const COUNT: Reg = Reg { id: 2 };

const IS_DONE: Reg = Reg { id: 3 };

const ITEM: Reg = Reg { id: 4 };

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    for (claim, less) in [("unsigned", Cond::Ult), ("signed", Cond::Slt)] {
        let compiled = run(&through(less), Options::usual(), tables);
        let f = &tables.middle.spare;
        expect(
            claim,
            compiled.is_ok() && !chooses(f) && !tests_end_first(f),
        );
    }
}

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn set(dst: Reg, src: Operand) -> Inst {
    Inst::Move { dst, src }
}

fn branch(cond: Cond, lhs: Operand, rhs: Operand, yes: u32, no: u32) -> Term {
    let w = Width::W32;
    Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes: Label { id: yes },
        no: Label { id: no },
    }
}

/// Stores each number from what the place holds through `END`, as an inclusive range gives them.
fn through(less: Cond) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 5];
    graph.results = vec![PLACE, END];
    graph.parameters = between(0, 2);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }];
    add_callee(&mut graph, between(0, 2));
    add_callee(&mut graph, EMPTY);

    let (w, zero, one) = (
        Width::W32,
        Operand::Imm { bits: 0 },
        Operand::Imm { bits: 1 },
    );
    let addr = Addr {
        base: Base::Reg { reg: PLACE },
        index: Index::None,
        disp: 0,
    };
    let step = Inst::Bin {
        op: BinOp::Add,
        s: Size::S32,
        dst: COUNT,
        lhs: reg(COUNT),
        rhs: one,
    };
    let (dst, src) = (COUNT, reg(ITEM));
    graph.instructions = vec![
        Inst::Load { w, dst, addr },
        set(IS_DONE, zero),
        set(ITEM, reg(COUNT)),
        step,
        set(IS_DONE, one),
        Inst::Store { w, addr, src },
    ];
    let to = |id: u32| Term::Jump { to: Label { id } };
    for (insts, term) in [
        (between(0, 2), to(1)),
        (EMPTY, branch(Cond::Ne, reg(IS_DONE), zero, 7, 2)),
        (EMPTY, branch(less, reg(END), reg(COUNT), 7, 3)),
        (between(2, 3), branch(less, reg(COUNT), reg(END), 4, 5)),
        (between(3, 4), to(6)),
        (between(4, 5), to(6)),
        (between(5, 6), to(1)),
        (EMPTY, Term::Return { values: EMPTY }),
    ] {
        graph.blocks.push(Block { insts, term });
    }
    graph
}

fn add_callee(graph: &mut Graph, parameters: Run) {
    graph.callees.push(Callee {
        target: Target::Code,
        parameters,
        results: EMPTY,
        leaves: false,
    });
}

fn chooses(f: &Func) -> bool {
    let is_choice = |inst: &Inst| matches!(inst, Inst::Select { .. } | Inst::Set { .. });
    let stores = |inst: &Inst| matches!(inst, Inst::Store { .. });
    f.blocks[..f.nblocks].iter().any(|b| {
        let rows = &f.insts[b.insts.first as usize..][..b.insts.len as usize];
        rows.iter().any(is_choice) && rows.iter().any(stores)
    })
}

/// Whether a block that steps a number asks if the end lies below what it made.
fn tests_end_first(f: &Func) -> bool {
    f.blocks[..f.nblocks].iter().any(|b| {
        let Term::Branch {
            test: Test::Int {
                cond: Cond::Ult | Cond::Slt,
                rhs: Operand::Reg { reg },
                ..
            },
            ..
        } = b.term
        else {
            return false;
        };
        let rows = &f.insts[b.insts.first as usize..][..b.insts.len as usize];
        let makes = |inst: &Inst| matches!(inst, Inst::Bin { dst, .. } if dst.id == reg.id);
        rows.iter().any(makes)
    })
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
