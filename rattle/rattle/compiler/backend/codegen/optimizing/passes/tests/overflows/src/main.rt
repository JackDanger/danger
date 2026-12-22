// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Each test for signed overflow is the flag of its sum, though two sums share a term.

use ids::{At, Class, Label, Run};
use machine::{Size, Width};
use mid::{Addr, Base, BinOp, Block, Cond, Index, Inst, Operand, Reg, Term, Test};
use o3_graph::{Callee, EMPTY, Graph, Target, between};
use o3_passes::{Options, run};
use x64::Op;

const PLACE: Reg = Reg { id: 0 };

const TERM: Reg = Reg { id: 1 };

const SUM: Reg = Reg { id: 2 };

const OLD: Reg = Reg { id: 3 };

const ORDER: Reg = Reg { id: 4 };

const SIGN: Reg = Reg { id: 5 };

fn main() {
    let mut all = o3_worker::zeroed::tables().expect("room for the tables");
    let tables = &mut all.passes;
    for (claim, back) in [("one after the other", 2), ("in a loop", 1)] {
        let compiled = run(&sums(back), Options::usual(), tables);
        let f = &tables.back.allocated;
        expect(
            claim,
            compiled.is_ok() && !f.insts[..f.ninsts].iter().any(sets),
        );
    }
}

fn reg(reg: Reg) -> Operand {
    Operand::Reg { reg }
}

fn less(dst: Reg, lhs: Operand, rhs: Operand) -> Inst {
    let (cond, w) = (Cond::Slt, Width::W32);
    let test = Test::Int { cond, w, lhs, rhs };
    Inst::Set { test, dst }
}

/// Adds `TERM` to the word at the place twice, or until it overflows.
fn sums(back: u32) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![Class::Int; 6];
    graph.results = vec![PLACE, TERM];
    graph.parameters = between(0, 2);
    graph.locations = vec![At::Gpr { n: 7 }, At::Gpr { n: 6 }];
    add_callee(&mut graph, between(0, 2));
    add_callee(&mut graph, EMPTY);

    let w = Width::W32;
    for disp in [0, 4] {
        let addr = Addr {
            base: Base::Reg { reg: PLACE },
            index: Index::None,
            disp,
        };
        graph.instructions.push(Inst::Load { w, dst: OLD, addr });
        graph.instructions.push(Inst::Bin {
            op: BinOp::Add,
            s: Size::S32,
            dst: SUM,
            lhs: reg(OLD),
            rhs: reg(TERM),
        });
        let src = reg(SUM);
        graph.instructions.push(Inst::Store { w, addr, src });
        graph.instructions.push(less(ORDER, reg(SUM), reg(OLD)));
        let zero = Operand::Imm { bits: 0 };
        graph.instructions.push(less(SIGN, reg(TERM), zero));
    }
    let test = Test::Int {
        cond: Cond::Ne,
        w: Width::W8,
        lhs: reg(ORDER),
        rhs: reg(SIGN),
    };
    let unless_over = |id: u32| Term::Branch {
        test,
        yes: Label { id: 3 },
        no: Label { id },
    };
    let addr = Addr {
        base: Base::Reg { reg: PLACE },
        index: Index::None,
        disp: 8,
    };
    let src = reg(TERM);
    graph.instructions.push(Inst::Store { w, addr, src });
    let end = Term::Return { values: EMPTY };
    for (insts, term) in [
        (between(0, 5), unless_over(1)),
        (between(5, 10), unless_over(back)),
        (between(10, 11), end),
        (EMPTY, end),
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

fn sets(inst: &wide_low::Inst<Op>) -> bool {
    let wide_low::Inst::Op { op } = inst else {
        return false;
    };
    matches!(op, Op::Set { .. })
}

fn expect(claim: &str, holds: bool) {
    assert!(holds, "{}", claim);
    println!("ok: {}", claim);
}
