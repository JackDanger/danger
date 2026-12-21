// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small lowered functions.

use ids::{At, Class, FnId, Label, Run};
use machine::{Float, Size, Width};
use mid::{
    Addr, Base, BinOp, Block, Cond, FloatCond, FloatOp, Index, Inst, Operand, Reg, Term, Test,
};
use o3_graph::{Callee, EMPTY, Graph, Target, between};

pub const HALF: u64 = 0x3fe0_0000_0000_0000;

/// Where `calls` has `r11` among its locations.
pub const RESULT_ADDRESS: usize = 3;

const FIRST: Reg = Reg { id: 0 };

const SECOND: Reg = Reg { id: 1 };

/// Counts from 0 by `step` while the test against the argument holds, and returns the argument.
pub fn counts(cond: Cond, step: u64) -> Graph {
    let mut graph = with_argument(Class::Int, At::Gpr { n: 7 }, At::Gpr { n: 0 });
    let start = Inst::Move {
        dst: SECOND,
        src: Operand::Imm { bits: 0 },
    };
    let count = Inst::Bin {
        op: BinOp::Add,
        s: Size::S64,
        dst: SECOND,
        lhs: register(SECOND),
        rhs: Operand::Imm { bits: step },
    };
    let test = Test::Int {
        cond,
        w: Width::W64,
        lhs: register(SECOND),
        rhs: register(FIRST),
    };
    let again = Term::Branch {
        test,
        yes: Label { id: 1 },
        no: Label { id: 2 },
    };
    add_block(&mut graph, &[start], jump(1));
    add_block(&mut graph, &[count], again);
    add_return(&mut graph, &[]);
    graph
}

pub fn spins() -> Graph {
    let mut graph = with_argument(Class::Int, At::Gpr { n: 7 }, At::Gpr { n: 0 });
    add_block(&mut graph, &[], jump(1));
    add_block(&mut graph, &[], jump(1));
    graph
}

pub fn adds_float(bits: u64) -> Graph {
    let mut graph = with_argument(Class::Float, At::Xmm { n: 0 }, At::Xmm { n: 0 });
    let constant = Inst::Move {
        dst: SECOND,
        src: Operand::Imm { bits },
    };
    let add = Inst::FloatBin {
        op: FloatOp::Add,
        f: Float::F64,
        dst: FIRST,
        lhs: FIRST,
        rhs: SECOND,
    };
    add_return(&mut graph, &[constant, add]);
    graph
}

/// Each of three blocks applies a number to the argument, and the second may be passed by.
pub fn scales_in_steps() -> Graph {
    let mut graph = with_argument(Class::Float, At::Xmm { n: 0 }, At::Xmm { n: 0 });
    let step = |op: FloatOp, bits: u64| {
        let src = Operand::Imm { bits };
        let applied = Inst::FloatBin {
            op,
            f: Float::F64,
            dst: FIRST,
            lhs: FIRST,
            rhs: SECOND,
        };
        [Inst::Move { dst: SECOND, src }, applied]
    };
    let test = Test::Float {
        cond: FloatCond::Lt,
        f: Float::F64,
        lhs: FIRST,
        rhs: SECOND,
    };
    let (yes, no) = (Label { id: 1 }, Label { id: 2 });
    let branch = Term::Branch { test, yes, no };
    add_block(&mut graph, &step(FloatOp::Add, HALF), branch);
    add_block(&mut graph, &step(FloatOp::Div, HALF + 1), jump(2));
    add_return(&mut graph, &step(FloatOp::Mul, HALF + 2));
    graph
}

/// Passes the argument on as a result's address, after a descriptor if the callee takes one.
pub fn calls(has_descriptor: bool) -> Graph {
    let mut graph = with_argument(Class::Int, At::Gpr { n: 7 }, At::Gpr { n: 0 });
    graph.locations.push(At::Gpr { n: 10 });
    graph.locations.push(At::Gpr { n: 11 });
    let first = if has_descriptor { 2 } else { RESULT_ADDRESS };
    add_callee(&mut graph, between(first, RESULT_ADDRESS + 1), EMPTY);

    graph.operands.push(register(FIRST));
    let call = Inst::Call {
        callee: FnId { id: 2 },
        args: between(0, RESULT_ADDRESS + 1 - first),
        results: EMPTY,
    };
    add_return(&mut graph, &[call]);
    graph
}

/// Passes an address past the argument to two calls.
pub fn passes_a_field() -> Graph {
    let mut graph = with_argument(Class::Int, At::Gpr { n: 7 }, At::Gpr { n: 0 });
    add_callee(&mut graph, between(0, 1), EMPTY);
    graph.operands.push(register(SECOND));
    let addr = Addr {
        base: Base::Reg { reg: FIRST },
        index: Index::None,
        disp: 16,
    };
    let field = Inst::Lea { dst: SECOND, addr };
    let call = Inst::Call {
        callee: FnId { id: 2 },
        args: between(1, 2),
        results: EMPTY,
    };
    add_return(&mut graph, &[field, call, call]);
    graph
}

/// A function of one word, which it returns, with two registers of this class.
fn with_argument(class: Class, parameter: At, returned: At) -> Graph {
    let mut graph = Graph::new();
    graph.classes = vec![class, class];
    graph.results.push(FIRST);
    graph.operands.push(register(FIRST));
    graph.parameters = between(0, 1);
    graph.locations = vec![parameter, returned];
    add_callee(&mut graph, between(0, 1), between(1, 2));
    add_callee(&mut graph, EMPTY, EMPTY);
    graph
}

fn add_callee(graph: &mut Graph, parameters: Run, results: Run) {
    graph.callees.push(Callee {
        target: Target::Code,
        parameters,
        results,
        leaves: false,
    });
}

fn add_return(graph: &mut Graph, lines: &[Inst]) {
    let values = between(0, 1);
    add_block(graph, lines, Term::Return { values });
}

fn add_block(graph: &mut Graph, lines: &[Inst], term: Term) {
    let start = graph.instructions.len();
    graph.instructions.extend_from_slice(lines);
    let insts = between(start, graph.instructions.len());
    graph.blocks.push(Block { insts, term });
}

fn jump(id: u32) -> Term {
    Term::Jump { to: Label { id } }
}

fn register(reg: Reg) -> Operand {
    Operand::Reg { reg }
}
