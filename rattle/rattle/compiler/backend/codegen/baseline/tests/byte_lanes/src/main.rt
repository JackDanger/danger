// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compiles programs that try each test on each pair of bytes, eight lanes at a time and lane by lane,
//! into the folder that the argument names. One aborts if the two ways differ.

use base::ItemId;
use layout::Layouts;
use mir::BinaryOp::{Add, BitAnd, Eq, Ge, Gt, Le, Lt, Mul, Ne, Shr};
use mir::Mode::Wrapping;
use mir::Operand::{Constant, Copy};
use mir::{
    AbortKind, BinaryOp, BodyBuf, Entry, Function, Generics, IntTy, List, Local, Mask,
    PackedFunction, Rvalue, Statement, Term, TermBuf, Ty, VectorOp,
};
use test_programs::{Backend, Fixed, Program, executable, save};
use x64_backend::{Compiled, Scratch, Signatures, compile};

const WORD: Ty = Ty::Int(IntTy::U64);

const LANES: u32 = 16;

/// Each left byte meets each group of right bytes.
const TURNS: u64 = 256 * 256 / LANES as u64;

// The locals.
const TURN: Local = 0;

const NUMBER: Local = 1;

const BITS: Local = 2;

const EXPECTED: Local = 3;

const TEST: Local = 4;

const BYTE: Local = 5;

const LEFT: Local = 6;

const RIGHT: Local = 7;

const ONES: Local = 8;

const CHOSEN: Local = 9;

const BOOLS: Local = 10;

#[derive(Drop)]
struct Proved {
    scratch: Scratch,
}

impl Backend for Proved {
    fn compile<'a>(
        &mut self,
        id: ItemId,
        function: &'a Function<'a>,
        layouts: &'a Layouts<'a>,
        signatures: &'a Signatures<'a>,
    ) -> Option<Compiled> {
        compile(id, function, layouts, signatures, true, &mut self.scratch).ok()
    }
}

fn on_words(body: &mut BodyBuf, to: Local, op: BinaryOp, left: Local, right: u64) {
    let value = Rvalue::Binary(op, WORD, Copy(left), Constant(WORD, right));
    body.push(&Statement::Assign(to, value));
}

fn splat_number(body: &mut BodyBuf, to: Local, lane: Ty) {
    let byte = Rvalue::TruncatingCast(WORD, lane, Copy(NUMBER));
    body.push(&Statement::Assign(BYTE, byte));
    let each = VectorOp::EachLane(Rvalue::Operand(Copy(BYTE)));
    body.push(&Statement::Vector(to, each));
}

fn abort_unless_equal(body: &mut BodyBuf, right: mir::Operand) {
    let same = Rvalue::Binary(Eq, WORD, Copy(BITS), right);
    body.push(&Statement::Assign(TEST, same));

    let mut aborts = BodyBuf::new();
    aborts.push(&Statement::Abort(AbortKind::UserAbort));
    body.push_cond(Copy(TEST), &mut BodyBuf::new(), &mut aborts);
}

fn turn(lane: Ty, op: BinaryOp) -> BodyBuf {
    let mut body = BodyBuf::new();
    on_words(&mut body, NUMBER, Shr(Wrapping), TURN, 4);
    splat_number(&mut body, LEFT, lane);
    on_words(&mut body, NUMBER, BitAnd, TURN, 15);
    on_words(&mut body, NUMBER, Mul(Wrapping), NUMBER, LANES as u64);
    splat_number(&mut body, RIGHT, lane);
    body.push(&Statement::Vector(ONES, VectorOp::LaneIndices));
    let sums = Rvalue::Binary(Add(Wrapping), lane, Copy(RIGHT), Copy(ONES));
    body.push(&Statement::Vector(RIGHT, VectorOp::EachLane(sums)));

    let holds = Rvalue::Binary(op, lane, Copy(LEFT), Copy(RIGHT));
    body.push(&Statement::Vector(ONES, VectorOp::AllOnesIf(holds)));
    body.push(&Statement::Vector(BITS, VectorOp::ToBitmask(Copy(ONES))));

    let holds = Rvalue::Binary(op, lane, Copy(LEFT), Copy(RIGHT));
    body.push(&Statement::Vector(BOOLS, VectorOp::EachLane(holds)));
    let bits = VectorOp::ToBitmask(Copy(BOOLS));
    body.push(&Statement::Vector(EXPECTED, bits));
    abort_unless_equal(&mut body, Copy(EXPECTED));

    let (mask, ones, none) = (
        Mask::TrueLanes(Copy(BOOLS)),
        Constant(lane, 255),
        Constant(lane, 0),
    );
    let chosen = VectorOp::Select(mask, ones, none);
    body.push(&Statement::Vector(CHOSEN, chosen));
    let same = Rvalue::Binary(Eq, lane, Copy(ONES), Copy(CHOSEN));
    body.push(&Statement::Vector(BOOLS, VectorOp::EachLane(same)));
    body.push(&Statement::Vector(BITS, VectorOp::ToBitmask(Copy(BOOLS))));
    abort_unless_equal(&mut body, Constant(WORD, (1 << LANES) - 1));

    on_words(&mut body, TURN, Add(Wrapping), TURN, 1);
    on_words(&mut body, TEST, Eq, TURN, TURNS);
    let mut leaves = BodyBuf::new();
    leaves.push(&Statement::Exit(1));
    body.push_cond(Copy(TEST), &mut leaves, &mut BodyBuf::new());
    body
}

fn program(lane: Ty) -> Program {
    let mut terms = TermBuf::new();
    let bytes = Ty::Term(terms.push(&Term::FixedSimd(lane, LANES)));
    let bools = Ty::Term(terms.push(&Term::FixedSimd(Ty::Bool, LANES)));
    let variables = [
        WORD,
        WORD,
        WORD,
        WORD,
        Ty::Bool,
        lane,
        bytes,
        bytes,
        bytes,
        bytes,
        bools,
    ];

    let (mut body, status) = (BodyBuf::new(), Ty::Int(IntTy::U8));
    for op in [Eq, Ne, Lt, Le, Gt, Ge] {
        let (mut turns, zero) = (BodyBuf::new(), Rvalue::Operand(Constant(WORD, 0)));
        turns.push(&Statement::Assign(TURN, zero));
        turns.push_loop(&mut turn(lane, op));
        body.push_block(&mut turns);
    }
    body.push(&Statement::Return(Constant(status, 0)));

    let main = Function {
        generics: Generics {
            parameter_count: 0,
            terms: terms.as_list(),
        },
        parameters: List::new(&[]),
        result: status,
        variables: List::new(&variables),
        entry: Entry::Start,
        body: body.as_body(),
    };
    Program {
        functions: vec![(Fixed::Main.id(), PackedFunction::new(&main))],
        declarations: Vec::new(),
    }
}

fn main() {
    let mut backend = Proved {
        scratch: Scratch::new(),
    };
    for (name, lane) in [("unsigned", IntTy::U8), ("signed", IntTy::I8)] {
        let program = program(Ty::Int(lane));
        save(name, executable(&program, true, &mut backend));
    }
}
