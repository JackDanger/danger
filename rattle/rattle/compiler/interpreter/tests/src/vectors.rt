// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Vectors: each operation, and one generic function at three widths.

use crate::build::*;
use interpreter::{Fault, Outcome, Program};
use mir::GenericArg::Known;
use mir::Mask::*;
use mir::VectorOp::*;
use mir::{
    AbortKind, BinaryOp, Format, Intrinsic, List, Mode, Operand, Rvalue, Statement, Term, Ty,
    VectorOp,
};

const F32: Ty = Ty::Float(Format::Binary32);

// The locals of `start`.
const A: Operand = Operand::Copy(0);

const B: Operand = Operand::Copy(1);

const MASK: Operand = Operand::Copy(2);

const INDICES: Operand = Operand::Copy(3);

fn vector(f: &mut Code, ty: Ty, op: VectorOp<'_>) -> Operand {
    let variable = f.variable(ty);
    f.push(Statement::Vector(local(variable), op));
    variable
}

fn lanes(f: &mut Code, lane: Ty, count: u32, op: VectorOp<'_>) -> Operand {
    let ty = f.ty(Term::FixedSimd(lane, count));
    vector(f, ty, op)
}

fn four(f: &mut Code, lane: Ty, numbers: [u64; 4]) -> Operand {
    let ty = f.ty(Term::FixedSimd(lane, 4));
    f.construct(
        ty,
        0,
        &numbers
            .into_iter()
            .map(|number| Operand::Constant(lane, number))
            .collect::<Vec<_>>(),
    )
}

fn start(returned: Ty) -> Code {
    let mut f = Code::new("main", returned);
    four(&mut f, U8, [1, 200, 3, 7]);
    four(&mut f, U8, [6, 100, 5, 8]);
    lanes(
        &mut f,
        Ty::Bool,
        4,
        EachLane(Rvalue::Binary(BinaryOp::Lt, U8, A, B)),
    );
    four(&mut f, U8, [0, 4, 1, 7]);
    f
}

/// Makes four bytes by the operation, and returns them as a `u32`.
fn finish(mut f: Code, op: VectorOp<'_>) -> Program {
    let bytes = lanes(&mut f, U8, 4, op);
    let words = lanes(&mut f, U32, 1, Reinterpret(bytes));
    let word = f.bind(U32, Rvalue::Extract(words, 0, 0));
    f.returns(word);
    link(vec![f])
}

#[unconfined]
fn gives_lanes(f: Code, op: VectorOp<'_>, expected: [u8; 4]) {
    gives(&finish(f, op), u32::from_le_bytes(expected) as u128);
}

fn making(lane: Ty, count: u32, op: VectorOp<'_>) -> Program {
    let mut f = start(Ty::Unit);
    lanes(&mut f, lane, count, op);
    f.returns(UNIT);
    link(vec![f])
}

fn reducing(mut f: Code, ty: Ty, op: VectorOp<'_>) -> Program {
    let total = vector(&mut f, ty, op);
    f.returns(total);
    link(vec![f])
}

#[test]
#[unconfined]
fn lane_by_lane() {
    gives_lanes(
        start(U32),
        EachLane(Rvalue::Operand(constant(U8, 9))),
        [9, 9, 9, 9],
    );
    gives_lanes(
        start(U32),
        EachLane(Rvalue::Binary(BinaryOp::Add(Mode::Wrapping), U8, A, B)),
        [7, 44, 8, 15],
    );
    gives_lanes(start(U32), Select(TrueLanes(MASK), A, B), [1, 100, 3, 7]);
    gives_lanes(start(U32), ShuffleBy(A, B, INDICES), [1, 6, 200, 8]);
    gives_lanes(
        start(U32),
        Shuffle(A, B, List::new(&[7, 0, 0, 5])),
        [8, 1, 1, 100],
    );
    gives_lanes(start(U32), Swizzle(None, A, INDICES), [1, 0, 200, 0]);
    gives_lanes(start(U32), Swizzle(Some(2), A, INDICES), [1, 0, 7, 0]);
    gives_lanes(
        start(U32),
        SetLane(A, long(2), constant(U8, 9)),
        [1, 200, 9, 7],
    );
    gives_lanes(
        start(U32),
        AllOnesIf(Rvalue::Operand(MASK)),
        [255, 0, 255, 255],
    );
    gives(&making(U16, 4, EachLane(Rvalue::Cast(U8, U16, A))), 0);
    gives(&making(U16, 512, LaneIndices), 0);
}

#[test]
#[unconfined]
fn a_fault_in_any_lane_is_a_fault() {
    faults(
        &making(U8, 4, EachLane(Rvalue::Binary(ADD, U8, A, B))),
        Fault::Overflow,
    );
    faults(&making(U8, 4, ShuffleBy(A, B, B)), Fault::IndexOutOfRange);
}

#[test]
#[unconfined]
fn shapes_have_to_agree() {
    faults(
        &making(U8, 2, EachLane(Rvalue::Operand(A))),
        Fault::WrongType,
    );
    faults(&making(U8, 2, Reinterpret(A)), Fault::WrongType);
    faults(
        &making(Ty::Bool, 128, ToBools(SetBits(long(0)))),
        Fault::WrongType,
    );
    faults(
        &making(U64, 2, EachLane(Rvalue::SizeOf(U8))),
        Fault::InvalidOperands,
    );
    ends(
        &making(U8, 0, LaneIndices),
        &[Outcome::Aborted(AbortKind::TypeOverflow)],
    );
}

#[test]
#[unconfined]
fn masks() {
    gives(&reducing(start(U64), U64, ToBitmask(MASK)), 0b1101);
    gives_lanes(
        start(U32),
        Select(SetBits(long(0xf2)), A, B),
        [6, 200, 5, 8],
    );
    gives_lanes(start(U32), Select(TopBits(A), A, B), [6, 200, 5, 8]);
}

fn with_an_array() -> (Code, Operand) {
    let mut f = start(U32);
    let ty = f.ty(Term::FixedArray(U8, 4));
    let array = vector(&mut f, ty, ToArray(A));
    (f, array)
}

#[test]
#[unconfined]
fn an_array_converts_but_is_no_vector() {
    let (f, array) = with_an_array();
    gives_lanes(f, FromArray(array), [1, 200, 3, 7]);

    let (f, array) = with_an_array();
    faults(
        &finish(f, EachLane(Rvalue::Operand(array))),
        Fault::WrongType,
    );
}

/// Each 1 is rounded away. From the other end, the sum would be 2^24 + 2.
#[test]
#[unconfined]
fn a_float_sum_is_in_order() {
    let mut f = start(F32);
    let x = four(&mut f, F32, [0x4b80_0000, 0x3f80_0000, 0x3f80_0000, 0]);
    gives(
        &reducing(f, F32, Fold(ADD, constant(F32, 0), x)),
        0x4b80_0000,
    );
}

/// Moves a vector of two pointers by 16 bytes, stores it, and reads through its lane 1.
#[test]
#[unconfined]
fn pointer_lanes_keep_provenance() {
    let mut f = start(U8);
    let ty = f.ty(Term::FixedSimd(Ty::RawPointer, 2));
    let page = f.map_pages(17);
    let old = lanes(
        &mut f,
        U64,
        2,
        EachLane(Rvalue::Intrinsic(Intrinsic::Addr, List::new(&[page]))),
    );
    let new = lanes(
        &mut f,
        U64,
        2,
        EachLane(Rvalue::Binary(ADD, U64, old, long(16))),
    );
    let moved = vector(
        &mut f,
        ty,
        EachLane(Rvalue::Intrinsic(Intrinsic::WithAddr, List::new(&[page, new]))),
    );
    f.store(page, ty, moved);

    let second = f.element(page, ty, 1);
    let pointer = f.load(second, Ty::RawPointer);
    let byte = f.load(pointer, U8);
    f.returns(byte);
    gives(&link(vec![f]), 0);
}

/// Scatters `A` to offsets 5, 0, 5 and 100 of eight bytes. It gathers them back, with 9 in inactive
/// lanes.
fn scattering(bits: u64) -> Program {
    let mut f = start(U32);
    let (page, offsets) = (f.map_pages(8), four(&mut f, Ty::Isize, [5, 0, 5, 100]));
    let pointers = lanes(
        &mut f,
        Ty::RawPointer,
        4,
        EachLane(Rvalue::Intrinsic(Intrinsic::Offset, List::new(&[page, offsets]))),
    );
    vector(&mut f, Ty::Unit, Scatter(SetBits(long(bits)), pointers, A));
    finish(f, Gather(SetBits(long(bits)), pointers, constant(U8, 9)))
}

#[test]
#[unconfined]
fn the_last_lane_wins() {
    gives(
        &scattering(0b0111),
        u32::from_le_bytes([3, 200, 3, 9]) as u128,
    );
    faults(&scattering(0b1111), Fault::OutOfBounds);
}

/// `fn fill_and_sum<T, const N: usize>(p: *mut T, stored: usize, loaded: usize) -> T`
///
/// Stores 5, 6, 7 and so on in the first `stored` lanes. It loads the first `loaded`, with 1 in the
/// other lanes, and adds them all up.
fn fill_and_sum() -> Code {
    let lane = Ty::Term(0);
    let mut f = Code::generic("fill_and_sum", 2, lane);
    let ty = f.ty(Term::Simd(0, 1));
    let (p, stored, loaded) = (
        f.parameter(Ty::RawPointer),
        f.parameter(U64),
        f.parameter(U64),
    );

    let indices = vector(&mut f, ty, LaneIndices);
    let values = vector(
        &mut f,
        ty,
        EachLane(Rvalue::Binary(ADD, lane, indices, constant(lane, 5))),
    );
    vector(&mut f, Ty::Unit, MaskedStore(FirstLanes(stored), p, values));

    let values = vector(
        &mut f,
        ty,
        MaskedLoad(FirstLanes(loaded), p, constant(lane, 1)),
    );
    let sum = vector(&mut f, lane, Fold(ADD, constant(lane, 0), values));
    f.returns(sum);
    f
}

/// Calls it on a block with room for only three lanes.
fn on_three(lane: Ty, count: u64, stored: u64, loaded: u64) -> Program {
    let mut f = Code::new("main", lane);
    let generic_args = [
        Known(f.term(Term::Type(lane))),
        Known(f.term(Term::Const(count))),
    ];
    let three = f.ty(Term::FixedArray(lane, 3));
    let p = f.storage(three);
    let sum = f.call(
        lane,
        function("fill_and_sum", &generic_args),
        &[p, long(stored), long(loaded)],
    );
    f.returns(sum);
    link(vec![f, fill_and_sum()])
}

#[test]
#[unconfined]
fn only_active_lanes_touch_memory() {
    gives(&on_three(U32, 4, 3, 3), 19);
    gives(&on_three(U8, 64, 3, 3), 79);
    gives(&on_three(U64, 32, 3, 3), 47);
    faults(&on_three(U32, 4, 4, 3), Fault::OutOfBounds);
    faults(&on_three(U32, 4, 3, 4), Fault::OutOfBounds);
}
