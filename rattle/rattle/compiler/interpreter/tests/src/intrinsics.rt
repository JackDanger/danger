// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bulk operations, atomic updates, places, and intrinsics that take or give more than a scalar.

use crate::build::*;
use interpreter::{Fault, Program};
use mir::Ordering::AcquireRelease;
use mir::{
    BinaryOp, BulkOp, IntTy, Intrinsic, List, Mode, Operand, Place, Projection, Rvalue, Statement,
    Term, Ty, WideOp,
};

const U128: Ty = Ty::Int(IntTy::U128);

const I128: Ty = Ty::Int(IntTy::I128);

// `FIRST` points to the bytes 1, 2, 3 and then zeros, and `SECOND` to the 2.
const FIRST: Operand = Operand::Copy(0);

const SECOND: Operand = Operand::Copy(1);

fn start(returned: Ty) -> Code {
    let mut f = Code::new("main", returned);
    f.map_pages(16);
    f.intrinsic(
        Ty::RawPointer,
        Intrinsic::Offset,
        &[FIRST, constant(Ty::Isize, 1)],
    );
    f.store(FIRST, U64, long(0x030201));
    f
}

fn finish(mut f: Code, value: Operand) -> Program {
    f.returns(value);
    link(vec![f])
}

fn bulk(f: &mut Code, ty: Ty, op: BulkOp, operands: [Operand; 3]) -> Operand {
    let variable = f.variable(ty);
    f.push(Statement::Bulk(local(variable), op, List::new(&operands)));
    variable
}

/// Gives the first eight bytes afterwards.
fn after_bulk(op: BulkOp, operands: [Operand; 3]) -> Program {
    let mut f = start(U64);
    bulk(&mut f, Ty::Unit, op, operands);
    let bytes = f.load(FIRST, U64);
    finish(f, bytes)
}

#[test]
#[unconfined]
fn copying() {
    let null = constant(Ty::RawPointer, 0);
    gives(
        &after_bulk(BulkOp::CopyBytes, [SECOND, FIRST, long(3)]),
        0x03020101,
    );
    gives(
        &after_bulk(BulkOp::CopyNonoverlapping, [SECOND, FIRST, long(1)]),
        0x030101,
    );
    gives(
        &after_bulk(BulkOp::CopyNonoverlapping, [null, null, long(0)]),
        0x030201,
    );
    faults(
        &after_bulk(BulkOp::CopyNonoverlapping, [SECOND, FIRST, long(2)]),
        Fault::OverlappingCopy,
    );
}

#[test]
#[unconfined]
fn filling() {
    let nine = constant(U8, 9);
    gives(
        &after_bulk(BulkOp::FillBytes, [SECOND, nine, long(3)]),
        0x09090901,
    );
    faults(
        &after_bulk(BulkOp::FillBytes, [SECOND, nine, long(16)]),
        Fault::OutOfBounds,
    );
    faults(
        &after_bulk(BulkOp::FillBytes, [SECOND, nine, long(u64::MAX)]),
        Fault::OutOfBounds,
    );
}

/// 1, 2, 3 is less than 2, 3, 0, though it is the larger little-endian number.
#[test]
#[unconfined]
fn the_first_byte_decides() {
    let mut f = start(Ty::Int(IntTy::I8));
    let order = bulk(
        &mut f,
        Ty::Int(IntTy::I8),
        BulkOp::CompareBytes,
        [FIRST, SECOND, long(3)],
    );
    gives(&finish(f, order), 0xff);
}

fn after_fetch(op: BinaryOp, ty: Ty) -> Program {
    let mut f = start(U64);
    f.intrinsic(
        ty,
        Intrinsic::Fetch(op, AcquireRelease, ty),
        &[FIRST, constant(U8, 2)],
    );
    let bytes = f.load(FIRST, U64);
    finish(f, bytes)
}

#[test]
#[unconfined]
fn an_update_wraps_in_its_own_bytes() {
    gives(&after_fetch(BinaryOp::Sub(Mode::Wrapping), U8), 0x0302ff);
    faults(
        &after_fetch(BinaryOp::Sub(Mode::Wrapping), U64),
        Fault::InvalidOperands,
    );
    gives(&after_fetch(BinaryOp::BitNand, U8), 0x0302ff);
    faults(&after_fetch(SUB, U8), Fault::InvalidOperands);
}

#[test]
#[unconfined]
fn an_updated_pointer_keeps_its_block() {
    let mut f = start(U8);
    f.store(FIRST, Ty::RawPointer, SECOND);
    let add = Intrinsic::Fetch(
        BinaryOp::Add(Mode::Wrapping),
        AcquireRelease,
        Ty::RawPointer,
    );
    f.intrinsic(Ty::RawPointer, add, &[FIRST, long(7)]);
    let moved = f.load(FIRST, Ty::RawPointer);
    let byte = f.load(moved, U8);
    gives(&finish(f, byte), 0);
}

fn reading(pointer: Operand, ty: Ty, projections: &[Projection]) -> Program {
    let mut f = start(ty);
    let value = f.bind(
        ty,
        Rvalue::Load(Place {
            pointer,
            ty,
            projections: List::new(projections),
        }),
    );
    finish(f, value)
}

#[test]
#[unconfined]
fn places() {
    gives(&reading(FIRST, U16, &[Projection::Further(long(1))]), 3);
    gives(
        &reading(
            SECOND,
            U8,
            &[Projection::Further(constant(Ty::Isize, u64::MAX))],
        ),
        1,
    );
    gives(&reading(SECOND, U16, &[Projection::Unaligned]), 0x0302);
    faults(&reading(SECOND, U16, &[]), Fault::Misaligned);
}

fn distance_to(in_one_block: bool) -> Program {
    let mut f = start(Ty::Isize);
    let other = if in_one_block { SECOND } else { f.map_pages(1) };
    let distance = f.intrinsic(Ty::Isize, Intrinsic::Distance, &[other, FIRST]);
    finish(f, distance)
}

#[test]
#[unconfined]
fn a_distance_is_within_a_block() {
    gives(&distance_to(true), 1);
    faults(&distance_to(false), Fault::DifferentBlocks);
}

/// Gives the second of the two results.
fn wide(op: WideOp, operands: &[Operand], first: Ty, second: Ty) -> Program {
    let mut f = start(second);
    let ty = Ty::Term(f.named("Pair", &[]));
    let pair = f.intrinsic(ty, Intrinsic::Wide(op, ty), operands);
    let field = f.bind(second, Rvalue::Extract(pair, 0, 1));

    let mut program = finish(f, field);
    declare_type(&mut program, "Pair", over(0, &[]), &[&[first, second]]);
    program
}

#[test]
#[unconfined]
fn wide_arithmetic_is_exact() {
    let (most, least) = (
        Operand::constant(U128, u128::MAX),
        Operand::constant(I128, 1 << 127),
    );
    gives(
        &wide(
            WideOp::OverflowingAdd,
            &[most, constant(U128, 0), constant(Ty::Bool, 1)],
            U128,
            Ty::Bool,
        ),
        1,
    );
    gives(
        &wide(WideOp::WideningMul, &[most, most, most, most], U128, U128),
        u128::MAX,
    );
    gives(
        &wide(WideOp::WideningMul, &[least, constant(I128, 3)], U128, I128),
        u128::MAX - 1,
    );
}

fn sevens_as(count: u64, ty: Ty) -> Program {
    let mut f = start(ty);
    let bytes = f.ty(Term::FixedArray(U8, count));
    let sevens = f.intrinsic(bytes, Intrinsic::Repeat(bytes), &[constant(U8, 7)]);
    let value = f.intrinsic(ty, Intrinsic::Transmute(bytes, ty), &[sevens]);
    finish(f, value)
}

#[test]
#[unconfined]
fn repeating_and_transmuting() {
    gives(&sevens_as(2, U16), 0x0707);
    faults(&sevens_as(3, U16), Fault::WrongType);
    faults(&sevens_as(1, Ty::Bool), Fault::InvalidValue);
}
