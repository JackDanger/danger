// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on vectors of bytes, eight lanes at a time.

ghost { from Rattle.mir.specs.Meaning use binary_op_of, int_ty_of, operand_of, vector_op_of };
ghost { from Rattle.x64_backend.specs.Bounds use height };
ghost { from Rattle.x64_backend.specs.Emits use Adds, Agrees, Emits };
ghost { from Rattle.x64_backend.specs.Meaning use repr_from };
ghost { from Rattle.x64_backend.specs.Statements.Vectors use AddWords, CompareEach, StoreEach };
ghost { from Rattle.x64_refinement.specs.Internal.Frame use Plan, home, plus };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Eights as spec };
ghost { from Rattle.x64_refinement.specs.Internal.Intrinsic.Lanewise use lane_repr };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };

use crate::codegen::Codegen;
use crate::frame::{Repr, Scalar, plus};
use crate::refusal::Refusal;
use crate::vector::lanes::log_size;
use assembler::AluOp::{Add, And, Or, Xor};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Address, ShiftOp, Width};
use mir::{BinaryOp, IntTy, Local, Operand, Rvalue, Ty, VectorOp};

const LOW_BITS: u64 = 0x0101_0101_0101_0101;

const LOWER_BITS: u64 = 0x7F7F_7F7F_7F7F_7F7F;

const GATHERING: u64 = 0x0102_0408_1020_4080;

/// A longer vector takes a loop over its lanes.
const MOST_WORDS: u32 = 8;

/// A vector of bytes in the frame.
#[derive(Clone, Copy)]
struct Words {
    start: Address,
    count: u32,
    lane: Repr,
    ghost is_near: { (height start ≡ 0) × (count ≤ 8) },
}

/// Emits nothing, and gives false, if the operation has no such form.
pub fn by_eights(pass: &mut Codegen<'_>, local: Local, op: &VectorOp<'_>) -> Result<bool, Refusal>
    ensures emits {
        IfOk result λ it.
          it ≡ true
          → Emits pass.old pass.new (λ plan. spec.ByEights plan local (vector_op_of op.now))
    }
    ensures waits { IfOk result λ it. it ≡ false → pass.new ≡ pass.old }
{
    match op {
        VectorOp::EachLane(Rvalue::Operand(source)) => splat(pass, local, *source),
        VectorOp::AllOnesIf(
            Rvalue::Binary(test, Ty::Int(ty), Operand::Copy(left), Operand::Copy(right)),
        ) => compare(pass, local, *test, *ty, *left, *right),
        VectorOp::ToBitmask(Operand::Copy(source)) => bitmask(pass, local, *source),
        _ => Ok(false),
    }
}

fn words_of(pass: &Codegen<'_>, local: Local) -> Result<Option<Words>, Refusal>
    ensures {
        IfOk result λ found. IfSome found λ it. (plan : Plan)
          → Agrees plan pass.now
          → spec.HasWords plan local it.count
            × (it.start ≡ home plan local)
            × (repr_from it.lane ≡ lane_repr plan local)
    }
{
    let Some(spare) = pass.frame.spare_of(local) else {
        return Ok(None);
    };
    let lane = pass.local_home(spare)?.repr;
    let home = pass.local_home(local)?;
    let Repr::Fixed(size, _) = home.repr else {
        return Ok(None);
    };
    if log_size(lane) != 0 || size % 8 != 0 || size > 8 * MOST_WORDS {
        return Ok(None);
    }
    Ok(Some(Words {
        start: home.address,
        count: size / 8,
        lane,
    }))
}

fn word(words: Words, index: u32) -> Address
    requires { index < words.count }
    ensures { result ≡ plus words.start (8 * index) }
{
    plus(words.start, 8 * index)
}

fn splat(pass: &mut Codegen<'_>, local: Local, source: Operand) -> Result<bool, Refusal>
    ensures emits {
        IfOk result λ it.
          it ≡ true
          → Emits pass.old pass.new
              λ plan. spec.ByEights plan local (Mir.each_lane (Mir.operand (operand_of source)))
    }
    ensures waits { IfOk result λ it. it ≡ false → pass.new ≡ pass.old }
{
    let Some(words) = words_of(pass, local)? else {
        return Ok(false);
    };
    let Repr::Scalar(_) = pass.operand_repr(source)? else {
        return Ok(false);
    };

    pass.load_scalar(Rax, source)?;
    pass.emit(ZeroExtend(Rax, Width::Bits8));
    pass.emit(MovAbs(Rcx, LOW_BITS));
    pass.emit(Imul(Rax, Reg(Rcx)));
    store_each(pass, words);
    Ok(true)
}

fn store_each(pass: &mut Codegen<'_>, words: Words)
    ensures { Adds pass.old pass.new (StoreEach words.start words.count) }
{
    for index in 0..words.count {
        pass.store(word(words, index), Rax);
    }
}

fn compare(
    pass: &mut Codegen<'_>,
    local: Local,
    op: BinaryOp,
    ty: IntTy,
    left: Local,
    right: Local,
) -> Result<bool, Refusal>
    ensures emits {
        IfOk result λ it.
          it ≡ true
          → Emits pass.old pass.new λ plan. spec.ByEights plan local (
              Mir.all_ones_if (
                Mir.binary
                  (binary_op_of op)
                  (Mir.Ty.int (int_ty_of ty))
                  (Mir.copy left)
                  (Mir.copy right)))
    }
    ensures waits { IfOk result λ it. it ≡ false → pass.new ≡ pass.old }
{
    let Some(signed) = sign_of_byte(ty) else {
        return Ok(false);
    };
    let Some(words) = words_of(pass, local)? else {
        return Ok(false);
    };
    let Some(first) = words_of(pass, left)? else {
        return Ok(false);
    };
    let Some(second) = words_of(pass, right)? else {
        return Ok(false);
    };
    if !is_test(op) || first.count != words.count || second.count != words.count {
        return Ok(false);
    }

    compare_each(pass, words, op, signed, first, second);
    Ok(true)
}

fn sign_of_byte(ty: IntTy) -> Option<bool>
    ensures { IfSome result λ signed. spec.is_byte (int_ty_of ty) signed ≡ true }
{
    match ty {
        IntTy::U8 => Some(false),
        IntTy::I8 => Some(true),
        _ => None,
    }
}

fn is_test(op: BinaryOp) -> bool
    ensures { result ≡ spec.is_test (binary_op_of op) }
{
    matches!(
        op,
        BinaryOp::Eq | BinaryOp::Ne | BinaryOp::Lt | BinaryOp::Le | BinaryOp::Gt | BinaryOp::Ge
    )
}

fn compare_each(
    pass: &mut Codegen<'_>,
    words: Words,
    op: BinaryOp,
    signed: bool,
    left: Words,
    right: Words,
)
    requires test { spec.is_test (binary_op_of op) ≡ true }
    requires counts { (left.count ≡ words.count) × (right.count ≡ words.count) }
    ensures {
        Adds pass.old pass.new
          (CompareEach words.start (binary_op_of op) signed left.start right.start words.count)
    }
{
    for index in 0..words.count {
        compare_words(pass, op, signed, word(left, index), word(right, index));
        pass.store(word(words, index), Rax);
    }
}

/// Leaves all ones in each byte of `rax` for which the test holds.
fn compare_words(pass: &mut Codegen<'_>, op: BinaryOp, signed: bool, left: Address, right: Address)
    requires { spec.is_test (binary_op_of op) ≡ true }
    ensures { Adds pass.old pass.new (spec.CompareWords (binary_op_of op) signed left right) }
{
    test(pass, op, signed, left, right);
    top_bits(pass);
    oppose(pass, op);
    pass.emit(Imul(Rax, Imm(255)));
}

fn test(pass: &mut Codegen<'_>, op: BinaryOp, signed: bool, left: Address, right: Address)
    requires { spec.is_test (binary_op_of op) ≡ true }
    ensures { Adds pass.old pass.new (spec.Test (binary_op_of op) signed left right) }
{
    match op {
        BinaryOp::Eq => differs(pass, left, right),
        BinaryOp::Ne => differs(pass, left, right),
        BinaryOp::Lt => is_less(pass, signed, left, right),
        BinaryOp::Ge => is_less(pass, signed, left, right),
        BinaryOp::Gt => is_less(pass, signed, right, left),
        BinaryOp::Le => is_less(pass, signed, right, left),
        _ => unreachable!(),
    }
}

fn oppose(pass: &mut Codegen<'_>, op: BinaryOp)
    ensures { Adds pass.old pass.new (spec.Oppose (binary_op_of op)) }
{
    match op {
        BinaryOp::Eq | BinaryOp::Ge | BinaryOp::Le => pass.emit(Alu(Xor, Rax, Reg(Rcx))),
        _ => {}
    }
}

/// No sum carries into the next byte.
fn differs(pass: &mut Codegen<'_>, left: Address, right: Address)
    ensures { Adds pass.old pass.new (spec.Differs left right) }
{
    pass.emit(Mov(Rax, Mem(left)));
    pass.emit(Alu(Xor, Rax, Mem(right)));
    pass.emit(MovAbs(Rsi, LOWER_BITS));
    pass.emit(Mov(Rdx, Reg(Rax)));
    pass.emit(Alu(And, Rax, Reg(Rsi)));
    pass.emit(Alu(Add, Rax, Reg(Rsi)));
    pass.emit(Alu(Or, Rax, Reg(Rdx)));
}

/// `x < y` if the average of `255 - x` and `y` is at least 128.
fn is_less(pass: &mut Codegen<'_>, signed: bool, left: Address, right: Address)
    ensures { Adds pass.old pass.new (spec.IsLess signed left right) }
{
    pass.emit(Mov(Rax, Mem(left)));
    pass.emit(Mov(Rcx, Mem(right)));
    pass.emit(MovAbs(Rsi, LOWER_BITS));
    flip(pass, signed);
    average(pass);
}

fn flip(pass: &mut Codegen<'_>, signed: bool)
    ensures { Adds pass.old pass.new (spec.Flip signed) }
{
    if signed {
        pass.emit(Alu(Xor, Rax, Reg(Rsi)));
        pass.emit(Alu(Xor, Rcx, Reg(Rsi)));
        pass.emit(Alu(Xor, Rcx, Imm(-1)));
    } else {
        pass.emit(Alu(Xor, Rax, Imm(-1)));
    }
}

fn average(pass: &mut Codegen<'_>)
    ensures { Adds pass.old pass.new spec.Average }
{
    pass.emit(Mov(Rdx, Reg(Rax)));
    pass.emit(Alu(And, Rdx, Reg(Rcx)));
    pass.emit(Alu(Xor, Rax, Reg(Rcx)));
    pass.emit(ShiftImm(ShiftOp::Shr, Rax, 1));
    pass.emit(Alu(And, Rax, Reg(Rsi)));
    pass.emit(Alu(Add, Rax, Reg(Rdx)));
}

fn top_bits(pass: &mut Codegen<'_>)
    ensures { Adds pass.old pass.new spec.TopBits }
{
    pass.emit(ShiftImm(ShiftOp::Shr, Rax, 7));
    pass.emit(MovAbs(Rcx, LOW_BITS));
    pass.emit(Alu(And, Rax, Reg(Rcx)));
}

fn bitmask(pass: &mut Codegen<'_>, local: Local, source: Local) -> Result<bool, Refusal>
    ensures emits {
        IfOk result λ it.
          it ≡ true
          → Emits pass.old pass.new
              (λ plan. spec.ByEights plan local (Mir.to_bitmask (Mir.copy source)))
    }
    ensures waits { IfOk result λ it. it ≡ false → pass.new ≡ pass.old }
{
    let Some(words) = words_of(pass, source)? else {
        return Ok(false);
    };
    let Repr::Scalar(Scalar::Int(_)) = words.lane else {
        return Ok(false);
    };

    pass.emit(Mov(R8, Imm(0)));
    add_words(pass, words);
    pass.emit(Mov(Rax, Reg(R8)));
    pass.store_scalar(local)?;
    Ok(true)
}

fn add_words(pass: &mut Codegen<'_>, words: Words)
    ensures { Adds pass.old pass.new (AddWords words.start words.count words.count) }
{
    for done in 0..words.count {
        add_top_bits(pass, word(words, words.count - 1 - done));
    }
}

fn add_top_bits(pass: &mut Codegen<'_>, word: Address)
    ensures { Adds pass.old pass.new (spec.AddTopBits word) }
{
    pass.emit(Mov(Rax, Mem(word)));
    top_bits(pass);
    pass.emit(MovAbs(Rcx, GATHERING));
    pass.emit(Imul(Rax, Reg(Rcx)));
    pass.emit(ShiftImm(ShiftOp::Shr, Rax, 56));
    pass.emit(ShiftImm(ShiftOp::Shl, R8, 8));
    pass.emit(Alu(Add, R8, Reg(Rax)));
}
