// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The routines that copy, fill and compare `rdx` bytes at `rdi`. They change only `rax`, `rcx`,
//! `rdx`, `rsi`, `rdi` and vector registers.

ghost { from Rattle.assembler.specs.Assembler use Appends, Meets };
ghost { from Rattle.assembler.specs.Labels use IsMade, SettlesWithin };
ghost { from Rattle.assembler.specs.Machine use byte_count };
ghost { from Rattle.x64_backend.specs.Routines use piece_of, way_of };
ghost { use Rattle.x64_refinement.specs.Internal.Memory.Routines as spec };

use crate::frame::at;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{
    Address, AluOp, Assembler, BitsOp, Condition, Instruction, Label, RelativeOp, ShiftOp, Width,
    Xmm,
};
use object::Code;

#[derive(Clone, Copy)]
pub enum Way {
    Up,
    Down,
    Fill,
}

/// What one step moves: a word's low bytes through `rax`, or 32 bytes.
#[derive(Clone, Copy)]
pub enum Piece {
    Narrow(Width),
    Wide,
}

/// The code of `Runtime::Copy`, which copies from `rsi`. It goes downward if the destination starts
/// inside the source.
pub fn copy_routine() -> Code
    ensures { Meets result spec.CopyRoutine }
{
    let mut asm = Assembler::new();
    let down = asm.new_label();
    let to_down = down.label();

    few_bytes(&mut asm);
    asm.emit(Mov(Rax, Reg(Rdi)));
    asm.emit(Alu(AluOp::Sub, Rax, Reg(Rsi)));
    asm.emit(Alu(AluOp::Cmp, Rax, Reg(Rdx)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_down);
    all_bytes(&mut asm, Way::Up);

    asm.bind(down);
    asm.emit(Alu(AluOp::Add, Rdi, Reg(Rdx)));
    asm.emit(Alu(AluOp::Add, Rsi, Reg(Rdx)));
    all_bytes(&mut asm, Way::Down);

    asm.finish_short()
}

/// The code of `Runtime::Fill`. The byte is in `rsi`.
pub fn fill_routine() -> Code
    ensures { Meets result spec.FillRoutine }
{
    let mut asm = Assembler::new();

    asm.emit(MovAbs(Rax, 0x0101_0101_0101_0101));
    asm.emit(Imul(Rax, Reg(Rsi)));
    all_bytes(&mut asm, Way::Fill);

    asm.finish_short()
}

/// The code of `Runtime::Compare`, which compares with the bytes at `rsi`. What differs is compared
/// again in smaller parts.
pub fn compare_routine() -> Code
    ensures { Meets result spec.CompareRoutine }
{
    let mut asm = Assembler::new();
    let blocks = asm.new_label();
    let to_blocks = blocks.label();
    let words = asm.new_label();
    let to_words = words.label();
    let differ = asm.new_label();
    let to_differ = differ.label();
    let many = asm.new_label();
    let to_many = many.label();

    if_block_fits(&mut asm, to_many);
    asm.bind(words);
    while_equal(&mut asm, to_differ);
    once_equal(&mut asm, Width::Bits32, 4, to_differ);
    once_equal(&mut asm, Width::Bits16, 2, to_differ);
    once_equal(&mut asm, Width::Bits8, 1, to_differ);
    asm.emit(Mov(Rax, Imm(0)));
    asm.emit(Ret);

    asm.bind(differ);
    differing_bytes(&mut asm);
    order_words(&mut asm);
    asm.emit(Ret);

    // Most comparisons are short, so this is out of their way.
    asm.bind(many);
    pass_many(&mut asm);
    asm.bind(blocks);
    pass_block(&mut asm, to_words);
    if_block_fits(&mut asm, to_blocks);
    asm.jump(RelativeOp::Jump, to_words);

    asm.finish_short()
}

/// Goes past four blocks a turn, until they differ. It leaves one.
fn pass_many(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.PassMany }
    ensures settles { SettlesWithin asm.old asm.new 420 }
{
    let few = asm.new_label();
    let to_few = few.label();
    let start = asm.new_label();
    let to_start = start.label();
    let done = asm.new_label();
    let to_done = done.label();

    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(160)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_few);
    asm.bind(start);
    pass_four(asm, to_done);
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(160)));
    asm.jump(RelativeOp::JumpIf(Condition::AboveOrEqual), to_start);
    asm.bind(done);
    asm.emit(ClearHighHalves);
    asm.bind(few);
}

fn pass_four(asm: &mut Assembler, to: Label)
    requires { IsMade asm.old to }
    ensures appends { Appends asm.old asm.new (spec.PassFour to) }
    ensures settles { SettlesWithin asm.old asm.new 345 }
{
    unless_same(asm, 0, to);
    unless_same(asm, 32, to);
    unless_same(asm, 64, to);
    unless_same(asm, 96, to);
    advance(asm, Way::Up, 128);
}

/// Jumps if the blocks this far on differ.
fn unless_same(asm: &mut Assembler, ahead: u8, to: Label)
    requires { IsMade asm.old to }
    ensures appends { Appends asm.old asm.new (spec.UnlessSame ahead to) }
    ensures settles { SettlesWithin asm.old asm.new 75 }
{
    asm.emit(LoadWide(at(Rdi, ahead as i32)));
    asm.emit(EqualWide(at(Rsi, ahead as i32)));
    asm.emit(SignsWide(Rax));
    asm.emit(Alu(AluOp::Cmp, Rax, Imm(15)));
    asm.jump(RelativeOp::JumpIf(Condition::NotEqual), to);
}

/// A block is four words.
fn if_block_fits(asm: &mut Assembler, to: Label)
    requires { IsMade asm.old to }
    ensures appends { Appends asm.old asm.new (spec.IfBlockFits to) }
    ensures settles { SettlesWithin asm.old asm.new 30 }
{
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(32)));
    asm.jump(RelativeOp::JumpIf(Condition::AboveOrEqual), to);
}

/// Jumps if the blocks differ, and else goes past them.
fn pass_block(asm: &mut Assembler, to: Label)
    requires { IsMade asm.old to }
    ensures appends { Appends asm.old asm.new (spec.PassBlock to) }
    ensures settles { SettlesWithin asm.old asm.new 225 }
{
    unless_equal(asm, 0, to);
    unless_equal(asm, 8, to);
    unless_equal(asm, 16, to);
    unless_equal(asm, 24, to);
    advance(asm, Way::Up, 32);
}

/// Jumps if the words this far on differ.
fn unless_equal(asm: &mut Assembler, ahead: u8, to: Label)
    requires { IsMade asm.old to }
    ensures appends { Appends asm.old asm.new (spec.UnlessEqual ahead to) }
    ensures settles { SettlesWithin asm.old asm.new 45 }
{
    asm.emit(Load(Rax, Width::Bits64, at(Rdi, ahead as i32)));
    asm.emit(Alu(AluOp::Cmp, Rax, Mem(at(Rsi, ahead as i32))));
    asm.jump(RelativeOp::JumpIf(Condition::NotEqual), to);
}

/// Returns if a word fits and all is equal. The last word overlaps those before it.
fn while_equal(asm: &mut Assembler, differ: Label)
    requires { IsMade asm.old differ }
    ensures appends { Appends asm.old asm.new (spec.WhileEqual differ) }
    ensures settles { SettlesWithin asm.old asm.new 285 }
{
    let start = asm.new_label();
    let to_start = start.label();
    let done = asm.new_label();
    let to_done = done.label();

    asm.bind(start);
    pass_equal(asm, Width::Bits64, 8, to_done, differ);
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(9)));
    asm.jump(RelativeOp::JumpIf(Condition::AboveOrEqual), to_start);
    last_word(asm, differ);
    asm.emit(Mov(Rax, Imm(0)));
    asm.emit(Ret);
    asm.bind(done);
}

fn last_word(asm: &mut Assembler, differ: Label)
    requires { IsMade asm.old differ }
    ensures appends { Appends asm.old asm.new (spec.LastWord differ) }
    ensures settles { SettlesWithin asm.old asm.new 90 }
{
    asm.emit(Alu(AluOp::Add, Rdi, Reg(Rdx)));
    asm.emit(Alu(AluOp::Add, Rsi, Reg(Rdx)));
    asm.emit(Load(Rax, Width::Bits64, at(Rdi, -8)));
    asm.emit(Load(Rcx, Width::Bits64, at(Rsi, -8)));
    asm.emit(Alu(AluOp::Cmp, Rax, Reg(Rcx)));
    asm.jump(RelativeOp::JumpIf(Condition::NotEqual), differ);
}

fn once_equal(asm: &mut Assembler, width: Width, bytes: u8, differ: Label)
    requires fits { bytes ≡ byte_count width }
    requires made { IsMade asm.old differ }
    ensures appends { Appends asm.old asm.new (spec.OnceEqual width differ) }
    ensures settles { SettlesWithin asm.old asm.new 135 }
{
    let short = asm.new_label();
    let to_short = short.label();

    pass_equal(asm, width, bytes, to_short, differ);
    asm.bind(short);
}

/// Goes past a piece, unless none fits or it differs.
fn pass_equal(asm: &mut Assembler, width: Width, bytes: u8, short: Label, differ: Label)
    requires fits { bytes ≡ byte_count width }
    requires made { IsMade asm.old short × IsMade asm.old differ }
    ensures appends { Appends asm.old asm.new (spec.PassEqual width short differ) }
    ensures settles { SettlesWithin asm.old asm.new 135 }
{
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(bytes as i32)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), short);
    asm.emit(Load(Rax, width, at(Rdi, 0)));
    asm.emit(Load(Rcx, width, at(Rsi, 0)));
    asm.emit(Alu(AluOp::Cmp, Rax, Reg(Rcx)));
    asm.jump(RelativeOp::JumpIf(Condition::NotEqual), differ);
    advance(asm, Way::Up, bytes);
}

/// Keeps the lowest bytes in which `rax` and `rcx` differ. Their difference has its lowest bit there.
fn differing_bytes(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.DifferingBytes }
    ensures settles { SettlesWithin asm.old asm.new 150 }
{
    asm.emit(Mov(Rdx, Reg(Rcx)));
    asm.emit(Alu(AluOp::Sub, Rcx, Reg(Rax)));
    asm.emit(Bits(BitsOp::Tzcnt, Rcx, Rcx));
    asm.emit(ShiftImm(ShiftOp::Shr, Rcx, 3));
    asm.emit(ShiftImm(ShiftOp::Shl, Rcx, 3));
    asm.emit(Shift(ShiftOp::Shr, Rax));
    asm.emit(Shift(ShiftOp::Shr, Rdx));
    asm.emit(ZeroExtend(Rax, Width::Bits8));
    asm.emit(ZeroExtend(Rdx, Width::Bits8));
    asm.emit(Mov(Rcx, Reg(Rdx)));
}

fn order_words(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.OrderWords }
    ensures settles { SettlesWithin asm.old asm.new 75 }
{
    asm.emit(Alu(AluOp::Cmp, Rax, Reg(Rcx)));
    asm.emit(Set(Condition::NotEqual, Rax));
    asm.emit(ZeroExtend(Rax, Width::Bits8));
    asm.emit(Mov(Rcx, Imm(-1)));
    asm.emit(Cmov(Condition::Below, Rax, Rcx));
}

/// Copies and returns, if there are at most 16 bytes.
fn few_bytes(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.FewBytes }
    ensures settles { SettlesWithin asm.old asm.new 660 }
{
    let many = asm.new_label();
    let to_many = many.label();

    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(17)));
    asm.jump(RelativeOp::JumpIf(Condition::AboveOrEqual), to_many);
    both_ends(asm, Width::Bits64, 8);
    both_ends(asm, Width::Bits32, 4);
    both_ends(asm, Width::Bits16, 2);
    both_ends(asm, Width::Bits8, 1);
    asm.emit(Ret);
    asm.bind(many);
}

/// Copies a piece at each end and returns, if one fits. It reads both first, so they may overlap.
fn both_ends(asm: &mut Assembler, width: Width, bytes: u8)
    requires { bytes ≡ byte_count width }
    ensures appends { Appends asm.old asm.new (spec.BothEnds width) }
    ensures settles { SettlesWithin asm.old asm.new 150 }
{
    let fewer = asm.new_label();
    let to_fewer = fewer.label();
    let back = -(bytes as i32);

    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(bytes as i32)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_fewer);
    asm.emit(Load(Rax, width, at(Rsi, 0)));
    asm.emit(Alu(AluOp::Add, Rsi, Reg(Rdx)));
    asm.emit(Load(Rcx, width, at(Rsi, back)));
    asm.emit(Store(width, at(Rdi, 0), Rax));
    asm.emit(Alu(AluOp::Add, Rdi, Reg(Rdx)));
    asm.emit(Store(width, at(Rdi, back), Rcx));
    asm.emit(Ret);
    asm.bind(fewer);
}

fn all_bytes(asm: &mut Assembler, way: Way)
    ensures appends { Appends asm.old asm.new (spec.AllBytes (way_of way)) }
    ensures settles { SettlesWithin asm.old asm.new 2011 }
{
    wide_pieces(asm, way);
    while_fits(asm, way, Piece::Narrow(Width::Bits64), 8, 1);
    while_fits(asm, way, Piece::Narrow(Width::Bits32), 4, 1);
    while_fits(asm, way, Piece::Narrow(Width::Bits8), 1, 1);
    asm.emit(Ret);
}

/// Leaves fewer than 32 bytes.
fn wide_pieces(asm: &mut Assembler, way: Way)
    ensures appends { Appends asm.old asm.new (spec.WidePieces (way_of way)) }
    ensures settles { SettlesWithin asm.old asm.new 1075 }
{
    let few = asm.new_label();
    let to_few = few.label();

    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(32)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_few);
    align(asm, way);
    spread(asm, way);
    while_fits(asm, way, Piece::Wide, 32, 4);
    while_fits(asm, way, Piece::Wide, 32, 1);
    asm.emit(ClearHighHalves);
    asm.bind(few);
}

/// A wide store is slower across cache lines, so a long run first takes narrow steps. Going
/// downward, some processors lose more than that if it costs the loads their alignment.
fn align(asm: &mut Assembler, way: Way)
    ensures appends { Appends asm.old asm.new (spec.Align (way_of way)) }
    ensures settles { SettlesWithin asm.old asm.new 475 }
{
    let Way::Down = way else {
        return align_long(asm, way);
    };
    let skip = asm.new_label();
    let to_skip = skip.label();

    asm.emit(Mov(Rcx, Reg(Rsi)));
    asm.emit(Alu(AluOp::And, Rcx, Imm(31)));
    asm.jump(RelativeOp::JumpIf(Condition::Equal), to_skip);
    align_long(asm, way);
    asm.bind(skip);
}

fn align_long(asm: &mut Assembler, way: Way)
    ensures appends { Appends asm.old asm.new (spec.AlignLong (way_of way)) }
    ensures settles { SettlesWithin asm.old asm.new 430 }
{
    let short = asm.new_label();
    let to_short = short.label();

    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(4096)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_short);
    until_aligned(asm, way, Width::Bits8, 1, 7);
    until_aligned(asm, way, Width::Bits64, 8, 31);
    asm.bind(short);
}

fn until_aligned(asm: &mut Assembler, way: Way, width: Width, bytes: u8, mask: u8)
    requires { bytes ≡ byte_count width }
    ensures appends { Appends asm.old asm.new (spec.UntilAligned (way_of way) width mask) }
    ensures settles { SettlesWithin asm.old asm.new 200 }
{
    let start = asm.new_label();
    let to_start = start.label();
    let done = asm.new_label();
    let to_done = done.label();

    asm.bind(start);
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(bytes as i32)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_done);
    asm.emit(Mov(Rcx, Reg(Rdi)));
    asm.emit(Alu(AluOp::And, Rcx, Imm(mask as i32)));
    asm.jump(RelativeOp::JumpIf(Condition::Equal), to_done);
    step(asm, way, Piece::Narrow(width), bytes, 0);
    advance(asm, way, bytes);
    asm.jump(RelativeOp::Jump, to_start);
    asm.bind(done);
}

fn spread(asm: &mut Assembler, way: Way)
    ensures appends { Appends asm.old asm.new (spec.Spread (way_of way)) }
    ensures settles { SettlesWithin asm.old asm.new 30 }
{
    if let Way::Fill = way {
        asm.emit(ToXmm(Xmm::Xmm0, Rax));
        asm.emit(SpreadWide(Xmm::Xmm0));
    }
}

/// A turn takes `count` steps.
fn while_fits(asm: &mut Assembler, way: Way, piece: Piece, bytes: u8, count: u8)
    requires fits { bytes ≡ spec.piece_bytes (piece_of piece) }
    requires count { (count ≡ 1) ⊎ (count ≡ 4) }
    ensures appends { Appends asm.old asm.new (spec.WhileFits (way_of way) (piece_of piece) count) }
    ensures settles { SettlesWithin asm.old asm.new 240 }
{
    let start = asm.new_label();
    let to_start = start.label();
    let done = asm.new_label();
    let to_done = done.label();
    let total = count * bytes;

    asm.bind(start);
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(total as i32)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_done);
    steps(asm, way, piece, bytes, count);
    advance(asm, way, total);
    asm.jump(RelativeOp::Jump, to_start);
    asm.bind(done);
}

fn steps(asm: &mut Assembler, way: Way, piece: Piece, bytes: u8, count: u8)
    requires fits { bytes ≡ spec.piece_bytes (piece_of piece) }
    requires count { (count ≡ 1) ⊎ (count ≡ 4) }
    ensures appends { Appends asm.old asm.new (spec.Steps (way_of way) (piece_of piece) count 0) }
    ensures settles { SettlesWithin asm.old asm.new 120 }
{
    step(asm, way, piece, bytes, 0);
    if count == 4 {
        step(asm, way, piece, bytes, bytes);
        step(asm, way, piece, bytes, 2 * bytes);
        step(asm, way, piece, bytes, 3 * bytes);
    }
}

/// It comes after `done` bytes of the turn.
fn step(asm: &mut Assembler, way: Way, piece: Piece, bytes: u8, done: u8)
    requires { bytes ≡ spec.piece_bytes (piece_of piece) }
    ensures appends { Appends asm.old asm.new (spec.Step (way_of way) (piece_of piece) done) }
    ensures settles { SettlesWithin asm.old asm.new 30 }
{
    let (ahead, back) = (done as i32, -(done as i32 + bytes as i32));
    match way {
        Way::Up => {
            asm.emit(read(piece, at(Rsi, ahead)));
            asm.emit(write(piece, at(Rdi, ahead)));
        }
        Way::Down => {
            asm.emit(read(piece, at(Rsi, back)));
            asm.emit(write(piece, at(Rdi, back)));
        }
        Way::Fill => asm.emit(write(piece, at(Rdi, ahead))),
    }
}

fn read(piece: Piece, from: Address) -> Instruction
    ensures { result ≡ spec.read_piece (piece_of piece) from }
{
    match piece {
        Piece::Narrow(width) => Load(Rax, width, from),
        Piece::Wide => LoadWide(from),
    }
}

fn write(piece: Piece, to: Address) -> Instruction
    ensures { result ≡ spec.write_piece (piece_of piece) to }
{
    match piece {
        Piece::Narrow(width) => Store(width, to, Rax),
        Piece::Wide => StoreWide(to),
    }
}

fn advance(asm: &mut Assembler, way: Way, bytes: u8)
    ensures appends { Appends asm.old asm.new (spec.Advance (way_of way) bytes) }
    ensures settles { SettlesWithin asm.old asm.new 45 }
{
    let (ahead, back) = (bytes as i32, -(bytes as i32));
    match way {
        Way::Up => {
            asm.emit(Lea(Rdi, at(Rdi, ahead)));
            asm.emit(Lea(Rsi, at(Rsi, ahead)));
        }
        Way::Down => {
            asm.emit(Lea(Rdi, at(Rdi, back)));
            asm.emit(Lea(Rsi, at(Rsi, back)));
        }
        Way::Fill => asm.emit(Lea(Rdi, at(Rdi, ahead))),
    }
    asm.emit(Lea(Rdx, at(Rdx, back)));
}
