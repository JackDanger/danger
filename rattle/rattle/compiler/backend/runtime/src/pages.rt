// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Mapping, unmapping and remapping memory.

ghost { from Rattle.assembler.specs.Assembler use Appends, Meets };
ghost { from Rattle.assembler.specs.Labels use SettlesWithin };
ghost { use Rattle.runtime.specs.Routines as spec };

use crate::linux::{self, SYS_MADVISE, SYS_MMAP, SYS_MREMAP, SYS_MUNMAP};
use crate::slots;
use assembler::Instruction::{Alu, Cmov, Mov, MovAbs, Ret, ShiftImm};
use assembler::Register::{R8, R9, R10, Rax, Rdi, Rdx, Rsi, Rsp};
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, Assembler, Condition, RelativeOp, ShiftOp};
use object::Code;

/// No mapping can be this large.
pub const ADDRESS_SPACE_BYTES: u64 = 1 << 47;

/// Those bytes, less the first page and the last.
const USABLE_BYTES: u64 = ADDRESS_SPACE_BYTES - 8192;

const PROT_READ_WRITE: i32 = 0x3;

pub const MAP_PRIVATE_ANONYMOUS: i32 = 0x22;

const MAP_STACK: i32 = 0x2_0000;

const MREMAP_MAYMOVE: i32 = 1;

const MADV_DONTNEED: i32 = 4;

const MADV_HUGEPAGE: i32 = 14;

const MADV_NOHUGEPAGE: i32 = 15;

const HUGE_PAGE_BYTES: i32 = 0x20_0000;

/// Shifting a multiple of a quarter of a huge page left by this leaves zero.
const ABOVE_QUARTER_BITS: u8 = 45;

/// Threads take turns to unmap, but may discard side by side. That repays a call from this size on.
const FEWEST_DISCARDED_BYTES: i32 = 0x4_0000;

const NO_FILE: i32 = -1;

/// `fn(size: u64) -> *mut u8`, which is null if Linux refuses. A size of one huge page asks for
/// that. Other multiples of a quarter of one take what Linux gives, and the rest decline.
pub fn map(reserve: i32) -> Code
    ensures { Meets result (spec.MapCode reserve) }
{
    let mut asm = Assembler::new();
    let failed = asm.new_label();
    let to_failed = failed.label();

    asm.emit(Mov(Rsi, Reg(Rdi)));
    at_least_one_byte(&mut asm);
    call_mmap(&mut asm, MAP_PRIVATE_ANONYMOUS);
    linux::jump_if_failed(&mut asm, to_failed);
    advise_on_huge_pages(&mut asm);
    asm.emit(Ret);

    asm.bind(failed);
    slots::make_room(&mut asm, reserve);
    asm.emit(Mov(Rax, Imm(0)));
    asm.emit(Ret);

    asm.finish_short()
}

/// For the `rsi` bytes at `rax`, which it keeps. It is only advice, so a refusal doesn't matter.
fn advise_on_huge_pages(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.AdvisesOnHugePages }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    let done = asm.new_label();
    let to_done = done.label();

    asm.emit(Mov(Rdx, Reg(Rsi)));
    asm.emit(ShiftImm(ShiftOp::Shl, Rdx, ABOVE_QUARTER_BITS));
    asm.emit(Alu(AluOp::Cmp, Rsi, Imm(HUGE_PAGE_BYTES)));
    asm.emit(Cmov(Condition::Equal, Rdx, Rsi));
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(0)));
    asm.jump(RelativeOp::JumpIf(Condition::Equal), to_done);

    asm.emit(Mov(Rdx, Imm(MADV_NOHUGEPAGE)));
    asm.emit(Mov(R8, Imm(MADV_HUGEPAGE)));
    asm.emit(Alu(AluOp::Cmp, Rsi, Imm(HUGE_PAGE_BYTES)));
    asm.emit(Cmov(Condition::Equal, Rdx, R8));

    asm.emit(Mov(Rdi, Reg(Rax)));
    linux::call(asm, SYS_MADVISE);
    asm.emit(Mov(Rax, Reg(Rdi)));
    asm.bind(done);
}

/// `fn(start: *mut u8, size: u64)`. If Linux refuses, the pages leak. A size of 0 does nothing, so
/// an empty mapping's page leaks too.
pub fn unmap() -> Code
    ensures { Meets result spec.UnmapCode }
{
    let mut asm = Assembler::new();
    let done = asm.new_label();
    let to_done = done.label();
    let small = asm.new_label();
    let to_small = small.label();

    asm.emit(Alu(AluOp::Cmp, Rsi, Imm(0)));
    asm.jump(RelativeOp::JumpIf(Condition::Equal), to_done);
    asm.emit(Alu(AluOp::Cmp, Rsi, Imm(FEWEST_DISCARDED_BYTES)));
    asm.jump(RelativeOp::JumpIf(Condition::Below), to_small);
    asm.emit(Mov(Rdx, Imm(MADV_DONTNEED)));
    linux::call(&mut asm, SYS_MADVISE);

    asm.bind(small);
    linux::call(&mut asm, SYS_MUNMAP);

    asm.bind(done);
    asm.emit(Ret);

    asm.finish_short()
}

/// `fn(start: *mut u8, size: u64, new_size: u64) -> *mut u8`, which is null if Linux refuses or
/// isn't asked.
pub fn remap() -> Code
    ensures { Meets result spec.RemapCode }
{
    let mut asm = Assembler::new();
    let failed = asm.new_label();
    let to_failed = failed.label();

    // It neither shrinks a mapping nor grows an empty one.
    asm.emit(Alu(AluOp::Cmp, Rsi, Imm(0)));
    asm.jump(RelativeOp::JumpIf(Condition::Equal), to_failed);
    asm.emit(Alu(AluOp::Cmp, Rsi, Reg(Rdx)));
    asm.jump(RelativeOp::JumpIf(Condition::Above), to_failed);

    asm.emit(MovAbs(Rax, USABLE_BYTES));
    asm.emit(Alu(AluOp::Cmp, Rdx, Reg(Rax)));
    asm.jump(RelativeOp::JumpIf(Condition::Above), to_failed);

    // The pages have to end below 2^47.
    asm.emit(Alu(AluOp::Sub, Rax, Reg(Rdx)));
    asm.emit(Alu(AluOp::Cmp, Rax, Reg(Rsp)));
    asm.emit(Cmov(Condition::Below, Rax, Rsp));
    asm.emit(Alu(AluOp::Cmp, Rdi, Reg(Rax)));
    asm.jump(RelativeOp::JumpIf(Condition::Above), to_failed);

    asm.emit(Mov(R10, Imm(MREMAP_MAYMOVE)));
    linux::call(&mut asm, SYS_MREMAP);
    linux::jump_if_failed(&mut asm, to_failed);
    asm.emit(Ret);

    asm.bind(failed);
    asm.emit(Mov(Rax, Imm(0)));
    asm.emit(Ret);

    asm.finish_short()
}

/// MIR allows an empty mapping and Linux doesn't, so this turns a 0 in `rsi` into a 1.
fn at_least_one_byte(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.AtLeastOneByte }
    ensures settles { SettlesWithin asm.old asm.new 64 }
{
    let done = asm.new_label();
    let to_done = done.label();

    asm.emit(Alu(AluOp::Cmp, Rsi, Imm(0)));
    asm.jump(RelativeOp::JumpIf(Condition::NotEqual), to_done);
    asm.emit(Mov(Rsi, Imm(1)));
    asm.bind(done);
}

/// Asks for `rsi` bytes of zeros, anywhere.
pub fn call_mmap(asm: &mut Assembler, flags: i32)
    ensures appends { Appends asm.old asm.new (spec.CallsMmap flags) }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    asm.emit(Mov(Rdi, Imm(0)));
    asm.emit(Mov(Rdx, Imm(PROT_READ_WRITE)));
    asm.emit(Mov(R10, Imm(flags)));
    asm.emit(Mov(R8, Imm(NO_FILE)));
    asm.emit(Mov(R9, Imm(0)));
    linux::call(asm, SYS_MMAP);
}

/// The same with no huge pages, or a stack's first byte could take 2 MiB.
pub fn map_stack(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.MapsStack }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    call_mmap(asm, MAP_PRIVATE_ANONYMOUS + MAP_STACK);
}

/// Rounds `rsi` up to whole pages.
pub fn round_up_to_pages(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.RoundsUpToPages }
    ensures settles { SettlesWithin asm.old asm.new 64 }
{
    asm.emit(Alu(AluOp::Add, Rsi, Imm(4095)));
    round_down_to_pages(asm);
}

/// Rounds `rsi` down to whole pages.
pub fn round_down_to_pages(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.RoundsDownToPages }
    ensures settles { SettlesWithin asm.old asm.new 32 }
{
    asm.emit(ShiftImm(ShiftOp::Shr, Rsi, 12));
    asm.emit(ShiftImm(ShiftOp::Shl, Rsi, 12));
}
