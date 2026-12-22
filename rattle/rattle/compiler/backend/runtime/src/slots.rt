// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two slots, in which a thread that ends may leave its region for the next spawn.
//!
//! A slot has a region's address, or 0. Only a region of the default size is left there.

ghost { from Rattle.assembler.specs.Assembler use Appends };
ghost { from Rattle.assembler.specs.Labels use IsMade, SettlesWithin };
ghost { use Rattle.runtime.specs.Routines as spec };

use crate::at;
use crate::linux::{self, SYS_MUNMAP};
use crate::thread::{self, SETTINGS_BYTES};
use assembler::AluOp::{Add, Cmp, Sub};
use assembler::Instruction::{Alu, Locked, Mov, Store};
use assembler::Register::{R8, R9, R10, Rax, Rbx, Rcx, Rdi, Rsi};
use assembler::RelativeOp::JumpIf;
use assembler::Source::{Imm, Reg};
use assembler::{Assembler, Condition, Label, LockedOp, Register, Width};

// Offsets into `Runtime::Settings`.
pub const FIRST: i32 = SETTINGS_BYTES;

pub const SECOND: i32 = FIRST + 8;

pub const END: i32 = SECOND + 8;

/// Puts in `rsi` the size of a region that may be in a slot.
pub fn find_size(asm: &mut Assembler, reserve: i32)
    ensures appends { Appends asm.old asm.new (spec.FindsDefaultSize reserve) }
    ensures settles { SettlesWithin asm.old asm.new 2304 }
{
    thread::load_stack_size(asm, Rsi);
    thread::find_region_size(asm, reserve);
}

/// Empties a slot into `register`, and compares that with 0.
pub fn take(asm: &mut Assembler, slot: i32, register: Register)
    ensures appends { Appends asm.old asm.new (spec.TakesFrom slot register) }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    thread::load_settings(asm, R10);
    asm.emit(Mov(register, Imm(0)));
    asm.emit(Locked(LockedOp::Swap, Width::Bits64, at(R10, slot), register));
    asm.emit(Alu(Cmp, register, Imm(0)));
}

/// Leaves the region that starts at `rbx` in the slot and jumps, if the slot is empty.
pub fn offer(asm: &mut Assembler, slot: i32, if_left: Label)
    requires { IsMade asm.old if_left }
    ensures appends { Appends asm.old asm.new (spec.OffersTo slot if_left) }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    thread::load_settings(asm, R10);
    asm.emit(Mov(Rax, Imm(0)));
    asm.emit(Locked(LockedOp::CompareSwap, Width::Bits64, at(R10, slot), Rbx));
    asm.jump(JumpIf(Condition::Equal), if_left);
}

/// Zeroes the thread locals of the region that starts at `r8`, whose size is in `rsi`.
pub fn clear_locals(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.ClearsLocals }
    ensures settles { SettlesWithin asm.old asm.new 768 }
{
    thread::load_locals_size(asm);
    asm.emit(Mov(R9, Reg(R8)));
    asm.emit(Alu(Add, R9, Reg(Rsi)));
    asm.emit(Mov(Rdi, Reg(R9)));
    asm.emit(Alu(Sub, Rdi, Reg(Rcx)));
    asm.emit(Mov(Rax, Imm(0)));

    let next = asm.label_here();
    asm.emit(Store(Width::Bits64, at(Rdi, 0), Rax));
    asm.emit(Alu(Add, Rdi, Imm(8)));
    asm.emit(Alu(Cmp, Rdi, Reg(R9)));
    asm.jump(JumpIf(Condition::NotEqual), next);
}

/// Unmaps what the slots hold. After a refusal, that may leave room to ask again.
pub fn make_room(asm: &mut Assembler, reserve: i32)
    ensures appends { Appends asm.old asm.new (spec.MakesRoom reserve) }
    ensures settles { SettlesWithin asm.old asm.new 6144 }
{
    release(asm, FIRST, reserve);
    release(asm, SECOND, reserve);
}

fn release(asm: &mut Assembler, slot: i32, reserve: i32)
    ensures appends { Appends asm.old asm.new (spec.Releases slot reserve) }
    ensures settles { SettlesWithin asm.old asm.new 3072 }
{
    let done = asm.new_label();
    let to_done = done.label();

    take(asm, slot, Rdi);
    asm.jump(JumpIf(Condition::Equal), to_done);
    find_size(asm, reserve);
    linux::call(asm, SYS_MUNMAP);
    asm.bind(done);
}
