// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sleeping and waking.

ghost { from Rattle.assembler.specs.Assembler use Appends, Meets };
ghost { from Rattle.assembler.specs.Labels use SettlesWithin };
ghost { use Rattle.runtime.specs.Routines as spec };

use crate::at;
use crate::linux::{self, SYS_FUTEX, SYS_SCHED_YIELD};
use assembler::Instruction::{Alu, Div, Lea, Mov, Ret, Store, ZeroExtend};
use assembler::Register::{R10, Rax, Rcx, Rdx, Rsi, Rsp};
use assembler::RelativeOp::JumpIf;
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, Assembler, Condition, Width};
use object::Code;

const FUTEX_WAIT_PRIVATE: i32 = 128;

const FUTEX_WAKE_PRIVATE: i32 = 129;

const NANOSECONDS_PER_SECOND: i32 = 1_000_000_000;

/// The count that the manual gives for waking all.
const MAX_WAKE_COUNT: i32 = 0x7fff_ffff;

/// `fn(word: *const u32, expected: u32, has_timeout: bool, nanoseconds: u64)`. The timeout counts
/// from now, and the wait may end early. A timeout of zero only lets other threads run.
pub fn wait() -> Code
    ensures { Meets result spec.WaitCode }
{
    let mut asm = Assembler::new();
    let sleep = asm.new_label();
    let to_sleep = sleep.label();
    let no_time = asm.new_label();
    let to_no_time = no_time.label();

    asm.emit(Mov(R10, Imm(0)));
    asm.emit(ZeroExtend(Rdx, Width::Bits8));
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(0)));
    asm.jump(JumpIf(Condition::Equal), to_sleep);
    asm.emit(Alu(AluOp::Cmp, Rcx, Imm(0)));
    asm.jump(JumpIf(Condition::Equal), to_no_time);
    store_timeout(&mut asm);

    asm.bind(sleep);
    asm.emit(Mov(Rdx, Reg(Rsi)));
    asm.emit(ZeroExtend(Rdx, Width::Bits32));
    asm.emit(Mov(Rsi, Imm(FUTEX_WAIT_PRIVATE)));
    linux::call(&mut asm, SYS_FUTEX);
    asm.emit(Ret);

    asm.bind(no_time);
    linux::call(&mut asm, SYS_SCHED_YIELD);
    asm.emit(Ret);

    asm.finish_short()
}

/// Points `r10` at the timeout in `rcx`, split into seconds and nanoseconds.
fn store_timeout(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.StoresTimeout }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    asm.emit(Mov(Rax, Reg(Rcx)));
    asm.emit(Mov(Rdx, Imm(0)));
    asm.emit(Mov(Rcx, Imm(NANOSECONDS_PER_SECOND)));
    asm.emit(Div(Rcx));

    asm.emit(Lea(R10, at(Rsp, -16)));
    asm.emit(Store(Width::Bits64, at(R10, 0), Rax));
    asm.emit(Store(Width::Bits64, at(R10, 8), Rdx));
}

/// `fn(address: u64, count: u32)`.
pub fn wake() -> Code
    ensures { Meets result spec.WakeCode }
{
    let mut asm = Assembler::new();
    let clamped = asm.new_label();
    let to_clamped = clamped.label();

    asm.emit(Mov(Rdx, Reg(Rsi)));
    asm.emit(ZeroExtend(Rdx, Width::Bits32));
    asm.emit(Alu(AluOp::Cmp, Rdx, Imm(MAX_WAKE_COUNT)));
    asm.jump(JumpIf(Condition::BelowOrEqual), to_clamped);
    asm.emit(Mov(Rdx, Imm(MAX_WAKE_COUNT)));

    asm.bind(clamped);
    asm.emit(Mov(Rsi, Imm(FUTEX_WAKE_PRIVATE)));
    linux::call(&mut asm, SYS_FUTEX);
    asm.emit(Ret);

    asm.finish_short()
}
