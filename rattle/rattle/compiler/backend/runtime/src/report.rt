// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sending a panic's message to standard error.

ghost { from Rattle.assembler.specs.Assembler use Meets };
ghost { use Rattle.runtime.specs.Routines as spec };

use crate::at;
use crate::linux::{self, SYS_PWRITEV2};
use assembler::Instruction::{Lea, Mov, Ret, Store};
use assembler::Register::{R8, R9, R10, Rdi, Rdx, Rsi, Rsp};
use assembler::Source::Imm;
use assembler::{Assembler, Width};
use object::Code;

const STANDARD_ERROR: i32 = 2;

const AT_CURSOR: i32 = -1;

/// `fn(text: *const u8, size: u64) -> i64`. It acts as `writev` of one buffer would. A program
/// can't make this form of `pwritev2`, so a trace or a filter can tell a report from its writes.
pub fn code() -> Code
    ensures { Meets result spec.ReportCode }
{
    let mut asm = Assembler::new();
    asm.emit(Store(Width::Bits64, at(Rsp, -16), Rdi));
    asm.emit(Store(Width::Bits64, at(Rsp, -8), Rsi));

    asm.emit(Mov(Rdi, Imm(STANDARD_ERROR)));
    asm.emit(Lea(Rsi, at(Rsp, -16)));
    asm.emit(Mov(Rdx, Imm(1)));
    asm.emit(Mov(R10, Imm(AT_CURSOR)));
    asm.emit(Mov(R8, Imm(0)));
    asm.emit(Mov(R9, Imm(0)));
    linux::call(&mut asm, SYS_PWRITEV2);
    asm.emit(Ret);

    asm.finish_short()
}
