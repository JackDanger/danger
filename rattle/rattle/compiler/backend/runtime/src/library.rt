// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Starting a library, in a process that belongs to foreign code. No theorem covers that.

ghost { from Rattle.assembler.specs.Labels use SettlesWithin };

use crate::thread::SETTINGS_BYTES;
use crate::{RuntimeConfig, at, inputs, pages, thread};
use assembler::Assembler;
use assembler::Instruction::{Lea, Mov, MovAbs};
use assembler::Register::{R8, R9, R10, R12, Rcx, Rdi, Rdx, Rsi};
use assembler::Source::Reg;

/// The part of the start code that all threads share. It doesn't read the stack's limit or change what
/// a signal does. It may change any register but `rsp`.
pub fn set_up_library(asm: &mut Assembler, config: RuntimeConfig)
    ensures settles { SettlesWithin asm.old asm.new 4096 }
{
    asm.emit(MovAbs(Rsi, config.stack_size().max(1)));
    pages::round_up_to_pages(asm);
    asm.emit(Mov(R12, Reg(Rsi)));

    thread::record_settings(asm, crate::table_bytes(config.table_space()));
    thread::fill_in_pointers(asm);

    // Not every libc tells a constructor the program's arguments, so a library's inputs are empty.
    // The two nulls are the settings' last words, which only `sysinfo` would fill.
    thread::load_settings(asm, Rdx);
    asm.emit(Mov(Rcx, Reg(Rdx)));
    asm.emit(Mov(R8, Reg(Rdx)));
    asm.emit(Lea(R9, at(Rdx, SETTINGS_BYTES - 16)));
    asm.emit(Lea(R10, at(R9, 8)));
    asm.emit(Lea(Rdi, at(R9, 16)));
    inputs::record_bounds(asm);
}
