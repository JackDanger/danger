// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reading a clock with no system call. Linux maps a small ELF library, the vDSO, into each process.
//! The start code looks up its `clock_gettime`, and keeps the address in the settings.
//!
//! The lookup reads only the library's first page. If the symbol isn't there, or the library is
//! malformed, the address is zero.

ghost { from Rattle.assembler.specs.Assembler use Appends };
ghost { from Rattle.assembler.specs.Labels use IsMade, SettlesWithin };
ghost { use Rattle.runtime.specs.Vdso as spec };

use crate::at;
use crate::thread::{self, CLOCK};
use assembler::AluOp::{Add, Cmp};
use assembler::Condition::{Above, Equal, NotEqual};
use assembler::Instruction::{
    Alu, CallIndirect, Lea, Load, Mov, MovAbs, Ret, SignExtend, Store, ZeroExtend,
};
use assembler::Register::{R8, R9, R10, R11, R12, R13, Rax, Rbx, Rcx, Rdi, Rdx, Rsi, Rsp};
use assembler::RelativeOp::JumpIf;
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Assembler, Label, Register, Width};

/// The lookup reads at most 64 bytes of a record.
const LAST_RECORD: i32 = 4096 - 64;

/// A table's offset and its size are each at most this, so that it ends within the page.
const HALF_PAGE: u16 = 2047;

const MOST_PROGRAM_HEADERS: u16 = 36;

const MOST_SYMBOLS: u16 = 85;

const AT_SYSINFO_EHDR: i32 = 33;

const EM_X86_64: u64 = 62;

const PT_DYNAMIC: i32 = 2;

const DT_HASH: u8 = 4;

const DT_STRTAB: u8 = 5;

const DT_SYMTAB: u8 = 6;

const DT_STRSZ: u8 = 10;

// Sizes of ELF's records, and offsets in them.
const E_MACHINE: u8 = 18;

const E_PHOFF: i32 = 32;

const E_PHENTSIZE: u8 = 54;

const E_PHNUM: i32 = 56;

const PROGRAM_HEADER_BYTES: u8 = 56;

const P_OFFSET: i32 = 8;

const P_VADDR: i32 = 16;

const P_FILESZ: i32 = 32;

const NCHAIN: i32 = 4;

const SYMBOL_BYTES: u8 = 24;

const ST_VALUE: i32 = 8;

/// The start of the routine for `clock_gettime`. It falls through if it can't use the vDSO.
pub fn try_clock(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.TriesClock }
    ensures settles { SettlesWithin asm.old asm.new 512 }
{
    let slow = asm.new_label();
    let to_slow = slow.label();

    thread::load_settings(asm, Rax);
    asm.emit(Mov(Rax, Mem(at(Rax, CLOCK))));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(Equal), to_slow);

    // It is a C function, so it needs an aligned stack and returns an `int`.
    asm.emit(ZeroExtend(Rdi, Width::Bits32));
    asm.emit(Lea(Rsp, at(Rsp, -8)));
    asm.emit(CallIndirect(Rax));
    asm.emit(Lea(Rsp, at(Rsp, 8)));
    asm.emit(SignExtend(Rax, Width::Bits32));
    asm.emit(Ret);

    asm.bind(slow);
}

/// `rbx` has the first stack pointer. This leaves the settings' address in `rdi`, and keeps `rbx`,
/// `rbp`, `r14` and `r15`.
pub fn record_clock(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.RecordsClock }
    ensures settles { SettlesWithin asm.old asm.new 5120 }
{
    let done = asm.new_label();
    let missing = done.label();

    asm.emit(Mov(R10, Imm(0)));
    find_library(asm, missing);
    check_header(asm, missing);
    find_dynamic_section(asm, missing);
    find_symbols(asm, missing);
    find_clock(asm, missing);

    asm.bind(done);
    thread::load_settings(asm, Rdi);
    asm.emit(Store(Width::Bits64, at(Rdi, CLOCK), R10));
}

/// Puts the library's address in `r11`. That is in the auxiliary vector, which follows the
/// addresses of the arguments and of the environment variables.
fn find_library(asm: &mut Assembler, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.FindsLibrary missing) }
    ensures settles { SettlesWithin asm.old asm.new 640 }
{
    asm.emit(Lea(Rdi, at(Rbx, 8)));
    skip_list(asm);
    skip_list(asm);

    let next = asm.label_here();
    asm.emit(Mov(Rax, Mem(at(Rdi, 0))));
    asm.emit(Mov(R11, Mem(at(Rdi, 8))));
    asm.emit(Lea(Rdi, at(Rdi, 16)));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(Equal), missing);
    asm.emit(Alu(Cmp, Rax, Imm(AT_SYSINFO_EHDR)));
    asm.jump(JumpIf(NotEqual), next);
}

/// Moves `rdi` past the next null.
fn skip_list(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.SkipsList }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    let next = asm.label_here();
    asm.emit(Mov(Rax, Mem(at(Rdi, 0))));
    asm.emit(Lea(Rdi, at(Rdi, 8)));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(NotEqual), next);
}

/// The library has to be a 64-bit, little-endian ELF file for x86-64.
fn check_header(asm: &mut Assembler, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.ChecksHeader missing) }
    ensures settles { SettlesWithin asm.old asm.new 448 }
{
    asm.emit(Mov(Rax, Reg(R11)));
    expect(asm, 0, Width::Bits32, 0x464c_457f, missing);
    expect(asm, 4, Width::Bits16, 0x0102, missing);
    expect(asm, E_MACHINE, Width::Bits16, EM_X86_64, missing);
    expect(asm, E_PHENTSIZE, Width::Bits16, 56, missing);
}

/// Puts the offsets of the section's start and end in `r8` and `r9`.
fn find_dynamic_section(asm: &mut Assembler, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.FindsDynamicSection missing) }
    ensures settles { SettlesWithin asm.old asm.new 768 }
{
    asm.emit(Mov(Rdi, Mem(at(R11, E_PHOFF))));
    asm.emit(Load(Rcx, Width::Bits16, at(R11, E_PHNUM)));
    at_most(asm, Rdi, HALF_PAGE, missing);
    at_most(asm, Rcx, MOST_PROGRAM_HEADERS, missing);

    let next = asm.label_here();
    next_record(asm, PROGRAM_HEADER_BYTES, missing);
    asm.emit(Load(Rdx, Width::Bits32, at(Rax, 0)));
    asm.emit(Alu(Cmp, Rdx, Imm(PT_DYNAMIC)));
    asm.jump(JumpIf(NotEqual), next);

    asm.emit(Mov(R8, Mem(at(Rax, P_OFFSET))));
    asm.emit(Mov(R9, Mem(at(Rax, P_VADDR))));

    // The library's addresses have to be its offsets.
    asm.emit(Alu(Cmp, R9, Reg(R8)));
    asm.jump(JumpIf(NotEqual), missing);

    asm.emit(Mov(R9, Mem(at(Rax, P_FILESZ))));
    at_most(asm, R8, HALF_PAGE, missing);
    at_most(asm, R9, HALF_PAGE, missing);
    asm.emit(Alu(Add, R9, Reg(R8)));
}

/// Puts the number of symbols in `rcx`, their offset in `rdi`, and the offset and size of their
/// names in `r12` and `r13`.
fn find_symbols(asm: &mut Assembler, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.FindsSymbols missing) }
    ensures settles { SettlesWithin asm.old asm.new 1792 }
{
    find_table(asm, DT_HASH, missing);
    locate(asm, missing);
    asm.emit(Load(Rcx, Width::Bits32, at(Rax, NCHAIN)));
    at_most(asm, Rcx, MOST_SYMBOLS, missing);
    find_table(asm, DT_STRTAB, missing);
    asm.emit(Mov(R12, Reg(Rax)));
    find_table(asm, DT_STRSZ, missing);
    asm.emit(Mov(R13, Reg(Rax)));
    find_table(asm, DT_SYMTAB, missing);
    asm.emit(Mov(Rdi, Reg(Rax)));
}

/// Puts this tag's value, which is a table's offset or size, in `rax`.
fn find_table(asm: &mut Assembler, tag: u8, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.FindsTable tag missing) }
    ensures settles { SettlesWithin asm.old asm.new 384 }
{
    asm.emit(Mov(Rdi, Reg(R8)));

    let next = asm.label_here();
    asm.emit(Mov(Rax, Reg(Rdi)));
    locate(asm, missing);
    asm.emit(Lea(Rdi, at(Rdi, 16)));
    asm.emit(Alu(Cmp, Rdi, Reg(R9)));
    asm.jump(JumpIf(Above), missing);
    asm.emit(Mov(Rdx, Mem(at(Rax, 0))));
    asm.emit(Alu(Cmp, Rdx, Imm(0)));
    asm.jump(JumpIf(Equal), missing);
    asm.emit(Alu(Cmp, Rdx, Imm(tag as i32)));
    asm.jump(JumpIf(NotEqual), next);

    asm.emit(Mov(Rax, Mem(at(Rax, 8))));
    at_most(asm, Rax, HALF_PAGE, missing);
}

/// Puts the address of `__vdso_clock_gettime` in `r10`.
fn find_clock(asm: &mut Assembler, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.FindsClock missing) }
    ensures settles { SettlesWithin asm.old asm.new 1024 }
{
    let next = asm.label_here();
    next_record(asm, SYMBOL_BYTES, missing);
    asm.emit(Mov(R8, Mem(at(Rax, ST_VALUE))));
    asm.emit(Load(R9, Width::Bits32, at(Rax, 0)));
    asm.emit(Mov(Rax, Reg(R9)));
    asm.emit(Alu(Add, Rax, Reg(R12)));
    locate(asm, missing);

    expect(asm, 0, Width::Bits64, 0x635f_6f73_6476_5f5f, next); // "__vdso_c"
    expect(asm, 8, Width::Bits64, 0x7465_675f_6b63_6f6c, next); // "lock_get"
    expect(asm, 16, Width::Bits32, 0x656d_6974, next); // "time"

    // The zero that ends the name has to be in the table too.
    asm.emit(Lea(R9, at(R9, 21)));
    asm.emit(Alu(Cmp, R9, Reg(R13)));
    asm.jump(JumpIf(Above), missing);
    expect(asm, 20, Width::Bits8, 0, next);

    asm.emit(Mov(R10, Reg(R8)));
    asm.emit(Alu(Add, R10, Reg(R11)));
}

/// Takes the first of `rcx` records at the offset in `rdi`, and puts its address in `rax`.
fn next_record(asm: &mut Assembler, size: u8, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.TakesRecord size missing) }
    ensures settles { SettlesWithin asm.old asm.new 192 }
{
    asm.emit(Alu(Cmp, Rcx, Imm(0)));
    asm.jump(JumpIf(Equal), missing);
    asm.emit(Lea(Rcx, at(Rcx, -1)));
    asm.emit(Mov(Rax, Reg(Rdi)));
    locate(asm, missing);
    asm.emit(Lea(Rdi, at(Rdi, size as i32)));
}

/// Turns a record's offset in `rax` into its address.
fn locate(asm: &mut Assembler, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.Locates missing) }
    ensures settles { SettlesWithin asm.old asm.new 64 }
{
    asm.emit(Alu(Cmp, Rax, Imm(LAST_RECORD)));
    asm.jump(JumpIf(Above), missing);
    asm.emit(Alu(Add, Rax, Reg(R11)));
}

fn at_most(asm: &mut Assembler, register: Register, most: u16, missing: Label)
    requires { IsMade asm.old missing }
    ensures appends { Appends asm.old asm.new (spec.IsAtMost register most missing) }
    ensures settles { SettlesWithin asm.old asm.new 48 }
{
    asm.emit(Alu(Cmp, register, Imm(most as i32)));
    asm.jump(JumpIf(Above), missing);
}

/// Jumps unless the record at `rax` has these bytes at this offset.
fn expect(asm: &mut Assembler, offset: u8, width: Width, bytes: u64, otherwise: Label)
    requires { IsMade asm.old otherwise }
    ensures appends { Appends asm.old asm.new (spec.Expects offset width bytes otherwise) }
    ensures settles { SettlesWithin asm.old asm.new 96 }
{
    asm.emit(Load(Rsi, width, at(Rax, offset as i32)));
    asm.emit(MovAbs(Rdx, bytes));
    asm.emit(Alu(Cmp, Rsi, Reg(Rdx)));
    asm.jump(JumpIf(NotEqual), otherwise);
}
