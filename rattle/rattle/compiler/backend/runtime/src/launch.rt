// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Claiming the stack that Linux made, as far down as `RLIMIT_STACK` and the machine's memory allow.
//!
//! Linux grows this stack on demand, and may refuse to. Growing it once, before `main` runs, means
//! that all of it above the limit in `r15` can be used.

ghost { from Rattle.assembler.specs.Assembler use Appends };
ghost { from Rattle.assembler.specs.Labels use IsMade, SettlesWithin };
ghost { use Rattle.runtime.specs.Launch as spec };

use crate::linux::{self, SYS_GETRLIMIT, SYS_RT_SIGPROCMASK, SYS_SYSINFO};
use crate::{at, pages, thread};
use assembler::AluOp::{Add, Cmp, Sub};
use assembler::Instruction::{Alu, Cmov, Lea, Load, Mov, MovAbs, ShiftImm};
use assembler::Register::{R8, R9, R10, R12, R13, R14, Rax, Rbp, Rbx, Rcx, Rdi, Rdx, Rsi, Rsp};
use assembler::RelativeOp::{Jump, JumpIf};
use assembler::Source::{Imm, Mem, Reg};
use assembler::{Assembler, Condition, Label, ShiftOp, Width};

/// The most room that Linux is sure to leave, about 21 TiB: a sixth of the address space, less
/// the guard gap, the stack's two random shifts and the heap's.
pub const MAX_STACK_BYTES: u64 = ((1 << 47) - 4096) / 6
    - ((1 << 20) + 0x3f_ffff * 4096 + 8192 + (1 << 30));

/// Offsets in the answer of `sysinfo`, which counts in bytes on 64-bit Linux.
const TOTAL_MEMORY: i32 = 32;

const TOTAL_SWAP: i32 = 64;

const RLIMIT_STACK: i32 = 3;

/// `rt_sigprocmask` reads the set at `rsi`, and only then refuses this operation with `EINVAL`.
const NO_SUCH_OPERATION: i32 = 3;

const EINVAL: i32 = 22;

/// At least what lies between the program's path and the top of the stack. The proofs count it loosely.
const BYTES_ABOVE_PATH: i32 = 9216;

/// Puts in `rbp` an address at or above the top of the stack. `rbx` has the first stack pointer,
/// where Linux put the number of arguments, their addresses and those of the environment variables.
/// Each list ends with a null. The program's path follows the last of those strings.
///
/// On the way it puts the arguments' start in `rdx`, their end in `rcx`, and the variables' end in
/// `r8`. The same three for the lists go in `r9`, `r10` and `rdi`.
pub fn find_top(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.FindsTop }
    ensures settles { SettlesWithin asm.old asm.new 1024 }
{
    asm.emit(Lea(Rdi, at(Rbx, 8)));
    asm.emit(Mov(R9, Reg(Rdi)));
    asm.emit(Mov(Rdx, Mem(at(Rdi, 0))));
    asm.emit(Mov(Rsi, Imm(0)));
    keep_highest(asm);
    asm.emit(Mov(R8, Reg(Rsi)));
    skip_string(asm);
    asm.emit(Mov(Rcx, Reg(Rsi)));
    asm.emit(Mov(R10, Reg(Rdi)));

    // With no variables, the last argument is the last string.
    asm.emit(Mov(Rsi, Reg(R8)));
    keep_highest(asm);
    skip_string(asm);
    asm.emit(Mov(R8, Reg(Rsi)));

    skip_string(asm);
    asm.emit(Alu(Add, Rsi, Imm(BYTES_ABOVE_PATH)));
    pages::round_down_to_pages(asm);
    asm.emit(Mov(Rbp, Reg(Rsi)));
}

/// Moves `rdi` past a list of addresses, and raises `rsi` to the highest.
fn keep_highest(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.KeepsHighest }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    let next = asm.label_here();
    asm.emit(Mov(Rax, Mem(at(Rdi, 0))));
    asm.emit(Alu(Add, Rdi, Imm(8)));
    asm.emit(Alu(Cmp, Rax, Reg(Rsi)));
    asm.emit(Cmov(Condition::Above, Rsi, Rax));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(Condition::NotEqual), next);
}

/// Moves `rsi` past the next zero byte.
fn skip_string(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.SkipsString }
    ensures settles { SettlesWithin asm.old asm.new 128 }
{
    let next = asm.label_here();
    asm.emit(Load(Rax, Width::Bits8, at(Rsi, 0)));
    asm.emit(Alu(Add, Rsi, Imm(1)));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.jump(JumpIf(Condition::NotEqual), next);
}

/// Linux writes its answer at `rdi`, into the settings, which are filled in later.
pub fn ask_for_memory(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.AsksForMemory }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    thread::load_settings(asm, Rdi);
    linux::call(asm, SYS_SYSINFO);
}

/// Puts the default in `r13`, and the most to claim in `r14`. That is the machine's memory and swap.
/// Linux usually grants that at no cost. Strict overcommit refuses it, up to a ratio of about 100.
pub fn pick_most(asm: &mut Assembler, default: u64)
    ensures appends { Appends asm.old asm.new (spec.PicksMost default) }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.emit(MovAbs(R13, default.min(MAX_STACK_BYTES)));
    asm.emit(Mov(R14, Mem(at(Rdi, TOTAL_MEMORY))));
    asm.emit(Mov(Rax, Mem(at(Rdi, TOTAL_SWAP))));
    asm.emit(Alu(Add, R14, Reg(Rax)));
    asm.emit(Alu(Cmp, R14, Reg(R13)));
    asm.emit(Cmov(Condition::Below, R14, R13));
    asm.emit(MovAbs(Rcx, MAX_STACK_BYTES));
    asm.emit(Alu(Cmp, R14, Reg(Rcx)));
    asm.emit(Cmov(Condition::Above, R14, Rcx));
}

/// Linux writes the limit at `rsi`, also into the settings.
pub fn ask_for_limit(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.AsksForLimit }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.emit(Mov(Rdi, Imm(RLIMIT_STACK)));
    thread::load_settings(asm, Rsi);
    linux::call(asm, SYS_GETRLIMIT);
}

/// Puts the size to try first in `r12`, and the size for other threads in `r14`. Both are the limit.
/// If that is above the most to claim, they are the most and the default.
pub fn pick_sizes(asm: &mut Assembler)
    ensures appends { Appends asm.old asm.new spec.PicksSizes }
    ensures settles { SettlesWithin asm.old asm.new 256 }
{
    asm.emit(Mov(R12, Mem(at(Rsi, 0))));
    asm.emit(Alu(Cmp, Rax, Imm(0)));
    asm.emit(Cmov(Condition::Less, R12, R13));
    asm.emit(Alu(Cmp, R12, Reg(R14)));
    asm.emit(Cmov(Condition::Above, R12, R14));
    asm.emit(Mov(R14, Reg(R12)));
    asm.emit(Cmov(Condition::Above, R14, R13));
}

/// Grows the stack to `r12` bytes below `rbp`, and leaves its lowest address in `r13`. Each time
/// that Linux refuses, it tries half the size, and at most the default. It leaves the size for other
/// threads in `r12`.
pub fn claim_stack(asm: &mut Assembler, reserve: i32, failed: Label)
    requires { IsMade asm.old failed }
    ensures appends { Appends asm.old asm.new (spec.ClaimsStack reserve failed) }
    ensures settles { SettlesWithin asm.old asm.new 1024 }
{
    let claimed = asm.new_label();
    let to_claimed = claimed.label();

    let again = asm.label_here();
    probe(asm, reserve, failed);
    asm.emit(Alu(Cmp, Rax, Imm(-EINVAL)));
    asm.jump(JumpIf(Condition::Equal), to_claimed);

    asm.emit(ShiftImm(ShiftOp::Shr, R12, 1));
    asm.emit(Alu(Cmp, R12, Reg(R13)));
    asm.emit(Cmov(Condition::Above, R12, R13));
    asm.jump(Jump, again);

    asm.bind(claimed);
    asm.emit(Mov(R13, Reg(Rbx)));
    asm.emit(Alu(Cmp, R12, Reg(R14)));
    asm.emit(Cmov(Condition::Above, R12, R14));
}

/// Has Linux read the lowest page, so that a refusal is an error and not a fault. The stack ends
/// a page above that, at `rbx`. It jumps to `failed` if that leaves no room for a call.
fn probe(asm: &mut Assembler, reserve: i32, failed: Label)
    requires { IsMade asm.old failed }
    ensures appends { Appends asm.old asm.new (spec.Probes reserve failed) }
    ensures settles { SettlesWithin asm.old asm.new 512 }
{
    asm.emit(Mov(Rsi, Reg(R12)));
    pages::round_down_to_pages(asm);
    asm.emit(Mov(Rbx, Reg(Rbp)));
    asm.emit(Alu(Sub, Rbx, Reg(Rsi)));
    asm.emit(Mov(Rsi, Reg(Rbx)));
    asm.emit(Alu(Add, Rbx, Imm(4096)));

    asm.emit(Lea(Rcx, at(Rbx, reserve)));
    asm.emit(Alu(Add, Rcx, Imm(16)));
    asm.emit(Alu(Cmp, Rcx, Reg(Rsp)));
    asm.jump(JumpIf(Condition::Above), failed);

    asm.emit(Mov(Rdi, Imm(NO_SUCH_OPERATION)));
    asm.emit(Mov(Rdx, Imm(0)));
    asm.emit(Mov(R10, Imm(linux::SIGNAL_SET_BYTES)));
    linux::call(asm, SYS_RT_SIGPROCMASK);
}
