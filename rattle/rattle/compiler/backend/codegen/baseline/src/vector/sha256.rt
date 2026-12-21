// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! SHA-256's steps (FIPS 180-4, section 6.2.2), in ordinary instructions, as x86-64-v3 has no others.
//!
//! Only the low 32 bits of a register count.

ghost { from Rattle.assembler.specs.Assembler use ForEach };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.x64_backend.specs.Bounds use CanAdd, height };
ghost { from Rattle.x64_backend.specs.Emits use Adds, EmitsUsing };
ghost { use Rattle.x64_refinement.specs.Internal.Intrinsic.Sha256 as spec };
ghost { from RattleLemmas.Results use OnOk };

use crate::codegen::Codegen;
use crate::frame::plus;
use crate::refusal::Refusal;
use assembler::AluOp::{Add, And, Or, Xor};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::Reg;
use assembler::{Address, AluOp, Register, ShiftOp, Width};
use mir::{Local, Operand};

pub fn sha256_rounds(
    pass: &mut Codegen<'_>,
    local: Local,
    state: Operand,
    words: Operand,
) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new (λ plan.
            spec.RoundsCode plan pass.old.depth local (operand_of state) (operand_of words)))
    }
{
    let variables = pass.temporary(48, 8)?;
    let sums = pass.temporary(16, 8)?;
    pass.write(word(variables, 4), state)?;
    pass.write(sums, words)?;

    four_rounds(pass, variables, sums);
    pass.read(local, variables)?;
    Ok(())
}

pub fn sha256_schedule(pass: &mut Codegen<'_>, local: Local, words: Operand) -> Result<(), Refusal>
    ensures {
        OnOk result (
          EmitsUsing pass.old pass.new
            (λ plan. spec.ScheduleCode plan pass.old.depth local (operand_of words)))
    }
{
    let schedule = pass.temporary(80, 8)?;
    pass.write(schedule, words)?;

    four_words(pass, schedule);
    pass.read(local, word(schedule, 16))?;
    Ok(())
}

/// The variables `a` to `h` start a word lower in each round, so none has to move.
fn four_rounds(pass: &mut Codegen<'_>, variables: Address, sums: Address)
    requires { CanAdd variables 48 × CanAdd sums 16 }
    ensures { Adds pass.old pass.new (ForEach 4 (spec.NthRound variables sums)) }
{
    for index in 0..4 {
        round(pass, word(variables, 3 - index), word(sums, index));
    }
}

/// The window's first word is for the new `a`, and the variables follow it.
fn round(pass: &mut Codegen<'_>, window: Address, sum: Address)
    requires { CanAdd window 32 }
    ensures { Adds pass.old pass.new (spec.Round window sum) }
{
    first_sum(pass, window, sum);
    start(pass, word(window, 4));
    store_sum(pass, word(window, 4), R8);

    sigma(pass, R9, word(window, 1), (2, 13), 22, true);
    pass.emit(Alu(Add, R8, Reg(R9)));
    majority(pass, window);
    store_sum(pass, word(window, 0), R8);
}

/// Leaves what the new `a` and `e` share in `r8`.
fn first_sum(pass: &mut Codegen<'_>, window: Address, sum: Address)
    requires { CanAdd window 32 }
    ensures { Adds pass.old pass.new (spec.FirstSum window sum) }
{
    sigma(pass, R8, word(window, 5), (6, 11), 25, true);

    start(pass, word(window, 6));
    apply(pass, Xor, word(window, 7));
    apply(pass, And, word(window, 5));
    apply(pass, Xor, word(window, 7));
    apply(pass, Add, word(window, 8));
    apply(pass, Add, sum);
    pass.emit(Alu(Add, R8, Reg(Rax)));
}

/// Leaves the bits that are set in most of `a`, `b` and `c` in `rax`.
fn majority(pass: &mut Codegen<'_>, window: Address)
    requires { CanAdd window 32 }
    ensures { Adds pass.old pass.new (spec.Majority window) }
{
    start(pass, word(window, 1));
    apply(pass, And, word(window, 2));
    pass.emit(Mov(R9, Reg(Rax)));

    start(pass, word(window, 1));
    apply(pass, Or, word(window, 2));
    apply(pass, And, word(window, 3));
    pass.emit(Alu(Or, Rax, Reg(R9)));
}

fn four_words(pass: &mut Codegen<'_>, schedule: Address)
    requires { CanAdd schedule 80 }
    ensures { Adds pass.old pass.new (ForEach 4 (spec.NthWord schedule)) }
{
    for index in 0..4 {
        next_word(pass, word(schedule, index));
    }
}

/// Stores the word that follows these sixteen.
fn next_word(pass: &mut Codegen<'_>, earlier: Address)
    requires { CanAdd earlier 64 }
    ensures { Adds pass.old pass.new (spec.NextWord earlier) }
{
    sigma(pass, R8, word(earlier, 14), (17, 19), 10, false);
    sigma(pass, R9, word(earlier, 1), (7, 18), 3, false);
    pass.emit(Alu(Add, R8, Reg(R9)));

    start(pass, word(earlier, 0));
    apply(pass, Add, word(earlier, 9));
    store_sum(pass, word(earlier, 16), R8);
}

/// Two rotations of a word to the right, and then a rotation or a shift, joined by xor.
fn sigma(
    pass: &mut Codegen<'_>,
    to: Register,
    from: Address,
    rotations: (u8, u8),
    last: u8,
    last_rotates: bool,
)
    ensures {
        Adds pass.old pass.new (spec.Sigma to from rotations.0 rotations.1 last last_rotates)
    }
{
    double(pass, from);

    pass.emit(Mov(to, Reg(if last_rotates { Rdx } else { Rax })));
    pass.emit(ShiftImm(ShiftOp::Shr, to, last));
    xor_rotation(pass, to, rotations.0);
    xor_rotation(pass, to, rotations.1);
}

/// Puts a word in `rax`, and two copies of it in `rdx`. Shifting those rotates the word.
fn double(pass: &mut Codegen<'_>, from: Address)
    ensures { Adds pass.old pass.new (spec.Double from) }
{
    start(pass, from);
    pass.emit(Mov(Rdx, Reg(Rax)));
    pass.emit(ShiftImm(ShiftOp::Shl, Rdx, 32));
    pass.emit(Alu(Or, Rdx, Reg(Rax)));
}

fn xor_rotation(pass: &mut Codegen<'_>, to: Register, amount: u8)
    ensures { Adds pass.old pass.new (spec.XorRotation to amount) }
{
    pass.emit(Mov(Rax, Reg(Rdx)));
    pass.emit(ShiftImm(ShiftOp::Shr, Rax, amount));
    pass.emit(Alu(Xor, to, Reg(Rax)));
}

/// Loads a word into `rax`.
fn start(pass: &mut Codegen<'_>, from: Address)
    ensures { Adds pass.old pass.new (spec.Start from) }
{
    pass.emit(Load(Rax, Width::Bits32, from));
}

/// Applies a word to `rax`.
fn apply(pass: &mut Codegen<'_>, op: AluOp, from: Address)
    ensures { Adds pass.old pass.new (spec.Apply op from) }
{
    pass.emit(Load(Rcx, Width::Bits32, from));
    pass.emit(Alu(op, Rax, Reg(Rcx)));
}

fn store_sum(pass: &mut Codegen<'_>, to: Address, other: Register)
    ensures { Adds pass.old pass.new (spec.StoreSum to other) }
{
    pass.emit(Alu(Add, Rax, Reg(other)));
    pass.emit(Store(Width::Bits32, to, Rax));
}

fn word(words: Address, index: u32) -> Address
    requires { CanAdd words (4 * index) }
    ensures value { result ≡ spec.word_in words index }
    ensures height { height result ≤ height words + 4 * index }
{
    plus(words, index * 4)
}
