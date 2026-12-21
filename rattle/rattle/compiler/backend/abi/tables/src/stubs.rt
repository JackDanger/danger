// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The routines that read and write a laid-out type's tag.

use crate::format::{
    ENUM, EXPLICIT, FIELD_COUNT, FIRST_OFFSET, FLAGS, HEAD, NICHE_OFFSET, TAG_SIZE,
};
use assembler::Address;
use assembler::AluOp::*;
use assembler::Condition::*;
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::RelativeOp::*;
use assembler::Source::*;
use assembler::Width::*;
use table_listings::Line;
use table_listings::Line::*;

/// The listing that goes from a type with explicit discriminants and a tag to a variant.
const FIND_VARIANT: u8 = 4;

// In the type's table.
const OWN_FLAGS: Address = Address {
    base: Rdi,
    offset: FLAGS,
};

const OWN_TAG_SIZE: Address = Address {
    base: Rdi,
    offset: TAG_SIZE,
};

const TAG_OFFSET: Address = Address {
    base: Rdi,
    offset: NICHE_OFFSET,
};

const OWN_FIELD_COUNT: Address = Address {
    base: Rdi,
    offset: FIELD_COUNT,
};

// The tag words, from the table's address less its offsets.
const FIRST_TAG: Address = Address {
    base: Rdi,
    offset: FIRST_OFFSET,
};

const LOWEST: Address = Address {
    base: Rdi,
    offset: FIRST_OFFSET - 8,
};

const TAGGED_COUNT: Address = Address {
    base: Rdi,
    offset: FIRST_OFFSET - 6,
};

const UNTAGGED: Address = Address {
    base: Rdi,
    offset: FIRST_OFFSET - 4,
};

// In the value.
const TAG: Address = Address {
    base: Rsi,
    offset: 0,
};

// How a table leads to its recipe.
const OWN_HEAD: Address = Address {
    base: Rdi,
    offset: HEAD,
};

const DISTANCE_BACK: Address = Address {
    base: Rdi,
    offset: 8,
};

// In the recipe.
const REPR_FLAGS: Address = Address {
    base: Rdi,
    offset: 16,
};

// The same, from as many units on as the variant's index.
const POSITION: Address = Address {
    base: Rdx,
    offset: 20,
};

// In the variant's row.
const ROW_LENGTH: Address = Address {
    base: Rdi,
    offset: 2,
};

// The same, from as many units on as it has fields.
const DISCRIMINANT: Address = Address {
    base: Rdi,
    offset: 4,
};

pub const READ_VARIANT: &[Line] = &[
    Emit(Load(Rax, Bits8, OWN_FLAGS)),
    Emit(Alu(And, Rax, Imm(ENUM as i32))),
    Emit(Alu(Cmp, Rax, Imm(0))),
    Goto(JumpIf(NotEqual), 0),
    Emit(Ret),
    Bind(0),
    Emit(Alu(Add, Rsi, Mem(TAG_OFFSET))),
    Emit(Load(Rcx, Bits8, OWN_TAG_SIZE)),
    // The tag goes in `rsi`, and its mask in `r8`.
    Emit(Alu(Cmp, Rcx, Imm(8))),
    Goto(JumpIf(NotEqual), 1),
    Emit(Load(Rsi, Bits64, TAG)),
    Emit(MovAbs(R8, 0xFFFFFFFFFFFFFFFF)),
    Goto(Jump, 5),
    Bind(1),
    Emit(Alu(Cmp, Rcx, Imm(1))),
    Goto(JumpIf(NotEqual), 2),
    Emit(Load(Rsi, Bits8, TAG)),
    Emit(MovAbs(R8, 0xFF)),
    Goto(Jump, 5),
    Bind(2),
    Emit(Alu(Cmp, Rcx, Imm(4))),
    Goto(JumpIf(NotEqual), 3),
    Emit(Load(Rsi, Bits32, TAG)),
    Emit(MovAbs(R8, 0xFFFFFFFF)),
    Goto(Jump, 5),
    Bind(3),
    Emit(Alu(Cmp, Rcx, Imm(2))),
    Goto(JumpIf(NotEqual), 4),
    Emit(Load(Rsi, Bits16, TAG)),
    Emit(MovAbs(R8, 0xFFFF)),
    Goto(Jump, 5),
    Bind(4),
    Emit(Mov(Rsi, Imm(0))),
    Emit(Mov(R8, Imm(0))),
    Bind(5),
    Emit(Load(Rax, Bits8, OWN_FLAGS)),
    Emit(Alu(And, Rax, Imm(EXPLICIT as i32))),
    Emit(Alu(Cmp, Rax, Imm(0))),
    Goto(JumpIf(Equal), 6),
    Refer(Jump, FIND_VARIANT),
    Bind(6),
    Emit(Load(Rax, Bits16, OWN_FIELD_COUNT)),
    Emit(Imul(Rax, Imm(-8))),
    Emit(Alu(Add, Rdi, Reg(Rax))),
    Emit(Alu(Sub, Rsi, Mem(FIRST_TAG))),
    Emit(Alu(And, Rsi, Reg(R8))),
    Emit(Load(Rdx, Bits16, LOWEST)),
    Emit(Alu(Add, Rdx, Reg(Rsi))),
    Emit(Load(Rax, Bits16, UNTAGGED)),
    Emit(Load(Rcx, Bits16, TAGGED_COUNT)),
    Emit(Alu(Cmp, Rsi, Reg(Rcx))),
    Emit(Cmov(Below, Rax, Rdx)),
    Emit(Ret),
];

pub const WRITE_TAG: &[Line] = &[
    Emit(Load(Rcx, Bits8, OWN_TAG_SIZE)),
    Emit(Alu(Cmp, Rcx, Imm(0))),
    Goto(JumpIf(NotEqual), 0),
    Bind(5),
    Emit(Ret),
    Bind(0),
    Emit(Alu(Add, Rsi, Mem(TAG_OFFSET))),
    Emit(Load(Rax, Bits8, OWN_FLAGS)),
    Emit(Alu(And, Rax, Imm(EXPLICIT as i32))),
    Emit(Alu(Cmp, Rax, Imm(0))),
    Goto(JumpIf(Equal), 6),
    // An explicit discriminant is in the recipe.
    Emit(Mov(Rax, Mem(OWN_HEAD))),
    Emit(Alu(Cmp, Rax, Imm(0))),
    Goto(JumpIf(NotEqual), 7),
    Emit(Alu(Sub, Rdi, Mem(DISTANCE_BACK))),
    Goto(Jump, 8),
    Bind(7),
    Emit(MovAbs(Rdi, 0xFFFFFFFFFFFF)),
    Emit(Alu(And, Rdi, Reg(Rax))),
    Bind(8),
    Emit(Mov(Rax, Reg(Rdx))),
    Emit(Load(R8, Bits16, REPR_FLAGS)),
    Emit(Alu(Cmp, R8, Imm(2))),
    Goto(JumpIf(Below), 9),
    Emit(Alu(Add, Rdx, Reg(Rdx))),
    Emit(Alu(Add, Rdx, Reg(Rdi))),
    Emit(Load(Rax, Bits16, POSITION)),
    Emit(Alu(Add, Rax, Reg(Rax))),
    Emit(Alu(Add, Rdi, Reg(Rax))),
    Emit(Load(Rax, Bits16, ROW_LENGTH)),
    Emit(Alu(Add, Rax, Reg(Rax))),
    Emit(Alu(Add, Rdi, Reg(Rax))),
    Emit(Mov(Rax, Mem(DISCRIMINANT))),
    Goto(Jump, 9),
    Bind(6),
    Emit(Load(Rax, Bits16, OWN_FIELD_COUNT)),
    Emit(Imul(Rax, Imm(-8))),
    Emit(Alu(Add, Rdi, Reg(Rax))),
    Emit(Load(Rax, Bits16, UNTAGGED)),
    Emit(Alu(Cmp, Rdx, Reg(Rax))),
    Goto(JumpIf(Equal), 5),
    Emit(Load(Rax, Bits16, LOWEST)),
    Emit(Alu(Sub, Rdx, Reg(Rax))),
    Emit(Load(Rax, Bits16, TAGGED_COUNT)),
    Emit(Alu(Cmp, Rdx, Reg(Rax))),
    Goto(JumpIf(AboveOrEqual), 5),
    Emit(Mov(Rax, Mem(FIRST_TAG))),
    Emit(Alu(Add, Rax, Reg(Rdx))),
    Bind(9),
    // The tag is in `rax`.
    Emit(Alu(Cmp, Rcx, Imm(8))),
    Goto(JumpIf(NotEqual), 1),
    Emit(Store(Bits64, TAG, Rax)),
    Emit(Ret),
    Bind(1),
    Emit(Alu(Cmp, Rcx, Imm(1))),
    Goto(JumpIf(NotEqual), 2),
    Emit(Store(Bits8, TAG, Rax)),
    Emit(Ret),
    Bind(2),
    Emit(Alu(Cmp, Rcx, Imm(4))),
    Goto(JumpIf(NotEqual), 3),
    Emit(Store(Bits32, TAG, Rax)),
    Emit(Ret),
    Bind(3),
    Emit(Alu(Cmp, Rcx, Imm(2))),
    Goto(JumpIf(NotEqual), 4),
    Emit(Store(Bits16, TAG, Rax)),
    Emit(Ret),
    Bind(4),
    Emit(Ret),
];
