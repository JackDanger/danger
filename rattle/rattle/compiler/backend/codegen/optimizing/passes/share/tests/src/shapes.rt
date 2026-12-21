// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions whose blocks end alike, and functions with empty blocks.

use crate::write::{alu, answer, call, frame_address, havoc, jmp, jne, mov, open, ret, start};
use wide_x64_low::Func;
use x64::AluOp;

pub const RAX: u32 = x64::RAX.n;

const RBP: u32 = x64::RBP.n;

pub const RSI: u32 = x64::RSI.n;

pub const RDI: u32 = x64::RDI.n;

/// Two arms of three lines after a move, which meet at block 4, one by way of the empty block 3.
pub fn arms(f: &mut Func, last: AluOp, depth: u8) {
    open(f, 5);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    mov(f, RAX, RDI);
    alu(f, AluOp::Add, RAX, RSI);
    alu(f, AluOp::Xor, RAX, RDI);
    alu(f, AluOp::Sub, RAX, RSI);
    jmp(f, 1, 4);
    mov(f, RAX, RSI);
    alu(f, AluOp::Add, RAX, RSI);
    alu(f, AluOp::Xor, RAX, RDI);
    alu(f, last, RAX, RSI);
    jmp(f, 2, 3);
    jmp(f, 3, 4);
    ret(f, 4);
    f.blocks[1].depth = depth;
    f.blocks[2].depth = depth;
}

/// Two equal arms of one line, in a loop.
pub fn equal_arms(f: &mut Func) {
    open(f, 4);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    for b in 1..3 {
        mov(f, RAX, RDI);
        jmp(f, b, 3);
        f.blocks[b as usize].depth = 3;
    }
    ret(f, 3);
}

/// Two equal branches with no line before them, in a loop.
pub fn bare_branches(f: &mut Func) {
    open(f, 5);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    for b in 1..3 {
        jne(f, b, 3, 4);
        f.blocks[b as usize].depth = 3;
    }
    mov(f, RAX, RDI);
    jmp(f, 3, 4);
    ret(f, 4);
}

/// One arm returns what a call gives, and the other a word of its own.
pub fn call_or_move(f: &mut Func) {
    open(f, 3);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    call(f, 1);
    ret(f, 1);
    start(f, 2);
    mov(f, RAX, RSI);
    ret(f, 2);
}

/// A word waits in `holder` while the call is made.
pub fn across_a_call(f: &mut Func, callee: u32, holder: u32) {
    open(f, 1);
    mov(f, holder, RDI);
    call(f, callee);
    alu(f, AluOp::Add, RAX, holder);
    ret(f, 0);
}

/// The caller's `rbp` waits in `holder`, while `rbp` may point into the frame.
pub fn around_a_call(f: &mut Func, holder: Option<u32>, is_based: bool) {
    open(f, 1);
    if let Some(holder) = holder {
        mov(f, holder, RBP);
    }
    if is_based {
        frame_address(f, RBP);
    }
    call(f, 1);
    if let Some(holder) = holder {
        mov(f, RBP, holder);
    }
    ret(f, 0);
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Dropped {
    Answer,
    Sum,
}

/// A line that writes `reg`, or a havoc in its place.
pub fn may_be_unused(f: &mut Func, line: Option<Dropped>, reg: u32, is_read: bool) {
    open(f, 1);
    alu(f, AluOp::Cmp, RDI, RSI);
    match line {
        Some(Dropped::Answer) => answer(f, reg),
        Some(Dropped::Sum) => alu(f, AluOp::Add, reg, RSI),
        None => havoc(f, reg),
    }
    mov(f, RAX, if is_read { reg } else { RDI });
    ret(f, 0);
}

/// How the three arms of `fan` end.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum End {
    Return,
    Branch,
}

/// Three arms. All end in the same two lines, and the last two arms are alike.
pub fn fan(f: &mut Func, end: End) {
    open(f, 7);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    for arm in 1..4 {
        mov(f, RAX, RDI);
        alu(f, if arm == 1 { AluOp::Or } else { AluOp::And }, RAX, RSI);
        alu(f, AluOp::Add, RAX, RSI);
        alu(f, AluOp::Sub, RAX, RDI);
        match end {
            End::Return => ret(f, arm),
            End::Branch => jne(f, arm, 5, 6),
        }
        start(f, arm + 1);
    }
    jmp(f, 4, 3);
    ret(f, 5);
    start(f, 6);
    mov(f, RAX, RSI);
    ret(f, 6);
}

/// The entry's lines are also the last of block 1.
pub fn like_entry(f: &mut Func) {
    open(f, 3);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    alu(f, AluOp::Add, RDI, RSI);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 1, 1, 2);
    mov(f, RAX, RDI);
    ret(f, 2);
}

/// Blocks 3 and 4 are alike. Once block 4 jumps to block 3, so that block 2 does too, blocks 1 and
/// 2 end alike.
pub fn meets_later(f: &mut Func) {
    open(f, 5);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    for arm in 1..3 {
        mov(f, RAX, if arm == 1 { RDI } else { RSI });
        alu(f, AluOp::Add, RAX, RSI);
        alu(f, AluOp::Xor, RAX, RDI);
        jmp(f, arm, arm + 2);
    }
    alu(f, AluOp::Sub, RAX, RDI);
    ret(f, 3);
    start(f, 4);
    alu(f, AluOp::Sub, RAX, RDI);
    ret(f, 4);
}

/// One arm returns, and the other reaches a cycle of `around` empty blocks past `before` more.
pub fn into_a_loop(f: &mut Func, before: u32, around: u32) {
    let first = 2 + before;
    let count = first + around;
    open(f, count as usize);
    alu(f, AluOp::Cmp, RDI, RSI);
    jne(f, 0, 1, 2);
    mov(f, RAX, RDI);
    ret(f, 1);
    start(f, 2);
    for b in 2..count - 1 {
        jmp(f, b, b + 1);
    }
    jmp(f, count - 1, first);
}

/// The entry reaches the return past `count` empty blocks.
pub fn past_empty_blocks(f: &mut Func, count: u32) {
    open(f, count as usize + 2);
    mov(f, RAX, RDI);
    for b in 0..count + 1 {
        jmp(f, b, b + 1);
    }
    ret(f, count + 1);
}
