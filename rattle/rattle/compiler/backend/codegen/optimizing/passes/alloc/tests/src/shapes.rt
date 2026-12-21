// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Functions with more values than registers.

use crate::write::{FIRST, alu, call, compare_behind, jmp, jne, mov, open, ret, start, table};
use ids::Run;
use wide_x64_low::Func;
use x64::AluOp;
use x64_convention::KEPT;

const RAX: u32 = x64::RAX.n;

const RSI: u32 = x64::RSI.n;

const RDI: u32 = x64::RDI.n;

/// The block of `many_arms` that runs on each turn of its loop, before the arms.
pub const HEAD: u32 = 1;

/// A loop whose head adds to a sum, and whose arms each change one of many other values.
pub fn many_arms(f: &mut Func) {
    let (arms, values) = (32, 14);
    let (sum, step, index, first) = (FIRST, FIRST + 1, FIRST + 2, FIRST + 5);
    let (latch, exit) = (HEAD + 1 + arms, HEAD + 2 + arms);
    open(f, exit + 1, 5 + values);
    mov(f, sum, RDI);
    mov(f, step, RSI);
    for k in 0..values {
        mov(f, first + k, sum);
        alu(f, AluOp::Add, sum, step);
    }
    jmp(f, 0, HEAD, 0);

    start(f, HEAD);
    alu(f, AluOp::Add, sum, step);
    mov(f, index, sum);
    let first_arm = HEAD + 1;
    let run = Run {
        first: first_arm,
        len: arms,
    };
    table(f, HEAD, index, run, 1);
    for k in 0..arms {
        start(f, first_arm + k);
        alu(f, AluOp::Add, first + k % values, first + (k + 1) % values);
        alu(f, AluOp::Xor, first + k % values, first + (k + 2) % values);
        jmp(f, first_arm + k, latch, 1);
    }
    start(f, latch);
    alu(f, AluOp::Cmp, sum, step);
    jne(f, latch, HEAD, exit, 1);

    start(f, exit);
    for k in 0..values {
        alu(f, AluOp::Xor, sum, first + k);
    }
    mov(f, RAX, sum);
    ret(f, exit);
}

/// Both arguments outlive a call, which only one arm makes.
pub fn call_in_one_arm(f: &mut Func) {
    let (first, second) = (FIRST, FIRST + 1);
    open(f, 3, 2);
    mov(f, first, RDI);
    mov(f, second, RSI);
    alu(f, AluOp::Cmp, first, second);
    jne(f, 0, 2, 1, 0);

    start(f, 1);
    mov(f, RDI, second);
    mov(f, RSI, first);
    call(f, 1);
    jmp(f, 1, 2, 0);

    start(f, 2);
    alu(f, AluOp::Cmp, first, second);
    mov(f, RAX, first);
    alu(f, AluOp::Add, RAX, second);
    ret(f, 2);
}

/// The block of `slow_way` that calls. Those before it don't.
pub const SLOW: u32 = 3;

/// Two tests lead to one block that calls, and the way past both returns at once.
pub fn slow_way(f: &mut Func) {
    let (a, b) = (FIRST, FIRST + 1);
    open(f, SLOW + 1, 2);
    mov(f, a, RDI);
    mov(f, b, RSI);
    alu(f, AluOp::Cmp, a, b);
    jne(f, 0, SLOW, 1, 0);

    start(f, 1);
    alu(f, AluOp::Add, a, b);
    jne(f, 1, SLOW, 2, 0);

    start(f, 2);
    mov(f, RAX, a);
    ret(f, 2);

    start(f, SLOW);
    mov(f, RDI, a);
    mov(f, RSI, b);
    call(f, 1);
    alu(f, AluOp::Add, RAX, a);
    alu(f, AluOp::Add, RAX, b);
    ret(f, SLOW);
}

/// One arm returns at once, and the other, block 1, calls and then loops.
pub fn call_then_loop(f: &mut Func) {
    let (a, b) = (FIRST, FIRST + 1);
    open(f, 4, 2);
    mov(f, a, RDI);
    mov(f, b, RSI);
    alu(f, AluOp::Cmp, a, b);
    jne(f, 0, 1, 3, 0);

    start(f, 1);
    mov(f, RDI, a);
    mov(f, RSI, b);
    call(f, 1);
    jmp(f, 1, 2, 0);

    start(f, 2);
    alu(f, AluOp::Add, a, b);
    jne(f, 2, 2, 3, 1);

    start(f, 3);
    mov(f, RAX, a);
    ret(f, 3);
}

/// One way into a loop sets `late`, and the other leaves it unset. Each arm of the loop calls, and
/// other values have the registers that calls keep.
pub fn set_on_one_way(f: &mut Func) {
    let (late, first, values) = (FIRST, FIRST + 1, KEPT.len() as u32);
    open(f, 8, 1 + values);
    for k in 0..values {
        mov(f, first + k, RDI);
        alu(f, AluOp::Add, first + k, RSI);
    }
    jne(f, 0, 2, 1, 0);

    start(f, 1);
    mov(f, late, RSI);
    jmp(f, 1, 2, 0);

    start(f, 2);
    for k in 0..values {
        alu(f, AluOp::Cmp, late, first + k);
    }
    jmp(f, 2, 3, 0);

    for test in [3, 5] {
        start(f, test);
        for k in 0..values {
            alu(f, AluOp::Add, first + k, first + (k + 1) % values);
            alu(f, AluOp::Xor, first + k, first + (k + 2) % values);
        }
        alu(f, AluOp::Cmp, late, first);
        alu(f, AluOp::Cmp, late, first + 1);
        jne(f, test, test + 2, test + 1, 1);

        start(f, test + 1);
        mov(f, RDI, first);
        mov(f, RSI, first + 1);
        call(f, 1);
        jmp(f, test + 1, if test == 3 { 5 } else { 3 }, 1);
    }

    start(f, 7);
    mov(f, RAX, late);
    ret(f, 7);
}

/// A loop in which block 2 calls, where the word behind the first argument is `tag`. The ways join
/// at a block of `work` lines and a test.
pub fn call_for_tag(f: &mut Func, tag: i32, calls_first: bool, work: u32) {
    let (a, b) = (FIRST, FIRST + 1);
    open(f, 5, 2);
    mov(f, a, RDI);
    mov(f, b, RSI);
    jmp(f, 0, 1, 0);

    start(f, 1);
    if calls_first {
        call(f, 1);
    }
    compare_behind(f, a, tag);
    jne(f, 1, 3, 2, 1);

    start(f, 2);
    mov(f, RDI, a);
    mov(f, RSI, a);
    call(f, 1);
    jmp(f, 2, 3, 1);

    start(f, 3);
    for _ in 0..work {
        alu(f, AluOp::Add, a, b);
    }
    alu(f, AluOp::Cmp, a, b);
    jne(f, 3, 1, 4, 1);

    start(f, 4);
    mov(f, RAX, a);
    ret(f, 4);
}
