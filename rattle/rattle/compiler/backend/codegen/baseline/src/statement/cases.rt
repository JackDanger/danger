// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Jumps on an integer's value, by tests, a binary search or a table.

ghost { from Rattle.assembler.specs.Labels use IsMade };
ghost { from Rattle.x64_backend.specs.Statements.Cases use AreMade, HasLabels, Searches, key_at };
ghost { from Rattle.x64_backend.specs.Emits use Adds };
ghost { from Rattle.x64_backend.specs.Statements.Keys use IsRising };
ghost { use Rattle.x64_refinement.specs.Internal.Statement.Cases as spec };

use crate::codegen::Codegen;
use crate::long::values::word_at;
use crate::statement::keys::{rising, table_entries};
use assembler::Instruction::*;
use assembler::Register::*;
use assembler::Source::{Imm, Reg};
use assembler::{AluOp, Condition, Label, RelativeOp, Unbound};

/// A key, and where the code goes for it.
pub type Case = (u128, Label);

/// Up to this many keys are tested in turn.
const MOST_TESTS: usize = 4;

/// Jumps to the first case whose key is `rax`, or `rdx:rax`, and to `default` if there is none.
pub fn jump_to_case(pass: &mut Codegen<'_>, cases: Vec<Case>, is_long: bool, default: Label)
    requires { AreMade pass.old.asm cases default }
    ensures { Adds pass.old pass.new (spec.JumpToCase is_long cases default) }
{
    if cases.len() <= MOST_TESTS {
        test_each(pass, &cases, is_long);
        return pass.jump_to(default);
    }
    search(pass, &rising(cases), is_long, default);
}

/// Halves the cases until each part has few keys, or dense ones.
fn search(pass: &mut Codegen<'_>, cases: &[Case], is_long: bool, default: Label)
    requires made { AreMade pass.old.asm cases.now default }
    requires rising { IsRising cases.now }
    ensures { Adds pass.old pass.new (spec.JumpToCase is_long cases.now default) }
{
    // The upper halves to come, each with the index at which it ends.
    let mut later: Vec<(Unbound, usize)> = Vec::new();
    let mut start = 0;
    let mut end = cases.len();

    'parts: loop {
        if jump_at_once(pass, cases, start, end, is_long, default) {
            let Some((upper, upper_end)) = later.pop() else {
                return;
            };
            pass.bind_label(upper);
            start = end;
            end = upper_end;
        } else {
            let middle = start + (end - start) / 2;
            let upper = pass.fresh_label();
            jump_if_at_least(pass, key_at(cases, middle), is_long, upper.label());
            later.push((upper, end));
            end = middle;
        }
    }
}

/// Finishes the search among some of the cases, unless they should be halved.
fn jump_at_once(
    pass: &mut Codegen<'_>,
    cases: &[Case],
    start: usize,
    end: usize,
    is_long: bool,
    default: Label,
) -> bool
    requires made { AreMade pass.old.asm cases.now default }
    requires rising { IsRising cases.now }
    requires inside { (start ≤ end) × (end ≤ length cases.now) × (0 < start → start < end) }
    ensures jumps {
        result ≡ true → Adds pass.old pass.new (Searches is_long cases.now default start end)
    }
    ensures waits { result ≡ false → (pass.new ≡ pass.old) × (start + 2 ≤ end) }
{
    if end - start <= MOST_TESTS {
        test_each(pass, &cases[start..end], is_long);
        pass.jump_to(default);
        return true;
    }

    let first = key_at(cases, start);
    let Some(count) = table_entries(first, key_at(cases, end - 1), end - start) else {
        return false;
    };
    enter_table(pass, first as u64, count, is_long, default);
    write_table(pass, cases, start, end, count, default);
    true
}

fn test_each(pass: &mut Codegen<'_>, cases: &[Case], is_long: bool)
    requires { HasLabels pass.old.asm cases.now }
    ensures { Adds pass.old pass.new (spec.JumpOnCases is_long cases.now) }
{
    for (key, label) in cases {
        jump_on_key(pass, *key, is_long, *label);
    }
}

fn jump_on_key(pass: &mut Codegen<'_>, key: u128, is_long: bool, label: Label)
    requires { IsMade pass.old.asm label }
    ensures { Adds pass.old pass.new (spec.JumpOnKey is_long key label) }
{
    if is_long {
        return pass.jump_if_long(key, label);
    }
    compare_word(pass, Condition::Equal, key, label);
}

fn jump_if_at_least(pass: &mut Codegen<'_>, key: u128, is_long: bool, label: Label)
    requires { IsMade pass.old.asm label }
    ensures { Adds pass.old pass.new (spec.JumpIfAtLeast is_long key label) }
{
    if !is_long {
        return compare_word(pass, Condition::AboveOrEqual, key, label);
    }

    pass.load_word(Rcx, word_at(key, 0));
    pass.emit(Mov(Rsi, Reg(Rdx)));
    pass.emit(Alu(AluOp::Cmp, Rax, Reg(Rcx)));
    pass.load_word(Rcx, word_at(key, 8));
    pass.emit(Alu(AluOp::Sbb, Rsi, Reg(Rcx)));
    pass.asm
        .jump(RelativeOp::JumpIf(Condition::AboveOrEqual), label);
}

/// Jumps if `rax` equals the key, or reaches it.
fn compare_word(pass: &mut Codegen<'_>, condition: Condition, key: u128, label: Label)
    requires { IsMade pass.old.asm label }
    ensures { Adds pass.old pass.new (spec.CompareWord condition key label) }
{
    // No narrower integer is this large.
    if key > u64::MAX as u128 {
        return;
    }

    let source = pass.word(key as u64, Rcx);
    pass.jump_if(Rax, condition, source, label);
}

/// Jumps into the table that follows, each of whose entries is a jump of five bytes.
fn enter_table(pass: &mut Codegen<'_>, first: u64, count: u64, is_long: bool, default: Label)
    requires { IsMade pass.old.asm default }
    ensures { Adds pass.old pass.new (spec.EnterTable is_long first count default) }
{
    leave_if_wide(pass, is_long, default);
    subtract(pass, first);
    compare_word(pass, Condition::AboveOrEqual, count as u128, default);
    jump_to_entry(pass);
}

fn leave_if_wide(pass: &mut Codegen<'_>, is_long: bool, default: Label)
    requires { IsMade pass.old.asm default }
    ensures { Adds pass.old pass.new (spec.LeaveIfWide is_long default) }
{
    if is_long {
        pass.jump_if(Rdx, Condition::NotEqual, Imm(0), default);
    }
}

fn subtract(pass: &mut Codegen<'_>, first: u64)
    ensures { Adds pass.old pass.new (spec.Subtract first) }
{
    if first != 0 {
        let first = pass.word(first, Rcx);
        pass.emit(Alu(AluOp::Sub, Rax, first));
    }
}

fn jump_to_entry(pass: &mut Codegen<'_>)
    ensures { Adds pass.old pass.new spec.JumpToEntry }
{
    let table = pass.fresh_label();

    pass.asm.jump(RelativeOp::LoadAddress(Rcx), table.label());
    pass.emit(Imul(Rax, Imm(5)));
    pass.emit(Alu(AluOp::Add, Rax, Reg(Rcx)));
    pass.emit(JumpIndirect(Rax));
    pass.bind_label(table);
}

fn write_table(
    pass: &mut Codegen<'_>,
    cases: &[Case],
    start: usize,
    end: usize,
    count: u64,
    default: Label,
)
    requires made { AreMade pass.old.asm cases.now default }
    requires rising { IsRising cases.now }
    requires inside { (start < end) × (end ≤ length cases.now) }
    requires spans { key_at cases.now start + count ≡ key_at cases.now (end - 1) + 1 }
    ensures {
        Adds pass.old pass.new
          (spec.Entries (spec.target_of cases.now default) (key_at cases.now start) count)
    }
{
    let first = key_at(cases, start);
    let mut next = start;

    for entry in 0..count {
        if key_at(cases, next) == first + entry as u128 {
            pass.jump_to(cases[next].1);
            next += 1;
        } else {
            pass.jump_to(default);
        }
    }
}

fn key_at(cases: &[Case], index: usize) -> u128
    requires { index < length cases.now }
    ensures { result ≡ key_at cases.now index }
{
    cases[index].0
}
