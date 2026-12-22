//===- llvm/CodeGen/TargetLowering.h - Target Lowering Info -----*- C++ -*-===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! The jump to the arm that an integer picks.

ghost { from Rattle.mid.types use Otherwise as Else };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.std.specs.Collections.Hashed use entries as entries_of };
ghost { from Rattle.to_mid.specs.Internal.Code use Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Switches use
    AreBelow, AreFound, ChoosesAlike, Enter, IsLonger, IsWordSized, LowersDispatch, Routes,
    cases_at, choices_for, chosen, halves_for, low_case, with_high
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, HasLong, IsSet as IsSet_, IsSound, Knows, Stays, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use IsSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use types_of };
ghost { from Rattle.to_mid.specs.Internal.Words.Pairs use IsShort };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };

use crate::builder::{Builder, Word, number};
use crate::function::{Lowering, is_general};
use crate::operator::long::{Long, long};
use crate::pair;
use ids::{Case, Class, Label};
use mid::{Cond, Inst, Otherwise, Reg, Test};
use mir::{List, Operand};
use std::collections::HashMap;

/// Where the code goes for a key. The first choice with the key counts.
#[derive(Clone, Copy)]
pub struct Choice {
    pub key: u128,
    pub to: Label,
}

/// The low words of the keys that have this high word.
#[derive(Drop)]
pub struct Group {
    pub high: u64,
    pub cases: Vec<Case>,
}

pub(crate) fn add_choices(choices: &mut Vec<Choice>, mut keys: List<'_, u128>, to: Label)
    ensures { choices.new ≡ choices.old ++ choices_for keys to }
{
    while let Some(key) = keys.next() {
        choices.push(Choice { key, to });
    }
}

/// How many lines above a switch are read.
const MAX_ABOVE: usize = 24;

/// The number below which a line above assumes the value to be, or 0.
pub(crate) fn assumed_count(lines: &[Inst], value: Operand) -> u32 {
    let Operand::Copy(local) = value else {
        return 0;
    };
    let mut wanted = local;
    let end = lines.len();
    for back in 0..end.min(MAX_ABOVE) {
        let line = lines[end - 1 - back];
        match line {
            Inst::Move {
                dst,
                src: Word::Reg { reg },
            } if dst.id == wanted => wanted = reg.id,
            Inst::Set {
                test: Test::Int {
                    cond: Cond::Ult,
                    lhs: Word::Reg { reg },
                    rhs: Word::Imm { bits },
                    ..
                },
                ..
            } if reg.id == wanted && bits <= MAX_ROWS => return bits as u32,
            _ => {}
        }
    }
    0
}

/// The most rows of a switch that lists all its numbers.
const MAX_ROWS: u64 = 128;

/// What `expand` asks of a table: this many spans of keys, with fewer than so many rows for each.
const TABLE_SPANS: u32 = 5;

const ROWS_PER_SPAN: u32 = 12;

/// What it asks of 1 to 3 masks: so many tests to replace, among numbers that a word has bits for.
/// The numbers are LLVM's.
const MIN_TESTS: [u32; 3] = [3, 5, 6];

const REACH: u32 = 63;

fn leads(choices: &[Choice], key: u128, back: u128, to: Label) -> bool {
    key >= back
        && choices
            .iter()
            .any(|c| c.key == key - back && c.to.id == to.id)
}

/// Whether the switch becomes a table or masks as it is. A few tests stay a few tests.
fn needs_no_search(choices: &[Choice], count: u32) -> bool {
    let (mut spans, mut tests, mut ways) = (0u32, 0u32, 0usize);
    let (mut least, mut most) = (u128::MAX, 0);
    let mut last = None;
    for &Choice { key, to } in choices {
        let goes_on = leads(choices, key, 1, to);
        spans = spans.saturating_add(!goes_on as u32);
        tests = tests.saturating_add(!(goes_on && leads(choices, key, 2, to)) as u32);
        ways = ways.saturating_add((last != Some(to.id)) as usize);
        last = Some(to.id);
        (least, most) = (least.min(key), most.max(key));
    }
    if spans >= TABLE_SPANS && count < ROWS_PER_SPAN.saturating_mul(spans) {
        // Where most numbers lie beside the keys, the test before the table is predicted.
        return most.saturating_sub(least) >= (count / 2) as u128;
    }
    1 <= ways && ways <= MIN_TESTS.len() && count <= REACH && tests >= MIN_TESTS[ways - 1]
}

fn target(choices: &[Choice], key: u128, default: Label) -> Label
    ensures { Else.Goto result ≡ chosen choices.now (Else.Goto default) key }
{
    for &choice in choices {
        if choice.key == key {
            return choice.to;
        }
    }
    default
}

fn are_below(choices: &[Choice], count: u32) -> bool
    ensures { IsTrue result → AreBelow choices.now count }
{
    for &choice in choices {
        if choice.key >= count as u128 {
            return false;
        }
    }
    true
}

/// The same choices, with one in order for each number below `count`. Where the value is known to
/// be such a number, `simplify` then drops the default.
pub(crate) fn filled(choices: Vec<Choice>, count: u32, otherwise: Otherwise) -> Vec<Choice>
    ensures { ChoosesAlike result choices otherwise }
{
    let Otherwise::Goto { to: default } = otherwise else {
        return choices;
    };
    if !are_below(&choices, count) || !needs_no_search(&choices, count) {
        return choices;
    }
    let mut rows = Vec::new();
    for number in 0..count {
        let key = number as u128;
        let to = target(&choices, key, default);
        rows.push(Choice { key, to });
    }
    rows
}

pub(crate) fn dispatch<level l>(
    pass: &mut Lowering<'_>,
    value: Operand,
    choices: &[Choice],
    otherwise: Otherwise,
)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (named_by value) × IsSized pass.old value }
    ensures value { LowersDispatch pass.old pass.new (operand_of value) choices.now otherwise }
    ensures exists { Stays pass.old pass.new }
{
    if exceeds_word(pass, value) {
        return dispatch_long(pass, value, choices, otherwise);
    }

    let key = pass.word(value);
    let on = pass.out.register(Class::Int, key);
    pass.out.switch(on, &short_cases(choices), otherwise);
}

fn exceeds_word(pass: &Lowering<'_>, value: Operand) -> bool
    requires { IsSet_ pass.now × Knows pass.now (named_by value) × IsSized pass.now value }
    ensures short { IsFalse result → IsWordSized pass.now (operand_of value) }
    ensures long { IsTrue result → IsLonger pass.now (operand_of value) }
{
    let ty = pass.type_of(value);
    if is_general(ty) {
        return false;
    }
    pair::size_in(pass.layouts, ty) > 8
}

fn dispatch_long<level l>(
    pass: &mut Lowering<'_>,
    value: Operand,
    choices: &[Choice],
    otherwise: Otherwise,
)
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × Knows pass.old (named_by value) }
    requires long { IsLonger pass.old (operand_of value) }
    ensures value { LowersDispatch pass.old pass.new (operand_of value) choices.now otherwise }
    ensures exists { Stays pass.old pass.new }
{
    let both = halves(pass, value);
    let low = pass.out.register(Class::Int, both.low);
    let high = pass.out.register(Class::Int, both.high);
    route(&mut pass.out, low, high, choices, otherwise);
}

fn halves(pass: &Lowering<'_>, value: Operand) -> Long
    requires { IsSet_ pass.now × Knows pass.now (named_by value) }
    ensures value { result ≡ halves_for (length (types_of pass.now)) value }
    ensures short { IsShort result.low }
    ensures exists { HasLong pass.now.out result }
{
    match value {
        Operand::WideConstant(_, bits) => long(number(low_word(bits)), number(high_word(bits))),
        _ => pair::pair(pass, value),
    }
}

/// Switches on the high word, to a block that switches on the low one.
fn route(out: &mut Builder, low: Reg, high: Reg, choices: &[Choice], otherwise: Otherwise)
    requires { IsSound out.old }
    ensures value {
        Writes out.old out.new λ graph from _. Routes low high otherwise graph choices.now from
    }
    ensures exists { Grows out.old out.new }
{
    let groups = grouped(choices);
    let start = out.new_label();
    out.jump(start);
    let entries = write_groups(out, low, &groups, otherwise);
    out.bind(start);
    out.switch(high, &entries, otherwise);
}

/// Gives the case that leads to each group's block.
fn write_groups(out: &mut Builder, low: Reg, groups: &[Group], otherwise: Otherwise) -> Vec<Case>
    requires { IsSound out.old }
    ensures value {
        Writes out.old out.new λ graph _ _. Enter low otherwise graph groups.now result
    }
    ensures exists { Grows out.old out.new }
{
    let mut entries = Vec::new();
    for group in groups {
        let to = out.new_label();
        out.bind(to);
        out.switch(low, &group.cases, otherwise);
        entries.push(Case {
            key: group.high,
            to,
        });
    }
    entries
}

fn grouped(choices: &[Choice]) -> Vec<Group>
    ensures { (high : ℕ) → cases_at high result ≡ with_high high choices.now }
{
    let mut groups = Vec::new();
    let mut positions = HashMap::new();
    for &choice in choices {
        add_choice(&mut groups, &mut positions, choice);
    }
    groups
}

fn add_choice(groups: &mut Vec<Group>, positions: &mut HashMap<u64, usize>, choice: Choice)
    requires { AreFound groups.old (entries_of positions.old) }
    ensures found { AreFound groups.new (entries_of positions.new) }
    ensures value {
        (high : ℕ)
        → cases_at high groups.new
          ≡ cases_at high groups.old ++ with_high high [ choice ]
    }
{
    let (high, case) = (high_word(choice.key), low_case(choice));
    if let Some(&position) = positions.get(&high) {
        return groups[position].cases.push(case);
    }

    positions.insert(high, groups.len());
    let mut cases = Vec::new();
    cases.push(case);
    groups.push(Group { high, cases });
}

/// The keys that fit in a word.
fn short_cases(choices: &[Choice]) -> Vec<Case>
    ensures { result ≡ with_high 0 choices.now }
{
    let mut cases = Vec::new();
    for &choice in choices {
        if high_word(choice.key) == 0 {
            cases.push(low_case(choice));
        }
    }
    cases
}

fn low_case(choice: Choice) -> Case
    ensures { result ≡ low_case choice }
{
    Case {
        key: low_word(choice.key),
        to: choice.to,
    }
}

fn high_word(bits: u128) -> u64
    ensures { result ≡ bits / 2 ^ 64 }
{
    (bits >> 64) as u64
}

fn low_word(bits: u128) -> u64
    ensures { result ≡ bits % 2 ^ 64 }
{
    (bits & u64::MAX as u128) as u64
}
