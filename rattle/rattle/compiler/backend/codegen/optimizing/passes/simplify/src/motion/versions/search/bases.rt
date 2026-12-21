// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The words that a loop loads in order to reach others, as a closure's captures or a borrowed
//! field.

ghost { from Rattle.mid.specs.TheConstants use INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Checks.Versions use Few, Listed };

use crate::motion::versions::search::blocks::{Blocks, has};
use crate::motion::versions::search::count::{step_of, writer};
use crate::motion::versions::search::words::{Range, Words, written};
use ids::{Label, Run};
use mid::{Addr, Base, BinOp, Func, Index, Inst, Operand, Reg, Term, Test};
use mid_func::operand::reg;

/// A word that the turn before loaded comes by two moves.
const MAX_MOVES: u32 = 2;

/// The line that makes the value.
fn source(f: &Func, blocks: &Blocks, x: Operand) -> Option<Inst>
    requires { Good f.now × Listed f.now blocks.now }
{
    let mut line = writer(f, blocks, x)?;
    for counter in 0..MAX_MOVES {
        if let Inst::Move { src, .. } = line {
            line = writer(f, blocks, src)?;
        }
    }
    Some(line)
}

/// The word that gives the address its base, if the address lies at a fixed distance from it.
fn base_of(f: &Func, blocks: &Blocks, words: &Words, at: Addr) -> u32
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    let (Base::Reg { reg: base }, Index::None) = (at.base, at.index) else {
        return 0;
    };
    let Some(Inst::Load { w, addr, .. }) = source(f, blocks, reg(base)) else {
        return 0;
    };
    match words.at(w, addr) {
        Some(k) => 1 << k,
        None => 0,
    }
}

/// The base of a word at this distance from it, of which `x` is one step on, as a length is.
fn stepped(f: &Func, blocks: &Blocks, words: &Words, x: Operand, disp: i32) -> u32
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    let Some(
        Inst::Bin {
            op: BinOp::Add,
            lhs,
            rhs: Operand::Imm { .. },
            ..
        },
    ) = source(f, blocks, x)
    else {
        return 0;
    };
    match source(f, blocks, lhs) {
        Some(Inst::Load { addr, .. }) if addr.disp == disp => base_of(f, blocks, words, addr),
        _ => 0,
    }
}

fn is_counter(f: &Func, blocks: &Blocks, r: Reg) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    let Some(Inst::Move { .. }) = writer(f, blocks, reg(r)) else {
        return false;
    };
    step_of(f, blocks, reg(r)).is_some()
}

/// The base of the word that points to the items, if a counter goes along them.
fn walked(f: &Func, blocks: &Blocks, words: &Words, at: Addr) -> u32
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    let (Base::Reg { reg: items }, Index::Scaled { reg: index, .. }) = (at.base, at.index) else {
        return 0;
    };
    if !is_counter(f, blocks, index) {
        return 0;
    }
    match source(f, blocks, reg(items)) {
        Some(Inst::Load { addr, .. }) => base_of(f, blocks, words, addr),
        _ => 0,
    }
}

fn bases_in(f: &Func, blocks: &Blocks, words: &Words, rows: Run) -> u32
    requires {
        Good f.now × Listed f.now blocks.now × Few words.now × (rows.first + rows.len ≤ INSTS)
    }
{
    let mut set = 0;
    for row in rows.first..rows.first + rows.len {
        if let Inst::Store { addr, src, .. } = f.insts[row as usize] {
            set |= base_of(f, blocks, words, addr) & stepped(f, blocks, words, src, addr.disp);
            set |= walked(f, blocks, words, addr);
        }
    }
    set
}

/// The words behind which each turn counts, or goes along items.
fn counted_behind(f: &Func, blocks: &Blocks, words: &Words) -> u32
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    let mut set = 0;
    for k in 0..blocks.len {
        if has(blocks.copied, k) && blocks.is_on_each_way(k) {
            set |= bases_in(f, blocks, words, blocks.rows(f, k));
        }
    }
    set
}

/// Those words, the words that lead to them, and the words beside either, which ask no more tests.
pub fn among(f: &Func, blocks: &Blocks, words: &Words) -> u32
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    let mut set = counted_behind(f, blocks, words);
    for back in 0..words.len {
        let k = words.len - 1 - back;
        if has(set, k) {
            set |= base_of(f, blocks, words, words.of[k].at);
        }
    }
    let mut near = set;
    for k in 0..words.len {
        let (at, len) = (words.of[k].at, 0);
        near |= (words.any_by(set, Range { at, len }) as u32) << k;
    }
    near
}

/// Whether the register counts, or holds a word behind a base, as a length is.
fn goes_along(f: &Func, blocks: &Blocks, words: &Words, r: Reg) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    if let Some(Inst::Load { addr, .. }) = source(f, blocks, reg(r)) {
        return base_of(f, blocks, words, addr) != 0;
    }
    is_counter(f, blocks, r)
}

/// Whether a row writes at a place that data gives: its test would stay in each turn.
fn strays_in(f: &Func, blocks: &Blocks, words: &Words, rows: Run) -> bool
    requires {
        Good f.now × Listed f.now blocks.now × Few words.now × (rows.first + rows.len ≤ INSTS)
    }
{
    for row in rows.first..rows.first + rows.len {
        if let Some(Range { at, .. }) = written(&f.insts[row as usize]) {
            let is_known = match at.index {
                Index::Scaled { reg, .. } => goes_along(f, blocks, words, reg),
                Index::None => base_of(f, blocks, words, at) != 0,
            };
            if !is_known && !blocks.keep_address(f, at) {
                return true;
            }
        }
    }
    false
}

pub fn has_stray(f: &Func, blocks: &Blocks, words: &Words) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    for k in 0..blocks.len {
        if has(blocks.copied, k) && strays_in(f, blocks, words, blocks.rows(f, k)) {
            return true;
        }
    }
    false
}

/// Whether the loop ends by a count. One that ends by data may make too few turns to gain.
pub fn ends_by_count(f: &Func, blocks: &Blocks, words: &Words) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    for k in 0..blocks.len {
        if leaves_by_count(f, blocks, words, blocks.list[k]) {
            return true;
        }
    }
    false
}

fn leaves_by_count(f: &Func, blocks: &Blocks, words: &Words, from: Label) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now × (from.id < f.now.nblocks) }
{
    let term = f.blocks[from.id as usize].term;
    let Term::Branch {
        test: Test::Int { lhs, rhs, .. },
        yes,
        no,
    } = term
    else {
        return false;
    };
    if !goes_on_outside(f, blocks, yes) && !goes_on_outside(f, blocks, no) {
        return false;
    }
    if counts(f, blocks, words, lhs) {
        return true;
    }
    counts(f, blocks, words, rhs)
}

fn goes_on_outside(f: &Func, blocks: &Blocks, to: Label) -> bool
    requires { Good f.now × Listed f.now blocks.now × (to.id < f.now.nblocks) }
{
    let term = &f.blocks[to.id as usize].term;
    blocks.only(to) == 0 && !matches!(*term, Term::Stuck)
}

fn counts(f: &Func, blocks: &Blocks, words: &Words, x: Operand) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    match x {
        Operand::Reg { reg } => goes_along(f, blocks, words, reg),
        Operand::Imm { .. } => false,
    }
}

pub fn has_counted(f: &Func, blocks: &Blocks, words: &Words) -> bool
    requires { Good f.now × Listed f.now blocks.now × Few words.now }
{
    counted_behind(f, blocks, words) != 0
}
