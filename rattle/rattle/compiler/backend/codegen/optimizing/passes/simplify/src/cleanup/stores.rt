// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Merges two stores of adjacent parts of one word, or of two constants, to adjacent bytes, if
//! nothing between them touches memory. The merged store takes the place of the second.

ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below as Below_, Within as Within_, operand_regs };
ghost { from Rattle.mid.specs.TheConstants use INSTS, REGS };
ghost { from Rattle.mid_flow.specs.Same use SameEdges };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_, SsaBy };
ghost {
  from Rattle.simplify.specs.Merging use
    LastAccess, Noted, OneMerge, QuietBetween, ShiftedIn, Took, Traced, WriterIs, Writers
};
ghost { from RattleLemmas.Widths use bits };

use crate::analyses::Analyses;
use crate::edit;
use crate::edit::Written;
use crate::link::Link;
use crate::ssa::roles::{Role, Roles};
use ids::{Class, Run};
use machine::{Size, Width};
use mid::{Addr, BinOp, Func, INSTS, Inst, Operand, REGS, Term};
use mid_func::operand::{imm, reg, same, same_start};
use mid_func::{build, lanes};
use support::word;

#[derive(Drop)]
pub struct Tables {
    /// The row of a reached block that writes each register.
    pub writer: [Link; REGS],
    /// The rows that a reached block holds.
    pub taken: [bool; INSTS],
}

impl Tables {
    /// Marks the rows up to the first that is already marked, and answers whether there was none.
    fn take(&mut self, insts: Run) -> bool
        requires { Within_ insts INSTS }
        ensures { Took self.old self.new insts result }
    {
        for row in insts.first..insts.first + insts.len {
            if self.taken[row as usize] {
                return false;
            }
            self.taken[row as usize] = true;
        }
        true
    }
}

/// Whether two stores of less than a word follow one another, with no other access between.
pub fn may_merge(f: &Func) -> bool
    requires { Good f.now }
{
    let mut follows = false;
    for row in 0..f.ninsts {
        match f.insts[row] {
            Inst::Store { w: Width::W64, .. }
            | Inst::Load { .. }
            | Inst::Copy { .. }
            | Inst::Bulk { .. }
            | Inst::Call { .. } => follows = false,
            Inst::Store { .. } => {
                if follows {
                    return true;
                }
                follows = true;
            }
            _ => {}
        }
    }
    false
}

/// Rows change in place, so a function in which two reached blocks share a row is left as it is.
pub fn merge(f: &mut Func, a: &Analyses, roles: &mut Roles, t: &mut Tables)
    requires { Good f.old × SsaBy f.old a.now roles.old × (length roles.old.of ≡ REGS) }
    ensures { Kept_ f.old f.new × (length roles.new.of ≡ REGS) × SameEdges f.old f.new }
{
    for r in 0..f.nregs {
        t.writer[r] = Link::End;
    }
    for row in 0..f.ninsts {
        t.taken[row] = false;
    }
    for i in 0..a.graph.norder {
        let insts = f.blocks[a.dom.preorder[i].id as usize].insts;
        if !t.take(insts) {
            return;
        }
        note_writers(f, t, insts);
    }
    for i in 0..a.graph.norder {
        let insts = f.blocks[a.dom.preorder[i].id as usize].insts;
        for row in insts.first..insts.first + insts.len {
            while merge_with_last(f, roles, t, insts.first, row) {}
        }
    }
}

/// The most bytes of registers that the run stores one above another.
fn bytes_in_a_row(f: &Func, insts: Run) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut last = None;
    let mut len: u32 = 0;
    let mut most = 0;
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Store {
            w: Width::W8,
            addr,
            src: Operand::Reg { .. },
        } = inst
        {
            len = if follows(last, addr) {
                len.saturating_add(1)
            } else {
                1
            };
            most = most.max(len);
            last = Some(addr);
        }
    }
    most
}

/// Whether the run stores a number in a byte next to one that it stores from a register.
fn mixes_numbers(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let (mut last, mut was_number) = (None, false);
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        if let Inst::Store {
            w: Width::W8,
            addr,
            src,
        } = inst
        {
            let is_number = matches!(src, Operand::Imm { .. });
            if follows(last, addr) && is_number != was_number {
                return true;
            }
            (last, was_number) = (Some(addr), is_number);
        }
    }
    false
}

fn follows(last: Option<Addr>, above: Addr) -> bool {
    match last {
        Some(below) => same_start(below, above) && below.disp as i64 + 1 == above.disp as i64,
        None => false,
    }
}

/// Whether a loop of one block may store a word byte by byte, which `vector` would otherwise split
/// into bytes. Items of three bytes, or with numbers among them, would merge in part, which `vector`
/// does not take.
pub fn parts_words_in_loop(f: &Func) -> bool
    requires { Good f.now }
{
    let mut any = false;
    for b in 0..f.nblocks {
        let block = &f.blocks[b];
        if let Term::Branch { yes, no, .. } = block.term {
            if yes.id as usize == b || no.id as usize == b {
                let bytes = bytes_in_a_row(f, block.insts);
                if bytes > 1 && (!bytes.is_power_of_two() || mixes_numbers(f, block.insts)) {
                    return false;
                }
                any |= bytes > 1;
            }
        }
    }
    any
}

fn note_writers(f: &Func, t: &mut Tables, insts: Run)
    requires { Good f.now × Within_ insts f.now.ninsts × Writers f.now t.old }
    ensures { Writers f.now t.new × Noted t.old t.new insts × (t.new.taken ≡ t.old.taken) }
{
    for row in insts.first..insts.first + insts.len {
        if let Written::One { dst } = edit::written_by(&f.insts[row as usize]) {
            t.writer[dst.id as usize] = Link::Row { row };
        }
    }
}

/// The instruction that writes the operand. `Nop`, which no rule matches, if there is none.
fn writer(f: &Func, t: &Tables, operand: Operand) -> Inst
    requires { Good f.now × Writers f.now t.now × Below_ f.now.nregs (operand_regs operand) }
    ensures { WriterIs f.now t.now operand result }
{
    if let Operand::Reg { reg } = operand {
        if let Link::Row { row } = t.writer[reg.id as usize] {
            return f.insts[row as usize];
        }
    }
    Inst::Nop
}

/// The bits of `word` from `shift` up.
#[derive(Drop)]
struct Part {
    word: Operand,
    shift: u64,
}

const MAX_DEPTH: u32 = 8;

/// Traces the low `len` bits of `stored` back through shifts and extensions.
fn origin(f: &Func, t: &Tables, stored: Operand, len: u64) -> Part
    requires {
        Good f.now
        × Writers f.now t.now
        × Below_ f.now.nregs (operand_regs stored)
        × (len ≤ 64)
        × (0 < len)
    }
    ensures { Traced f.now t.now len stored 0 result.word result.shift × (result.shift + len ≤ 64) }
{
    let (mut word, mut shift) = (stored, 0);
    for counter in 0..MAX_DEPTH {
        match writer(f, t, word) {
            Inst::Zext { from, src, .. } if shift + len <= word::bits(from) as u64 => {
                word = reg(src);
            }
            Inst::Bin {
                op: BinOp::Shr,
                s,
                lhs,
                rhs: Operand::Imm { bits },
                ..
            } if bits < 64 && shift + bits + len <= word::bits(word::width_of(s)) as u64 => {
                word = lhs;
                shift += bits;
            }
            _ => break,
        }
    }
    Part { word, shift }
}

#[derive(Drop)]
struct TwoParts {
    low: Part,
    high: Part,
}

/// Where the low bits of two stored words come from. Two constants are the halves of a third.
fn halves(f: &Func, t: &Tables, low: Operand, high: Operand, w: Width) -> TwoParts
    requires {
        Good f.now
        × Writers f.now t.now
        × Below_ f.now.nregs (operand_regs low)
        × Below_ f.now.nregs (operand_regs high)
    }
    ensures {
        Traced f.now t.now (bits (width w)) low 0 result.low.word result.low.shift
        × (result.low.shift + bits (width w) ≤ 64)
        × Traced f.now t.now (bits (width w)) high 0 result.high.word result.high.shift
        × (result.high.shift + bits (width w) ≤ 64)
    }
{
    let len = word::bits(w) as u64;
    if let Operand::Imm { bits: x } = low {
        if let Operand::Imm { bits: y } = high {
            if len < 64 {
                let word = imm(word::low(w, x) | word::low(w, y) << len);
                return TwoParts {
                    low: Part { word, shift: 0 },
                    high: Part { word, shift: len },
                };
            }
        }
    }
    TwoParts {
        low: origin(f, t, low, len),
        high: origin(f, t, high, len),
    }
}

/// The last row of `first .. row` that touches memory.
fn last_access(f: &Func, first: u32, row: u32) -> Link
    requires { Good f.now × (first ≤ row) × (row < f.now.ninsts) }
    ensures { LastAccess f.now first row result }
{
    let mut at = row;
    while at > first {
        at -= 1;
        match f.insts[at as usize] {
            Inst::Load { .. }
            | Inst::Store { .. }
            | Inst::Copy { .. }
            | Inst::Bulk { .. }
            | Inst::Call { .. } => {
                return Link::Row { row: at };
            }
            _ => {}
        }
    }
    Link::End
}

fn merge_with_last(f: &mut Func, roles: &mut Roles, t: &mut Tables, first: u32, row: u32) -> bool
    requires {
        Good f.old
        × Writers f.old t.old
        × (first ≤ row)
        × (row < f.old.ninsts)
        × (length roles.old.of ≡ REGS)
    }
    ensures { OneMerge f.old f.new t.old t.new first row result × (length roles.new.of ≡ REGS) }
{
    if let Inst::Store { .. } = f.insts[row as usize] {
        if let Link::Row { row: last } = last_access(f, first, row) {
            return merge_rows(f, roles, t, last, row);
        }
    }
    false
}

fn merge_rows(f: &mut Func, roles: &mut Roles, t: &mut Tables, last: u32, row: u32) -> bool
    requires {
        Good f.old
        × Writers f.old t.old
        × (last < row)
        × (row < f.old.ninsts)
        × QuietBetween f.old last row
        × (length roles.old.of ≡ REGS)
    }
    ensures { OneMerge f.old f.new t.old t.new last row result × (length roles.new.of ≡ REGS) }
{
    let Inst::Store {
        w,
        addr: above,
        src,
    } = f.insts[row as usize]
    else {
        return false;
    };
    let Inst::Store {
        w: width,
        addr,
        src: lower,
    } = f.insts[last as usize]
    else {
        return false;
    };
    let adjacent = same_start(addr, above)
        && addr.disp as i64 + word::bytes(w) as i64 == above.disp as i64;
    let len = word::bits(w) as u64;
    let TwoParts { low: a, high: b } = halves(f, t, lower, src, w);
    let fits = w == width && w != Width::W64 && f.nregs < REGS;
    if adjacent && fits && same(a.word, b.word) && a.shift + len == b.shift {
        let src = shifted_in(f, roles, t, last, a);
        f.insts[row as usize] = Inst::Store {
            w: lanes::twice(w),
            addr,
            src,
        };
        return true;
    }
    false
}

/// Replaces the row by the shift that extracts the part, and returns the result.
fn shifted_in(f: &mut Func, roles: &mut Roles, t: &mut Tables, row: u32, part: Part) -> Operand
    requires {
        Sized f.old × (f.old.nregs < REGS) × (row < f.old.ninsts) × (length roles.old.of ≡ REGS)
    }
    ensures {
        ShiftedIn f.old f.new t.old t.new row part.word part.shift result
        × (length roles.new.of ≡ REGS)
    }
{
    if part.shift == 0 {
        f.insts[row as usize] = Inst::Nop;
        return part.word;
    }
    let dst = build::fresh(f, Class::Int);
    roles.of[dst.id as usize] = Role::Value;
    t.writer[dst.id as usize] = Link::Row { row };
    let rhs = imm(part.shift);
    f.insts[row as usize] = Inst::Bin {
        op: BinOp::Shr,
        s: Size::S64,
        dst,
        lhs: part.word,
        rhs,
    };
    reg(dst)
}
