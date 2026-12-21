// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop that only copies, an item a turn, becomes one copy of all its bytes, where no turn reads
//! what an earlier one wrote. `expand` spells that line.

ghost { from Rattle.expand_theory.specs.Running use Begun };
ghost { from Rattle.lower_build.specs.Emits use Whole };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost {
  from Rattle.vector.specs.Items use
    Addressed, Backs, Beside, Copies, Found, LoadOf, Measured, Named, Part, Parts, Placed, Spared,
    work_for
};
ghost { from Rattle.vector.specs.Turns.Ranged use Tabled, Way };
ghost { from Rattle.vector.specs.Sizes use PlanSized };
ghost { from Rattle.vector.specs.View use Found as TurnFound, InTable, len_of };
ghost { from Rattle.vector.specs.Wide use Plain, Tried, Under };
ghost { from Rattle.vector_theory.specs.Guards use GuardsFrom };

use crate::chain::sums::disp_of;
use crate::ranges::{access, require};
use crate::roles::SUMS;
use crate::turn::Turn;
use crate::wide::Try;
use crate::wide::gain::loads_first;
use crate::wide::restoring::{Final, restore};
use crate::wide::guards::{require_count, require_starts};
use crate::{Plan, Tables};
use expand::emit::{bin, bin_to, branch, test};
use expand::moves::{Move, NARROWEST, VECTOR};
use expand::sites::{Lines, is_framed, share_root};
use ids::{Class, Label};
use machine::Size;
use mid::{Addr, Base, BinOp, Cond, Func, Inst, Lengths, Operand, Reg, Term, Work};
use mid_func::build;
use mid_func::operand::{imm, reg};
use support::word;

/// So many items of at most 64 bytes are fewer bytes than a word counts.
const MAX_ITEMS: u64 = 1 << 57;

/// Where the first turn's item is: `disp` bytes past what `start` holds, modulo 2^64.
#[derive(Clone, Copy)]
pub struct Place {
    start: Reg,
    disp: u64,
}

/// Each turn copies `bytes` bytes, which follow those of the turn before or come before them.
#[derive(Clone, Copy)]
pub struct Item {
    from: Place,
    to: Place,
    bytes: u64,
    /// The bases of a load and of a store, which searches read.
    base: Base,
    to_base: Base,
}

/// Whether the row touches bytes from `at` on of the item at `place`.
fn is_at(f: &Func, t: &Turn, p: &Plan, row: usize, place: Place, bytes: u64, at: u64) -> bool
    requires { InTable f.now t.now × Tabled p.now.ranges × (row < len_of f.now t.now) × (at ≤ 64) }
    ensures { result ≡ true → Placed f.now t.now p.now.ranges row place bytes at }
{
    let Some(a) = access(t.row(f, row)) else {
        return false;
    };
    if p.ranges.start(row).id != place.start.id {
        return false;
    }
    if p.ranges.stride(row) != bytes {
        return false;
    }
    if disp_of(a.addr) != word::add(place.disp, at) {
        return false;
    }
    at + word::bytes(a.w) as u64 <= bytes
}

/// The row that loads what the row stores, at the same width.
fn load_of(f: &Func, t: &Turn, row: usize) -> Option<usize>
    requires { InTable f.now t.now × (row < len_of f.now t.now) }
    ensures { LoadOf f.now t.now row result }
{
    let Inst::Store {
        w,
        src: Operand::Reg { reg: value },
        ..
    } = t.row(f, row)
    else {
        return None;
    };
    let load = t.writer(f, value)?;
    match t.row(f, load) {
        Inst::Load { w: loaded, .. } if loaded == w => Some(load),
        _ => None,
    }
}

/// How far into the item the load reads, if it reads within it.
fn offset_of(f: &Func, t: &Turn, row: usize, item: Item) -> u64
    requires { InTable f.now t.now × (row < len_of f.now t.now) }
    ensures { result ≤ 64 }
{
    let Some(a) = access(t.row(f, row)) else {
        return 0;
    };
    let at = word::sub(disp_of(a.addr), item.from.disp);
    if at > 64 { 0 } else { at }
}

/// How many bytes of the item are stored after the row, where `done` are stored before it.
fn stored_after(f: &Func, t: &Turn, p: &Plan, row: usize, item: Item, done: u64) -> Option<u64>
    requires {
        InTable f.now t.now
        × Tabled p.now.ranges
        × (row < len_of f.now t.now)
        × (done ≤ 64)
        × (item.bytes ≤ 64)
    }
    ensures { Part f.now t.now p.now.ranges row item done result }
{
    match t.row(f, row) {
        Inst::Store { w, .. } => {
            let load = load_of(f, t, row)?;
            if is_at(f, t, p, row, item.to, item.bytes, done)
                && is_at(f, t, p, load, item.from, item.bytes, done)
            {
                Some(done + word::bytes(w) as u64)
            } else {
                None
            }
        }
        Inst::Load { .. } => {
            let at = offset_of(f, t, row, item);
            if is_at(f, t, p, row, item.from, item.bytes, at) {
                Some(done)
            } else {
                None
            }
        }
        Inst::Div { .. } => None,
        _ => Some(done),
    }
}

/// Whether the stores write the item in order, each what was loaded at its place in the item.
fn copies(f: &Func, t: &Turn, p: &Plan, item: Item) -> bool
    requires { InTable f.now t.now × Tabled p.now.ranges × (item.bytes ≤ 64) }
    ensures { result ≡ true → Parts f.now t.now p.now.ranges item (len_of f.now t.now) item.bytes }
{
    let mut done = 0;
    let row_end = t.len();
    for row in 0..row_end {
        let Some(more) = stored_after(f, t, p, row, item, done) else {
            return false;
        };
        done = more;
    }
    let _kept = row_end; // The loop's invariant reads this.
    done == item.bytes
}

fn place_of(f: &Func, t: &Turn, p: &Plan, row: usize) -> Place
    requires { InTable f.now t.now × Tabled p.now.ranges × (row < len_of f.now t.now) }
{
    let disp = match access(t.row(f, row)) {
        Some(a) => disp_of(a.addr),
        None => 0,
    };
    Place {
        start: p.ranges.start(row),
        disp,
    }
}

/// The item that the first store suggests.
fn guess(f: &Func, t: &Turn, p: &Plan) -> Option<Item>
    requires { InTable f.now t.now × Tabled p.now.ranges }
{
    for row in 0..t.len() {
        if let Some(load) = load_of(f, t, row) {
            let Inst::Load { addr, .. } = t.row(f, load) else {
                return None;
            };
            let Inst::Store { addr: to, .. } = t.row(f, row) else {
                return None;
            };
            return Some(Item {
                from: place_of(f, t, p, load),
                to: place_of(f, t, p, row),
                bytes: p.ranges.stride(row),
                base: addr.base,
                to_base: to.base,
            });
        }
    }
    None
}

pub fn find(f: &Func, t: &Turn, p: &Plan) -> Option<Item>
    requires { TurnFound f.now t.now × PlanSized p.now }
    ensures { Found f.now t.now p.now result }
{
    if p.roles.nsums != 0 || p.ranges.any_against() || !loads_first(f, t) {
        return None;
    }
    let item = guess(f, t, p)?;
    if item.bytes == 0 || item.bytes > 64 || !copies(f, t, p, item) {
        return None;
    }
    Some(item)
}

/// The fewest bytes that are worth the tests.
fn least(item: Item) -> u32
    ensures { 1 ≤ result }
{
    if item.bytes == 1 { NARROWEST } else { VECTOR }
}

/// Sets the length, and tests it.
fn require_length(out: &mut Func, y: Try, item: Item, m: Move, least: u32, head: Label) -> Label
    requires {
        Sized out.old
        × (y.tests.id < BLOCKS)
        × Begun out.old y.tests.id
        × (head.id < BLOCKS)
        × (item.bytes ≤ 64)
        × (Whole out.old → Named m y out.old.nregs)
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × GuardsFrom m.to.id out.old out.new y.tests.id result.id head.id (Measured y item m least)
    }
{
    bin_to(out, BinOp::Mul, Size::S64, m.len, y.all, imm(item.bytes));
    let enough = test(Cond::Uge, m.len, imm(least as u64));
    let here = require(out, y.tests, enough, head);
    if item.bytes == 1 {
        return here;
    }
    require(out, here, test(Cond::Ule, y.all, imm(MAX_ITEMS)), head)
}

fn address(out: &mut Func, place: Place) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Addressed out.old out.new place result }
{
    bin(out, BinOp::Add, Size::S64, place.start, imm(place.disp))
}

/// How far the lowest item lies below the first.
fn back_for(out: &mut Func, way: u64, item: Item, m: Move) -> Operand
    requires { Sized out.old × (item.bytes ≤ 64) }
    ensures { Sized out.new × Backs out.old out.new way item m result }
{
    if way == 1 {
        return imm(0);
    }
    reg(bin(out, BinOp::Sub, Size::S64, m.len, imm(item.bytes)))
}

/// Sets where the bytes start, and tests that the stores keep behind the loads or clear of them.
fn require_gap(out: &mut Func, block: Label, way: u64, item: Item, m: Move, head: Label) -> Label
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (head.id < BLOCKS)
        × Way way
        × (item.bytes ≤ 64)
        × (Whole out.old
            → (item.from.start.id < m.to.id)
              × (item.to.start.id < m.to.id)
              × (m.from.id ≡ m.to.id + 1)
              × (m.len.id ≡ m.to.id + 2)
              × (m.len.id < out.old.nregs))
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Begun out.new result.id
        × GuardsFrom m.to.id out.old out.new block.id result.id head.id (Spared way item m)
    }
{
    let from = address(out, item.from);
    let to = address(out, item.to);
    let back = back_for(out, way, item, m);
    bin_to(out, BinOp::Sub, Size::S64, m.from, from, back);
    bin_to(out, BinOp::Sub, Size::S64, m.to, to, back);
    let ahead = if way == 1 { to } else { from };
    let behind = if way == 1 { from } else { to };
    let gap = bin(out, BinOp::Sub, Size::S64, ahead, reg(behind));
    require(out, block, test(Cond::Uge, gap, reg(m.len)), head)
}

/// Way 1 rises. `require_gap` shows that the ranges lie as the work asks.
fn work_for(way: u64) -> Work
    ensures { result ≡ work_for way }
{
    if way == 1 { Work::Up } else { Work::Down }
}

/// Writes the copy, which takes every turn, and fills the block of tests. Returns whether that
/// leads to the copy.
pub fn write(f: &Func, out: &mut Func, tables: &Tables, t: &Turn, y: Try, item: Item) -> bool
    requires {
        Sized out.old
        × Plain f.now t.now tables.now y
        × (tables.now.plan.roles.nsums ≡ 0)
        × Copies f.now t.now tables.now.plan.ranges item
        × (Whole out.old
            → Under f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old.nregs
              × (y.tests.id < out.old.nblocks))
    }
    ensures {
        Sized out.new
        × Tried f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old out.new true
    }
{
    let r = &tables.plan.roles;
    let after = build::label(out);
    let to = build::fresh(out, Class::Int);
    let from = build::fresh(out, Class::Int);
    let len = build::fresh(out, Class::Int);
    let m = Move { to, from, len };
    let least = least(item);
    build::start(out, after);
    let copy = Inst::Bulk {
        dst: to,
        src: from,
        len,
        within: Lengths {
            work: work_for(y.way),
            least,
            most: u64::MAX,
        },
    };
    build::push(out, copy);
    let no_sums = Final {
        tips: [len; SUMS],
        totals: [len; SUMS],
    };
    let ok = restore(f, t, tables, out, &no_sums, y.all);
    build::end(out, after, Term::Jump { to: t.exit });
    build::start(out, y.tests);
    let long = require_length(out, y, item, m, least, t.head);
    let counted = require_count(t, r, out, long, y.count);
    let started = require_starts(f, t, r, out, counted);
    let here = require_gap(out, started, y.way, item, m, t.head);
    let next = if ok { after } else { t.head };
    build::end(out, here, Term::Jump { to: next });
    ok
}

/// Whether the loop may repeat what it has just written, as a match of LZ77 does. Lanes take such
/// a loop where it reads far enough back. All locals share the frame, so that tells nothing.
pub fn may_repeat(f: &Func, lines: &Lines, item: Item, way: u64) -> bool {
    way == 1
        && item.bytes == 1
        && !is_framed(f, lines, item.base)
        && share_root(f, lines, item.base, item.to_base)
}

/// As `write`, but where the stores start within the bytes to load, the tests go to the block that
/// is returned, which is yet to be written.
pub fn write_beside(
    f: &Func,
    out: &mut Func,
    tables: &Tables,
    t: &Turn,
    y: Try,
    item: Item,
) -> Label
    requires {
        Sized out.old
        × Plain f.now t.now tables.now y
        × (tables.now.plan.roles.nsums ≡ 0)
        × Copies f.now t.now tables.now.plan.ranges item
        × (Whole out.old
            → Under f.now t.now tables.now.plan.roles tables.now.plan.ranges y out.old.nregs
              × (y.tests.id < out.old.nblocks))
    }
    ensures {
        Sized out.new
        × (result.id < BLOCKS)
        × Beside f.now t.now tables.now.plan.roles tables.now.plan.ranges y result out.old out.new
    }
{
    build::start(out, y.tests);
    let from = address(out, item.from);
    let to = address(out, item.to);
    let gap = bin(out, BinOp::Sub, Size::S64, to, reg(from));
    let rest = build::label(out);
    let tests = build::label(out);
    branch(out, y.tests, test(Cond::Ult, gap, reg(y.all)), rest, tests);
    write(f, out, tables, t, y.at(tests), item);
    rest
}
