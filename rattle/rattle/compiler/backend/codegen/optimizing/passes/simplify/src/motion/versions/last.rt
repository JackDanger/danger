// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop gets a copy for its last turn: where a turn takes the lesser of what is left and a
//! number, as `chunks` does, so that the walk knows what each takes, or where what follows reads a
//! value that lanes would hold.

ghost { from Rattle.mid.specs.Grown use RowsStay, Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost {
  from Rattle.simplify.specs.TheConstants use motion-versions-search-blocks-MAX_BLOCKS as MAX_BLOCKS
};
ghost { from Rattle.simplify.specs.Checks.Versions use Listed, Near };

use crate::branches::copies::redirect;
use crate::motion::versions::plan::{Place, Plan};
use crate::motion::versions::search::blocks::{Blocks, MAX_BLOCKS};
use crate::motion::versions::search::count::writer;
use crate::motion::versions::write::{claim, copy_block, difference, name_set, new_block};
use ids::{ENTRY, Label, Run};
use machine::Width;
use mid::{BLOCKS, BinOp, Cond, Func, INSTS, Inst, Operand, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};
use support::{run, word};

/// What a turn takes, and of what.
#[derive(Clone, Copy)]
struct Share {
    test: Test,
    left: Operand,
    taken: Operand,
}

fn share_at(inst: &Inst) -> Option<Share> {
    let Inst::Select { test, dst, yes, no } = *inst else {
        return None;
    };
    let Test::Int { lhs, rhs, .. } = test else {
        return None;
    };
    let is_number = matches!(rhs, Operand::Imm { .. });
    let picks = same(yes, lhs) && same(no, rhs) || same(yes, rhs) && same(no, lhs);
    if !is_number || !picks {
        return None;
    }
    Some(Share {
        test,
        left: lhs,
        taken: reg(dst),
    })
}

fn is_rest(inst: &Inst, share: Share) -> bool {
    match *inst {
        Inst::Bin {
            op: BinOp::Sub,
            lhs,
            rhs,
            ..
        } => same(lhs, share.left) && same(rhs, share.taken),
        _ => false,
    }
}

fn takes_away(f: &Func, rows: Run, share: Share) -> bool
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if is_rest(&f.insts[row as usize], share) {
            return true;
        }
    }
    false
}

fn with_left(test: Test, left: Operand) -> Test {
    match test {
        Test::Int { cond, w, rhs, .. } => Test::Int {
            cond,
            w,
            lhs: left,
            rhs,
        },
        Test::Float { .. } => test,
    }
}

/// What tells the turns apart before the head: the test, of its left side less `less`. The copy
/// takes the way of `is_last`.
#[derive(Clone, Copy)]
pub struct Choice {
    test: Test,
    less: u64,
    is_last: bool,
}

/// For a turn that takes the lesser.
pub fn find(f: &Func, blocks: &Blocks) -> Option<Choice>
    requires { Good f.now × Listed f.now blocks.now × (0 < blocks.now.len) }
{
    let rows = blocks.rows(f, 0);
    for row in rows.first..rows.first + rows.len {
        let Some(share) = share_at(&f.insts[row as usize]) else {
            continue;
        };
        if !takes_away(f, rows, share) {
            continue;
        }
        if let Some(Inst::Move { src, .. }) = writer(f, blocks, share.left) {
            return Some(Choice {
                test: with_left(share.test, src),
                less: 0,
                is_last: true,
            });
        }
    }
    None
}

/// The step that the select takes round a ring, as `(i + 1) % n` does.
fn ring_at(f: &Func, blocks: &Blocks, inst: &Inst) -> Option<Choice>
    requires { Good f.now × Listed f.now blocks.now × (0 < blocks.now.len) }
{
    let Inst::Select { test, no, .. } = *inst else {
        return None;
    };
    let Test::Int {
        cond: Cond::Uge,
        w: Width::W64,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    if !same(lhs, no) || writer(f, blocks, rhs).is_some() {
        return None;
    }
    let Some(
        Inst::Bin {
            op: BinOp::Add,
            lhs: held,
            rhs: Operand::Imm { bits },
            ..
        },
    ) = writer(f, blocks, lhs)
    else {
        return None;
    };
    let Some(Inst::Move { src, .. }) = writer(f, blocks, held) else {
        return None;
    };
    if !counts(f, blocks, src, held) || !ends_at(f, blocks, rhs) {
        return None;
    }
    Some(Choice {
        test: with_left(test, src),
        less: word::neg(bits),
        is_last: true,
    })
}

/// Whether a turn hands on what it took, and a number more.
fn counts(f: &Func, blocks: &Blocks, handed: Operand, taken: Operand) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    let Some(Inst::Move { src, .. }) = writer(f, blocks, handed) else {
        return false;
    };
    match writer(f, blocks, src) {
        Some(
            Inst::Bin {
                op: BinOp::Add,
                lhs,
                rhs: Operand::Imm { .. },
                ..
            },
        ) => same(lhs, taken),
        _ => false,
    }
}

/// Whether a block of the loop ends by a test against the limit.
fn ends_at(f: &Func, blocks: &Blocks, limit: Operand) -> bool
    requires { Good f.now × Listed f.now blocks.now }
{
    for k in 0..blocks.len {
        let term = f.blocks[blocks.list[k].id as usize % BLOCKS].term;
        if let Term::Branch {
            test: Test::Int { rhs, .. },
            ..
        } = term
        {
            if same(rhs, limit) {
                return true;
            }
        }
    }
    false
}

/// For a counter whose step goes round a ring in the last turns alone.
pub fn find_ring(f: &Func, blocks: &Blocks) -> Option<Choice>
    requires { Good f.now × Listed f.now blocks.now × (0 < blocks.now.len) }
{
    for k in 0..blocks.len {
        let rows = blocks.rows(f, k);
        for row in rows.first..rows.first + rows.len {
            if let Some(choice) = ring_at(f, blocks, &f.insts[row as usize]) {
                return Some(choice);
            }
        }
    }
    None
}

fn stores(f: &Func, rows: Run, x: Operand) -> bool
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if let Inst::Store { src, .. } = f.insts[row as usize] {
            if same(src, x) {
                return true;
            }
        }
    }
    false
}

fn moves(f: &Func, rows: Run, x: Operand) -> bool
    requires { rows.first + rows.len ≤ INSTS }
{
    for row in rows.first..rows.first + rows.len {
        if let Inst::Move { src, .. } = f.insts[row as usize] {
            if same(src, x) {
                return true;
            }
        }
    }
    false
}

/// Whether each turn makes the value for memory alone, as a lane is made. What a turn hands on, as a
/// sum or a hash, is no such value.
fn is_data(f: &Func, blocks: &Blocks, x: Operand) -> bool
    requires { Good f.now × Listed f.now blocks.now × (0 < blocks.now.len) }
{
    let rows = blocks.rows(f, 0);
    writer(f, blocks, x).is_some() && stores(f, rows, x) && !moves(f, rows, x)
}

fn stores_data(f: &Func, blocks: &Blocks, rows: Run) -> bool
    requires {
        Good f.now
        × Listed f.now blocks.now
        × (0 < blocks.now.len)
        × (rows.first + rows.len ≤ INSTS)
    }
{
    for row in rows.first..rows.first + rows.len {
        if let Inst::Store { src, .. } = f.insts[row as usize] {
            if is_data(f, blocks, src) {
                return true;
            }
        }
    }
    false
}

/// For a loop of one block, after which a value of the last turn is stored.
pub fn find_kept(f: &Func, blocks: &Blocks) -> Option<Choice>
    requires { Good f.now × Listed f.now blocks.now × (0 < blocks.now.len) }
{
    let head = blocks.list[0];
    let term = &f.blocks[head.id as usize].term;
    let Term::Branch { test, yes, no } = *term else {
        return None;
    };
    let Test::Int { lhs, .. } = test else {
        return None;
    };
    let rows = f.blocks[no.id as usize % BLOCKS].insts;
    if blocks.len != 1 || yes.id != head.id || !run::within(rows, INSTS) {
        return None;
    }
    if !stores_data(f, blocks, rows) {
        return None;
    }
    let Some(
        Inst::Bin {
            op: BinOp::Add,
            lhs: held,
            rhs: Operand::Imm { bits },
            ..
        },
    ) = writer(f, blocks, lhs)
    else {
        return None;
    };
    let Some(Inst::Move { src, .. }) = writer(f, blocks, held) else {
        return None;
    };
    Some(Choice {
        test: with_left(test, src),
        less: word::neg(bits),
        is_last: false,
    })
}

fn lead_in(out: &mut Func, count: usize, head: Label, to: Label)
    requires { Sized out.old × EndsIn out.old × (count ≤ out.old.nblocks) × (to.id < BLOCKS) }
    ensures { Grew out.old out.new }
{
    for b in 0..count {
        redirect(out, Label { id: b as u32 }, head, to);
    }
}

pub fn lead_on(out: &mut Func, blocks: &Blocks, block: Label, names: &[Label; MAX_BLOCKS])
    requires { Sized out.old × EndsIn out.old × Near names.now × (blocks.now.len ≤ MAX_BLOCKS) }
    ensures { Grew out.old out.new }
{
    if block.id as usize >= out.nblocks {
        return;
    }
    for to in 0..blocks.len {
        redirect(out, block, blocks.list[to], names[to]);
    }
}

fn lessened(out: &mut Func, choice: Choice) -> Test
    requires { Sized out.old }
    ensures { Sized out.new × RowsStay out.old out.new × (out.old.ninsts ≤ out.new.ninsts) }
{
    match choice.test {
        Test::Int { lhs, .. } if choice.less != 0 => {
            with_left(choice.test, reg(difference(out, lhs, imm(choice.less))))
        }
        _ => choice.test,
    }
}

/// Puts the test before the head. Both ways make a turn, and come back to it.
pub fn write(f: &Func, out: &mut Func, plan: &mut Plan, blocks: &Blocks, choice: Choice)
    requires {
        Good f.now
        × Listed f.now blocks.now
        × (0 < blocks.now.len)
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
    }
    ensures { Grew out.old out.new }
{
    let head = blocks.list[0];
    let mut names = [ENTRY; MAX_BLOCKS];
    name_set(out, u32::MAX >> (MAX_BLOCKS - blocks.len), &mut names);
    let entry = new_block(out);
    lead_in(out, f.nblocks, head, entry);
    claim(plan, entry, Place::Before { block: head }, run::EMPTY, 0);
    build::start(out, entry);
    let test = lessened(out, choice);
    let (yes, no) = if choice.is_last {
        (names[0], head)
    } else {
        (head, names[0])
    };
    build::end(out, entry, Term::Branch { test, yes, no });
    let mut ways = names;
    ways[0] = entry;
    for k in 0..blocks.len {
        let block = blocks.list[k];
        claim(plan, names[k], Place::Start { block }, run::EMPTY, 0);
        copy_block(f, out, blocks, k, names[k]);
        lead_on(out, blocks, names[k], &ways);
    }
}
