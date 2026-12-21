// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A loop whose sums are tested for overflow gets a version for the turns in which none can
//! overflow. A count of such turns is set where each sum is low, and the facts of the check decide
//! the tests.

mod parts;

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.simplify.specs.Bounds.Copying use Grew };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Renaming use EndsIn };
ghost {
  from Rattle.simplify.specs.TheConstants use
    motion-versions-plan-AT_ONCE as AT_ONCE, motion-versions-plan-FACTS as FACTS
};
ghost { from Rattle.simplify.specs.Bounds.Unrolling use Turns };
ghost { from Rattle.simplify.specs.Checks.Versions use Fits, Gathered as Gathered_, Listed };
ghost { from RattleLemmas.Options use IfSome };

use crate::branches::copies::redirect;
use crate::motion::versions::check::facts::Alive;
use crate::motion::versions::check::room::{decides, has_turns};
use crate::motion::versions::loops::Wanted;
use crate::motion::versions::plan::{AT_ONCE, Place, Plan};
use crate::motion::versions::search::blocks::{Blocks, MAX_BLOCKS, has};
use crate::motion::versions::search::count;
use crate::motion::versions::search::count::{Count, is_counted};
use crate::motion::versions::write::{claim, copy_block, enough, name_set, new_block};
use crate::unroll::copying::set_end;
use crate::unroll::peel::Loop;
use ids::{Class, ENTRY, Label, Run};
use machine::Size;
use mid::{BLOCKS, BinOp, Func, Inst, Operand, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg};
use parts::{Parts, is_low, may_have};

/// What is known as control enters each block, where it goes if its test is decided, and the
/// blocks that it still enters.
#[derive(Drop)]
struct Ways {
    known: [u64; MAX_BLOCKS],
    jumps: [Option<Label>; MAX_BLOCKS],
    entered: u32,
}

fn alive(set: Run, mask: u64) -> Alive
    ensures { result.set ≡ set }
{
    let mut on = [false; AT_ONCE];
    for k in 0..AT_ONCE {
        on[k] = (mask >> k) & 1 == 1;
    }
    Alive { set, on }
}

fn mask_of(a: &Alive) -> u64 {
    let mut mask = 0;
    for k in 0..AT_ONCE {
        mask |= (a.on[k] as u64) << k;
    }
    mask
}

fn walked(f: &Func, plan: &Plan, rows: Run, start: Alive) -> Alive
    requires { Fits start × (rows.first + rows.len ≤ INSTS) }
    ensures { Fits result }
{
    let mut now = start;
    for row in rows.first..rows.first + rows.len {
        now = now.step(plan, &f.insts[row as usize]);
    }
    now
}

fn jump_of(term: &Term, now: &Alive, plan: &Plan) -> Option<Label>
    requires { Fits now.now }
{
    let Term::Branch { test, yes, no } = *term else {
        return None;
    };
    match decides(now, plan, test)? {
        true => Some(yes),
        false => Some(no),
    }
}

/// Whether a test that stays, and may leave the loop, is of counters.
fn counts(f: &Func, blocks: &Blocks, k: usize) -> bool
    requires { Good f.now × Listed f.now blocks.now × (k < blocks.now.len) }
{
    let term = &f.blocks[blocks.list[k].id as usize].term;
    match *term {
        Term::Jump { .. } => true,
        Term::Branch { .. } if blocks.next[k].count_ones() == 2 => true,
        Term::Branch {
            test: Test::Int { lhs, rhs, .. },
            ..
        } => is_counted(f, blocks, lhs) && is_counted(f, blocks, rhs),
        _ => false,
    }
}

impl Ways {
    /// Whether each turn keeps the room of the sums, and some test is decided.
    fn find(&mut self, f: &Func, blocks: &Blocks, plan: &Plan, parts: &Parts, set: Run) -> bool
        requires {
            Good f.now
            × Listed f.now blocks.now
            × (set.len ≤ AT_ONCE)
            × (set.first + set.len ≤ FACTS)
        }
    {
        self.known[0] = parts.fresh | parts.spent;
        let (mut round, mut any) = (u64::MAX, false);
        for k in 0..blocks.len {
            if !has(self.entered, k) {
                continue;
            }
            let now = walked(f, plan, blocks.rows(f, k), alive(set, self.known[k]));
            self.jumps[k] = jump_of(&f.blocks[blocks.list[k].id as usize].term, &now, plan);
            let next = match self.jumps[k] {
                Some(to) => blocks.only(to),
                None => blocks.next[k],
            };
            if self.jumps[k].is_none() && !counts(f, blocks, k) {
                return false;
            }
            any |= self.jumps[k].is_some();
            self.entered |= next;
            let after = mask_of(&now);
            if has(next, 0) {
                round &= after;
            }
            for to in 1..blocks.len {
                if has(next, to) {
                    self.known[to] &= after;
                }
            }
        }
        any && round & parts.spent == parts.spent
    }
}

/// A block of one difference, into the count of turns.
fn counting(out: &mut Func, block: Label, turns: Reg, lhs: Operand, less: u64, to: Label)
    requires { Sized out.old × EndsIn out.old × (block.id < BLOCKS) × (to.id < BLOCKS) }
    ensures { Grew out.old out.new }
{
    build::start(out, block);
    let line = Inst::Bin {
        op: BinOp::Sub,
        s: Size::S64,
        dst: turns,
        lhs,
        rhs: imm(less),
    };
    build::push(out, line);
    build::end(out, block, Term::Jump { to });
}

fn testing(out: &mut Func, block: Label, test: Test, yes: Label, no: Label)
    requires {
        Sized out.old × EndsIn out.old × (block.id < BLOCKS) × (yes.id < BLOCKS) × (no.id < BLOCKS)
    }
    ensures { Grew out.old out.new }
{
    build::start(out, block);
    build::end(out, block, Term::Branch { test, yes, no });
}

fn copy_with_jump(
    f: &Func,
    out: &mut Func,
    blocks: &Blocks,
    k: usize,
    new: Label,
    jump: Option<Label>,
)
    requires {
        Good f.now
        × Listed f.now blocks.now
        × (k < blocks.now.len)
        × Sized out.old
        × EndsIn out.old
        × (new.id < BLOCKS)
    }
    ensures { Grew out.old out.new }
{
    copy_block(f, out, blocks, k, new);
    if let Some(to) = jump {
        if (to.id as usize) < BLOCKS && (new.id as usize) < out.nblocks {
            set_end(out, new, Term::Jump { to });
        }
    }
}

/// The tests that each sum is low. Returns the block after them.
fn test_lows(out: &mut Func, plan: &mut Plan, parts: &Parts, set: Run, at: (Label, Label)) -> Label
    requires {
        Gathered_ parts.now
        × Sized out.old
        × EndsIn out.old
        × (at.0.id < BLOCKS)
        × (at.1.id < BLOCKS)
    }
    ensures { Grew out.old out.new × (result.id < BLOCKS) }
{
    let (mut block, head) = at;
    let mut known = 0;
    for k in 0..parts.nsums {
        claim(plan, block, Place::Before { block: head }, set, known);
        let next = new_block(out);
        testing(out, block, is_low(parts.sums[k]), next, head);
        known |= parts.sums[k].low;
        block = next;
    }
    claim(plan, block, Place::Before { block: head }, set, known);
    block
}

/// The count of a loop whose sums may lose their tests.
pub fn find(turns: &Loop, blocks: &mut Blocks, wanted: Wanted) -> Option<Count>
    requires { Turns turns.now }
    ensures { IfSome result λ t. Listed turns.now.f.now blocks.new × (0 < blocks.new.len) }
{
    if wanted != Wanted::Words || !blocks.list(turns) || blocks.len == 0 {
        return None;
    }
    if !may_have(turns.f, blocks) || !blocks.are_plain(turns.f) {
        return None;
    }
    let count = count::find(turns.f, blocks)?;
    if count.is_loaded { None } else { Some(count) }
}

/// Writes the version, whose facts go from `first` on, if the loop is to have one. Returns how many
/// facts it took.
pub fn write(
    f: &Func,
    out: &mut Func,
    plan: &mut Plan,
    blocks: &Blocks,
    count: Count,
    first: usize,
) -> usize
    requires {
        Good f.now
        × Listed f.now blocks.now
        × (0 < blocks.now.len)
        × Sized out.old
        × EndsIn out.old
        × (f.now.nblocks ≤ out.old.nblocks)
        × (first + AT_ONCE ≤ FACTS)
    }
    ensures { Grew out.old out.new × (result ≤ AT_ONCE) }
{
    let turns = build::fresh(out, Class::Int);
    let mut parts = Parts::new(turns);
    if !parts.find(f, blocks) {
        return 0;
    }
    for k in 0..parts.len {
        plan.facts[first + k] = parts.facts[k];
    }
    let set = Run {
        first: first as u32,
        len: parts.len as u32,
    };
    let mut ways = Ways {
        known: [u64::MAX; MAX_BLOCKS],
        jumps: [None; MAX_BLOCKS],
        entered: 1,
    };
    if !ways.find(f, blocks, plan, &parts, set) {
        return 0;
    }
    let head = blocks.list[0];
    let place = Place::Before { block: head };
    let mut names = [ENTRY; MAX_BLOCKS];
    name_set(out, ways.entered, &mut names);
    let (entry, lows) = (new_block(out), new_block(out));
    for b in 0..f.nblocks {
        let block = Label { id: b as u32 };
        if blocks.only(block) == 0 {
            redirect(out, block, head, entry);
        }
    }
    claim(plan, entry, place, set, 0);
    enough(out, entry, count, lows, head);
    let start = test_lows(out, plan, &parts, set, (lows, head));
    let (again, spend) = (new_block(out), new_block(out));
    counting(out, start, turns, imm(parts.turns), 0, again);
    claim(plan, again, place, set, parts.spent);
    testing(out, again, has_turns(turns), spend, head);
    claim(plan, spend, place, set, parts.spent | parts.left);
    counting(out, spend, turns, reg(turns), 1, names[0]);
    let mut ways_on = names;
    ways_on[0] = again;
    for k in 0..blocks.len {
        if !has(ways.entered, k) {
            continue;
        }
        let block = blocks.list[k];
        claim(plan, names[k], Place::Start { block }, set, ways.known[k]);
        copy_with_jump(f, out, blocks, k, names[k], ways.jumps[k]);
        crate::motion::versions::last::lead_on(out, blocks, names[k], &ways_on);
    }
    parts.len
}
