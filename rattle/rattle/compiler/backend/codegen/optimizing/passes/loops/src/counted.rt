// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks that a loop ends. Every way on from a block leaves the loop or comes to one test, and two
//! counters that differ while the test stays come closer by 1 on every way round.

ghost { from Rattle.counted_theory.specs.Counted use Counted, Ways };
ghost { from Rattle.counted_theory.specs.Sums use parts };
ghost { from Rattle.idle_theory.specs.Escapes use AlwaysEscapes };
ghost {
  from Rattle.loops.specs.Counting use
    CanWalk, Closes, ClosesIn, Continues, Followed, Gains, along, walked, walking
};
ghost { from Rattle.mid.specs.Graph use graph };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Shaped };
ghost { from Rattle.mid_func.specs.Filled use Room };
ghost { from Rattle.shallow.specs.Levels use Descends };
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::sums::{Sum, back_over_rows};
use ids::Label;
use machine::Width;
use mid::{Cond, Func, Operand, Term, Test};
use mid_func::operand::same;
use mid_func::regs;
use mid_func::regs::Regs;
use shallow::{FixedStack, Nested};
use stack::Step;
use support::word;

/// The most blocks on one way round.
const MAX_DEPTH: usize = 8;

/// The most blocks on all ways together.
const MAX_VISITS: u32 = 512;

/// The blocks that have run since the walk began.
#[derive(Clone, Copy)]
pub struct Path {
    blocks: [Label; MAX_DEPTH],
    len: usize,
}

/// What has to hold where a way comes to the test.
#[derive(Clone, Copy)]
pub enum Goal {
    Nothing,
    /// `low` has gained 1 on `high`, in `w` bits.
    Closer {
        w: Width,
        low: Operand,
        high: Operand,
    },
}

/// Whether the two sides differ where the comparison gives this answer.
fn sides_differ(cond: Cond, answer: bool) -> bool
    ensures { result ≡ parts cond answer }
{
    match cond {
        Cond::Ne | Cond::Ult | Cond::Ugt | Cond::Slt | Cond::Sgt => answer,
        Cond::Eq | Cond::Ule | Cond::Uge | Cond::Sle | Cond::Sge => !answer,
    }
}

/// The sum before the first `count` blocks of the path, from the sum after them.
fn back_along(
    f: &Func,
    w: Width,
    path: &Path,
    mut count: usize,
    after: Sum,
    list: &mut Regs,
) -> Option<Sum>
    requires { Room list.old × Sized f.now × Shaped f.now × (count ≤ 8) }
    ensures { Room list.new × Followed w (along f.now path.now.blocks count) after result }
{
    let mut sum = after;
    'back: while count > 0 {
        let block = path.blocks[count - 1].id as usize;
        if block >= f.nblocks {
            return None;
        }
        sum = back_over_rows(f, w, f.blocks[block].insts, sum, list)?;
        count -= 1;
    }
    Some(sum)
}

/// What the path adds to the operand, if it only adds a constant.
fn gain(f: &Func, w: Width, path: &Path, a: Operand, list: &mut Regs) -> Option<u64>
    requires { Room list.old × Sized f.now × Shaped f.now × (path.now.len ≤ 8) }
    ensures { Room list.new × Gains w (along f.now path.now.blocks path.now.len) a result }
{
    let sum = back_along(f, w, path, path.len, Sum { base: a, by: 0 }, list)?;
    if same(sum.base, a) {
        Some(sum.by)
    } else {
        None
    }
}

fn meets(f: &Func, path: &Path, goal: Goal, list: &mut Regs) -> bool
    requires { Room list.old × Sized f.now × Shaped f.now × (path.now.len ≤ 8) }
    ensures { Room list.new × (T result → Closes goal (along f.now path.now.blocks path.now.len)) }
{
    match goal {
        Goal::Nothing => true,
        Goal::Closer { w, low, high } => {
            let Some(up) = gain(f, w, path, low, list) else {
                return false;
            };
            let Some(other) = gain(f, w, path, high, list) else {
                return false;
            };
            word::low(w, word::sub(up, other)) == 1
        }
    }
}

/// The ends of a walk, and what is left of its budget.
#[derive(Drop)]
pub struct Walk<'a, 'l> {
    f: &'a Func,
    exit: Label,
    test: Label,
    goal: Goal,
    visits: u32,
    list: &'l mut Regs,
}

/// Asks whether each way on from the block leaves for the exit, or meets the goal at the test.
#[derive(Clone, Copy)]
pub struct Way {
    path: Path,
    block: Label,
}

/// The path ends with the block, whose edges from `next` on are left.
#[derive(Clone, Copy)]
pub struct Edges {
    path: Path,
    block: Label,
    next: u32,
}

impl Nested<Way> for Walk<'_, '_> {
    type Frame = Edges;

    type Value = bool;

    ghost contract = { lifted walking };

    ghost levels = { walked };

    fn start(&mut self, task: Way) -> Step<Way, Edges, bool> {
        if task.path.len == MAX_DEPTH || self.visits == 0 {
            return Step::Done(false);
        }
        self.visits -= 1;
        let mut path = task.path;
        path.blocks[task.path.len] = task.block;
        path.len = task.path.len + 1;
        if task.block.id == self.test.id {
            return Step::Done(meets(self.f, &path, self.goal, self.list));
        }
        let edges = Edges {
            path,
            block: task.block,
            next: 0,
        };
        next_edge(self.f, self.exit, edges)
    }

    fn resume(&mut self, frame: Edges, holds: bool) -> Step<Way, Edges, bool> {
        if !holds {
            return Step::Done(false);
        }
        next_edge(self.f, self.exit, frame)
    }
}

fn next_edge<level l>(f: &Func, exit: Label, at: Edges) -> Step<Way, Edges, bool>
where
    l >= 1,
    logic l
    requires { CanWalk f.now at.path at.block }
    ensures goes { Continues f.now exit at result }
    ensures descends { Descends walked (9 - at.path.len) (2 ^ 32 - at.next) result }
{
    let term = &f.blocks[at.block.id as usize].term;
    for k in at.next..regs::edges(term) {
        let block = regs::edge(f, term, k);
        if block.id != exit.id {
            let way = Way {
                path: at.path,
                block,
            };
            return Step::Call(way, Edges { next: k + 1, ..at });
        }
    }
    Step::Done(true)
}

fn ways_from(f: &Func, block: Label, exit: Label, test: Label, goal: Goal, list: &mut Regs) -> bool
    requires { Room list.old × Sized f.now × Shaped f.now × (block.id < f.now.nblocks) }
    ensures {
        Room list.new × (T result → Ways (graph f.now) exit.id test.id (Closes goal) [] block.id)
    }
{
    let mut walk = Walk {
        f,
        exit,
        test,
        goal,
        visits: MAX_VISITS,
        list,
    };
    let path = Path {
        blocks: [block; MAX_DEPTH],
        len: 0,
    };
    shallow::run(
        &mut walk,
        Way { path, block },
        FixedStack::<_, MAX_DEPTH>::new(),
    )
}

/// Whether one operand gains 1 on the other, on each way from `stay` round to the test.
fn closes_in(
    f: &Func,
    stay: Label,
    exit: Label,
    test: Label,
    w: Width,
    a: Operand,
    b: Operand,
    list: &mut Regs,
) -> bool
    requires { Room list.old × Sized f.now × Shaped f.now × (stay.id < f.now.nblocks) }
    ensures { Room list.new × (T result → ClosesIn f.now stay.id exit.id test.id w a b) }
{
    ways_from(
        f,
        stay,
        exit,
        test,
        Goal::Closer { w, low: a, high: b },
        list,
    ) || ways_from(
        f,
        stay,
        exit,
        test,
        Goal::Closer { w, low: b, high: a },
        list,
    )
}

fn is_counted(f: &Func, exit: Label, test: Label, list: &mut Regs) -> bool
    requires { Room list.old × Sized f.now × Shaped f.now × (test.id < f.now.nblocks) }
    ensures { Room list.new × (T result → Counted (graph f.now) exit.id test.id) }
{
    let term = &f.blocks[test.id as usize].term;
    let Term::Branch {
        test: Test::Int { cond, w, lhs, rhs },
        yes,
        no,
    } = *term
    else {
        return false;
    };
    if no.id == exit.id {
        sides_differ(cond, true) && closes_in(f, yes, exit, test, w, lhs, rhs, list)
    } else if yes.id == exit.id {
        sides_differ(cond, false) && closes_in(f, no, exit, test, w, lhs, rhs, list)
    } else {
        false
    }
}

/// Whether a run from the block surely comes to the exit, by the test at the end of `test`.
pub fn surely_leaves(f: &Func, block: Label, exit: Label, test: Label, list: &mut Regs) -> bool
    requires { Room list.old × Sized f.now × Shaped f.now × (block.id < f.now.nblocks) }
    ensures { Room list.new × (T result → AlwaysEscapes (graph f.now) exit.id block.id) }
{
    (test.id as usize) < f.nblocks
        && is_counted(f, exit, test, list)
        && ways_from(f, block, exit, test, Goal::Nothing, list)
}
