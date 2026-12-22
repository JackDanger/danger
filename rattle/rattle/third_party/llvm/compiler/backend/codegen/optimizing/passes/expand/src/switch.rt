//===- LowerSwitch.cpp - Eliminate Switch instructions --------------------===//
//
// Part of the LLVM Project, under the Apache License v2.0 with LLVM Exceptions.
// See https://llvm.org/LICENSE.txt for license information.
// SPDX-License-Identifier: Apache-2.0 WITH LLVM-exception
//
//===----------------------------------------------------------------------===//
// Modified by Anthropic, 2026-12-14

//! A switch as a tree of comparisons and tests of masks, whose leaves are jumps and jump tables.
//! The keys are sorted and distinct, so the arithmetic on them cannot wrap.

pub mod guarded;
pub mod masks;
pub mod spans;

ghost { from Rattle.expand.specs.Deciding use decided, deciding };
ghost { from Rattle.expand.specs.Depth use FitsDepth, spans_in };
ghost { from Rattle.expand.specs.View use RowOf };
ghost { from Rattle.expand.types use switch-Task as Task };
ghost {
  from Rattle.expand_theory.specs.Choosing use
    Chooses, Covered, Near, Numbered, OneSpan, Placed, Reaches, Rebased, Rising, Sifted, Stays,
    Tests, else_term, has_gaps, key_at, to_at
};
ghost { from Rattle.expand_theory.specs.Lemmas.Parked use patched };
ghost { from Rattle.expand_theory.specs.Lemmas.Switches.Picking use against };
ghost { from Rattle.expand_theory.specs.Running use Begun, Leaves };
ghost { from Rattle.mid.specs.Graph use end_of };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, LISTS };
ghost { from Rattle.mid.types use Term };
ghost { from Rattle.shallow.specs.Levels use Descends };
ghost { from Rattle.stack.specs.Machine use Goes, lifted };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::emit;
use ids::{Case, Label, Run};
use machine::Size;
use masks::{BASE_LIMIT, REACH, Set};
use mid::{BinOp, Cond, Func, LISTS, Otherwise, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::imm;
use shallow::{FixedStack, Nested};
use stack::Step;

/// A table pays from this many spans on, and from one more where there is no default.
const TABLE_SPANS: u32 = 5;
/// A table's keys cover fewer than this many values for each span.
const ROWS_PER_SPAN: u64 = 12;
/// A table whose lowest key is below this starts at 0, which saves a subtraction.
const SKIPPED_ROWS: u64 = 5;
/// Up to this many spans are tried one after another, where a miss has somewhere to go.
const MAX_CHAIN_SPANS: u32 = 4;
/// 17 halvings bring `LISTS` spans down to 4. Then up to 4 spans and 63 keys come off singly.
const MAX_DEPTH: u32 = 84;

const ROOM: usize = MAX_DEPTH as usize;

#[derive(Clone, Copy)]
struct Switch {
    on: Reg,
    otherwise: Otherwise,
    /// Where blocks are tested for one by one, this one goes first.
    first: Option<Label>,
    /// How many rows of the table of cases to leave for the switches to come.
    kept: usize,
    /// A block was tested for, so the others are too.
    has_begun: bool,
    /// No block but `first` is tested for by a mask.
    only_first: bool,
    /// At most this many more comparisons nest. No choice depends on it.
    depth: u32,
}

/// What the comparisons so far say: the value is in `lo ..= hi`.
#[derive(Clone, Copy)]
struct Bounds {
    lo: u64,
    hi: u64,
}

fn between(lo: u64, hi: u64) -> Bounds
    ensures { (result.lo ≡ lo) × (result.hi ≡ hi) }
{
    Bounds { lo, hi }
}

/// The rows `first .. end`.
fn rows_from(first: u32, end: u32) -> Run
    requires { first ≤ end }
    ensures { (result.first ≡ first) × (result.len ≡ end - first) }
{
    support::run::from(first as usize, end as usize)
}

/// Ends the open block `block` with the switch, and leaves room for each other case of `f`.
pub fn choose(
    f: &Func,
    out: &mut Func,
    block: Label,
    on: Reg,
    cases: Run,
    otherwise: Otherwise,
    first: Option<Label>,
)
    requires {
        Sized f.now
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (cases.first + cases.len ≤ f.now.ncases)
    }
    ensures {
        Sized out.new
        × Leaves out.old out.new block.id (end_of f.now (Term.Switch on cases otherwise))
    }
{
    let kept = f.ncases - cases.len as usize;
    choose_keeping(f, out, block, on, cases, otherwise, first, false, kept);
}

/// The same, but it leaves `kept` rows of the table of cases.
pub(crate) fn choose_keeping(
    f: &Func,
    out: &mut Func,
    block: Label,
    on: Reg,
    cases: Run,
    otherwise: Otherwise,
    first: Option<Label>,
    only_first: bool,
    kept: usize,
)
    requires {
        Sized f.now
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (cases.first + cases.len ≤ f.now.ncases)
    }
    ensures {
        Sized out.new
        × Leaves out.old out.new block.id (end_of f.now (Term.Switch on cases otherwise))
    }
{
    let sorted = spans::sorted(f, cases, out);
    if out.full {
        return;
    }
    let sw = Switch {
        on,
        otherwise,
        first,
        kept,
        has_begun: false,
        only_first,
        depth: MAX_DEPTH,
    };
    let whole = Task::Tree(block, sw, sorted, between(0, u64::MAX));
    shallow::run(out, whole, FixedStack::<_, ROOM>::new());
}

fn key(out: &Func, row: u32) -> u64
    requires { row < LISTS }
    ensures { result ≡ key_at out.now row }
{
    out.cases[row as usize].key
}

fn target(out: &Func, row: u32) -> Label
    requires { row < LISTS }
    ensures { result.id ≡ to_at out.now row }
{
    out.cases[row as usize].to
}

fn test(cond: Cond, lhs: Reg, bits: u64) -> Test
    ensures { result ≡ against cond lhs bits }
{
    emit::test(cond, lhs, imm(bits))
}

/// `on - least`
fn rebase(out: &mut Func, on: Reg, least: u64) -> Reg
    requires { Sized out.old }
    ensures { Sized out.new × Rebased out.old out.new on least result }
{
    if least == 0 {
        return on;
    }
    emit::bin(out, BinOp::Sub, Size::S64, on, imm(least))
}

/// Each gives the label that chooses among the cases.
#[derive(Clone, Copy)]
enum Task {
    Tree(Label, Switch, Run, Bounds),
    Subtree(Switch, Run, Bounds),
}

/// A block that branches by this test, once it has the labels.
#[derive(Clone, Copy)]
enum Waiting {
    /// With the cases that fail the test.
    ForYes(Label, Test, Switch, Run, Bounds),
    /// With the label for those that pass.
    ForNo(Label, Test, Label),
}

type Next = Step<Task, Waiting, Label>;

impl Nested<Task> for Func {
    type Frame = Waiting;

    type Value = Label;

    ghost contract = { lifted deciding };

    ghost levels = { decided };

    fn start(&mut self, task: Task) -> Next {
        match task {
            Task::Tree(block, sw, cases, known) => tree(self, block, &sw, cases, known),
            Task::Subtree(sw, cases, known) => subtree(self, &sw, cases, known),
        }
    }

    fn resume(&mut self, frame: Waiting, label: Label) -> Next {
        match frame {
            Waiting::ForYes(block, test, sw, cases, known) => Step::Call(
                Task::Subtree(sw, cases, known),
                Waiting::ForNo(block, test, label),
            ),
            Waiting::ForNo(block, test, yes) => {
                patch_branch(self, block, test, yes, label);
                Step::Done(block)
            }
        }
    }
}

/// Whether a switch with a default becomes masks or a table, by its blocks, its spans of keys and
/// the distance between its least and greatest key.
pub fn needs_no_search(ways: usize, spans: u32, width: u64) -> bool {
    let masks = width < REACH && masks::are_worth(ways, spans);
    masks || (spans >= TABLE_SPANS && width < ROWS_PER_SPAN * spans as u64)
}

/// Ends `block` with the choice among `cases`, which are sorted.
fn tree(out: &mut Func, block: Label, sw: &Switch, cases: Run, known: Bounds) -> Next
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
        × FitsDepth out.old sw.now.otherwise cases sw.now.depth
    }
    ensures goes { Goes deciding out.old (Task.Tree block sw.now cases known) out.new result }
    ensures descends { Descends decided sw.now.depth 2 result }
{
    if cases.len == 0 {
        build::end(out, block, sw.elsewhere());
        return Step::Done(block);
    }
    let n = spans::count(out, cases, sw.otherwise);
    let width = key(out, cases.first + cases.len - 1) - key(out, cases.first);
    if width < REACH && key(out, cases.first) < BASE_LIMIT && sw.may_mask(out, cases) {
        if let Some(k) = sw.row_to_test(out, cases) {
            return one_block(out, block, sw, cases, known, cases.first + k);
        }
    }
    if sw.may_tabulate(out, n, width) && width < ROWS_PER_SPAN * n as u64 {
        table(out, block, sw, cases, known);
        Step::Done(block)
    } else if n == 1 || (n <= MAX_CHAIN_SPANS && sw.has_default()) {
        first_span(out, block, sw, cases, known)
    } else {
        split(out, block, sw, cases, known, n / 2)
    }
}

impl Switch {
    fn deeper(&self) -> Switch
        requires { 0 < self.now.depth }
        ensures { result ≡ record self.now { depth = self.now.depth - 1 } }
    {
        Switch {
            depth: self.depth - 1,
            ..*self
        }
    }

    fn row_to_test(&self, out: &Func, cases: Run) -> Option<u32>
        ensures { RowOf cases result }
    {
        match (self.only_first, self.first) {
            (true, Some(to)) => masks::first_to(out, cases, to),
            (true, None) => None,
            _ => masks::row_to_test(out, cases, self.otherwise, self.first, self.has_begun),
        }
    }

    fn has_default(&self) -> bool
        ensures { result ≡ has_gaps self.now.otherwise }
    {
        match self.otherwise {
            Otherwise::Stuck => false,
            Otherwise::Goto { .. } => true,
        }
    }

    fn has_rows(&self, out: &Func, rows: u64) -> bool
        requires { Sized out.now }
    {
        rows.saturating_add(self.kept as u64) <= (LISTS - out.ncases) as u64
    }

    /// Each mask copies the cases that are left.
    fn may_mask(&self, out: &Func, cases: Run) -> bool
        requires { Sized out.now }
    {
        self.has_rows(out, masks::MAX_MASKS * cases.len as u64) && emit::has_room(out)
    }

    /// Whether `spans` are enough for a table, and there is room for keys that are `width` apart.
    /// If there isn't, a part of the keys may still get one.
    fn may_tabulate(&self, out: &Func, spans: u32, width: u64) -> bool
        requires { Sized out.now }
    {
        spans >= self.spans_for_table() && self.has_rows(out, width.saturating_add(SKIPPED_ROWS))
    }

    fn spans_for_table(&self) -> u32 {
        if self.has_default() {
            TABLE_SPANS
        } else {
            TABLE_SPANS + 1
        }
    }

    fn elsewhere(&self) -> Term
        ensures { result ≡ else_term self.now.otherwise }
    {
        match self.otherwise {
            Otherwise::Stuck => Term::Stuck,
            Otherwise::Goto { to } => Term::Jump { to },
        }
    }
}

/// Gives a label that chooses among `cases`: a new block, unless only one target is left.
fn subtree(out: &mut Func, sw: &Switch, cases: Run, known: Bounds) -> Next
    requires {
        Sized out.old
        × (out.old.full ≡ false → Rising out.old cases)
        × (out.old.full ≡ false → FitsDepth out.old sw.now.otherwise cases sw.now.depth)
    }
    ensures goes { Goes deciding out.old (Task.Subtree sw.now cases known) out.new result }
    ensures descends { Descends decided sw.now.depth 2 result }
{
    if out.full {
        return Step::Done(Label { id: 0 });
    }
    if cases.len == 0 {
        if let Otherwise::Goto { to } = sw.otherwise {
            return Step::Done(to);
        }
    } else if covers(out, sw, cases, known) {
        return Step::Done(target(out, cases.first));
    }
    let block = build::label(out);
    if out.full {
        return Step::Done(block);
    }
    build::start(out, block);
    tree(out, block, sw, cases, known)
}

/// Whether the cases are one span that contains every value still possible.
fn covers(out: &Func, sw: &Switch, cases: Run, known: Bounds) -> bool
    requires { Sized out.now × Rising out.now cases × (0 < cases.len) }
    ensures true_only_if_covered {
        T result
        → OneSpan out.now sw.now.otherwise cases.first (cases.first + cases.len)
          × Covered out.now sw.now.otherwise cases known.lo known.hi
    }
    ensures true_if_covered {
        OneSpan out.now sw.now.otherwise cases.first (cases.first + cases.len)
        → Covered out.now sw.now.otherwise cases known.lo known.hi
        → T result
    }
{
    let last = cases.first + cases.len - 1;
    spans::count(out, cases, sw.otherwise) == 1
        && (!sw.has_default() || (key(out, cases.first) <= known.lo && known.hi <= key(out, last)))
}

/// Sets the branch of `block`, which was ended first so that its targets' blocks could start.
fn patch_branch(out: &mut Func, block: Label, test: Test, yes: Label, no: Label)
    requires { Sized out.old × (block.id < BLOCKS) }
    ensures { Sized out.new × (out.new ≡ patched out.old block.id (Term.Branch test yes no)) }
{
    out.blocks[block.id as usize].term = Term::Branch { test, yes, no };
}

fn split(out: &mut Func, block: Label, sw: &Switch, cases: Run, known: Bounds, nth: u32) -> Next
    requires ready {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
        × (1 ≤ nth)
        × (2 ≤ cases.len)
    }
    requires fits { FitsDepth out.old sw.now.otherwise cases sw.now.depth }
    requires half { nth ≡ spans_in out.old sw.now.otherwise cases / 2 }
    ensures goes { Goes deciding out.old (Task.Tree block sw.now cases known) out.new result }
    ensures descends { Descends decided sw.now.depth 2 result }
{
    let middle = spans::start(out, cases, sw.otherwise, nth);
    let pivot = key(out, middle);
    build::end(out, block, Term::Stuck);
    let below = rows_from(cases.first, middle);
    let above = rows_from(middle, cases.first + cases.len);
    let (inner, less) = (sw.deeper(), test(Cond::Ult, sw.on, pivot));
    Step::Call(
        Task::Subtree(inner, below, between(known.lo, pivot - 1)),
        Waiting::ForYes(block, less, inner, above, between(pivot, known.hi)),
    )
}

fn first_span(out: &mut Func, block: Label, sw: &Switch, cases: Run, known: Bounds) -> Next
    requires ready {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
        × (0 < cases.len)
    }
    requires fits { FitsDepth out.old sw.now.otherwise cases sw.now.depth }
    requires few { spans_in out.old sw.now.otherwise cases ≤ 4 }
    ensures goes { Goes deciding out.old (Task.Tree block sw.now cases known) out.new result }
    ensures descends { Descends decided sw.now.depth 2 result }
{
    let to = target(out, cases.first);
    if covers(out, sw, cases, known) {
        build::end(out, block, Term::Jump { to });
        return Step::Done(block);
    }
    let end = spans::first_end(out, cases, sw.otherwise);
    let span = between(key(out, cases.first), key(out, end - 1));
    let inside = within(out, sw.on, span, known);
    build::end(out, block, Term::Stuck);
    let rest = rows_from(end, cases.first + cases.len);
    let least = if span.lo <= known.lo && span.hi < u64::MAX {
        span.hi + 1
    } else {
        known.lo
    };
    Step::Call(
        Task::Subtree(sw.deeper(), rest, between(least, known.hi)),
        Waiting::ForNo(block, inside, to),
    )
}

/// Tests for the block of the case at `row`, and then chooses among the other cases.
fn one_block(out: &mut Func, block: Label, sw: &Switch, cases: Run, known: Bounds, row: u32) -> Next
    requires ready {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
        × Near out.old cases
        × (cases.first ≤ row)
        × (row < cases.first + cases.len)
    }
    requires fits { FitsDepth out.old sw.now.otherwise cases sw.now.depth }
    ensures goes { Goes deciding out.old (Task.Tree block sw.now cases known) out.new result }
    ensures descends { Descends decided sw.now.depth 2 result }
{
    let to = target(out, row);
    let set = masks::set_of(out, cases, row);
    let rest = spans::without(out, cases, row);
    let inside = in_set(out, sw, set, known);
    build::end(out, block, Term::Stuck);
    let begun = Switch {
        has_begun: true,
        ..sw.deeper()
    };
    Step::Call(
        Task::Subtree(begun, rest, known),
        Waiting::ForNo(block, inside, to),
    )
}

/// A test that the value is in the set.
fn in_set(out: &mut Func, sw: &Switch, set: Set, known: Bounds) -> Test
    requires { Sized out.old × Reaches set.least set.mask set.key }
    ensures {
        Sized out.new
        × Sifted out.old out.new sw.now.on sw.now.otherwise set.least set.mask known.lo known.hi
            result
    }
{
    if set.mask == 1u64 << (set.key - set.least) {
        return test(Cond::Eq, sw.on, set.key);
    }
    let at = place(out, sw, set.least, known);
    let down = emit::shifted(out, set.mask, at);
    let bit = emit::bin(out, BinOp::And, Size::S64, down, imm(1));
    test(Cond::Ne, bit, 0)
}

/// The value's place in a mask that starts at `least`.
fn place(out: &mut Func, sw: &Switch, least: u64, known: Bounds) -> Reg
    requires { Sized out.old × (least < 2 ^ 63) }
    ensures {
        Sized out.new
        × Placed out.old out.new sw.now.on sw.now.otherwise least known.lo known.hi result
    }
{
    let index = rebase(out, sw.on, least);
    if !sw.has_default() {
        return index;
    }
    if least <= known.lo && known.hi <= least + REACH {
        return index;
    }
    emit::at_most(out, index, REACH)
}

/// A test that the value is in `span`.
fn within(out: &mut Func, on: Reg, span: Bounds, known: Bounds) -> Test
    requires { Sized out.old × (span.lo ≤ span.hi) }
    ensures { Sized out.new × Tests out.old out.new on span.lo span.hi known.lo known.hi result }
{
    if span.lo == span.hi {
        test(Cond::Eq, on, span.lo)
    } else if span.lo <= known.lo {
        test(Cond::Ule, on, span.hi)
    } else if known.hi <= span.hi {
        test(Cond::Uge, on, span.lo)
    } else {
        let index = rebase(out, on, span.lo);
        test(Cond::Ule, index, span.hi - span.lo)
    }
}

fn table(out: &mut Func, block: Label, sw: &Switch, cases: Run, known: Bounds)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
        × (0 < cases.len)
        × (key_at out.old (cases.first + cases.len - 1) - key_at out.old cases.first < 2 ^ 32)
    }
    ensures {
        Sized out.new
        × Chooses out.old out.new block.id sw.now.on.id sw.now.otherwise cases known.lo known.hi
        × Stays out.old out.new block.id
    }
{
    let lowest = key(out, cases.first);
    let most = key(out, cases.first + cases.len - 1);
    let least = if lowest < SKIPPED_ROWS { 0 } else { lowest };
    let numbered = rows(out, sw, cases, least);
    let index = rebase(out, sw.on, least);
    let jump = Term::Switch {
        on: index,
        cases: numbered,
        otherwise: Otherwise::Stuck,
    };
    let Otherwise::Goto { to } = sw.otherwise else {
        return build::end(out, block, jump);
    };
    if least <= known.lo && known.hi <= most {
        return build::end(out, block, jump);
    }
    let inside = build::label(out);
    emit::branch(out, block, test(Cond::Ugt, index, most - least), to, inside);
    build::start(out, inside);
    build::end(out, inside, jump);
}

/// A row for each value from `least` to the last key, keyed from 0.
fn rows(out: &mut Func, sw: &Switch, cases: Run, least: u64) -> Run
    requires {
        Sized out.old
        × Rising out.old cases
        × (0 < cases.len)
        × (least ≤ key_at out.old cases.first)
        × (key_at out.old (cases.first + cases.len - 1) - least < 2 ^ 33)
    }
    ensures { Sized out.new × Numbered out.old out.new cases least sw.now.otherwise result }
{
    let first = out.ncases;
    let mut key = 0;
    for k in 0..cases.len {
        let case = out.cases[(cases.first + k) as usize];
        let gap = match sw.otherwise {
            Otherwise::Stuck => case.to,
            Otherwise::Goto { to } => to,
        };
        while key < case.key - least {
            build::push_case(out, Case { key, to: gap });
            key += 1;
        }
        build::push_case(out, Case { key, to: case.to });
        key += 1;
    }
    support::run::from(first, out.ncases)
}
