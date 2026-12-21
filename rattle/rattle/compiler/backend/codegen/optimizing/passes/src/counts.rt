// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Completes counts from training. Blocks keep their numbers from selection on, and sharing adds
//! its blocks after them. No pass's correctness depends on a count. So each look-up here that can
//! miss loses only a hint when it does, and stands in for no proof.

ghost { from Rattle.o3_passes.specs.Ready use BackReady };
ghost { from Rattle.wide_low.specs.Grown use Sized };

mod marks;
mod stale;

use crate::tables::{Back, first};
use ids::{Case, Label, Run};
use o3_graph::Graph;
use wide_x64_low::{Block, Func, Inst, Term};

/// How many jumps in a row hand a count on.
const ROUNDS: u32 = 4;

/// A table that ran less often than this stays as it is.
const OFTEN: u8 = 8;

/// A case is tested first if its count has at most this many bits less than the table's.
const NEARLY: u8 = 2;

/// How often each block of the selected function ran in training, when it had this shape: the
/// number of bits of each count. The blocks past the last count never ran.
#[derive(Drop)]
pub struct Trained {
    shape: u32,
    counts: Vec<u8>,
    /// One for each count, or none.
    marks: Vec<u16>,
    /// What the marks say for each callee of the function in hand.
    callees: Vec<u32>,
}

impl Trained {
    pub fn none() -> Trained {
        Trained::new(0, &[])
    }

    pub fn new(shape: u32, counts: &[u8]) -> Trained {
        Trained::marked(shape, counts, &[])
    }

    pub fn marked(shape: u32, counts: &[u8], marks: &[u16]) -> Trained {
        Trained {
            shape,
            counts: counts.to_vec(),
            marks: marks.to_vec(),
            callees: Vec::new(),
        }
    }

    /// Reads what marks need of the function that it is for.
    pub fn meet(&mut self, graph: &Graph) {
        if !self.marks.is_empty() {
            self.callees = marks::of_callees(graph);
        }
    }
}

fn mix(hash: u64, word: u32) -> u64 {
    (hash.rotate_left(13) ^ word as u64).wrapping_mul(40_503)
}

/// The shape of the last selected function: a number that most changes of its blocks change.
pub fn shape(back: &Back) -> u32
    requires { BackReady back.now }
{
    let mut hash = 0;
    for block in first(&back.selected.blocks, back.selected.nblocks) {
        let (one, other) = match block.term {
            Term::Jmp { to } => (to.id, u32::MAX),
            Term::Jcc { yes, no, .. } | Term::JccEither { yes, no, .. } => (yes.id, no.id),
            Term::Table { cases, .. } => (u32::MAX, cases.len),
            Term::Ret | Term::Trap => (u32::MAX, u32::MAX),
        };
        hash = mix(mix(mix(hash, block.insts.len), one), other);
    }
    ((hash >> 32) ^ (hash & 0xffff_ffff)) as u32
}

/// The marks of the last selected function's blocks, as training lists them.
pub fn marks(back: &Back, graph: &Graph) -> Vec<u16>
    requires { BackReady back.now }
{
    marks::of_blocks(back.selected, &marks::of_callees(graph))
}

/// A count for each block of the selected function, or none.
pub(crate) fn of_selected(back: &Back) -> Vec<u8>
    requires { BackReady back.now }
{
    let (trained, nblocks) = (&back.trained, back.selected.nblocks);
    let fits = !trained.counts.is_empty() && trained.counts.len() <= nblocks;
    let mut counts = if fits && shape(back) == trained.shape {
        trained.counts.clone()
    } else if trained.marks.is_empty() {
        Vec::new()
    } else {
        let own = marks::of_blocks(back.selected, &trained.callees);
        stale::counts(back.selected, &own, &trained.marks, &trained.counts)
    };
    if counts.is_empty() {
        return counts;
    }
    counts.resize(nblocks, 0);
    complete(back.selected, &mut counts);
    counts
}

fn complete(f: &Func, counts: &mut [u8])
    requires { Sized f.now × (length counts.old ≡ f.now.nblocks) }
{
    for _ in 0..ROUNDS {
        fill_passages(f, counts);
        follow_jumps(f, counts);
    }
}

/// A count for each block of the allocated function, or none.
pub fn of_allocated(back: &Back) -> Vec<u8>
    requires { BackReady back.now }
{
    let mut counts = of_selected(back);
    if counts.is_empty() {
        return counts;
    }
    counts.resize(back.allocated.nblocks, 0);
    for _ in 0..ROUNDS {
        follow_jumps(back.allocated, &mut counts);
    }
    counts
}

/// The block to which a table that ran `own` times went most often, if that was often.
fn hot_case(counts: &[u8], own: u8, cases: &[Case]) -> Option<Label> {
    let mut best = (own.saturating_sub(NEARLY + 1), None);
    for case in cases {
        let count = count_of(counts, case.to);
        if best.0 < count && count <= own {
            best = (count, Some(case.to));
        }
    }
    best.1
}

/// For each block of the selected function the case to test ahead of its table, or no list if
/// there is none at all.
pub(crate) fn hot_cases(back: &Back, counts: &[u8]) -> Vec<Option<Label>>
    requires { BackReady back.now }
{
    let f = &back.selected;
    let (mut hot, mut has_any) = (Vec::new(), false);
    for (block, &own) in first(&f.blocks, f.nblocks).iter().zip(counts) {
        let case = match block.term {
            Term::Table { cases, .. } if own >= OFTEN => {
                hot_case(counts, own, rows(&f.cases, cases).unwrap_or(&[]))
            }
            _ => None,
        };
        has_any |= case.is_some();
        hot.push(case);
    }
    if has_any { hot } else { Vec::new() }
}

/// How often the blocks ran to which this end leads.
fn runs_after(f: &Func, counts: &[u8], term: Term) -> u64 {
    let runs = |block: Label| least_runs(count_of(counts, block));
    match term {
        Term::Jmp { to } => runs(to),
        Term::Jcc { yes, no, .. } | Term::JccEither { yes, no, .. } => {
            runs(yes).saturating_add(runs(no))
        }
        Term::Table { cases, .. } => {
            let (mut sum, mut last) = (0u64, u32::MAX);
            for case in rows(&f.cases, cases).unwrap_or(&[]) {
                if case.to.id != last {
                    sum = sum.saturating_add(runs(case.to));
                }
                last = case.to.id;
            }
            sum
        }
        Term::Ret | Term::Trap => 0,
    }
}

/// The function was selected again, and its new blocks only choose among the old ones. Each ran
/// as often as those to which it leads, and no more than the test that leads to it.
pub(crate) fn carry(back: &mut Back, mut counts: Vec<u8>)
    requires { BackReady back.old }
    ensures { back.new ≡ record back.old { trained = back.new.trained } }
{
    let (f, old) = (&back.selected, counts.len());
    counts.resize(f.nblocks, 0);
    count_new(f, &mut counts, old);
    lower_all_new(f, &mut counts, old);
    back.trained = Trained::new(shape(back), &counts);
}

fn count_new(f: &Func, counts: &mut [u8], old: usize)
    requires { Sized f.now × (length counts.old ≡ f.now.nblocks) }
{
    let mut b = f.nblocks;
    while old < b {
        b -= 1;
        counts[b] = bits_of(runs_after(f, counts, f.blocks[b].term));
    }
}

fn lower_all_new(f: &Func, counts: &mut [u8], old: usize)
    requires { Sized f.now × (length counts.old ≡ f.now.nblocks) }
{
    for b in 0..f.nblocks {
        let most = counts[b];
        if let Term::Jcc { yes, no, .. } = f.blocks[b].term {
            lower_new(counts, old, yes, most);
            lower_new(counts, old, no, most);
        }
    }
}

/// A miss loses a hint.
fn lower_new(counts: &mut [u8], old: usize, block: Label, most: u8) {
    if let Some(own) = counts.get_mut(block.id as usize)
        && block.id as usize >= old
    {
        *own = most.min(*own);
    }
}

/// A block with no count passes for one that never ran, which loses a hint.
fn count_of(counts: &[u8], block: Label) -> u8 {
    counts.get(block.id as usize).copied().unwrap_or(0)
}

/// A miss loses a hint.
fn raise(counts: &mut [u8], block: Label, count: u8) {
    if let Some(own) = counts.get_mut(block.id as usize) {
        *own = count.max(*own);
    }
}

/// The least number of runs that has this many bits.
fn least_runs(count: u8) -> u64 {
    if count == 0 {
        0
    } else {
        1 << (count - 1).min(63)
    }
}

fn bits_of(runs: u64) -> u8 {
    (64 - runs.leading_zeros()) as u8
}

/// A block runs at least as often as the jumps to it. Layout may have copied it in their place.
/// A jump to a block with no count loses a hint.
fn follow_jumps(f: &Func, counts: &mut [u8])
    requires { Sized f.now }
{
    let mut brought = vec![0u64; counts.len()];
    for (block, &count) in first(&f.blocks, f.nblocks).iter().zip(counts.iter()) {
        if let Term::Jmp { to } = block.term
            && let Some(sum) = brought.get_mut(to.id as usize)
        {
            *sum = sum.saturating_add(least_runs(count));
        }
    }
    for (count, sum) in counts.iter_mut().zip(brought) {
        *count = (*count).max(bits_of(sum));
    }
}

/// A caller takes a miss for no rows, which loses a hint.
fn rows<T>(table: &[T], run: Run) -> Option<&[T]> {
    table.get(run.first as usize..)?.get(..run.len as usize)
}

/// Where the block goes, if allocation may leave nothing of it but the jump. A miss loses a hint.
fn passage(f: &Func, block: Label) -> Option<Label> {
    let Block { insts, term, .. } = *f.blocks.get(block.id as usize)?;
    let Term::Jmp { to } = term else {
        return None;
    };
    let lines = rows(&f.insts, insts)?;
    let moves = |line: &Inst| matches!(line, Inst::Nop | Inst::Move { .. });
    lines.iter().all(moves).then_some(to)
}

/// The count where passages that were never seen end.
fn count_beyond(f: &Func, counts: &[u8], mut block: Label) -> u8 {
    for _ in 0..ROUNDS {
        match passage(f, block) {
            Some(to) if count_of(counts, block) == 0 => block = to,
            _ => break,
        }
    }
    count_of(counts, block)
}

/// Jumps may have gone past a passage, so it takes what its test and its target allow.
fn fill_passage(f: &Func, counts: &mut [u8], block: Label, most: u8) {
    if count_of(counts, block) == 0 && passage(f, block).is_some() {
        let count = count_beyond(f, counts, block).min(most);
        raise(counts, block, count);
    }
}

/// What is left of a test's count for one way, where the other way has this count.
fn left_by(test: u8, other: u8) -> u8 {
    if other >= test {
        test.saturating_sub(2)
    } else {
        test
    }
}

fn fill_passages(f: &Func, counts: &mut [u8])
    requires { Sized f.now × (length counts.old ≡ f.now.nblocks) }
{
    for b in 0..f.nblocks {
        let test = counts[b];
        match f.blocks[b].term {
            Term::Jcc { yes, no, .. } | Term::JccEither { yes, no, .. } => {
                let (to_yes, to_no) = (count_of(counts, yes), count_of(counts, no));
                fill_passage(f, counts, yes, left_by(test, to_no));
                fill_passage(f, counts, no, left_by(test, to_yes));
            }
            Term::Table { cases, .. } => {
                for case in rows(&f.cases, cases).unwrap_or(&[]) {
                    fill_passage(f, counts, case.to, test.saturating_sub(2));
                }
            }
            _ => {}
        }
    }
}
