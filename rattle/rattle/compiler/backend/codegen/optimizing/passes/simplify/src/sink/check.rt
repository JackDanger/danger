// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checks a function against its source after lines moved down. In each block a line stays, leaves,
//! or is one that left above and would still give the same word.

ghost { from Rattle.bits_theory.specs.Sets use member };
ghost { from Rattle.check_reshape.specs.Paths use line_at };
ghost { from Rattle.mid.specs.Graph use graph, line_of, plain };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Below as Below_, InstRuns, line_reads, line_writes };
ghost { from Rattle.mid.specs.TheConstants use INSTS, REGS };
ghost { from Rattle.mid.types use Func };
ghost { from Rattle.mid_func.specs.Filled use Room as Room_, ids_of };
ghost { from Rattle.mid_func.specs.Memory use writes_memory };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost {
  from Rattle.simplify.specs.Checks.Sinking use
    FreshIn, HandsOn, Lasts, Leavable, Left as Left_, ListsFit, NumberIs, Paid, Passed as Passed_,
    PlanFit, Stayed, SunkAt, WrittenBy, WrittenNumber, row_of, stale_of
};
ghost { from Rattle.simplify_theory.specs.Fused use Quiet };
ghost { from Rattle.simplify_theory.specs.Sunk use Passes, Sunk };
ghost { from Rattle.simplify_theory.specs.Uses use All };
ghost { from Rattle.simplify.specs.TheConstants use sink-LINES as LINES };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::edit;
use crate::edit::Written;
use crate::motion::hoist::is_total;
use crate::motion::hoist_check::same_term;
use crate::sink::{LINES, Plan, Set, WORDS, add, has, includes, remove};
use crate::walk::memory::carrying::are_apart;
use check_reshape::equal;
use mid::{Func, INSTS, Inst, Reg, ThreeOp};
use mid_func::regs::{Regs, edge, edges, reads, term_reads, writes, writes_memory};

/// What holds at a point of a block.
#[derive(Drop)]
struct Here {
    stale: Set,
    owed: Set,
}

/// Lists that each query overwrites.
#[derive(Drop)]
pub struct Lists {
    pub read: Regs,
    pub written: Regs,
}

fn is_empty(set: &Set) -> bool
    ensures { T result → (y : ℕ) → member set.now y ≡ false }
{
    for w in 0..WORDS {
        if set[w] != 0 {
            return false;
        }
    }
    true
}

/// The number of the line that moves and writes the register.
fn number_of(plan: &Plan, reg: Reg) -> Option<usize>
    requires { PlanFit plan.now × (reg.id < REGS) }
    ensures { NumberIs plan.now reg.id result }
{
    let k = plan.numbers[reg.id as usize] as usize;
    if k < plan.len { Some(k) } else { None }
}

/// The number under which the line's register is listed.
fn number_written(plan: &Plan, inst: &Inst) -> Option<usize>
    requires { PlanFit plan.now × Below_ REGS (line_writes (plain inst.now)) }
    ensures { WrittenNumber plan.now inst.now result }
{
    match edit::written_by(inst) {
        Written::One { dst } => number_of(plan, dst),
        Written::None | Written::Many { .. } => None,
    }
}

fn row_of(plan: &Plan, k: usize) -> usize
    requires { PlanFit plan.now × (k < LINES) }
    ensures { (result ≡ row_of plan.now k) × (result < INSTS) }
{
    plan.rows[k] as usize % INSTS
}

fn are_fresh(plan: &Plan, stale: &Set, regs: &Regs) -> bool
    requires { PlanFit plan.now × Room_ regs.now × Below_ REGS (ids_of regs.now) }
    ensures {
        T result → (f : Func) → All (λ r. stale_of f plan.now stale.now r ≡ false) (ids_of regs.now)
    }
{
    for i in 0..regs.len {
        if let Some(k) = number_of(plan, regs.regs[i]) {
            if has(stale, k) {
                return false;
            }
        }
    }
    true
}

pub fn is_listed(regs: &Regs, reg: Reg) -> bool
    requires { Room_ regs.now }
    ensures { result ≡ false → All (λ x. ¬ (x ≡ reg.id)) (ids_of regs.now) }
{
    for i in 0..regs.len {
        if regs.regs[i].id == reg.id {
            return true;
        }
    }
    false
}

fn share_none(a: &Regs, b: &Regs) -> bool
    requires { Room_ a.now × Room_ b.now }
    ensures { T result → All (λ r. All (λ x. ¬ (x ≡ r)) (ids_of b.now)) (ids_of a.now) }
{
    for i in 0..a.len {
        if is_listed(b, a.regs[i]) {
            return false;
        }
    }
    true
}

/// Whether the line neither reads nor writes memory.
pub fn is_quiet(inst: &Inst) -> bool
    ensures { T result → Quiet (plain inst.now) }
{
    match *inst {
        Inst::Load { .. } => false,
        _ => !writes_memory(inst),
    }
}

/// Whether the first line loads what the second, a store, leaves alone.
pub fn passes(load: &Inst, store: &Inst) -> bool
    ensures { T result → Passes load.now store.now }
{
    if let Inst::Load { w, addr, .. } = *load
        && let Inst::Store { w: x, addr: to, .. } = *store
    {
        return are_apart(x, to, w, addr);
    }
    false
}

/// Whether what `owed` reads of memory is the same after `line`.
fn reads_same(owed: &Inst, line: &Inst) -> bool
    ensures {
        T result
        → (writes_memory line.now ≡ false) ⊎ Quiet (plain owed.now) ⊎ Passes owed.now line.now
    }
{
    if !writes_memory(line) {
        return true;
    }
    if is_quiet(owed) {
        return true;
    }
    passes(owed, line)
}

/// Whether `owed` gives the same word after `line`, which writes `l.written`.
fn outlasts(f: &Func, owed: &Inst, line: &Inst, l: &mut Lists) -> bool
    requires { Sized f.now × ListsFit l.old × InstRuns f.now line.now }
    ensures {
        ListsFit l.new
        × (l.new.written ≡ l.old.written)
        × (T result → WrittenBy f.now line.now l.old → Lasts (line_of f.now line.now) owed.now)
    }
{
    let Written::One { dst } = edit::written_by(owed) else {
        return false;
    };
    if is_listed(&l.written, dst) || !reads_same(owed, line) {
        return false;
    }
    reads(f, owed, &mut l.read);
    share_none(&l.read, &l.written)
}

/// Keeps of what is owed the lines that outlast row `x`.
fn pass(f: &Func, plan: &Plan, x: usize, here: &mut Here, l: &mut Lists)
    requires { Good f.now × PlanFit plan.now × ListsFit l.old × (x < f.now.ninsts) }
    ensures { ListsFit l.new × Passed_ f.now plan.now (line_at f.now x) here.old here.new }
{
    if is_empty(&here.owed) {
        return;
    }
    let line = &f.insts[x];
    writes(f, line, &mut l.written);
    let mut k = 0;
    while k < plan.len {
        if k % 64 == 0 && here.owed[k / 64] == 0 {
            k += 64;
        } else {
            if has(&here.owed, k) {
                if !outlasts(f, &f.insts[row_of(plan, k)], line, l) {
                    remove(&mut here.owed, k);
                }
            }
            k += 1;
        }
    }
}

/// Whether what the line reads is fresh.
fn reads_fresh(f: &Func, plan: &Plan, stale: &Set, inst: &Inst, l: &mut Lists) -> bool
    requires {
        Sized f.now
        × PlanFit plan.now
        × ListsFit l.old
        × InstRuns f.now inst.now
        × Below_ REGS (line_reads (line_of f.now inst.now))
    }
    ensures { ListsFit l.new × (T result → FreshIn f.now plan.now stale.now inst.now) }
{
    reads(f, inst, &mut l.read);
    are_fresh(plan, stale, &l.read)
}

/// Whether row `y` of `target` is a line that is owed, which it then pays.
fn pays(source: &Func, target: &Func, plan: &Plan, y: usize, here: &mut Here, l: &mut Lists) -> bool
    requires {
        Sized source.now
        × PlanFit plan.now
        × ListsFit l.old
        × Good target.now
        × (y < target.now.ninsts)
    }
    ensures {
        ListsFit l.new
        × (T result → Paid source.now target.now plan.now y here.old here.new)
        × (result ≡ false → here.new ≡ here.old)
    }
{
    let Some(k) = number_written(plan, &target.insts[y]) else {
        return false;
    };
    let row = row_of(plan, k);
    if !has(&here.owed, k) || !equal::inst(source, target, row, y) {
        return false;
    }
    if !reads_fresh(source, plan, &here.stale, &source.insts[row], l) {
        return false;
    }
    remove(&mut here.stale, k);
    true
}

/// Whether the line may be run again: it names one word, and does not read its own register. A
/// division that may trap stays though no proof needs it, since the trap may be why it is there.
fn can_leave(f: &Func, inst: &Inst, l: &mut Lists) -> bool
    requires { Sized f.now × ListsFit l.old × InstRuns f.now inst.now }
    ensures { ListsFit l.new × (T result → Leavable f.now inst.now) }
{
    match *inst {
        Inst::Havoc { .. } => return false,
        Inst::Div { .. } if !is_total(inst) => return false,
        Inst::Three {
            op: ThreeOp::Divide { .. },
            ..
        } => return false,
        _ => {}
    }
    reads(f, inst, &mut l.read);
    writes(f, inst, &mut l.written);
    share_none(&l.read, &l.written)
}

/// Whether row `x` of `source` is a line that moves, which then is owed.
fn leaves(source: &Func, plan: &Plan, x: usize, here: &mut Here, l: &mut Lists) -> bool
    requires { Good source.now × PlanFit plan.now × ListsFit l.old × (x < source.now.ninsts) }
    ensures {
        ListsFit l.new
        × (T result → Left_ source.now plan.now x here.old here.new)
        × (result ≡ false → here.new ≡ here.old)
    }
{
    let Some(k) = number_written(plan, &source.insts[x]) else {
        return false;
    };
    if row_of(plan, k) != x || !can_leave(source, &source.insts[x], l) {
        return false;
    }
    pass(source, plan, x, here, l);
    add(&mut here.owed, k);
    add(&mut here.stale, k);
    true
}

fn stays(
    source: &Func,
    target: &Func,
    plan: &Plan,
    x: usize,
    y: usize,
    here: &mut Here,
    l: &mut Lists,
) -> bool
    requires {
        Good source.now × PlanFit plan.now × ListsFit l.old × (x < source.now.ninsts) × (y < INSTS)
    }
    ensures {
        ListsFit l.new
        × (T result → Stayed source.now target.now plan.now x y here.old here.new)
        × (result ≡ false → here.new ≡ here.old)
    }
{
    if !equal::inst(source, target, x, y) {
        return false;
    }
    if !reads_fresh(source, plan, &here.stale, &source.insts[x], l) {
        return false;
    }
    pass(source, plan, x, here, l);
    true
}

/// Whether each block that follows may start from what holds here.
fn hands_on(source: &Func, plan: &Plan, b: usize, here: &Here, l: &mut Lists) -> bool
    requires { Good source.now × PlanFit plan.now × ListsFit l.old × (b < source.now.nblocks) }
    ensures { ListsFit l.new × (T result → HandsOn source.now plan.now b here.now) }
{
    let term = &source.blocks[b].term;
    term_reads(source, term, &mut l.read);
    if !are_fresh(plan, &here.stale, &l.read) {
        return false;
    }
    for k in 0..edges(term) {
        let to = edge(source, term, k).id as usize;
        if !includes(&plan.stale[to], &here.stale) || !includes(&here.owed, &plan.owed[to]) {
            return false;
        }
    }
    true
}

fn block_holds(source: &Func, target: &Func, plan: &Plan, b: usize, l: &mut Lists) -> bool
    requires {
        Good source.now
        × Good target.now
        × PlanFit plan.now
        × ListsFit l.old
        × (b < source.now.nblocks)
        × (b < target.now.nblocks)
    }
    ensures { ListsFit l.new × (T result → SunkAt source.now target.now plan.now b) }
{
    let code = &source.blocks[b];
    let code2 = &target.blocks[b];
    if !same_term(source, target, &code.term, &code2.term) {
        return false;
    }
    let mut here = Here {
        stale: plan.stale[b],
        owed: plan.owed[b],
    };
    let end = (code.insts.first + code.insts.len) as usize;
    let end2 = (code2.insts.first + code2.insts.len) as usize;
    let mut x = code.insts.first as usize;
    let mut y = code2.insts.first as usize;
    while x < end || y < end2 {
        if y < end2 && pays(source, target, plan, y, &mut here, l) {
            y += 1;
        } else if x < end && leaves(source, plan, x, &mut here, l) {
            x += 1;
        } else if x < end && y < end2 && stays(source, target, plan, x, y, &mut here, l) {
            x += 1;
            y += 1;
        } else {
            return false;
        }
    }
    hands_on(source, plan, b, &here, l)
}

/// Whether `target` is `source` with the lines of the plan moved down.
pub fn holds(source: &Func, target: &Func, plan: &Plan, l: &mut Lists) -> bool
    requires { Good source.now × Good target.now }
    ensures { T result → Sunk (graph source.now) (graph target.now) }
{
    l.read = Regs::new();
    l.written = Regs::new();
    if plan.len > LINES
        || source.nblocks != target.nblocks
        || source.area != target.area
        || !equal::results(source, target, source.params, target.params)
        || !is_empty(&plan.owed[0])
    {
        return false;
    }
    for b in 0..source.nblocks {
        if !block_holds(source, target, plan, b, l) {
            return false;
        }
    }
    true
}
