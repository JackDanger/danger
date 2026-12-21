// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The search: reads the blocks below a test, which the walk has not reached, for the arm that each
//! value of the tested register leads to.

ghost { from Rattle.mid.specs.Shape use TermRuns, Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid_flow.specs.Flow use Flowing, len_at };
ghost { from Rattle.mid_flow.specs.Tree use InOrder };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost {
  from Rattle.simplify.specs.Walk.Lookup use
    ArmIs, ArmsUpTo, BranchGoes, CaseGoes, FoundFits, GoesIn, GoesOn, LookOk, OtherGoes, TrialKept,
    tested_of
};
ghost { from Rattle.simplify.types use walk-deciding-lookup-chain-Goes as Goes };

use crate::analyses::Analyses;
use crate::blocks::only_moves;
use crate::cleanup::tidy::is_stuck;
use crate::values::known::Known;
use crate::values::eval;
use crate::walk::deciding::lookup::Tables;
use expand::picks::table_join;
use ids::{Case, Label, Run};
use mid::{BLOCKS, Func, Inst, Operand, Otherwise, Reg, Term, Test};
use mid_flow::dom::Dom;
use mid_flow::graph::Graph;
use support::word;

/// The most keys that a chain tells apart.
pub const KEYS: usize = 256;

/// The same for a ladder of tests. Each test may start a chain where those above it do not, so a
/// ladder is read once for each.
const LADDER_KEYS: usize = 64;

/// Fewer arms than this are not worth computing a value for.
pub const MIN_ARMS: u32 = 4;

/// The most `Bin` and `Zext` instructions in an arm. Moves cost nothing.
const MAX_COST: u32 = 2;

/// The register that the terminator compares with constants.
pub fn tested_by(term: &Term) -> Option<Reg>
    ensures { result ≡ tested_of term.now }
{
    match *term {
        Term::Branch {
            test: Test::Int {
                lhs: Operand::Reg { reg },
                rhs: Operand::Imm { .. },
                ..
            },
            ..
        } => Some(reg),
        Term::Switch { on, .. } => Some(on),
        _ => None,
    }
}

fn tests(term: &Term, key: Reg) -> bool {
    match tested_by(term) {
        None => false,
        Some(reg) => reg.id == key.id,
    }
}

fn is_cheap(f: &Func, insts: Run) -> bool
    requires { Good f.now × Within_ insts f.now.ninsts }
{
    let mut cost = 0;
    for k in insts.first..insts.first + insts.len {
        match f.insts[k as usize] {
            Inst::Nop | Inst::Move { .. } | Inst::AssumeFits { .. } | Inst::AssumeIs { .. } => {}
            Inst::Bin { .. } | Inst::Zext { .. } => cost += 1,
            _ => return false,
        }
    }
    cost <= MAX_COST
}

pub fn is_arm(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    let block = &f.blocks[b.id as usize];
    match block.term {
        Term::Jump { .. } => is_cheap(f, block.insts),
        _ => false,
    }
}

/// Whether the block does no more than test again what its one predecessor tests.
pub fn tests_again(f: &Func, g: &Graph, b: Label) -> bool
    requires { Good f.now × Flowing f.now g.now × InOrder g.now b.id }
    ensures { result ≡ true → len_at g.now b.id ≡ 1 }
{
    let block = &f.blocks[b.id as usize];
    let Some(key) = tested_by(&block.term) else {
        return false;
    };
    g.npreds(b) == 1
        && tests(&f.blocks[g.pred(b, 0).id as usize].term, key)
        && only_moves(f, block.insts)
}

/// Whether the block may be an arm, a further test or a way that no run takes.
fn may_pick(f: &Func, b: Label) -> bool
    requires { Good f.now }
{
    if b.id as usize >= f.nblocks {
        return false;
    }
    let block = &f.blocks[b.id as usize];
    match block.term {
        Term::Jump { .. } => is_cheap(f, block.insts),
        Term::Branch { .. } | Term::Switch { .. } => only_moves(f, block.insts),
        Term::Stuck => true,
        Term::Return { .. } => false,
    }
}

fn all_may_pick(f: &Func, cases: Run) -> bool
    requires { Good f.now × Within_ cases f.now.ncases }
{
    for k in cases.first..cases.first + cases.len {
        if !may_pick(f, f.cases[k as usize].to) {
            return false;
        }
    }
    true
}

/// Whether the function may have a chain, so that another walk is worth its time.
pub fn is_likely(f: &Func, g: &Graph) -> bool
    requires { Good f.now × Flowing f.now g.now }
{
    for i in 0..g.norder {
        let b = g.order[i];
        match f.blocks[b.id as usize].term {
            Term::Switch { cases, .. } => {
                if cases.len >= MIN_ARMS
                    && is_arm(f, f.cases[cases.first as usize].to)
                    && all_may_pick(f, cases)
                {
                    return true;
                }
            }
            Term::Branch { yes, .. } => {
                if is_arm(f, yes) && tests_again(f, g, b) && tests_again(f, g, g.pred(b, 0)) {
                    return true;
                }
            }
            Term::Jump { .. } | Term::Return { .. } | Term::Stuck => {}
        }
    }
    false
}

/// A value of the key, what the key may hold at most, and the greatest constant that it has met.
#[derive(Drop)]
struct Trial {
    bits: u64,
    hi: u64,
    most: u64,
}

#[derive(Clone, Copy)]
enum Goes {
    To { block: Label },
    Stuck,
    Unknown,
}

fn goes_otherwise(otherwise: Otherwise) -> Goes
    ensures { OtherGoes otherwise result }
{
    match otherwise {
        Otherwise::Stuck => Goes::Stuck,
        Otherwise::Goto { to } => Goes::To { block: to },
    }
}

/// Where the key goes, if this case is its own.
fn goes_if(found: Goes, case: Case, bits: u64) -> Goes
    ensures { (result ≡ found) ⊎ (result ≡ Goes.To case.to) }
{
    if case.key == bits {
        return Goes::To { block: case.to };
    }
    found
}

fn case_for(f: &Func, cases: Run, otherwise: Otherwise, trial: &mut Trial) -> Goes
    requires { Good f.now × Within_ cases f.now.ncases }
    ensures { CaseGoes f.now cases otherwise result × TrialKept trial.old trial.new }
{
    let mut found = goes_otherwise(otherwise);
    for k in cases.first..cases.first + cases.len {
        let case = f.cases[k as usize];
        trial.most = u64::max(trial.most, case.key);
        found = goes_if(found, case, trial.bits);
    }
    found
}

fn branch_on(test: Test, yes: Label, no: Label, trial: &mut Trial) -> Goes
    ensures { BranchGoes yes no result × TrialKept trial.old trial.new }
{
    let Test::Int { cond, w, rhs, .. } = test else {
        return Goes::Unknown;
    };
    let Operand::Imm { bits } = rhs else {
        return Goes::Unknown;
    };
    if trial.hi > word::mask(w) {
        return Goes::Unknown;
    }
    if eval::is_signed(cond) {
        return Goes::Unknown;
    }
    trial.most = u64::max(trial.most, bits);
    if eval::compare(cond, w, trial.bits, bits) {
        return Goes::To { block: yes };
    }
    Goes::To { block: no }
}

fn goes_on(f: &Func, term: Term, trial: &mut Trial) -> Goes
    requires { Good f.now × TermRuns f.now term }
    ensures { GoesOn f.now term result × TrialKept trial.old trial.new }
{
    match term {
        Term::Branch { test, yes, no } => branch_on(test, yes, no, trial),
        Term::Switch {
            cases,
            otherwise,
            ..
        } => case_for(f, cases, otherwise, trial),
        Term::Jump { .. } | Term::Return { .. } | Term::Stuck => Goes::Unknown,
    }
}

fn is_switch(term: Term) -> bool {
    match term {
        Term::Switch { .. } => true,
        _ => false,
    }
}

fn most_keys(term: Term) -> usize
    ensures { result ≤ 256 }
{
    if is_switch(term) { KEYS } else { LADDER_KEYS }
}

/// The arm that the tests lead to.
fn arm_for(f: &Func, g: &Graph, from: Label, trial: &mut Trial) -> Goes
    requires { Good f.now × Flowing f.now g.now × InOrder g.now from.id }
    ensures { GoesIn f.now result × TrialKept trial.old trial.new }
{
    let mut at = from;
    for counter in 0..KEYS {
        let term = f.blocks[at.id as usize].term;
        let next = goes_on(f, term, trial);
        let Goes::To { block } = next else {
            return next;
        };
        if !tests_again(f, g, block) {
            // The last test of a ladder would stay, so only a switch gains by a key that is stuck.
            if is_switch(term) && is_stuck(f, block) {
                return Goes::Stuck;
            }
            if g.npreds(block) != 1 {
                return Goes::Unknown;
            }
            if !is_arm(f, block) {
                return Goes::Unknown;
            }
            return next;
        }
        at = block;
    }
    Goes::Unknown
}

pub fn successor(f: &Func, b: Label) -> Label
    requires { Good f.now × (b.id < f.now.nblocks) }
    ensures { result.id < f.now.nblocks }
{
    match f.blocks[b.id as usize].term {
        Term::Jump { to } => to,
        _ => b,
    }
}

fn is_child(dom: &Dom, parent: Label, b: Label) -> bool
    requires { b.id < BLOCKS }
{
    dom.idom[b.id as usize].id == parent.id
}

/// Follows blocks that only pass values on, as far as a child of the current block.
fn merge_after(f: &Func, dom: &Dom, parent: Label, arm: Label) -> Label
    requires { Good f.now × (arm.id < f.now.nblocks) }
    ensures { result.id < f.now.nblocks }
{
    let mut at = successor(f, arm);
    for counter in 0..KEYS {
        if is_child(dom, parent, at) || !only_moves(f, f.blocks[at.id as usize].insts) {
            return at;
        }
        at = successor(f, at);
    }
    at
}

/// The `len` keys from `base`. In an open chain the last stands for all above it too.
#[derive(Drop)]
pub struct Chain {
    /// The tested register of the output.
    pub key: Reg,
    pub base: u64,
    pub len: usize,
    pub is_open: bool,
    pub merge: Label,
}

/// The arm of the key at `len`. A key that is stuck takes the arm of the key before it.
fn arm_of(look: &Tables, len: usize, found: Goes) -> Option<Label>
    requires { len < 256 }
    ensures { ArmIs look.now len found result }
{
    if let Goes::To { block } = found {
        return Some(block);
    }
    if len == 0 {
        return None;
    }
    let Goes::Stuck = found else {
        return None;
    };
    Some(look.arms[len - 1])
}

/// How many keys the table of arms holds, and whether no run goes on from the keys above them.
#[derive(Clone, Copy)]
struct Filled {
    len: usize,
    is_closed: bool,
}

/// Fills the table of arms, and says how many keys it holds: none if the tests do more than pick.
fn fill_arms(f: &Func, g: &Graph, from: Label, look: &mut Tables, lo: u64, hi: u64) -> Filled
    requires { Good f.now × Flowing f.now g.now × InOrder g.now from.id × LookOk look.old }
    ensures { LookOk look.new × (result.len ≤ 256) × ArmsUpTo f.now look.new result.len }
{
    let mut trial = Trial {
        bits: lo,
        hi,
        most: 0,
    };
    for len in 0..most_keys(f.blocks[from.id as usize].term) {
        let found = arm_for(f, g, from, &mut trial);
        let Some(block) = arm_of(look, len, found) else {
            return Filled {
                len: 0,
                is_closed: false,
            };
        };
        look.arms[len] = block;
        if trial.bits >= hi || trial.bits > trial.most {
            if let Goes::Stuck = found {
                return Filled {
                    len,
                    is_closed: true,
                };
            }
            return Filled {
                len: len + 1,
                is_closed: false,
            };
        }
        trial.bits += 1;
    }
    Filled {
        len: 0,
        is_closed: false,
    }
}

/// A key's arm, beside that of the key before it.
#[derive(Drop, PartialEq, Eq)]
enum Step {
    Same,
    New,
    /// A new arm that does not lead to the merge.
    Leaves,
}

fn arm_step(f: &Func, dom: &Dom, parent: Label, look: &Tables, i: usize, merge: Label) -> Step
    requires { Good f.now × (1 ≤ i) × (i < 256) × ArmsUpTo f.now look.now (i + 1) }
{
    let arm = look.arms[i];
    if arm.id == look.arms[i - 1].id {
        return Step::Same;
    }
    if merge_after(f, dom, parent, arm).id != merge.id {
        return Step::Leaves;
    }
    Step::New
}

/// Whether each arm leads to `merge`, and enough runs of keys have an arm of their own.
fn has_arms(f: &Func, dom: &Dom, parent: Label, look: &Tables, len: usize, merge: Label) -> bool
    requires { Good f.now × (1 ≤ len) × (len ≤ 256) × ArmsUpTo f.now look.now len }
{
    let mut count = 1;
    for i in 1..len {
        match arm_step(f, dom, parent, look, i, merge) {
            Step::Same => {}
            Step::New => count += 1,
            Step::Leaves => return false,
        }
    }
    count >= MIN_ARMS
}

/// Whether the block ends in a switch with more cases than a chain has keys.
fn has_many_cases(f: &Func, b: Label) -> bool
    requires { Good f.now × (b.id < f.now.nblocks) }
{
    match f.blocks[b.id as usize].term {
        Term::Switch { cases, .. } => cases.len as usize > KEYS,
        _ => false,
    }
}

/// Whether keys among the cases go to the default, where the walk cannot tell them apart, and a
/// table in memory can replace the whole switch.
fn is_left_to_table(f: &Func, b: Label, look: &Tables, len: usize) -> bool {
    let term = f.blocks[b.id as usize % BLOCKS].term;
    let Term::Switch {
        otherwise: Otherwise::Goto { to },
        ..
    } = term
    else {
        return false;
    };
    for i in 1..len.min(KEYS) {
        if look.arms[i - 1].id == to.id {
            return table_join(f, term).is_some();
        }
    }
    false
}

/// The chain that starts at the end of the current block, which tests `key`.
pub fn below(
    f: &Func,
    a: &Analyses,
    block: Label,
    look: &mut Tables,
    key: Reg,
    k: Known,
) -> Option<Chain>
    requires { Good f.now × Analyzed a.now f.now × InOrder a.now.graph block.id × LookOk look.old }
    ensures { LookOk look.new × FoundFits f.now look.new key result }
{
    // `table` adds to the base, and those sums must not wrap.
    if k.lo > u64::MAX - 4 * KEYS as u64 {
        return None;
    }
    if has_many_cases(f, block) {
        return None;
    }
    let filled = fill_arms(f, &a.graph, block, look, k.lo, k.hi);
    let len = filled.len;
    if len == 0 {
        return None;
    }
    if is_left_to_table(f, block, look, len) {
        return None;
    }
    let merge = merge_after(f, &a.dom, block, look.arms[0]);
    if !is_child(&a.dom, block, merge) {
        return None;
    }
    if a.loops.is_head[merge.id as usize] {
        return None;
    }
    if !has_arms(f, &a.dom, block, look, len, merge) {
        return None;
    }
    let chain = Chain {
        key,
        base: k.lo,
        len,
        is_open: !filled.is_closed && k.hi >= k.lo + len as u64,
        merge,
    };
    Some(chain)
}
