// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether the end of a block of the target goes where the end of a block of the source does.

ghost {
  from Rattle.check_reshape.specs.Paths use
    AllReach, Branches, CasesFit, Empty, Ends, Known, Led, Narrows, OneKey, Reach, Rows, SameCases,
    Steps, from, goes_at, key_at, lines_of, origin_of, to
};
ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Edges use edge_count };
ghost { from Rattle.mid.specs.Graph use Graph, end_of, graph, jump, otherwise };
ghost { from Rattle.mid.specs.TheConstants use LISTS };
ghost { from Rattle.mid.types use Cond, Func, Operand, Term, Test-Type as Test };
ghost { from std.Option use some };

use crate::{Origin, equal};
use ids::{Label, Run};
use machine::Width;
use mid::{Block, Cond, Func, INSTS, Inst, LISTS, Operand, Otherwise, Reg, Term, Test};
use mid_func::regs::{edge, edges};
use support::run;

/// An edge is followed over this many empty blocks at most.
const MAX_STEPS: u32 = 40;

/// Where a function goes on.
#[derive(Drop)]
pub enum Goes {
    To { block: Label },
    Nowhere,
}

fn does_nothing(f: &Func, insts: Run) -> bool
    requires { Rows f.now }
    ensures { result ≡ true → Empty (lines_of f.now insts) }
{
    if !run::within(insts, INSTS) {
        return false;
    }
    for k in 0..insts.len {
        match f.insts[(insts.first + k) as usize] {
            Inst::Nop => {}
            _ => return false,
        }
    }
    true
}

/// What a block of the source does at once. `NotEmpty` is any block but an empty one that is
/// stuck or jumps.
#[derive(Drop)]
enum AtOnce {
    Stuck,
    Forwards { to: Label },
    NotEmpty,
}

fn step(f: &Func, block: Label) -> AtOnce
    requires { Known f.now }
    ensures { Steps f.now block.id result }
{
    if block.id as usize >= f.nblocks {
        return AtOnce::NotEmpty;
    }
    let row = &f.blocks[block.id as usize];
    if !does_nothing(f, row.insts) {
        return AtOnce::NotEmpty;
    }
    match row.term {
        Term::Stuck => AtOnce::Stuck,
        Term::Jump { to } => AtOnce::Forwards { to },
        _ => AtOnce::NotEmpty,
    }
}

/// Where a block with no row at all jumps. A pass writes no `Nop` in a block that it puts in.
fn forwards(block: &Block) -> Goes
    ensures {
        (l : ℕ)
        → to result ≡ some l
        → (f : Func) → (lines_of f block.now.insts ≡ []) × (end_of f block.now.term ≡ jump l)
    }
{
    if block.insts.len != 0 {
        return Goes::Nowhere;
    }
    match block.term {
        Term::Jump { to } => Goes::To { block: to },
        _ => Goes::Nowhere,
    }
}

/// The origin of the block that the target reaches, past inserted blocks that are empty and jump,
/// and `Inserted` where it reaches none that has one.
fn skip_inserted(target: &Func, origins: &[Origin], goes: Goes) -> Origin
    requires { Known target.now × (target.now.nblocks ≤ length origins.now) }
    ensures {
        (G : Graph) → Led G (graph target.now) (origin_of origins.now) (from result) (to goes)
    }
{
    let mut at = goes;
    let mut steps = 0;
    while let Goes::To { block } = at {
        if steps == MAX_STEPS || block.id as usize >= target.nblocks {
            return Origin::Inserted;
        }
        let origin = origins[block.id as usize];
        if let Origin::From { .. } = origin {
            return origin;
        }
        at = forwards(&target.blocks[block.id as usize]);
        steps += 1;
    }
    Origin::Inserted
}

/// A trap has no rows, so that nothing can run in the place of the one that the source reaches.
fn is_trap(block: &Block) -> bool {
    block.insts.len == 0 && matches!(block.term, Term::Stuck)
}

/// Whether the jumps from an inserted block come to a trap, or to a block that has an origin,
/// within the steps that `skip_inserted` takes.
pub fn settles(target: &Func, origins: &[Origin], from: Label) -> bool
    requires { Known target.now × (target.now.nblocks ≤ length origins.now) }
{
    let mut at = from;
    for counter in 0..MAX_STEPS {
        if at.id as usize >= target.nblocks {
            return false;
        }
        let block = &target.blocks[at.id as usize];
        if matches!(origins[at.id as usize], Origin::From { .. }) || is_trap(block) {
            return true;
        }
        let Goes::To { block: next } = forwards(block) else {
            return false;
        };
        at = next;
    }
    false
}

pub fn is_from(origin: Origin, block: Label) -> bool
    ensures { result ≡ true → from origin ≡ some block.id }
{
    match origin {
        Origin::From { block: from } => from.id == block.id,
        Origin::Inserted => false,
    }
}

/// Whether the target stops at `goal`. No proof needs it: it keeps the trap that ends a run which
/// is not proved.
fn traps(source: &Func, goal: Origin) -> bool
    requires { Known source.now }
{
    match goal {
        Origin::Inserted => true,
        Origin::From { block } => is_stuck(source, block),
    }
}

fn is_stuck(f: &Func, from: Label) -> bool
    requires { Known f.now }
{
    let mut at = from;
    for counter in 0..MAX_STEPS {
        match step(f, at) {
            AtOnce::Stuck => return true,
            AtOnce::Forwards { to } => at = to,
            AtOnce::NotEmpty => return false,
        }
    }
    false
}

/// Whether the source, going to `start`, reaches `goal` before it does anything, or both are stuck.
/// No block meets a goal that has no origin, so then only a stuck source passes.
fn reaches(source: &Func, start: Label, goal: Origin) -> bool
    requires { Known source.now }
    ensures { result ≡ true → Reach (graph source.now) (from goal) start.id }
{
    let mut at = start;
    for counter in 0..MAX_STEPS {
        if is_from(goal, at) {
            return true;
        }
        match step(source, at) {
            AtOnce::Stuck => return traps(source, goal),
            AtOnce::Forwards { to } => at = to,
            AtOnce::NotEmpty => return false,
        }
    }
    false
}

fn cases_fit(term: &Term) -> bool
    ensures { result ≡ true → CasesFit term.now }
{
    match *term {
        Term::Switch { cases, .. } => run::within(cases, LISTS),
        _ => true,
    }
}

fn all_reach(source: &Func, term: &Term, goal: Origin) -> bool
    requires { Known source.now × CasesFit term.now }
    ensures { result ≡ true → AllReach source.now term.now (from goal) (edge_count term.now) }
{
    let mut all = true;
    for k in 0..edges(term) {
        all &= reaches(source, edge(source, term, k), goal);
    }
    all
}

/// The first block on the way that is more than a jump.
fn first_nonempty(source: &Func, from: Label) -> Goes
    requires { Known source.now }
{
    let mut at = from;
    for counter in 0..MAX_STEPS {
        match step(source, at) {
            AtOnce::Stuck => return Goes::Nowhere,
            AtOnce::Forwards { to } => at = to,
            AtOnce::NotEmpty => return Goes::To { block: at },
        }
    }
    Goes::Nowhere
}

/// A block that every edge reaches, unless it is stuck first.
pub fn common_successor(source: &Func, term: &Term) -> Goes
    requires { Known source.now }
    ensures { Narrows source.now term.now result }
{
    if let Term::Jump { to } = *term {
        return Goes::To { block: to };
    }
    if !cases_fit(term) {
        return Goes::Nowhere;
    }
    for k in 0..edges(term) {
        if let Goes::To { block } = first_nonempty(source, edge(source, term, k)) {
            if all_reach(source, term, Origin::From { block }) {
                return Goes::To { block };
            }
            return Goes::Nowhere;
        }
    }
    Goes::Nowhere
}

fn otherwise(rest: Otherwise) -> Goes
    ensures { (f : Func) → to result ≡ otherwise f rest }
{
    match rest {
        Otherwise::Stuck => Goes::Nowhere,
        Otherwise::Goto { to } => Goes::To { block: to },
    }
}

fn rest_reaches(source: &Func, rest: Otherwise, goal: Origin) -> bool
    requires { Known source.now }
    ensures {
        result ≡ true
        → (l : ℕ) → otherwise source.now rest ≡ some l
        → Reach (graph source.now) (from goal) l
    }
{
    match rest {
        Otherwise::Stuck => true,
        Otherwise::Goto { to } => reaches(source, to, goal),
    }
}

fn same_cases(source: &Func, target: &Func, origins: &[Origin], cases: Run, cases2: Run) -> bool
    requires {
        Known source.now
        × (Known target.now × (target.now.nblocks ≤ length origins.now))
        × (cases.first + cases.len ≤ LISTS)
    }
    ensures {
        result ≡ true
        → (cases.len ≡ cases2.len)
          × (cases2.first + cases2.len ≤ LISTS)
          × SameCases source.now target.now origins.now cases cases2 cases.len
    }
{
    if cases.len != cases2.len || !run::within(cases2, LISTS) {
        return false;
    }
    for k in 0..cases.len {
        let case = source.cases[(cases.first + k) as usize];
        let case2 = target.cases[(cases2.first + k) as usize];
        let goal = skip_inserted(target, origins, Goes::To { block: case2.to });
        if case.key != case2.key || !reaches(source, case.to, goal) {
            return false;
        }
    }
    true
}

/// Whether each case of another key reaches `other`.
fn other_keys(source: &Func, cases: Run, key: u64, other: Origin) -> bool
    requires { Known source.now × (cases.first + cases.len ≤ LISTS) }
    ensures {
        result ≡ true
        → (k : ℕ) → k < cases.len
        → ¬ (key_at source.now cases k ≡ key)
        → Reach (graph source.now) (from other) (goes_at source.now cases k)
    }
{
    for k in 0..cases.len {
        let case = source.cases[(cases.first + k) as usize];
        if case.key != key && !reaches(source, case.to, other) {
            return false;
        }
    }
    true
}

/// Whether the first case of this key reaches `taken`, and each case of another key `other`.
fn one_key(source: &Func, cases: Run, key: u64, taken: Origin, other: Origin) -> bool
    requires { Known source.now × (cases.first + cases.len ≤ LISTS) }
    ensures { result ≡ true → OneKey source.now cases key (from taken) (from other) cases.len }
{
    if !other_keys(source, cases, key, other) {
        return false;
    }
    for k in 0..cases.len {
        let case = source.cases[(cases.first + k) as usize];
        if case.key == key {
            return reaches(source, case.to, taken);
        }
    }
    false
}

fn is_test_of(on: Reg, key: u64, test: Test) -> bool
    ensures { result ≡ true → test ≡ Test.Int Cond.Eq Width.W64 (Operand.Reg on) (Operand.Imm key) }
{
    let lhs = Operand::Reg { reg: on };
    equal::test(
        test,
        Test::Int {
            cond: Cond::Eq,
            w: Width::W64,
            lhs,
            rhs: Operand::Imm { bits: key },
        },
    )
}

fn to_branch(source: &Func, term: &Term, test2: Test, yes2: Origin, no2: Origin) -> bool
    requires { Known source.now × CasesFit term.now }
    ensures { result ≡ true → Branches source.now term.now test2 (from yes2) (from no2) }
{
    match *term {
        Term::Branch { test, yes, no } => {
            equal::test(test, test2) && reaches(source, yes, yes2) && reaches(source, no, no2)
        }
        Term::Switch {
            on,
            cases,
            otherwise: rest,
        } => match test2 {
            Test::Int {
                rhs: Operand::Imm { bits },
                ..
            } => {
                is_test_of(on, bits, test2)
                    && one_key(source, cases, bits, yes2, no2)
                    && rest_reaches(source, rest, no2)
            }
            _ => false,
        },
        // The target adds a test where the source jumps, and each arm copies the jump's target.
        Term::Jump { to } => reaches(source, to, yes2) && reaches(source, to, no2),
        Term::Return { .. } | Term::Stuck => false,
    }
}

/// A switch with no default has no trap, so one that has a default keeps it.
fn keeps_default(rest: Otherwise, rest2: Otherwise) -> bool {
    matches!(rest, Otherwise::Stuck) || matches!(rest2, Otherwise::Goto { .. })
}

/// Whether the source's end is a switch that the target's, on `on2`, does the same as.
fn switch_follows(
    source: &Func,
    target: &Func,
    origins: &[Origin],
    term: &Term,
    on2: Reg,
    cases2: Run,
    rest2: Otherwise,
) -> bool
    requires {
        Known source.now
        × (Known target.now × (target.now.nblocks ≤ length origins.now))
        × CasesFit term.now
    }
    ensures {
        result ≡ true
        → Ends source.now target.now origins.now term.now
            (end_of target.now (Term.Switch on2 cases2 rest2))
    }
{
    let Term::Switch {
        on,
        cases,
        otherwise: rest,
    } = *term
    else {
        return false;
    };
    on.id == on2.id
        && keeps_default(rest, rest2)
        && same_cases(source, target, origins, cases, cases2)
        && rest_reaches(
            source,
            rest,
            skip_inserted(target, origins, otherwise(rest2)),
        )
}

fn return_follows(source: &Func, target: &Func, values: Run, term2: &Term) -> bool
    ensures { result ≡ true → end_of target.now term2.now ≡ end_of source.now (Term.Return values) }
{
    match *term2 {
        Term::Return { values: values2 } => equal::operands(source, target, values, values2),
        _ => false,
    }
}

pub fn follows(source: &Func, target: &Func, origins: &[Origin], term: &Term, term2: &Term) -> bool
    requires { Known source.now × (Known target.now × (target.now.nblocks ≤ length origins.now)) }
    ensures {
        result ≡ true
        → Ends source.now target.now origins.now term.now (end_of target.now term2.now)
    }
{
    if let Term::Stuck = *term {
        return matches!(*term2, Term::Stuck);
    }
    if let Term::Return { values } = *term {
        return return_follows(source, target, values, term2);
    }
    if !cases_fit(term) {
        return false;
    }
    match *term2 {
        Term::Return { .. } => false,
        Term::Stuck => all_reach(source, term, Origin::Inserted),
        Term::Jump { to } => all_reach(
            source,
            term,
            skip_inserted(target, origins, Goes::To { block: to }),
        ),
        Term::Branch { test, yes, no } => {
            let yes2 = skip_inserted(target, origins, Goes::To { block: yes });
            to_branch(
                source,
                term,
                test,
                yes2,
                skip_inserted(target, origins, Goes::To { block: no }),
            )
        }
        Term::Switch {
            on: on2,
            cases: cases2,
            otherwise: rest2,
        } => switch_follows(source, target, origins, term, on2, cases2, rest2),
    }
}
