// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A branch in a loop on either of two tests of floats, as a running `max` leaves, becomes two
//! branches. The first test settles most turns, which then make neither flag. The block branches on
//! that test to two copies of its end, and the next walk decides one and shortens the other. The
//! branches that `ties` and `checked` find get their first test in the same way.

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.simplify.specs.Kept use Good };
ghost { from Rattle.simplify.specs.Bounds.Lent use Fresh, Ready as Ready_, Stays, Stepped };
ghost { from Rattle.simplify.specs.View use Analyzed };

use crate::analyses::Analyses;
use crate::branches::copies::has_room;
use crate::branches::ties;
use crate::diamonds::checked;
use crate::ssa::roles::Roles;
use crate::steps::keep::{is_whole, keep_if_hoisted, keep_if_reshaped, is_ssa_so_far};
use crate::steps::start_copy;
use crate::{Scratch, edit};
use check_reshape::Origin;
use ids::{Label, Run};
use mid::{BLOCKS, BinOp, Cond, Func, INSTS, Inst, Operand, Term, Test};
use mid_func::build;
use mid_func::operand::{reg, same, same_test};
use support::run;

#[derive(Drop)]
pub struct Tables {
    /// The test that each block is to make first.
    pub first: [Option<Test>; BLOCKS],
    pub wanted: [bool; BLOCKS],
}

/// The first `Set` or `Bin` of the run that writes the operand, which others may write again.
fn writer(f: &Func, insts: Run, x: Operand) -> Option<Inst>
    requires { insts.first + insts.len ≤ INSTS }
{
    for row in insts.first..insts.first + insts.len {
        let inst = f.insts[row as usize];
        match inst {
            Inst::Set { dst, .. } | Inst::Bin { dst, .. } if same(x, reg(dst)) => {
                return Some(inst);
            }
            _ => {}
        }
    }
    None
}

/// A test of a float against itself looks for a NaN, and seldom holds.
fn likelier(one: Test, other: Test) -> Option<Test> {
    match (one, other) {
        (Test::Float { lhs, rhs, .. }, Test::Float { .. }) => {
            Some(if lhs.id == rhs.id { other } else { one })
        }
        _ => None,
    }
}

fn first_test(f: &Func, b: usize) -> Option<Test>
    requires { b < BLOCKS }
{
    let block = f.blocks[b];
    let Term::Branch {
        test: Test::Int {
            cond: Cond::Ne,
            lhs,
            rhs: Operand::Imm { bits: 0 },
            ..
        },
        ..
    } = block.term
    else {
        return None;
    };
    if !run::within(block.insts, INSTS) {
        return None;
    }
    let Inst::Bin {
        op: BinOp::Or,
        lhs: x,
        rhs: y,
        ..
    } = writer(f, block.insts, lhs)?
    else {
        return None;
    };
    match (writer(f, block.insts, x)?, writer(f, block.insts, y)?) {
        (Inst::Set { test, .. }, Inst::Set { test: other, .. }) => likelier(test, other),
        _ => None,
    }
}

/// Which branches get a test in front.
#[derive(Clone, Copy, PartialEq)]
pub enum Kind {
    Floats,
    Ties,
    Unordered,
    Checks,
}

/// The check that block `b` is to make first.
fn first_check(f: &Func, a: &Analyses, roles: &Roles, b: Label) -> Option<Test> {
    Some(checked::check_of(f, checked::arm_of(f, a, roles, b)?)?.0)
}

fn search(f: &Func, a: &Analyses, roles: &Roles, t: &mut Tables, kind: Kind) -> bool
    requires { Good f.now }
{
    if !has_room(f) {
        return false;
    }
    let mut any = false;
    for b in 0..f.nblocks {
        t.first[b] = if a.loops.depth[b] == 0 {
            None
        } else if kind == Kind::Floats {
            first_test(f, b)
        } else if kind == Kind::Ties {
            ties::first_test(f, a, Label { id: b as u32 })
        } else if kind == Kind::Checks {
            first_check(f, a, roles, Label { id: b as u32 })
        } else {
            ties::first_float_test(f, Label { id: b as u32 })
        };
        t.wanted[b] = t.first[b].is_some();
        any |= t.wanted[b];
    }
    any
}

/// Gives the end in block `from` a copy of the branch that follows it.
fn copy_second(f: &Func, out: &mut Func, origins: &mut [Origin], from: Label, next: Label)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    if !has_room(out) {
        return;
    }
    let copy = build::label(out);
    origins[copy.id as usize] = Origin::From { block: next };
    out.blocks[copy.id as usize].insts = out.blocks[next.id as usize % BLOCKS].insts;
    out.blocks[copy.id as usize].term = f.blocks[next.id as usize % BLOCKS].term;
    if let Term::Branch { yes, no, .. } = &mut out.blocks[from.id as usize % BLOCKS].term {
        if yes.id == next.id {
            *yes = copy;
        } else {
            *no = copy;
        }
    }
}

/// Each wanted block among the first `count` jumps to its branch, which gets a copy.
fn add_tests(f: &Func, out: &mut Func, origins: &mut [Origin], t: &Tables, count: usize)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) × (count ≤ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    for b in 0..count {
        let end = f.blocks[b].term;
        if let (Some(test), Term::Jump { to }) = (t.first[b], end) {
            if !has_room(out) {
                return;
            }
            let no = build::label(out);
            origins[no.id as usize] = Origin::From { block: to };
            out.blocks[no.id as usize].term = f.blocks[to.id as usize % BLOCKS].term;
            out.blocks[b].term = Term::Branch { test, yes: to, no };
            if let (Test::Int { .. }, Some(next)) = (test, ties::second(f, to)) {
                copy_second(f, out, origins, no, next);
            }
        }
    }
}

/// Gives the end in block `from`, a copy of `first`, copies of the tests that follow it in a row.
fn copy_row(f: &Func, out: &mut Func, origins: &mut [Origin], from: Label, first: Label)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    let (mut copy, mut at) = (from, first);
    for counter in 1..ties::MAX_ROW {
        let Some(next) = ties::next_in_row(f, at) else {
            return;
        };
        let made = Label {
            id: out.nblocks as u32,
        };
        copy_second(f, out, origins, copy, next);
        (copy, at) = (made, next);
    }
}

/// Each wanted block jumps twice to its branch. The two jumps become tests for NaN, and the row of
/// tests gets a copy for two numbers.
fn add_numbers(f: &Func, out: &mut Func, origins: &mut [Origin], t: &Tables, count: usize)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) × (count ≤ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    for b in 0..count {
        let end = f.blocks[b].term;
        let (Some(test), Term::Jump { to: between }) = (t.first[b], end) else {
            continue;
        };
        let row = between.id as usize % BLOCKS;
        let Term::Jump { to: no } = f.blocks[row].term else {
            continue;
        };
        let Some(other) = ties::is_number(f, no, false) else {
            continue;
        };
        if !has_room(out) {
            return;
        }
        let yes = build::label(out);
        origins[yes.id as usize] = Origin::From { block: no };
        out.blocks[yes.id as usize].term = f.blocks[no.id as usize % BLOCKS].term;
        out.blocks[row].term = Term::Branch {
            test: other,
            yes,
            no,
        };
        out.blocks[b].term = Term::Branch {
            test,
            yes: between,
            no,
        };
        copy_row(f, out, origins, yes, no);
    }
}

/// Gives the end in block `from` a copy of the arm, and of what follows its check.
fn copy_arm(f: &Func, out: &mut Func, origins: &mut [Origin], a: &Analyses, from: Label, arm: Label)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    if !checked::is_alone(a, arm) {
        return;
    }
    let copy = Label {
        id: out.nblocks as u32,
    };
    copy_second(f, out, origins, from, arm);
    if let Some((_, next)) = checked::check_of(f, arm) {
        if checked::is_alone(a, next) {
            copy_second(f, out, origins, copy, next);
        }
    }
}

/// Whether the arm makes the check, and goes on where it holds.
fn passes(f: &Func, arm: Label, check: Test) -> Option<bool> {
    let Term::Branch { test, yes, .. } = f.blocks[arm.id as usize % BLOCKS].term else {
        return None;
    };
    let (_, next) = checked::check_of(f, arm)?;
    if same_test(test, check) {
        Some(next.id == yes.id)
    } else {
        None
    }
}

/// Each wanted block jumps to its branch. The jump becomes the check, and the branch and its arms
/// get a copy for where it passes.
fn add_checks(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    a: &Analyses,
    t: &Tables,
    count: usize,
)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) × (count ≤ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    for b in 0..count {
        let end = f.blocks[b].term;
        let (Some(test), Term::Jump { to }) = (t.first[b], end) else {
            continue;
        };
        let term = f.blocks[to.id as usize % BLOCKS].term;
        let Term::Branch { yes, no, .. } = term else {
            continue;
        };
        let Some(holds) = passes(f, yes, test).or(passes(f, no, test)) else {
            continue;
        };
        if !has_room(out) {
            return;
        }
        let copy = build::label(out);
        origins[copy.id as usize] = Origin::From { block: to };
        out.blocks[copy.id as usize].term = term;
        out.blocks[b].term = Term::Branch {
            test,
            yes: if holds { copy } else { to },
            no: if holds { to } else { copy },
        };
        copy_arm(f, out, origins, a, copy, yes);
        copy_arm(f, out, origins, a, copy, no);
    }
}

fn part_ends(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if s.stopped || !expand::ends::part(f, spare, &s.either.wanted) || !is_whole(spare, s) {
        return false;
    }
    edit::replace_with(f, spare);
    true
}

fn add(
    f: &Func,
    out: &mut Func,
    origins: &mut [Origin],
    a: &Analyses,
    t: &Tables,
    count: usize,
    kind: Kind,
)
    requires { Sized out.old × (length origins.old ≡ BLOCKS) × (count ≤ BLOCKS) }
    ensures { Sized out.new × (length origins.new ≡ BLOCKS) }
{
    if kind == Kind::Unordered {
        add_numbers(f, out, origins, t, count);
    } else if kind == Kind::Checks {
        add_checks(f, out, origins, a, t, count);
    } else {
        add_tests(f, out, origins, t, count);
    }
}

/// Marks the blocks to which the branches moved, which come after the first `count`.
fn mark_ends(f: &Func, wanted: &mut [bool; BLOCKS], count: usize)
    requires { Good f.now }
{
    for b in count..f.nblocks {
        wanted[b] = false;
    }
    for b in 0..f.nblocks {
        let end = f.blocks[b].term;
        if let (true, Term::Jump { to }) = (wanted[b], end) {
            wanted[b] = false;
            wanted[to.id as usize % BLOCKS] = true;
        }
    }
}

fn want_ends(f: &Func, s: &mut Scratch, count: usize)
    requires { Good f.now }
    ensures { Stays s.old s.new }
{
    mark_ends(f, &mut s.either.wanted, count);
}

/// Once for each test that goes in front.
fn part_for(f: &mut Func, spare: &mut Func, s: &mut Scratch, kind: Kind) -> bool
    requires { Ready_ f.old spare.old s.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    let count = f.nblocks;
    if !part_ends(f, spare, s) {
        return false;
    }
    if kind != Kind::Unordered {
        return true;
    }
    want_ends(f, s, count);
    part_ends(f, spare, s)
}

fn test_first(f: &mut Func, spare: &mut Func, s: &mut Scratch, count: usize, kind: Kind)
    requires { Ready_ f.old spare.old s.old × (count ≤ BLOCKS) }
    ensures { Stepped f.old f.new spare.new s.new }
{
    start_copy(f, spare, s);
    add(
        f,
        spare,
        &mut s.origins,
        &s.analyses,
        &s.either,
        count,
        kind,
    );
    keep_if_reshaped(f, spare, s);
}

/// The kind of the first branch in a loop that `ties` takes.
pub fn finds_ties(f: &Func, a: &Analyses) -> Option<Kind>
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        let at = Label { id: b as u32 };
        if a.loops.depth[b] == 0 {
            continue;
        }
        if ties::first_test(f, a, at).is_some() {
            return Some(Kind::Ties);
        }
        if ties::first_float_test(f, at).is_some() {
            return Some(Kind::Unordered);
        }
    }
    None
}

/// Gives each such branch its first test. It runs just before SSA form is built again.
pub fn part(f: &mut Func, spare: &mut Func, s: &mut Scratch, kind: Kind)
    requires { Ready_ f.old spare.old s.old × Fresh f.old s.old }
    ensures { Stepped f.old f.new spare.new s.new × Fresh f.new s.new }
{
    let count = f.nblocks;
    if !search(f, &s.analyses, &s.roles, &mut s.either, kind) {
        return;
    }
    if part_for(f, spare, s, kind) {
        test_first(f, spare, s, count, kind);
    }
    s.analyses.update(f);
}

fn finds_checks(f: &Func, s: &mut Scratch) -> bool
    requires { Good f.now }
    ensures { Stays s.old s.new }
{
    search(f, &s.analyses, &s.roles, &mut s.either, Kind::Checks)
}

fn raise(f: &mut Func, spare: &mut Func, s: &mut Scratch)
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures { Stepped f.old f.new spare.new s.new }
{
    if is_ssa_so_far(f, s) {
        checked::raise(f, spare, &s.analyses, &s.roles);
        keep_if_hoisted(f, spare, s);
    }
}

/// Raises the lines that the checks read, and makes the checks first. Returns whether it found any:
/// the function is then no longer in SSA form.
pub fn part_checks(f: &mut Func, spare: &mut Func, s: &mut Scratch) -> bool
    requires { Ready_ f.old spare.old s.old × Analyzed s.old.analyses f.old }
    ensures {
        Stepped f.old f.new spare.new s.new × (result ≡ false → Analyzed s.new.analyses f.new)
    }
{
    let count = f.nblocks;
    if !finds_checks(f, s) {
        return false;
    }
    raise(f, spare, s);
    if part_ends(f, spare, s) {
        test_first(f, spare, s, count, Kind::Checks);
    }
    true
}
