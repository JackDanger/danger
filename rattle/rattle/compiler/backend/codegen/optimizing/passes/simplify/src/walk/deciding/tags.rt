// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variant's number is counted from its tag by a select. A test or a switch of that number goes
//! by the tag itself, in the last walk: before it, what is known of the number decides more.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.types use Operand, Term };
ghost { from Rattle.simplify.specs.Walk.Conditions use KeptTest, LiveTest };
ghost {
  from Rattle.simplify.specs.Walk.Conditions.Tags use
    Counts, From as From_, GrewCases, LowOf, OfIndex, Rekeyed, SideOf, SidedBy, Targets
};
ghost { from Rattle.simplify.specs.Walk.Ends use Switched };
ghost { from Rattle.simplify.specs.Walk.Lookup use Emits };
ghost { from Rattle.simplify.specs.Walk.Reading use SpanOk, Unmoved };
ghost {
  from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, TermRead, WalkOk, out_of
};
ghost { from Rattle.simplify_theory.specs.Uses use of_test };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::values::eval;
use crate::walk::arith;
use crate::walk::deciding::flags;
use crate::walk::deciding::flags::Span;
use crate::walk::state::{Dest, Stage, Walk};
use crate::walk::tables::values::{Values, def, resolved};
use ids::{Case, Label, Run};
use machine::{Size, Width};
use mid::{Cond, Func, Inst, LISTS, Operand, Otherwise, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};
use support::word;

/// `index` where it is below `count`, and else `rest`, which is below it too.
#[derive(Clone, Copy)]
pub struct Counted {
    index: Reg,
    count: u64,
    rest: u64,
}

fn counted(out: &Func, v: &Values, x: Operand) -> Option<Counted>
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { IfSome result (Counts out.now v.now x) }
{
    let Inst::Select { test, yes, no, .. } = def(out, v, x) else {
        return None;
    };
    let Test::Int {
        cond: Cond::Ult,
        w: Width::W64,
        lhs: Operand::Reg { reg: index },
        rhs,
    } = test
    else {
        return None;
    };
    let Operand::Imm { bits: count } = resolved(out, v, rhs) else {
        return None;
    };
    let Operand::Imm { bits: rest } = resolved(out, v, no) else {
        return None;
    };
    if rest < count && same(yes, reg(index)) {
        Some(Counted { index, count, rest })
    } else {
        None
    }
}

/// The low `w` bits of `of`.
#[derive(Clone, Copy)]
pub struct Low {
    w: Width,
    of: Reg,
}

/// The register as the low bits of what it extends, or of itself.
fn low_part(out: &Func, v: &Values, whole: Reg) -> Low
    requires { Readable_ out.now v.now × (whole.id < out.now.nregs) }
    ensures { LowOf out.now v.now whole result }
{
    let w = match def(out, v, reg(whole)) {
        Inst::Zext { from, src, .. } => return Low { w: from, of: src },
        Inst::Bin { s: Size::S32, .. } => Width::W32,
        _ => Width::W64,
    };
    if v.known_of(reg(whole)).fits(w) {
        Low { w, of: whole }
    } else {
        Low {
            w: Width::W64,
            of: whole,
        }
    }
}

/// A test that holds inside the span, or with `outside` everywhere else.
#[derive(Clone, Copy)]
pub struct Sided {
    span: Span,
    outside: bool,
}

fn sided(test: Test) -> Option<Sided>
    ensures { IfSome result (SidedBy test) }
{
    let Test::Int {
        cond,
        w,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return None;
    };
    let n = word::low(w, bits);
    if cond == Cond::Ne || cond == Cond::Ugt {
        let span = flags::tested(eval::negated(cond), w, lhs, n)?;
        return Some(Sided {
            span,
            outside: true,
        });
    }
    let span = flags::tested(cond, w, lhs, n)?;
    Some(Sided {
        span,
        outside: false,
    })
}

/// The same, past a sum with a number.
fn plain_side(out: &Func, v: &Values, test: Test) -> Option<Sided>
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { IfSome result (SideOf out.now v.now test) }
{
    let asked = sided(test)?;
    Some(Sided {
        span: flags::unmoved(out, v, asked.span),
        outside: asked.outside,
    })
}

fn index_side(c: Counted, lo: u64, hi: u64, outside: bool) -> Sided
    ensures {
        (result.span.of ≡ Operand.Reg c.index)
        × (result.span.w ≡ Width.W64)
        × (result.span.lo ≡ lo)
        × (result.span.hi ≡ hi)
        × (result.outside ≡ outside)
    }
{
    let span = Span {
        of: reg(c.index),
        w: Width::W64,
        lo,
        hi,
    };
    Sided { span, outside }
}

/// The same test of the index, for one of the number. A span that has `rest` gives way to the
/// numbers that it lacks, where those are one span.
fn of_index(c: Counted, s: Sided) -> Option<Sided>
    requires { SpanOk s.span × (c.rest < c.count) }
    ensures { IfSome result (OfIndex c s) }
{
    let Span { w, lo, hi, .. } = s.span;
    let last = c.count - 1;
    if last > word::mask(w) || lo > last {
        return None;
    }
    let top = u64::min(hi, last);
    if c.rest < lo || top < c.rest {
        return Some(index_side(c, lo, top, s.outside));
    }
    if lo == 0 && top < last {
        return Some(index_side(c, top + 1, last, !s.outside));
    }
    if lo > 0 && top == last {
        return Some(index_side(c, 0, lo - 1, !s.outside));
    }
    None
}

/// The same span of the low bits that the register extends.
fn unextended(out: &Func, v: &Values, whole: Reg, span: Span) -> Span
    requires {
        Readable_ out.now v.now
        × (whole.id < out.now.nregs)
        × (span.of ≡ Operand.Reg whole)
        × (span.w ≡ Width.W64)
        × SpanOk span
    }
    ensures { Unmoved out.now v.now span result }
{
    let low = low_part(out, v, whole);
    if span.hi > word::mask(low.w) {
        return span;
    }
    Span {
        of: reg(low.of),
        w: low.w,
        lo: span.lo,
        hi: span.hi,
    }
}

/// What a test of a variant's number asks of the tag.
fn tag_side(out: &Func, v: &Values, test: Test) -> Option<Sided>
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { IfSome result (SideOf out.now v.now test) }
{
    let number = plain_side(out, v, test)?;
    let c = counted(out, v, number.span.of)?;
    let index = of_index(c, number)?;
    let low = unextended(out, v, c.index, index.span);
    Some(Sided {
        span: flags::unmoved(out, v, low),
        outside: index.outside,
    })
}

fn int(cond: Cond, w: Width, lhs: Operand, n: u64) -> Test
    ensures { of_test result [] ≡ lhs ∷ Operand.Imm n ∷ [] }
{
    let rhs = imm(n);
    Test::Int { cond, w, lhs, rhs }
}

/// Proposes a test, which `is_side` checks.
fn propose(w: &mut Walk, s: Sided) -> Test
    requires { WalkOk w.old × Live (out_of w.old) s.span.of × SpanOk s.span }
    ensures { Emits w.old w.new (s.span.of ∷ []) (of_test result []) }
{
    let Span {
        of,
        w: width,
        lo,
        hi,
    } = s.span;
    if lo == hi {
        let cond = if s.outside { Cond::Ne } else { Cond::Eq };
        return int(cond, width, of, lo);
    }
    let size = word::size_for(width);
    let back = word::low(word::width_of(size), word::neg(lo));
    let from_zero = arith::added(w, Dest::Fresh, size, of, back);
    let cond = if s.outside { Cond::Ugt } else { Cond::Ule };
    int(cond, width, from_zero, hi - lo)
}

fn same_side(a: Sided, b: Sided) -> bool
    ensures { T result → a ≡ b }
{
    if a.span.w != b.span.w || a.outside != b.outside {
        return false;
    }
    a.span.lo == b.span.lo && a.span.hi == b.span.hi && same(a.span.of, b.span.of)
}

/// The check: whether the test asks just that.
fn is_side(out: &Func, v: &Values, test: Test, s: Sided) -> bool
    requires { Readable_ out.now v.now × LiveTest out.now test }
    ensures { T result → SideOf out.now v.now test s }
{
    match plain_side(out, v, test) {
        Some(found) => same_side(found, s),
        None => false,
    }
}

/// The test, of the tag where it is of a variant's number.
pub fn of_variant(w: &mut Walk, test: Test) -> Test
    requires { WalkOk w.old × LiveTest (out_of w.old) test }
    ensures { KeptTest w.old w.new test result }
{
    if w.stage == Stage::Early {
        return test;
    }
    let Some(wanted) = tag_side(w.out, &w.t.values, test) else {
        return test;
    };
    let proposed = propose(w, wanted);
    if is_side(w.out, &w.t.values, proposed, wanted) {
        proposed
    } else {
        test
    }
}

/// The register whose numbers from `least` on are the index's from 0 on.
#[derive(Clone, Copy)]
pub struct Source {
    on: Reg,
    least: u64,
}

fn source(out: &Func, v: &Values, c: Counted) -> Source
    requires { Readable_ out.now v.now × (c.index.id < out.now.nregs) × (0 < c.count) }
    ensures { From_ out.now v.now c result }
{
    let low = low_part(out, v, c.index);
    let parts = arith::parts_of(out, v, word::size_for(low.w), reg(low.of));
    let least = word::low(low.w, word::neg(parts.by));
    if let Operand::Reg { reg: on } = parts.from {
        if c.count - 1 <= word::mask(low.w) - least && v.known_of(parts.from).fits(low.w) {
            return Source { on, least };
        }
    }
    Source {
        on: c.index,
        least: 0,
    }
}

/// Where the switch goes for the key.
fn target(out: &Func, cases: Run, otherwise: Otherwise, key: u64) -> Otherwise
    requires { Sized out.now × (cases.first + cases.len ≤ out.now.ncases) }
    ensures { Targets out.now cases otherwise key result }
{
    for k in 0..cases.len {
        let case = out.cases[(cases.first + k) as usize];
        if case.key == key {
            return Otherwise::Goto { to: case.to };
        }
    }
    otherwise
}

/// Writes a row for each number below `count` that does not lead to `rest`, keyed from `least`.
fn rekey(
    out: &mut Func,
    cases: Run,
    otherwise: Otherwise,
    count: u64,
    least: u64,
    rest: Label,
) -> Run
    requires {
        Sized out.old × (cases.first + cases.len ≤ out.old.ncases) × (least + count ≤ 2 ^ 64)
    }
    ensures { Rekeyed out.old out.new cases otherwise count least rest result }
{
    let first = out.ncases;
    for k in 0..count {
        if let Otherwise::Goto { to } = target(out, cases, otherwise, k) {
            if to.id != rest.id {
                build::push_case(out, Case { key: least + k, to });
            }
        }
    }
    support::run::from(first, out.ncases)
}

/// The most variants for which a switch is written again.
const MAX_COUNT: u64 = 256;

/// Whether the default would take several rows. The ways into a block may not grow in a walk.
fn spreads(out: &Func, cases: Run, otherwise: Otherwise, rest: Label, count: u64) -> bool
    requires { Sized out.now × (cases.first + cases.len ≤ out.now.ncases) }
{
    let Otherwise::Goto { to } = otherwise else {
        return false;
    };
    if to.id == rest.id {
        return false;
    }
    let mut has_one = false;
    for key in 0..count {
        if let Otherwise::Stuck = target(out, cases, Otherwise::Stuck, key) {
            if has_one {
                return true;
            }
            has_one = true;
        }
    }
    false
}

/// Whether the table has room for the new rows, and for those that the walk may still copy.
fn has_room(out: &Func, to_copy: usize, count: u64) -> bool {
    count <= MAX_COUNT && out.ncases.saturating_add(to_copy) <= LISTS - MAX_COUNT as usize
}

/// The switch on the tag, where it is on a variant's number. The way for `rest` is the default.
pub fn switch(
    out: &mut Func,
    v: &Values,
    stage: Stage,
    to_copy: usize,
    on: Reg,
    cases: Run,
    otherwise: Otherwise,
) -> Option<Term>
    requires { Readable_ out.old v.now × TermRead out.old (Term.Switch on cases otherwise) }
    ensures grew { GrewCases out.old out.new }
    ensures switched { IfSome result (Switched out.new v.now on cases otherwise) }
{
    if stage == Stage::Early || v.known_of(reg(on)).is_exact() {
        return None;
    }
    let c = counted(out, v, reg(on))?;
    let Otherwise::Goto { to: rest } = target(out, cases, otherwise, c.rest) else {
        return None;
    };
    if !has_room(out, to_copy, c.count) || spreads(out, cases, otherwise, rest, c.count) {
        return None;
    }
    let from = source(out, v, c);
    let rows = rekey(out, cases, otherwise, c.count, from.least, rest);
    if out.full {
        return None;
    }
    Some(Term::Switch {
        on: from.on,
        cases: rows,
        otherwise: Otherwise::Goto { to: rest },
    })
}
