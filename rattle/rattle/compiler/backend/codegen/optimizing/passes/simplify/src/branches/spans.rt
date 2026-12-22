// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two branches in a row that test whether a register lies between two constants become one:
//! `x` lies in `lo ..= hi` where `x - lo`, read as unsigned, is at most `hi - lo`. So do a test for
//! less and a test for equal of the same operands, in either order, as a comparison through
//! `Ordering` leaves them. Two tests that go by the same upper words become a select and one test.

ghost { from Rattle.mid.specs.Grown use block_row };
ghost { from Rattle.mid.specs.Shape use Within as Within_ };
ghost { from Rattle.mid.specs.TheConstants use INSTS, REGS };
ghost { from Rattle.mid_flow.specs.Flow use Flowing };
ghost { from Rattle.simplify.specs.Kept use Good, Kept as Kept_ };
ghost { from Rattle.simplify.specs.Rules.Ways use Forks };
ghost {
  from Rattle.simplify.specs.Walk.Conditions.Spans use
    AtMost, Both as Both_, Branches, Exactly, IsOf, Joins, OneTest, Onward, Outcome, PairOk,
    SameKey, Shares, Skips, Sound, TestKey, Twins, less_of_floats, or_equal, test_of_ints
};

use crate::blocks::{all_nops, is_empty, past_bare, row_in};
use crate::motion::hoist_check::same_term;
use crate::ssa::roles::{Role, Roles};
use crate::values::eval;
use crate::walk::deciding::flags;
use crate::walk::deciding::flags::Span;
use crate::walk::deciding::ways::Way;
use check_reshape::equal;
use ids::{Class, Label, Run};
use machine::{Float, Width};
use mid::{BLOCKS, BinOp, Cond, FloatCond, Func, INSTS, Inst, Operand, REGS, Reg, Term, Test};
use mid_flow::graph::Graph;
use mid_func::build;
use mid_func::operand::{imm, is_imm, reg, same, same_pair, same_test};
use support::word;

/// The span where the test has exactly this outcome, if there is one. A test of one number stays
/// as it is.
fn span_of(test: Test, outcome: bool) -> Option<Span>
    ensures { Sound result × Exactly result (Outcome test outcome) × TestKey test result }
{
    match test {
        Test::Int {
            cond,
            w,
            lhs: Operand::Reg { reg: of },
            rhs: Operand::Imm { bits },
        } => {
            let holding = if outcome { cond } else { eval::negated(cond) };
            if holding == Cond::Eq {
                return None;
            }
            flags::tested(holding, w, reg(of), word::low(w, bits))
        }
        _ => None,
    }
}

fn both(a: Option<Span>, b: Option<Span>) -> Option<Span>
    requires { Sound a }
    ensures { Sound result × Exactly result (Both_ a b) × SameKey result a × (IsOf result → IsOf b) }
{
    let Some(x) = a else {
        return None;
    };
    let Some(y) = b else {
        return None;
    };
    let lo = if x.lo < y.lo { y.lo } else { x.lo };
    let hi = if x.hi < y.hi { x.hi } else { y.hi };
    if same(x.of, y.of) && x.w == y.w && lo <= hi {
        Some(Span {
            of: x.of,
            w: x.w,
            lo,
            hi,
        })
    } else {
        None
    }
}

/// Where two branches lead: to `inside` within the span, and to `outside` elsewhere.
#[derive(Drop)]
struct Pair {
    span: Option<Span>,
    inside: Label,
    outside: Label,
}

/// The first branch goes to `second` within `first`, and else to `outside`.
fn pair_of(f: &Func, first: Option<Span>, second: Label, outside: Label) -> Pair
    requires { Good f.now × (second.id < f.now.nblocks) × Sound first }
    ensures { PairOk f.now first second.id outside.id result }
{
    let block = &f.blocks[second.id as usize];
    if let Term::Branch { test, yes, no } = block.term {
        if all_nops(f, block.insts) && no.id == outside.id {
            let span = both(first, span_of(test, true));
            return Pair {
                span,
                inside: yes,
                outside,
            };
        }
        if all_nops(f, block.insts) && yes.id == outside.id {
            let span = both(first, span_of(test, false));
            return Pair {
                span,
                inside: no,
                outside,
            };
        }
    }
    Pair {
        span: None,
        inside: second,
        outside,
    }
}

fn has_room_for(f: &Func, insts: Run) -> bool
    requires { Good f.now }
    ensures { result ≡ true → (f.now.nregs < REGS) × (insts.len + f.now.ninsts < INSTS) }
{
    f.nregs < REGS && (insts.len as usize) < INSTS - f.ninsts
}

/// The register that `end_anew` adds.
fn next_reg(f: &Func) -> Reg
    requires { f.now.nregs < REGS }
    ensures { result.id ≡ f.now.nregs }
{
    Reg { id: f.nregs as u32 }
}

/// Writes the block again with one more line, and a test of what that gives.
fn end_anew(
    f: &mut Func,
    roles: &mut Roles,
    b: Label,
    line: Inst,
    test: Test,
    yes: Label,
    no: Label,
)
    requires {
        Good f.old
        × (length roles.old.of ≡ REGS)
        × (b.id < f.old.nblocks)
        × OneTest f.old b.id line test yes.id no.id
        × (f.old.nregs < REGS)
        × ((block_row f.old b.id).insts.len + f.old.ninsts < INSTS)
    }
    ensures {
        Kept_ f.old f.new × (f.new.nblocks ≡ f.old.nblocks) × (length roles.new.of ≡ REGS)
    }
{
    let own = f.blocks[b.id as usize].insts;
    let dst = build::fresh(f, Class::Int);
    roles.of[dst.id as usize] = Role::Value;
    build::start(f, b);
    for k in own.first..own.first + own.len {
        let inst = f.insts[k as usize];
        build::push(f, inst);
    }
    build::push(f, line);
    build::end(f, b, Term::Branch { test, yes, no });
}

/// Returns whether it gave the block one test for the pair.
fn join(f: &mut Func, roles: &mut Roles, b: Label, p: &Pair) -> bool
    requires {
        Good f.old
        × (length roles.old.of ≡ REGS)
        × (b.id < f.old.nblocks)
        × Joins f.old b.id p.now.span p.now.inside.id p.now.outside.id
    }
    ensures {
        Kept_ f.old f.new
        × (result ≡ false → f.new ≡ f.old)
        × (f.new.nblocks ≡ f.old.nblocks)
        × (length roles.new.of ≡ REGS)
    }
{
    let Some(Span { of, w, lo, hi }) = p.span else {
        return false;
    };
    let own = f.blocks[b.id as usize].insts;
    if !has_room_for(f, own) || !word::fits_i32(lo) || !word::fits_i32(hi) {
        return false;
    }
    let dst = next_reg(f);
    let above = Inst::Bin {
        op: BinOp::Sub,
        s: word::size_for(w),
        dst,
        lhs: of,
        rhs: imm(lo),
    };
    let test = Test::Int {
        cond: Cond::Ule,
        w,
        lhs: reg(dst),
        rhs: imm(hi - lo),
    };
    end_anew(f, roles, b, above, test, p.inside, p.outside);
    true
}

pub fn or_equal(cond: Cond) -> Option<Cond>
    ensures { result ≡ or_equal cond }
{
    match cond {
        Cond::Ult => Some(Cond::Ule),
        Cond::Ugt => Some(Cond::Uge),
        Cond::Slt => Some(Cond::Sle),
        Cond::Sgt => Some(Cond::Sge),
        Cond::Eq | Cond::Ne | Cond::Ule | Cond::Uge | Cond::Sle | Cond::Sge => None,
    }
}

fn ints_at_most(cond: Cond, w: Width, lhs: Operand, rhs: Operand, equal: Test) -> Option<Test>
    ensures { AtMost (test_of_ints cond w lhs rhs) equal result }
{
    let Test::Int {
        cond: Cond::Eq,
        w: width,
        lhs: x,
        rhs: y,
    } = equal
    else {
        return None;
    };
    match or_equal(cond) {
        Some(cond) if w == width && same_pair(lhs, rhs, x, y) => Some(Test::Int {
            cond,
            w,
            lhs,
            rhs,
        }),
        _ => None,
    }
}

fn floats_at_most(f: Float, lhs: Reg, rhs: Reg, equal: Test) -> Option<Test>
    ensures { AtMost (less_of_floats f lhs rhs) equal result }
{
    match equal {
        Test::Float {
            cond: FloatCond::Eq,
            f: format,
            lhs: x,
            rhs: y,
        } if f == format && same_pair(reg(lhs), reg(rhs), reg(x), reg(y)) => Some(Test::Float {
            cond: FloatCond::Le,
            f,
            lhs,
            rhs,
        }),
        _ => None,
    }
}

/// The test that holds where either does, if the first is a strict order and the second an
/// equality of its operands.
fn at_most(less: Test, equal: Test) -> Option<Test>
    ensures { AtMost less equal result }
{
    match less {
        Test::Int { cond, w, lhs, rhs } => ints_at_most(cond, w, lhs, rhs, equal),
        Test::Float {
            cond: FloatCond::Lt,
            f,
            lhs,
            rhs,
        } => floats_at_most(f, lhs, rhs, equal),
        Test::Float { .. } => None,
    }
}

/// Block `b` goes to `met` where `less` holds, and else to `second`. Returns whether it gave the
/// block one test for both branches.
fn join_order(f: &mut Func, b: Label, less: Test, met: Label, second: Label) -> bool
    requires { Good f.old × (b.id < f.old.nblocks) × Branches f.old b less met second }
    ensures {
        Kept_ f.old f.new × (result ≡ false → f.new ≡ f.old) × (f.new.nblocks ≡ f.old.nblocks)
    }
{
    let block = f.blocks[second.id as usize];
    let Term::Branch { test, yes, no } = block.term else {
        return false;
    };
    if yes.id != met.id || !all_nops(f, block.insts) {
        return false;
    }
    let Some(test) = at_most(less, test) else {
        return false;
    };
    f.blocks[b.id as usize].term = Term::Branch { test, yes, no };
    true
}

/// Block `b` goes to `second` as `on` says, and else to `met`, where `second` may go too. Returns
/// whether it gave the block one test for both branches.
fn join_pair(f: &mut Func, b: Label, on: Way, met: Label, second: Label) -> bool
    requires { Good f.old × (b.id < f.old.nblocks) × Forks f.old b on met second }
    ensures {
        Kept_ f.old f.new × (result ≡ false → f.new ≡ f.old) × (f.new.nblocks ≡ f.old.nblocks)
    }
{
    let block = f.blocks[second.id as usize];
    let Term::Branch { test, yes, no } = block.term else {
        return false;
    };
    if !all_nops(f, block.insts) {
        return false;
    }
    let again = Way::When { test };
    let (leaves, rest) = if no.id == met.id {
        (again, yes)
    } else if yes.id == met.id {
        (again.not(), no)
    } else {
        return false;
    };
    let both = on.and(leaves);
    if let Way::When { test } = both.not() {
        f.blocks[b.id as usize].term = Term::Branch {
            test,
            yes: met,
            no: rest,
        };
        return true;
    }
    // The opposite of an order of floats is no test.
    let Way::When { test } = both else {
        return false;
    };
    f.blocks[b.id as usize].term = Term::Branch {
        test,
        yes: rest,
        no: met,
    };
    true
}

/// The test of the select among the last rows that writes what the test compares with a number.
fn key_of(f: &Func, insts: Run, test: Test) -> Option<Test> {
    let Test::Int { lhs, rhs, .. } = test else {
        return None;
    };
    if !is_imm(rhs) {
        return None;
    }
    for k in insts.len.saturating_sub(MAX_ROWS)..insts.len {
        if let Inst::Select { test: key, dst, .. } = row_in(f, insts, k) {
            if same(lhs, reg(dst)) {
                return Some(key);
            }
        }
    }
    None
}

/// Whether the two values that are tested were picked by one test, as by that for equal upper words.
fn go_by_keys(f: &Func, insts: Run, first: Test, second: Test) -> bool {
    match (key_of(f, insts, first), key_of(f, insts, second)) {
        (Some(key), Some(other)) => same_test(key, other),
        _ => false,
    }
}

/// The condition under which the branch does not lead to `met`, and where it leads then.
fn onward(cond: Cond, yes: Label, no: Label, met: Label) -> Option<(Cond, Label)>
    ensures { Onward cond yes no met result }
{
    if no.id == met.id {
        return Some((cond, yes));
    }
    if yes.id == met.id {
        return Some((eval::negated(cond), no));
    }
    None
}

/// Block `b` goes to `met` where `first` holds, and else to `second`, which may go there too. A
/// select gives the second test a number that leads there. Returns whether it did.
fn join_keys(
    f: &mut Func,
    roles: &mut Roles,
    b: Label,
    first: Test,
    met: Label,
    second: Label,
) -> bool
    requires {
        Good f.old
        × (length roles.old.of ≡ REGS)
        × (b.id < f.old.nblocks)
        × Branches f.old b first met second
    }
    ensures {
        Kept_ f.old f.new
        × (result ≡ false → f.new ≡ f.old)
        × (f.new.nblocks ≡ f.old.nblocks)
        × (length roles.new.of ≡ REGS)
    }
{
    let block = f.blocks[second.id as usize];
    let Term::Branch { test, yes, no } = block.term else {
        return false;
    };
    let own = f.blocks[b.id as usize].insts;
    if !go_by_keys(f, own, first, test) {
        return false;
    }
    if !all_nops(f, block.insts) {
        return false;
    }
    if !has_room_for(f, own) {
        return false;
    }
    let Test::Int {
        cond: asked,
        w,
        lhs,
        rhs: Operand::Imm { bits },
    } = test
    else {
        return false;
    };
    let Some((cond, rest)) = onward(asked, yes, no, met) else {
        return false;
    };
    let number = eval::compare(cond, w, 0, bits) as u64;
    if eval::compare(cond, w, number, bits) {
        return false;
    }
    let dst = next_reg(f);
    let line = Inst::Select {
        test: first,
        dst,
        yes: imm(number),
        no: lhs,
    };
    let joined = Test::Int {
        cond,
        w,
        lhs: reg(dst),
        rhs: imm(bits),
    };
    end_anew(f, roles, b, line, joined, rest, met);
    true
}

/// Returns whether a rule gave the block one test for both branches.
fn join_either(
    f: &mut Func,
    roles: &mut Roles,
    b: Label,
    p: &Pair,
    less: Test,
    met: Label,
    second: Label,
) -> bool
    requires {
        Good f.old
        × (length roles.old.of ≡ REGS)
        × (b.id < f.old.nblocks)
        × Joins f.old b.id p.now.span p.now.inside.id p.now.outside.id
        × Branches f.old b less met second
    }
    ensures {
        Kept_ f.old f.new
        × (result ≡ false → f.new ≡ f.old)
        × (f.new.nblocks ≡ f.old.nblocks)
        × (length roles.new.of ≡ REGS)
    }
{
    if join(f, roles, b, p) {
        return true;
    }
    if join_order(f, b, less, met, second) {
        return true;
    }
    if join_keys(f, roles, b, less, met, second) {
        return true;
    }
    let holds = Way::When { test: less };
    if join_pair(f, b, holds.not(), met, second) {
        return true;
    }
    join_pair(f, b, holds, second, met)
}

/// The first row from `from` on that is no `Nop`, counted from the run's first.
fn next_code(f: &Func, insts: Run, from: u32) -> u32
    requires { Good f.now × Within_ insts f.now.ninsts × (from ≤ insts.len) }
    ensures { (from ≤ result) × (result ≤ insts.len) × Skips f.now insts from result }
{
    let mut k = from;
    while k < insts.len {
        match f.insts[(insts.first + k) as usize] {
            Inst::Nop => k += 1,
            _ => return k,
        }
    }
    k
}

/// Longer blocks are not compared.
const MAX_ROWS: u32 = 40;

/// Whether the two blocks have the same lines and end alike.
pub fn same_code(f: &Func, a: Label, b: Label) -> bool
    requires { Good f.now × (a.id < f.now.nblocks) × (b.id < f.now.nblocks) }
    ensures { result ≡ true → Twins f.now a.id b.id }
{
    let x = f.blocks[a.id as usize];
    let y = f.blocks[b.id as usize];
    if x.insts.len > MAX_ROWS || y.insts.len > MAX_ROWS || !same_term(f, f, &x.term, &y.term) {
        return false;
    }
    let mut i = next_code(f, x.insts, 0);
    let mut j = next_code(f, y.insts, 0);
    while i < x.insts.len && j < y.insts.len {
        if !equal::inst(
            f,
            f,
            (x.insts.first + i) as usize,
            (y.insts.first + j) as usize,
        ) {
            return false;
        }
        i = next_code(f, x.insts, i + 1);
        j = next_code(f, y.insts, j + 1);
    }
    i == x.insts.len && j == y.insts.len
}

/// Whether the block is short and does nothing but move.
pub fn moves_briefly(f: &Func, b: Label) -> bool {
    let insts = f.blocks[b.id as usize % BLOCKS].insts;
    if insts.len > MAX_ROWS {
        return false;
    }
    for k in 0..insts.len {
        let row = insts.first.wrapping_add(k) as usize % INSTS;
        if !matches!(f.insts[row], Inst::Move { .. } | Inst::Nop) {
            return false;
        }
    }
    true
}

/// Whether both test numbers, and what the first has on its left the second reads too.
fn share_operand(first: Test, second: Test) -> bool {
    match (first, second) {
        (Test::Int { lhs: key, .. }, Test::Int { lhs, rhs, .. }) => {
            same(key, lhs) || same(key, rhs)
        }
        (Test::Float { lhs: a, rhs: b, .. }, Test::Float { lhs, rhs, .. }) => {
            (a.id == lhs.id && b.id == rhs.id) || (a.id == rhs.id && b.id == lhs.id)
        }
        _ => false,
    }
}

/// False for tests against two numbers that no rule joins, where the first leads to the second with
/// this outcome. Their twins stay apart, so that the tests can become selects.
fn may_join(first: Test, outcome: bool, second: Test) -> bool {
    let (Test::Int { rhs, .. }, Test::Int { rhs: other, .. }) = (first, second) else {
        return true;
    };
    !is_imm(rhs) || !is_imm(other) || same(rhs, other) || span_of(first, outcome).is_some()
}

fn way(test: Test, outcome: bool) -> Way {
    let holds = Way::When { test };
    if outcome { holds } else { holds.not() }
}

/// False for tests of floats, unless one test says where both have these outcomes.
fn is_one_test(first: Test, outcome: bool, second: Test, then: bool) -> bool {
    let Test::Float { .. } = first else {
        return true;
    };
    let both = way(first, outcome).and(way(second, then));
    matches!(both, Way::When { .. }) || matches!(both.not(), Way::When { .. })
}

/// Where the second of two such tests goes to a twin of the block to which the first goes, sends it
/// to that block, so that a rule may join the tests. Returns whether it did.
fn share_way(
    f: &mut Func,
    g: &Graph,
    above: Run,
    first: Test,
    outcome: bool,
    second: Label,
    outside: Label,
) -> bool
    requires {
        Good f.old × (second.id < f.old.nblocks) × (0 < outside.id) × (outside.id < f.old.nblocks)
    }
    ensures {
        Kept_ f.old f.new
        × (result ≡ false → f.new ≡ f.old)
        × (f.new.nblocks ≡ f.old.nblocks)
        × Shares f.old f.new second.id outside.id
    }
{
    let block = f.blocks[second.id as usize];
    let Term::Branch { test, yes, no } = block.term else {
        return false;
    };
    if g.npreds(second) != 1
        || !(share_operand(first, test) || go_by_keys(f, above, first, test))
        || !may_join(first, outcome, test)
        || !all_nops(f, block.insts)
        || yes.id == outside.id
        || no.id == outside.id
        || !moves_briefly(f, outside)
    {
        return false;
    }
    if same_code(f, yes, outside) && is_one_test(first, outcome, test, false) {
        f.blocks[second.id as usize].term = Term::Branch {
            test,
            yes: outside,
            no,
        };
        return true;
    }
    if same_code(f, no, outside) && is_one_test(first, outcome, test, true) {
        f.blocks[second.id as usize].term = Term::Branch {
            test,
            yes,
            no: outside,
        };
        return true;
    }
    false
}

/// Whether `second` only tests what `first` tests, and leads where `met` does once empty blocks are
/// gone.
fn meets_later(f: &Func, first: Test, met: Label, second: Label) -> bool
    requires { Good f.now }
{
    let below = f.blocks[second.id as usize % BLOCKS];
    let Term::Branch { test, yes, no } = below.term else {
        return false;
    };
    if met.id == yes.id || met.id == no.id || !is_empty(f, second) {
        return false;
    }
    let to = past_bare(f, met).id;
    (to == past_bare(f, yes).id || to == past_bare(f, no).id) && share_operand(first, test)
}

/// The register, the number and the next block, if the block only sets a number and jumps.
fn number_set(f: &Func, b: Label) -> Option<(u32, u64, u32)> {
    let block = f.blocks[b.id as usize % BLOCKS];
    let Term::Jump { to } = block.term else {
        return None;
    };
    let mut found = None;
    for k in 0..block.insts.len {
        let inst = f.insts[(block.insts.first as usize % INSTS + k as usize % INSTS) % INSTS];
        match inst {
            Inst::Nop => {}
            Inst::Move {
                dst,
                src: Operand::Imm { bits },
            } if found.is_none() => found = Some((dst.id, bits, to.id)),
            _ => return None,
        }
    }
    found
}

/// Whether both ways of a test of floats set one number, so that the test above may be a flag.
pub fn has_idle_test(f: &Func) -> bool {
    for b in 0..f.nblocks {
        let block = f.blocks[b % BLOCKS];
        let Term::Branch { test, yes, no } = block.term else {
            continue;
        };
        if let Test::Float { .. } = test {
            let set = number_set(f, yes);
            if set.is_some() && set == number_set(f, no) {
                return true;
            }
        }
    }
    false
}

/// Whether two tests wait for a tidying before a rule can join them.
pub fn is_veiled(f: &Func) -> bool
    requires { Good f.now }
{
    for b in 0..f.nblocks {
        let block = f.blocks[b % BLOCKS];
        if let Term::Branch { test, yes, no } = block.term {
            if meets_later(f, test, yes, no) || meets_later(f, test, no, yes) {
                return true;
            }
        }
    }
    false
}

/// Returns whether it changed `f`.
pub fn join_all(f: &mut Func, g: &Graph, roles: &mut Roles) -> bool
    requires { Good f.old × Flowing f.old g.now × (length roles.old.of ≡ REGS) }
    ensures { Kept_ f.old f.new × (result ≡ false → f.new ≡ f.old) × (length roles.new.of ≡ REGS) }
{
    let mut changed = false;
    for i in 0..g.norder {
        let b = g.order[i];
        let Term::Branch { test, yes, no } = f.blocks[b.id as usize].term else {
            continue;
        };
        let own = f.blocks[b.id as usize].insts;
        changed |= share_way(f, g, own, test, true, yes, no)
            || share_way(f, g, own, test, false, no, yes);
        let mut p = pair_of(f, span_of(test, true), yes, no);
        if let None = p.span {
            p = pair_of(f, span_of(test, false), no, yes);
        }
        changed |= join_either(f, roles, b, &p, test, yes, no);
    }
    changed
}
