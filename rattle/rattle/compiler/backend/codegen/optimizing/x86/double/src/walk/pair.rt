// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lines that both functions run together, and the walk over a block.

ghost { from Rattle.abi_theory.specs.Signed use places_at };
ghost { from Rattle.check_alloc.specs.Walked use code_at, loc_of };
ghost { from Rattle.low_func.types use regs-InLineResult as InLineResult };
ghost { from Rattle.machine.types use Size as Size__ };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, INSTS };
ghost { from Rattle.x64.types use Op-Type as Op__ };
ghost {
  from Rattle.x64_double.specs.Check use
    Calls, Did, Flagged, Given, PairsOps, PlainPair, ReadsSent, SentFits, SigsOk, WalkOk, WordsOk,
    plan_of, view_of
};
ghost { from Rattle.x64_double.specs.Check.Blocks use Advanced, Crosses };
ghost { from Rattle.x64_double_theory.specs.Doubled use Paired, Read, Wrote };
ghost { from Rattle.x64_double_theory.specs.Doubled.Lines use Within };

use crate::check::{Tables, is_real};
use crate::names;
use crate::names::{UNKNOWN, same_halves};
use crate::walk::stores::same_const;
use crate::walk::{alone, stores};
use equation::Pair;
use equation_func::locs;
use ids::{At, FnId, Run, Signatures};
use low_func::regs;
use low_func::regs::InLineResult;
use low_pairs::{Paired, Pairs};
use machine::{Reg, Size, Vreg};
use support::run;
use wide_low::{INSTS, Loc};
use wide_x64_low::{FIRST_VIRTUAL, Func, Inst};
use x64::{Long, Op};
use x64_machine::X64;

/// A place in the lines of each function: `x` in the function before and `l` in the one after.
#[derive(Clone, Copy)]
pub struct Place {
    x: usize,
    l: usize,
}

/// Whether the two are one location, and not a vector register.
fn same_plain(a: Loc, b: Loc) -> bool
    ensures { PlainPair result a b }
{
    if locs::is_vector(a) {
        false
    } else {
        locs::same(a, b)
    }
}

/// Where a caller has the word.
fn sent_in(at: At) -> Loc
    ensures { result ≡ loc_of at }
{
    match at {
        At::Gpr { n } => Loc::Gpr {
            reg: Reg { n: n as u32 },
        },
        At::Xmm { n } => Loc::Xmm {
            xmm: Vreg { n: n as u32 },
        },
        At::Stack { nth } => Loc::Out { nth },
    }
}

pub fn read(tables: &mut Tables, p: Pair)
    requires { WalkOk tables.old }
    ensures { Flagged tables.old tables.new (Read (plan_of tables.old) (view_of tables.old) p) }
{
    match p.before {
        Loc::Xmm { xmm: x } => match p.after {
            Loc::Xmm { xmm: l } => {
                let a = tables.before_of(x);
                let b = tables.after_of(l).low;
                tables.need(names::same(a, b));
            }
            _ => tables.need(false),
        },
        _ => tables.need(same_plain(p.before, p.after)),
    }
}

/// The two registers are given one new number.
fn write_both(tables: &mut Tables, x: Vreg, l: Vreg)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (Given (plan_of tables.old) (view_of tables.old) x.n l.n (view_of tables.new))
    }
{
    let value = tables.terms.given();
    tables.set_before(x, value);
    tables.set_after(l, value, UNKNOWN);
}

pub fn write(tables: &mut Tables, p: Pair)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (Wrote (plan_of tables.old) (view_of tables.old) p (view_of tables.new))
    }
{
    match p.before {
        Loc::Xmm { xmm: x } => match p.after {
            Loc::Xmm { xmm: l } => write_both(tables, x, l),
            _ => tables.need(false),
        },
        _ => tables.need(same_plain(p.before, p.after)),
    }
}

/// Both functions move a constant into a vector register.
fn word_pair(tables: &mut Tables, dst: Vreg, dst2: Vreg, src: Reg, src2: Reg) -> bool
    requires { WalkOk tables.old }
    ensures {
        WordsOk tables.old tables.new
          (Op__.ToXmm Size__.S64 dst src)
          (Op__.ToXmm Size__.S64 dst2 src2)
          result
    }
{
    if src.n != src2.n {
        return false;
    }
    let Some(bits) = tables.terms.held(src) else {
        return false;
    };
    let value = names::once(bits);
    tables.set_before(dst, value);
    tables.set_after(dst2, value, UNKNOWN);
    true
}

/// Puts a constant in a vector register, if the two lines do, and says whether they did.
fn names_word(tables: &mut Tables, before: Op, after: Op) -> bool
    requires { WalkOk tables.old }
    ensures { WordsOk tables.old tables.new before after result }
{
    match before {
        Op::ToXmm {
            s: Size::S64,
            dst,
            src,
        } => match after {
            Op::ToXmm {
                s: Size::S64,
                dst: dst2,
                src: src2,
            } => word_pair(tables, dst, dst2, src, src2),
            _ => false,
        },
        _ => false,
    }
}

pub fn ops(tables: &mut Tables, before: Op, after: Op)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (PairsOps (plan_of tables.old) (view_of tables.old) before after (view_of tables.new))
    }
{
    if !names_word(tables, before, after) {
        other_ops(tables, before, after);
    }
}

fn other_ops(tables: &mut Tables, before: Op, after: Op)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (PairsOps (plan_of tables.old) (view_of tables.old) before after (view_of tables.new))
    }
{
    match before {
        Op::Long { op } => match op {
            Long::Signs { w, dst, src } => match after {
                Op::Long { op: other } => match other {
                    Long::Signs {
                        w: w2,
                        dst: dst2,
                        src: src2,
                    } => {
                        tables.need(w == w2);
                        tables.need(dst.n == dst2.n);
                        tables.need(same_halves(tables.both_before(src), tables.after_of(src2)));
                    }
                    _ => tables.need(false),
                },
                _ => tables.need(false),
            },
            _ => ops_pair(tables, before, after),
        },
        _ => ops_pair(tables, before, after),
    }
}

/// Whether the operation names more of a register than a half.
fn is_beyond(op: Op) -> bool
    ensures { result ≡ false → Within op }
{
    match op {
        Op::Long { .. } => true,
        _ => false,
    }
}

/// The two operations by the table of pairs.
fn ops_pair(tables: &mut Tables, before: Op, after: Op)
    requires { WalkOk tables.old }
    ensures {
        Did tables.old tables.new
          (PairsOps (plan_of tables.old) (view_of tables.old) before after (view_of tables.new))
    }
{
    tables.need(!is_beyond(before));
    tables.need(!is_beyond(after));
    let mut p = Pairs::new();
    X64::pair(&mut p, before, after);
    tables.need(p.alike);
    for k in 0..p.nreads {
        read(tables, p.reads[k]);
    }
    for k in 0..p.nwrites {
        write(tables, p.writes[k]);
    }
}

/// Each word of the call holds the same on both sides.
fn read_sent(tables: &mut Tables, sigs: &Signatures, sent: Run)
    requires { WalkOk tables.old × SentFits sigs.now sent }
    ensures {
        Flagged tables.old tables.new
          (ReadsSent (plan_of tables.old) (view_of tables.old) sigs.now sent)
    }
{
    for k in 0..sent.len {
        let loc = sent_in(sigs.ats[(sent.first + k) as usize]);
        read(
            tables,
            Pair {
                before: loc,
                after: loc,
            },
        );
    }
}

fn is_general(answer: InLineResult) -> bool
    ensures { result ≡ true → ¬ (answer ≡ InLineResult.Other) }
{
    match answer {
        InLineResult::Nothing | InLineResult::General { .. } => true,
        InLineResult::Other => false,
    }
}

fn call(tables: &mut Tables, sigs: &Signatures, callee: FnId)
    requires { WalkOk tables.old × SigsOk sigs.now }
    ensures {
        Did tables.old tables.new (
          Calls
            (plan_of tables.old)
            (places_at sigs.now)
            (view_of tables.old)
            callee
            (view_of tables.new))
    }
{
    if !is_real(sigs, callee) {
        tables.need(false);
        return;
    }
    let sig = sigs.of[callee.id as usize];
    read_sent(tables, sigs, sig.params);
    if sig.in_line {
        let answer = regs::in_line_result(sigs, sig.results);
        tables.need(is_general(answer));
        return;
    }
    for n in 0..FIRST_VIRTUAL {
        write_both(tables, Vreg { n }, Vreg { n });
    }
}

fn paired(tables: &mut Tables, sigs: &Signatures, before: Inst, after: Inst)
    requires { WalkOk tables.old × SigsOk sigs.now }
    ensures {
        Did tables.old tables.new (
          Paired
            (plan_of tables.old)
            (places_at sigs.now)
            (view_of tables.old)
            before after
            (view_of tables.new))
    }
{
    match before {
        Inst::Op { op } => match after {
            Inst::Op { op: other } => ops(tables, op, other),
            _ => tables.need(false),
        },
        Inst::Move { dst, src } => match after {
            Inst::Move {
                dst: dst2,
                src: src2,
            } => {
                tables.need(same_plain(dst, dst2));
                tables.need(same_plain(src, src2));
            }
            _ => tables.need(false),
        },
        Inst::Havoc { dst } => match after {
            Inst::Havoc { dst: dst2 } => tables.need(same_plain(dst, dst2)),
            _ => tables.need(false),
        },
        Inst::Address { dst, at } => match after {
            Inst::Address { dst: dst2, at: at2 } => {
                tables.need(dst.n == dst2.n);
                tables.need(at == at2);
            }
            _ => tables.need(false),
        },
        Inst::Call { callee } => match after {
            Inst::Call { callee: other } => {
                tables.need(callee.id == other.id);
                call(tables, sigs, callee);
            }
            _ => tables.need(false),
        },
        Inst::Nop => tables.need(false),
    }
}

/// Both lines run together, or one store of the function after stands for two.
fn pair_lines(
    tables: &mut Tables,
    sigs: &Signatures,
    before: &Func,
    after: &Func,
    at: Place,
    x_end: usize,
    l_end: usize,
) -> Place
    requires {
        WalkOk tables.old
        × SigsOk sigs.now
        × Sized before.now
        × Sized after.now
        × (at.x < x_end)
        × (at.l < l_end)
        × (x_end ≤ INSTS)
        × (l_end ≤ INSTS)
    }
    ensures {
        Advanced
          (plan_of tables.old)
          (places_at sigs.now)
          tables.old tables.new before.now after.now at x_end l_end result
    }
{
    let x = at.x;
    let l = at.l;
    if x + 1 < x_end {
        if stores::stores(tables, before.insts[x], before.insts[x + 1], after.insts[l]) {
            tables.terms.forget_loads();
            return Place { x: x + 2, l: l + 1 };
        }
    }
    paired(tables, sigs, before.insts[x], after.insts[l]);
    tables.terms.forget_loads();
    Place { x: x + 1, l: l + 1 }
}

/// Both functions write a constant, which a row keeps for the next line, or go by their lines.
fn held_or_pair(
    tables: &mut Tables,
    sigs: &Signatures,
    before: &Func,
    after: &Func,
    at: Place,
    x_end: usize,
    l_end: usize,
) -> Place
    requires {
        WalkOk tables.old
        × SigsOk sigs.now
        × Sized before.now
        × Sized after.now
        × (at.x < x_end)
        × (at.l < l_end)
        × (x_end ≤ INSTS)
        × (l_end ≤ INSTS)
    }
    ensures {
        Advanced
          (plan_of tables.old)
          (places_at sigs.now)
          tables.old tables.new before.now after.now at x_end l_end result
    }
{
    if let Some(held) = same_const(before.insts[at.x], after.insts[at.l]) {
        tables.terms.forget_loads();
        tables.terms.note_held(held.reg, held.bits);
        return Place {
            x: at.x + 1,
            l: at.l + 1,
        };
    }
    pair_lines(tables, sigs, before, after, at, x_end, l_end)
}

/// The lines of both functions have to go together.
fn pair_or_stop(
    tables: &mut Tables,
    sigs: &Signatures,
    before: &Func,
    after: &Func,
    at: Place,
    x_end: usize,
    l_end: usize,
) -> Place
    requires {
        WalkOk tables.old
        × SigsOk sigs.now
        × Sized before.now
        × Sized after.now
        × (at.x < x_end)
        × (at.l ≤ l_end)
        × (x_end ≤ INSTS)
        × (l_end ≤ INSTS)
    }
    ensures {
        Advanced
          (plan_of tables.old)
          (places_at sigs.now)
          tables.old tables.new before.now after.now at x_end l_end result
    }
{
    if at.l == l_end {
        tables.need(false);
        at
    } else {
        held_or_pair(tables, sigs, before, after, at, x_end, l_end)
    }
}

/// A havoc of the function before, or a line of both.
fn havoc_or_pair(
    tables: &mut Tables,
    sigs: &Signatures,
    before: &Func,
    after: &Func,
    at: Place,
    x_end: usize,
    l_end: usize,
) -> Place
    requires {
        WalkOk tables.old
        × SigsOk sigs.now
        × Sized before.now
        × Sized after.now
        × (at.x < x_end)
        × (at.l ≤ l_end)
        × (x_end ≤ INSTS)
        × (l_end ≤ INSTS)
    }
    ensures {
        Advanced
          (plan_of tables.old)
          (places_at sigs.now)
          tables.old tables.new before.now after.now at x_end l_end result
    }
{
    match before.insts[at.x] {
        Inst::Havoc { dst } => match dst {
            Loc::Xmm { xmm } => {
                alone::adopt(tables, xmm);
                Place {
                    x: at.x + 1,
                    l: at.l,
                }
            }
            _ => pair_or_stop(tables, sigs, before, after, at, x_end, l_end),
        },
        _ => pair_or_stop(tables, sigs, before, after, at, x_end, l_end),
    }
}

/// Neither function has a line that may run alone.
fn no_alone(
    tables: &mut Tables,
    sigs: &Signatures,
    before: &Func,
    after: &Func,
    at: Place,
    x_end: usize,
    l_end: usize,
) -> Place
    requires {
        WalkOk tables.old
        × SigsOk sigs.now
        × Sized before.now
        × Sized after.now
        × (at.x ≤ x_end)
        × (at.l ≤ l_end)
        × (x_end ≤ INSTS)
        × (l_end ≤ INSTS)
    }
    ensures {
        Advanced
          (plan_of tables.old)
          (places_at sigs.now)
          tables.old tables.new before.now after.now at x_end l_end result
    }
{
    if at.x == x_end {
        tables.need(false);
        at
    } else {
        havoc_or_pair(tables, sigs, before, after, at, x_end, l_end)
    }
}

/// The function before has no line that may run alone.
fn no_drop(
    tables: &mut Tables,
    sigs: &Signatures,
    before: &Func,
    after: &Func,
    at: Place,
    x_end: usize,
    l_end: usize,
) -> Place
    requires {
        WalkOk tables.old
        × SigsOk sigs.now
        × Sized before.now
        × Sized after.now
        × (at.x ≤ x_end)
        × (at.l ≤ l_end)
        × (x_end ≤ INSTS)
        × (l_end ≤ INSTS)
    }
    ensures {
        Advanced
          (plan_of tables.old)
          (places_at sigs.now)
          tables.old tables.new before.now after.now at x_end l_end result
    }
{
    if at.l < l_end {
        if alone::adds(tables, after.insts[at.l]) {
            Place {
                x: at.x,
                l: at.l + 1,
            }
        } else {
            no_alone(tables, sigs, before, after, at, x_end, l_end)
        }
    } else {
        no_alone(tables, sigs, before, after, at, x_end, l_end)
    }
}

/// One step of the walk: the line or lines that it has taken.
fn advance(
    tables: &mut Tables,
    sigs: &Signatures,
    before: &Func,
    after: &Func,
    at: Place,
    x_end: usize,
    l_end: usize,
) -> Place
    requires {
        WalkOk tables.old
        × SigsOk sigs.now
        × Sized before.now
        × Sized after.now
        × (at.x ≤ x_end)
        × (at.l ≤ l_end)
        × (x_end ≤ INSTS)
        × (l_end ≤ INSTS)
    }
    ensures {
        Advanced
          (plan_of tables.old)
          (places_at sigs.now)
          tables.old tables.new before.now after.now at x_end l_end result
    }
{
    if at.x < x_end {
        if alone::drops(tables, before.insts[at.x]) {
            Place {
                x: at.x + 1,
                l: at.l,
            }
        } else {
            no_drop(tables, sigs, before, after, at, x_end, l_end)
        }
    } else {
        no_drop(tables, sigs, before, after, at, x_end, l_end)
    }
}

pub fn body(tables: &mut Tables, sigs: &Signatures, before: &Func, after: &Func, b: usize)
    requires {
        WalkOk tables.old × SigsOk sigs.now × Sized before.now × Sized after.now × (b < BLOCKS)
    }
    ensures {
        Did tables.old tables.new (
          Crosses
            (plan_of tables.old)
            (places_at sigs.now)
            tables.old tables.new
            (code_at before.now b).0
            (code_at after.now b).0)
    }
{
    let xs = before.blocks[b].insts;
    let ls = after.blocks[b].insts;
    if !run::within(xs, INSTS) || !run::within(ls, INSTS) {
        tables.need(false);
        return;
    }
    let x_end = (xs.first + xs.len) as usize;
    let l_end = (ls.first + ls.len) as usize;
    let mut at = Place {
        x: xs.first as usize,
        l: ls.first as usize,
    };
    while !tables.bad && at.x + at.l < x_end + l_end {
        at = advance(tables, sigs, before, after, at, x_end, l_end);
    }
}
