// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Global value numbering with constant and range propagation, in one walk over the dominator tree
//! of a function in SSA form. Each instruction is rewritten by a rule from the facts at its place.

pub mod arith;
pub mod bytes;
pub mod chains;
pub mod deciding;
pub mod divide;
pub mod lanes;
pub mod memory;
pub mod state;
pub mod tables;
pub mod threading;
pub mod words;

ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.Shape use Listed, TermRuns };
ghost { from Rattle.mid.specs.TheConstants use REGS };
ghost { from Rattle.mid.types use Inst, Term };
ghost { from Rattle.simplify.specs.Kept use BuiltBy, Good, SsaBy };
ghost { from Rattle.simplify.specs.View use Analyzed };
ghost {
  from Rattle.simplify.specs.Walk.Between use
    Answered, Binds, BlockLeft, BlockReady, BlockWalked, BoundMoved, CanName, Computed, CountsGrew,
    EdgesRead, Framed, Havocks, Onward, RewritesEnd, Rewrote, Steady, Whole, block_names
};
ghost {
  from Rattle.simplify.specs.Walk.Calling use CallRewrites, OperandsIn, ResolvedUpTo, ResultsLow
};
ghost { from Rattle.simplify.specs.Walk.Conditions use Alike };
ghost { from Rattle.simplify.specs.Walk.Conditions.Tags use GrewCases };
ghost { from Rattle.simplify.specs.Walk.Ends use OnlyCase, RowOf, Switched };
ghost { from Rattle.simplify.specs.Walk.Known use Ordered, k_of };
ghost { from Rattle.simplify.specs.Walk.Lookup use LookOk };
ghost { from Rattle.simplify.specs.Walk.Reading use FloatKnown, FormatKnown };
ghost { from Rattle.simplify.specs.Walk.Storing use RewritesAs };
ghost {
  from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, TablesOk, WalkOk, out_of
};
ghost { from Rattle.simplify.specs.Walk.Trying use Clean, EdgesBelow, TermRead };
ghost { from Rattle.simplify_theory.specs.Uses use All, inputs, output };
ghost { from RattleLemmas.Options use IfSome };
ghost { from std.Option use some };

use crate::walk::lanes::places::Extent;
use crate::analyses::Analyses;
use crate::edit;
use crate::edit::{renamed_addr, renamed_operand};
use crate::ssa::roles::{Role, Roles};
use crate::values::known;
use crate::values::known::{Known, Truth};
use deciding::conditions::Simple;
use deciding::{conditions, keys, lookup, narrow, picked, rungs, taken, told};
use ids::{Class, ENTRY, Label, Run};
use lanes::floats::{bits, relaned, singles};
use machine::{Float, Width};
use memory::{address, stores};
use mid::{BinOp, Func, Inst, Operand, Otherwise, Reg, Term, ThreeOp};
use mid_func::build;
use mid_func::operand::reg;
use state::{Dest, Stage, Tables, Walk, Walked, in_reg};
use tables::value_table::{Change, Expr, OnFloats};
use tables::values::{Values, class, resolved};
use tables::{edges, phis, values};
use words::{casts, extended, joined, negated};

/// Writes the result to `spare`. Blocks keep their labels.
pub fn walk<'a>(
    f: &'a Func,
    spare: &'a mut Func,
    analyses: &'a Analyses,
    roles: &'a mut Roles,
    t: &'a mut Tables,
    look: &'a mut lookup::Tables,
    stage: Stage,
) -> Walked
    requires {
        Good f.now
        × SsaBy f.now analyses.now roles.old
        × Sized spare.old
        × TablesOk t.old
        × Analyzed analyses.now f.now
        × (length roles.old.of ≡ REGS)
    }
    ensures {
        BuiltBy f.now spare.new analyses.now roles.new
        × Sized spare.new
        × TablesOk t.new
        × (length roles.new.of ≡ REGS)
    }
{
    edit::begin(f, spare);
    edit::name_blocks(f, spare);
    let entry = ENTRY;
    t.places.fill(f);
    t.places.count_reads(f, stage);
    t.phis.forget_last(f, roles);
    t.claim_failed = false;
    let mut w = Walk {
        f,
        out: spare,
        analyses,
        roles,
        t,
        stage,
        block: entry,
        version: memory::Version {
            home: entry,
            nth: 0,
            rows: 0,
        },
        versions: 0,
    };
    w.reset();
    phis::reset(&mut w);
    edges::reset(&mut w);
    look.clear();
    let mut i = 0;
    while i < analyses.graph.norder && !w.out.full {
        w.block = analyses.dom.preorder[i];
        walk_block(&mut w, look);
        i += 1;
    }
    w.t.places.walked = Extent::of(f, w.out, w.roles);
    ending(w.out, w.t)
}

fn ending(out: &Func, t: &Tables) -> Walked {
    if t.claim_failed {
        Walked::ClaimFailed
    } else if out.full {
        Walked::NoRoom
    } else {
        Walked::Whole
    }
}

fn walk_block(w: &mut Walk, look: &mut lookup::Tables)
    requires {
        WalkOk w.old × BlockReady w.old × Clean w.old × LookOk look.old × CanName w.old block_names
    }
    ensures {
        BlockLeft w.old w.new
        × (Whole w.new → BlockWalked w.old w.new × Clean w.new × CountsGrew w.old w.new)
        × LookOk look.new
        × (Whole w.new → w.new.versions ≤ w.old.versions + block_names)
    }
{
    let b = w.block;
    let depth = w.analyses.dom.depth[b.id as usize] as usize;
    if depth > 0 {
        let mark = w.t.values.log_at_depth[depth - 1];
        w.undo_to(mark);
    }
    if edges::enter(w) {
        build::start(w.out, b);
        let insts = w.f.blocks[b.id as usize].insts;
        let mut k = 0;
        while k < insts.len && !w.out.full {
            let f = w.f;
            let inst = &f.insts[(insts.first + k) as usize];
            let end = insts.first as usize + insts.len as usize;
            let below = &f.insts[insts.first as usize + k as usize + 1..end];
            rewrite(w, inst, below);
            k += 1;
        }
        lookup::propose(w, look);
        let term = rewrite_term(w);
        phis::write_all(w, look, &term);
        build::end(w.out, b, term);
        if w.out.full {
            return;
        }
        edges::leave(w, &term);
        threading::try_edges(w, &term, look.looks_on);
    }
    edges::pass(w);
    w.t.values.log_at_depth[depth] = w.t.values.nlog;
}

/// Replaces `dst` by `value` from here on.
fn bind(w: &mut Walk, dst: Reg, value: Operand)
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) value }
    ensures { WalkOk w.new × Binds w.old w.new dst value }
{
    let holder = in_reg(w, Dest::Reg { reg: dst }, value);
    w.t.values.named(dst, holder);
}

/// The commonest rows are renamed part by part, and the others whole. `below` has the rows that
/// follow in the block.
fn rewrite(w: &mut Walk, inst: &Inst, below: &[Inst])
    requires {
        WalkOk w.old
        × Whole w.old
        × Good w.old.f.now
        × (w.old.block.id < w.old.f.now.nblocks)
        × RowOf w.old.f.now inst.now
        × (w.old.f.now.nregs ≤ (out_of w.old).nregs)
        × CanName w.old 1
    }
    ensures { Rewrote w.old w.new inst.now × Onward w.old w.new }
{
    match *inst {
        Inst::Move { dst, src } => {
            let value = renamed_operand(&w.t.values.names, src);
            rewrite_move(w, dst, value);
        }
        Inst::Load {
            w: width,
            dst,
            addr,
        } => {
            let at = renamed_addr(&w.t.values.names, addr);
            let result = memory::load(w, dst, width, at);
            bind(w, dst, result);
        }
        Inst::Store {
            w: width,
            addr,
            src,
        } => {
            let at = renamed_addr(&w.t.values.names, addr);
            let value = renamed_operand(&w.t.values.names, src);
            stores::store(w, width, at, value, below);
        }
        Inst::Bin {
            op,
            s,
            dst,
            lhs,
            rhs,
        } => {
            let a = renamed_operand(&w.t.values.names, lhs);
            let b = renamed_operand(&w.t.values.names, rhs);
            let result = taken::bin(w, dst, op, s, a, b);
            bind(w, dst, result);
        }
        _ => rewrite_other(w, *inst, below),
    }
}

/// `rewrite` takes `Store`, `Move`, `Bin` and `Load` itself, so that their arms here and in
/// `computed` are not reached. They stay so that the clause holds of any row.
fn rewrite_other(w: &mut Walk, inst: Inst, below: &[Inst])
    requires {
        WalkOk w.old
        × Whole w.old
        × Good w.old.f.now
        × (w.old.block.id < w.old.f.now.nblocks)
        × RowOf w.old.f.now inst
        × (w.old.f.now.nregs ≤ (out_of w.old).nregs)
        × CanName w.old 1
    }
    ensures { Rewrote w.old w.new inst × Onward w.old w.new }
{
    let read = edit::with_reads_renamed(w.f, w.out, &w.t.values.names, inst);
    // A full output is dropped, so nothing more is worth writing.
    if w.out.full {
        return;
    }
    match read {
        Inst::Nop => {}
        Inst::Store {
            w: width,
            addr,
            src,
        } => stores::store(w, width, addr, src, below),
        Inst::Copy {
            dst,
            src,
            len,
            apart,
        } => memory::copy(w, dst, src, len, apart),
        Inst::Call {
            callee,
            args,
            results,
        } => call(w, callee, args, results),
        Inst::AssumeFits { w: width, dst, src } => fit(w, width, dst, src),
        Inst::AssumeIs { dst, src, bits } => assume_is(w, dst, src, bits),
        Inst::Move { dst, src } => rewrite_move(w, dst, src),
        Inst::Bulk {
            dst,
            src,
            len,
            within,
        } => memory::copy_short(w, dst, src, len, within),
        Inst::Bin { .. }
        | Inst::Div { .. }
        | Inst::Un { .. }
        | Inst::Zext { .. }
        | Inst::Sext { .. }
        | Inst::Set { .. }
        | Inst::Select { .. }
        | Inst::Lea { .. }
        | Inst::Load { .. }
        | Inst::FloatBin { .. }
        | Inst::Three { .. }
        | Inst::FloatNeg { .. }
        | Inst::FloatToFloat { .. }
        | Inst::IntToFloat { .. }
        | Inst::FloatToInt { .. }
        | Inst::Lanes { .. }
        | Inst::Block { .. }
        | Inst::Address { .. }
        | Inst::Havoc { .. } => {
            if let edit::Written::One { dst } = edit::written_by(&read) {
                let result = computed(w, dst, read);
                bind(w, dst, result);
            }
        }
    }
}

#[inline(always)]
fn computed(w: &mut Walk, dst: Reg, inst: Inst) -> Operand
    requires {
        WalkOk w.old
        × Answered inst
        × (output inst ≡ some dst.id)
        × (dst.id < (out_of w.old).nregs)
        × All (Live (out_of w.old)) (inputs inst)
    }
    ensures {
        WalkOk w.new × Computed w.old w.new dst inst result × Havocks w.old w.new dst inst result
    }
{
    let dest = Dest::Reg { reg: dst };
    match inst {
        Inst::Bin {
            op,
            s,
            lhs,
            rhs,
            ..
        } => bytes::fields::bin(w, dst, op, s, lhs, rhs),
        Inst::Div {
            op,
            s,
            lhs,
            rhs,
            ..
        } => divide::div(w, dest, op, s, lhs, rhs),
        Inst::Un { op, s, src, .. } => arith::un(w, dest, op, s, src),
        Inst::Zext { from, src, .. } => taken::zext(w, dest, from, reg(src)),
        Inst::Sext { from, to, src, .. } => extended::sext(w, dest, from, to, src),
        Inst::Set { test, .. } => picked::set(w, dest, test),
        Inst::Select { test, yes, no, .. } => bytes::masks::select(w, dst, test, yes, no),
        Inst::Lea { addr, .. } => address::lea(w, dest, addr),
        Inst::Address { at, .. } => w.value(dest, Expr::Address { at }, known::ANY),
        Inst::Load { w: width, addr, .. } => memory::load(w, dst, width, addr),
        Inst::Lanes {
            op,
            w: width,
            lhs,
            rhs,
            ..
        } => {
            let line = lanes::Line {
                op,
                w: width,
                lhs,
                rhs,
            };
            match singles::as_float(w, line) {
                Some(of) => w.value(dest, Expr::Float { of }, format_known(of.f)),
                None => lanes::value(w, dst, line),
            }
        }
        Inst::FloatNeg { f, src, .. } => match negated::constant(&w.t.values, f, src) {
            Some(bits) => reg(lanes::moved(w, dest, Operand::Imm { bits })),
            None if singles::turns_sign(w, f) => singles::negated(w, dest, f, src),
            None => casts::changed(w, dst, Change::Negate { f }, src),
        },
        Inst::FloatBin {
            op,
            f,
            lhs,
            rhs,
            ..
        } => match relaned::of_double(w, dst, OnFloats { op, f, lhs, rhs }) {
            Some(value) => value,
            None => joined::value(w, dst, OnFloats { op, f, lhs, rhs }),
        },
        Inst::FloatToInt { f, s, src, .. } => casts::to_int(w, f, s, dst, src),
        Inst::IntToFloat { f, s, src, .. } => match divide::floats::whole(&w.t.values, f, src) {
            Some(bits) => reg(lanes::moved(w, dest, Operand::Imm { bits })),
            None => casts::changed(w, dst, Change::ToFloat { f, s }, src),
        },
        Inst::FloatToFloat { to, src, .. } => casts::changed(w, dst, Change::ToFormat { to }, src),
        Inst::Three {
            op: ThreeOp::Fma { f },
            a,
            b,
            c,
            ..
        } => casts::fused(w, dst, f, a, b, c),
        Inst::Three {
            op: ThreeOp::Divide { rest },
            a,
            b,
            c,
            ..
        } => casts::divided(w, dst, rest, a, b, c),
        Inst::Three { .. } | Inst::Havoc { .. } => {
            let k = kept_known(inst);
            w.define(inst, dst, k)
        }
        Inst::Block {
            op,
            high,
            dst: to,
            a,
            b,
            c,
        } => {
            let line = Inst::Block {
                op,
                high,
                dst: to,
                a,
                b,
                c,
            };
            w.define(line, dst, kept_known(line))
        }
        Inst::Nop
        | Inst::Move { .. }
        | Inst::AssumeFits { .. }
        | Inst::AssumeIs { .. }
        | Inst::Store { .. }
        | Inst::Copy { .. }
        | Inst::Bulk { .. }
        | Inst::Call { .. } => reg(dst),
    }
}

/// What is known of the result of an instruction that the walk does not compute.
fn kept_known(inst: Inst) -> Known
    ensures { Ordered (k_of result) × FloatKnown inst result }
{
    match inst {
        Inst::Three {
            op: ThreeOp::Carry { .. },
            ..
        } => known::range(0, 1),
        _ => known::ANY,
    }
}

/// A 32-bit float fills the low half of its register.
pub fn format_known(f: Float) -> Known
    ensures { Ordered (k_of result) × FormatKnown f result }
{
    match f {
        Float::F32 => known::of_width(Width::W32),
        Float::F64 => known::ANY,
    }
}

/// Whether a walk may need to be told that the register fits. That a step down does may rest on a
/// claim that no later walk is given.
fn tells(w: &Walk, width: Width, src: Reg) -> bool
    requires { WalkOk w.now × (src.id < (out_of w.now).nregs) }
{
    if !w.t.values.known_of(reg(src)).fits(width) {
        return true;
    }
    match values::def(w.out, &w.t.values, reg(src)) {
        Inst::Bin {
            op: BinOp::Add,
            rhs: Operand::Imm { bits },
            ..
        } => bits > i64::MAX as u64,
        _ => false,
    }
}

/// The result is the operand. The instruction stays in the early stage, to inform the next walk.
fn fit(w: &mut Walk, width: Width, dst: Reg, src: Reg)
    requires { WalkOk w.old × (dst.id < REGS) × (src.id < (out_of w.old).nregs) }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Steady w.old w.new
        × RewritesAs w.old w.new (Inst.AssumeFits width dst src)
    }
{
    if tells(w, width, src) {
        w.narrow(reg(src), known::of_width(width));
        if w.stage == Stage::Early {
            build::push(w.out, Inst::AssumeFits { w: width, dst, src });
        }
    }
    w.t.values.named(dst, src);
}

/// The result is the operand, which now holds `bits`. No line stays, at either stage.
fn assume_is(w: &mut Walk, dst: Reg, src: Reg, bits: u64)
    requires { WalkOk w.old × (dst.id < REGS) × (src.id < (out_of w.old).nregs) }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Steady w.old w.new
        × RewritesAs w.old w.new (Inst.AssumeIs dst src bits)
    }
{
    let told = told::ceiling_of(w.out, &w.t.values, src, bits);
    w.narrow(reg(told.reg), known::range(0, told.most));
    w.narrow(reg(src), known::exactly(bits));
    w.t.values.named(dst, src);
}

fn rewrite_move(w: &mut Walk, dst: Reg, src: Operand)
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) src }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Steady w.old w.new
        × RewritesAs w.old w.new (Inst.Move dst src)
    }
{
    if w.roles.is_phi(dst) {
        return;
    }
    let mut value = src;
    if let Operand::Reg { reg: from } = src {
        if let Role::Phi { nth, .. } = w.roles.of[from.id as usize] {
            value = phis::read(w, dst, from, nth);
        }
    }
    bind_moved(w, dst, value);
}

#[inline(always)]
fn bind_moved(w: &mut Walk, dst: Reg, src: Operand)
    requires { WalkOk w.old × (dst.id < (out_of w.old).nregs) × Live (out_of w.old) src }
    ensures {
        WalkOk w.new × Framed w.old w.new × Steady w.old w.new × BoundMoved w.old w.new dst src
    }
{
    let from = match src {
        Operand::Reg { reg } => class(w.out, reg),
        Operand::Imm { .. } => Class::Int,
    };
    let dest = Dest::Reg { reg: dst };
    let holder = if from == class(w.out, dst) {
        in_reg(w, dest, src)
    } else {
        bits::brought(w, dst, src)
    };
    w.t.values.named(dst, holder);
}

fn resolve_all(w: &mut Walk, run: Run)
    requires {
        WalkOk w.old
        × (run.first + run.len ≤ length (out_of w.old).operands)
        × OperandsIn (out_of w.old) run
    }
    ensures { WalkOk w.new × ResolvedUpTo w.old w.new run run.len }
{
    for k in 0..run.len {
        let at = (run.first + k) as usize;
        let old = w.out.operands[at];
        let new = resolved(w.out, &w.t.values, old);
        w.out.operands[at] = new;
    }
}

fn call(w: &mut Walk, callee: ids::FnId, args: Run, results: Run)
    requires {
        WalkOk w.old
        × Listed args (out_of w.old).noperands
        × OperandsIn (out_of w.old) args
        × Listed results w.old.f.now.nresults
        × ResultsLow w.old.f.now results
        × CanName w.old 1
    }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × Onward w.old w.new
        × CallRewrites w.old w.new (Inst.Call callee args results)
    }
{
    resolve_all(w, args);
    let to = edit::copy_results(w.f, w.out, results);
    build::push(
        w.out,
        Inst::Call {
            callee,
            args,
            results: to,
        },
    );
    for k in 0..results.len {
        let result = w.f.results[(results.first + k) as usize].id as usize;
        w.t.values.home[result] = w.block;
    }
    memory::forget(w);
}

fn rewrite_term(w: &mut Walk) -> Term
    requires { WalkOk w.old × Good w.old.f.now × (w.old.block.id < w.old.f.now.nblocks) }
    ensures {
        WalkOk w.new
        × Framed w.old w.new
        × RewritesEnd w.old w.new result
        × EdgesRead result
        × TermRead (out_of w.new) result
        × EdgesBelow w.new.f.now (out_of w.new) result
        × Steady w.old w.new
        × TermRuns (out_of w.new) result
    }
{
    let source = w.f.blocks[w.block.id as usize].term;
    let is_rung = rungs::ends_rung(w);
    let term = edit::renamed_term(w.f, w.out, &w.t.values.names, source);
    if w.out.full {
        return Term::Stuck;
    }
    match term {
        Term::Jump { .. } | Term::Stuck => term,
        Term::Return { values } => {
            resolve_all(w, values);
            term
        }
        Term::Branch { test, yes, no } => {
            let plain = conditions::simplest(w.out, &w.t.values, test);
            let s = facing(plain, yes, no, w.block);
            let holds = if s.flipped { no } else { yes };
            let fails = if s.flipped { yes } else { no };
            match taken::decide(w, s.test) {
                Truth::Holds => Term::Jump { to: holds },
                Truth::Fails => Term::Jump { to: fails },
                Truth::Unknown => Term::Branch {
                    test: taken::for_branch(w, s.test, is_rung),
                    yes: holds,
                    no: fails,
                },
            }
        }
        Term::Switch {
            on,
            cases,
            otherwise,
        } => rewrite_switch(
            w.out,
            &w.t.values,
            w.stage,
            w.f.ncases,
            on,
            cases,
            otherwise,
        ),
    }
}

/// States the test of a block that branches to itself so that it holds on the way back, and as a
/// strict comparison, which is the form that the vectorizer takes.
fn facing(plain: Simple, yes: Label, no: Label, block: Label) -> Simple
    ensures { Alike plain result }
{
    let stays = if plain.flipped { yes } else { no };
    if stays.id == block.id {
        return plain.turned().strict();
    }
    if yes.id == block.id {
        return plain.strict();
    }
    plain
}

/// `to_copy` bounds the cases that the walk has still to write.
fn rewrite_switch(
    out: &mut Func,
    v: &Values,
    stage: Stage,
    to_copy: usize,
    on: Reg,
    cases: Run,
    otherwise: Otherwise,
) -> Term
    requires {
        Readable_ out.old v.now
        × TermRead out.old (Term.Switch on cases otherwise)
        × EdgesRead (Term.Switch on cases otherwise)
    }
    ensures { GrewCases out.old out.new × Switched out.new v.now on cases otherwise result }
{
    match keys::switch(out, v, stage, to_copy, on, cases, otherwise) {
        Some(on_tag) => on_tag,
        None => switch(out, v, on, cases, otherwise),
    }
}

/// Which case alone has a key that the value may be.
fn only_case(out: &Func, k: Known, cases: Run) -> Option<u32>
    requires { Sized out.now × (cases.first + cases.len ≤ length out.now.cases) }
    ensures { IfSome result (OnlyCase out.now k cases cases.len) }
{
    let mut found = None;
    for n in 0..cases.len {
        let key = out.cases[(cases.first + n) as usize].key;
        if k.lo <= key && key <= k.hi {
            if found.is_some() {
                return None;
            }
            found = Some(n);
        }
    }
    found
}

/// A switch on a known value is a jump, and so is one with no default and a single case in reach.
/// One whose cases cover every possible value has no default.
fn switch(out: &Func, v: &Values, on: Reg, cases: Run, otherwise: Otherwise) -> Term
    requires {
        Sized out.now
        × (on.id < REGS)
        × TermRead out.now (Term.Switch on cases otherwise)
        × EdgesRead (Term.Switch on cases otherwise)
    }
    ensures { Switched out.now v.now on cases otherwise result }
{
    let k = v.known_of(reg(on));
    let mut next = k.lo;
    for n in 0..cases.len {
        let case = out.cases[(cases.first + n) as usize];
        if k.is_exact() && case.key == k.lo {
            return Term::Jump { to: case.to };
        }
        if case.key == next && next < u64::MAX {
            next += 1;
        }
    }
    if let Otherwise::Goto { to } = otherwise {
        if k.is_exact() {
            return Term::Jump { to };
        }
    }
    if let Otherwise::Stuck = otherwise {
        if let Some(n) = only_case(out, k, cases) {
            let to = out.cases[(cases.first + n) as usize].to;
            return Term::Jump { to };
        }
    }
    let otherwise = if next > k.hi {
        Otherwise::Stuck
    } else {
        otherwise
    };
    Term::Switch {
        on,
        cases,
        otherwise,
    }
}
