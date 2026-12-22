// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One block of both functions, from its start to the blocks that follow.

ghost { from Rattle.abi_theory.specs.Signed use places_at };
ghost { from Rattle.alloc_theory.specs.Allocated use Free };
ghost {
  from Rattle.check_alloc.specs.Walked use
    Adds, Covers, Crosses, Did, Ending, Follows, Frees, Moved, Pairs_up, Plain, Ready as Ready_,
    Scribbled, Switched, Tests, Walked, Whole, between, code_at, side_of
};
ghost { from Rattle.equation.types use Equation };
ghost { from Rattle.equation_func.specs.Views use EntriesOk, LimitsFit, SideFit, StateFit };
ghost { from Rattle.ids.types use Signatures };
ghost { from Rattle.wide_low.specs.Func use Func };
ghost { from Rattle.wide_low.specs.Graph use end_of };
ghost { from Rattle.wide_low.specs.Grown use Sized };
ghost { from Rattle.wide_low.specs.TheConstants use BLOCKS, CASES, INSTS };
ghost { from Rattle.wide_low.types use Inst };
ghost { from Rattle.wide_run.specs.Places use Places };

use crate::calls;
use equation::{Pair, Val};
use equation_func::equations::Entries;
use equation_func::locs::is_vector;
use equation_func::state::{Side, State};
use ids::{Label, Run, Signatures};
use low_func::rows;
use low_func::target::{Constant, FuncOf, Machine};
use low_pairs::{Paired, Pairs, gprs};
use machine::Reg;
use support::run;
use wide_low::{CASES, Func, Inst, Loc, Term};

/// Takes the instruction where it is one that allocation may add or drop, and says whether it is.
fn step_if_unpaired<M: Machine>(side: &mut Side, inst: &Inst<M::Op>) -> bool
    requires { SideFit side.old × LimitsFit side.old.limits }
    ensures moved { Moved side.old side.new }
    ensures cases {
        (result ≡ true
          → Whole side.new
          → Free M-Machine.target (side_of side.old) inst.now (side_of side.new))
        × (result ≡ false → side.new ≡ side.old)
    }
{
    match *inst {
        Inst::Nop => true,
        Inst::Move { dst, src } => {
            side.bad |= is_vector(dst) != is_vector(src);
            let val = side.get(src);
            side.set(dst, val);
            true
        }
        Inst::Op { op } => {
            let Some(Constant { dst, value }) = M::constant(op) else {
                return false;
            };
            side.set(Loc::Gpr { reg: dst }, Val::Const { value });
            true
        }
        Inst::Call { .. } | Inst::Havoc { .. } | Inst::Address { .. } => false,
    }
}

/// Takes the free instructions from row `from` on, and returns the row after them.
fn skip<M: Machine>(side: &mut Side, f: &FuncOf<M>, from: usize, end: usize) -> usize
    requires { SideFit side.old × LimitsFit side.old.limits × (from ≤ end) × (end ≤ INSTS) }
    ensures moved_in_range { Moved side.old side.new × (from ≤ result) × (result ≤ end) }
    ensures frees {
        Whole side.new
        → Frees M-Machine.target (side_of side.old) (between f.now.insts from result) (side_of side.new)
    }
{
    let mut row = from;
    while row < end && step_if_unpaired::<M>(side, rows::inst(f, row)) {
        row += 1;
    }
    row
}

/// Takes the instruction where it puts an address of the frame in `base`, and says whether it does.
fn step_if_base<M: Machine>(st: &mut State, inst: &Inst<M::Op>, base: Option<Reg>) -> bool
    requires { Ready_ st.old }
    ensures taken { result ≡ true → Did st.old st.new (Scribbled M-Machine.target st.old st.new inst.now) }
    ensures left { result ≡ false → st.new ≡ st.old }
{
    let (Some(base), Inst::Op { op }) = (base, *inst) else {
        return false;
    };
    match M::frame_address(op) {
        Some(dst) if dst.n == base.n => {
            st.write_after(Loc::Gpr { reg: dst });
            true
        }
        _ => false,
    }
}

/// The same as `skip` for the function after allocation, which may also set `base`.
fn skip_after<M: Machine>(
    st: &mut State,
    after: &FuncOf<M>,
    from: usize,
    end: usize,
    base: Option<Reg>,
) -> usize
    requires { Ready_ st.old × (from ≤ end) × (end ≤ INSTS) × Sized after.now }
    ensures in_range { (from ≤ result) × (result ≤ end) }
    ensures adds {
        Did st.old st.new (
          Adds M-Machine.target st.old st.new
            (between after.now.insts from end)
            (between after.now.insts result end))
    }
{
    let mut row = skip::<M>(&mut st.after, after, from, end);
    while row < end && step_if_base::<M>(st, rows::inst(after, row), base) {
        row = skip::<M>(&mut st.after, after, row + 1, end);
    }
    row
}

/// The operation is dropped, and a havoc stands in its place.
fn unused<M: Machine>(st: &mut State, before: M::Op, after: Loc)
    requires { Ready_ st.old }
    ensures {
        Did st.old st.new (λ here. (π : ℕ → Places)
          → Pairs_up M-Machine.target π st.old st.new (Inst.Op before) (Inst.Havoc after) here)
    }
{
    let Some(reg) = M::answer(before) else {
        st.differ = true;
        return;
    };
    st.write_before(Loc::Gpr { reg });
    st.write_after(after);
}

fn op<M: Paired>(st: &mut State, before: M::Op, after: M::Op)
    requires { Ready_ st.old }
    ensures {
        Did st.old st.new (λ here. (π : ℕ → Places)
          → Pairs_up M-Machine.target π st.old st.new (Inst.Op before) (Inst.Op after) here)
    }
{
    let mut p = Pairs::new();
    M::pair(&mut p, before, after);
    st.differ |= !p.alike;
    for k in 0..p.nreads {
        st.read(p.reads[k]);
    }
    for k in 0..p.nwrites {
        st.write(p.writes[k]);
    }
}

fn paired<M: Paired>(st: &mut State, sigs: &Signatures, before: &Inst<M::Op>, after: &Inst<M::Op>)
    requires { Ready_ st.old }
    ensures {
        Did st.old st.new
          (Pairs_up M-Machine.target (places_at sigs.now) st.old st.new before.now after.now)
    }
{
    match *before {
        Inst::Op { op: x } => match *after {
            Inst::Op { op: l } => op::<M>(st, x, l),
            Inst::Havoc { dst: l } => unused::<M>(st, x, l),
            _ => st.differ = true,
        },
        Inst::Call { callee } => match *after {
            Inst::Call { callee: callee2 } => {
                st.differ |= callee.id != callee2.id;
                calls::call::<M>(st, sigs, callee);
            }
            _ => st.differ = true,
        },
        Inst::Havoc { dst: x } => match *after {
            Inst::Havoc { dst: l } => {
                st.differ |= is_vector(x) != is_vector(l);
                st.write(Pair {
                    before: x,
                    after: l,
                });
            }
            _ => st.differ = true,
        },
        Inst::Address { dst: x, at } => match *after {
            Inst::Address { dst: l, at: at2 } => {
                st.differ |= at != at2;
                st.write(gprs(x, l));
            }
            _ => st.differ = true,
        },
        Inst::Nop | Inst::Move { .. } => st.differ = true,
    }
}

fn body<M: Paired>(
    st: &mut State,
    sigs: &Signatures,
    before: &FuncOf<M>,
    after: &FuncOf<M>,
    block: Label,
    base: Option<Reg>,
)
    requires { Ready_ st.old × (block.id < BLOCKS) × Sized before.now × Sized after.now }
    ensures {
        Did st.old st.new (
          Crosses M-Machine.target sigs.now st.old st.new
            (code_at before.now block.id).0
            (code_at after.now block.id).0)
    }
{
    let xs = rows::block(before, block.id as usize).insts;
    let ls = rows::block(after, block.id as usize).insts;
    if !run::within(xs, wide_low::INSTS) || !run::within(ls, wide_low::INSTS) {
        st.differ = true;
        return;
    }
    let x_end = (xs.first + xs.len) as usize;
    let l_end = (ls.first + ls.len) as usize;
    let mut x = skip::<M>(&mut st.before, before, xs.first as usize, x_end);
    let mut l = skip_after::<M>(st, after, ls.first as usize, l_end, base);
    while x < x_end && l < l_end && st.is_sound() {
        paired::<M>(st, sigs, rows::inst(before, x), rows::inst(after, l));
        x = skip::<M>(&mut st.before, before, x + 1, x_end);
        l = skip_after::<M>(st, after, l + 1, l_end, base);
    }
    st.differ |= x < x_end || l < l_end;
    st.taken = l as u32 - ls.first;
}

/// Asks for both runs of the block that follows.
fn edge(st: &mut State, entries: &Entries, nblocks: usize, to: Label, to2: Label)
    requires { StateFit st.old × EntriesOk entries.now nblocks }
    ensures { Did st.old st.new (Follows entries.now st.old st.new to to2) }
{
    st.edge(entries, nblocks, to, to2);
    st.edge_also(entries, nblocks, to);
}

fn table<O, C>(
    st: &mut State,
    entries: &Entries,
    before: &Func<O, C>,
    after: &Func<O, C>,
    cases: Run,
    cases2: Run,
)
    requires ready_entries { Ready_ st.old × EntriesOk entries.now before.now.nblocks }
    requires cases_len { (length before.now.cases ≡ CASES) × (length after.now.cases ≡ CASES) }
    ensures { Did st.old st.new (Switched entries.now st.old before.now after.now cases cases2) }
{
    if cases.len != cases2.len || !run::within(cases, CASES) || !run::within(cases2, CASES) {
        st.differ = true;
        return;
    }
    for k in 0..cases.len {
        let to = before.cases[(cases.first + k) as usize].to;
        let to2 = after.cases[(cases2.first + k) as usize].to;
        edge(st, entries, before.nblocks, to, to2);
    }
}

fn conds<M: Paired>(st: &mut State, before: M::Cond, after: M::Cond)
    requires { Ready_ st.old }
    ensures { Did st.old st.new (Tests M-Machine.target st.old st.new before after) }
{
    let mut p = Pairs::new();
    M::pair_conds(&mut p, before, after);
    st.differ |= !p.alike;
    for k in 0..p.nreads {
        st.read(p.reads[k]);
    }
}

fn branch<M: Paired>(
    st: &mut State,
    entries: &Entries,
    nblocks: usize,
    before: &Term<M::Cond>,
    after: &Term<M::Cond>,
)
    requires { Ready_ st.old × EntriesOk entries.now nblocks }
    ensures {
        Did st.old st.new (λ here. (s : Signatures) (id : ℕ) (f g : Func M-Op M-Cond)
          → Ending M-Machine.target s entries.now id st.old (end_of f before.now) (end_of g after.now) here)
    }
{
    match *before {
        Term::Jmp { to } => match *after {
            Term::Jmp { to: to2 } => edge(st, entries, nblocks, to, to2),
            _ => st.differ = true,
        },
        Term::Jcc { cond, yes, no } => match *after {
            Term::Jcc {
                cond: cond2,
                yes: yes2,
                no: no2,
            } => {
                conds::<M>(st, cond, cond2);
                edge(st, entries, nblocks, yes, yes2);
                edge(st, entries, nblocks, no, no2);
            }
            _ => st.differ = true,
        },
        Term::JccEither {
            first,
            second,
            yes,
            no,
        } => match *after {
            Term::JccEither {
                first: first2,
                second: second2,
                yes: yes2,
                no: no2,
            } => {
                conds::<M>(st, first, first2);
                conds::<M>(st, second, second2);
                edge(st, entries, nblocks, yes, yes2);
                edge(st, entries, nblocks, no, no2);
            }
            _ => st.differ = true,
        },
        _ => st.differ = true,
    }
}

fn terminator<M: Paired>(
    st: &mut State,
    sigs: &Signatures,
    entries: &Entries,
    before: &FuncOf<M>,
    after: &FuncOf<M>,
    block: Label,
)
    requires {
        Ready_ st.old
        × EntriesOk entries.now before.now.nblocks
        × (block.id < BLOCKS)
        × Plain M-Machine.target sigs.now before.now.id.id
        × Sized before.now
        × Sized after.now
    }
    ensures did {
        Did st.old st.new (
          Ending M-Machine.target sigs.now entries.now before.now.id.id st.old
            (code_at before.now block.id).1
            (code_at after.now block.id).1)
    }
    ensures blocks_len { length after.now.blocks ≡ BLOCKS }
{
    let term = &rows::block(before, block.id as usize).term;
    let term2 = &rows::block(after, block.id as usize).term;
    match *term {
        Term::Jmp { .. } | Term::Jcc { .. } | Term::JccEither { .. } => {
            branch::<M>(st, entries, before.nblocks, term, term2)
        }
        Term::Table {
            index,
            base,
            target,
            cases,
        } => match *term2 {
            Term::Table {
                index: index2,
                base: base2,
                target: target2,
                cases: cases2,
            } => {
                st.read(gprs(index, index2));
                st.write(gprs(base, base2));
                st.write(gprs(target, target2));
                table(st, entries, before, after, cases, cases2);
            }
            _ => st.differ = true,
        },
        Term::Ret => match *term2 {
            Term::Ret => calls::ret::<M>(st, sigs, before.id),
            _ => st.differ = true,
        },
        Term::Trap => match *term2 {
            Term::Trap => {}
            _ => st.differ = true,
        },
    }
}

/// Adds to `st.needs` what must hold at the block's start for the two functions to do the same
/// in it and to meet the equations of the block that follows. False where no equations are
/// enough, or a table has no room.
pub fn walk<M: Paired>(
    st: &mut State,
    sigs: &Signatures,
    entries: &Entries,
    before: &FuncOf<M>,
    after: &FuncOf<M>,
    block: Label,
    base: Option<Reg>,
) -> bool
    requires {
        Ready_ st.old
        × EntriesOk entries.now before.now.nblocks
        × (block.id < BLOCKS)
        × Plain M-Machine.target sigs.now before.now.id.id
        × Sized before.now
        × Sized after.now
    }
    ensures ready { Ready_ st.new }
    ensures walked {
        result ≡ true
        → st.new.needs.len ≡ st.old.needs.len
        → (here : List Equation) → Covers here st.old.needs
        → Walked M-Machine.target sigs.now entries.now before.now after.now block.id here
    }
{
    st.start(block);
    body::<M>(st, sigs, before, after, block, base);
    terminator::<M>(st, sigs, entries, before, after, block);
    st.is_sound()
}
