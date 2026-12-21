// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A switch behind a test, which brings its keys into the form that a table takes: keys on both
//! sides of 0 are moved together, and keys with gaps are told from the gaps by a mask.

ghost {
  from Rattle.expand_theory.specs.Choosing use Chooses, Marks, Near, Rising, cases_of, key_at
};
ghost { from Rattle.expand_theory.specs.Guarding use Moved, has_key };
ghost { from Rattle.expand_theory.specs.Running use Begun, Leaves };
ghost { from Rattle.machine.specs.Sizes use width };
ghost { from Rattle.mid.specs.Graph use end_of };
ghost { from Rattle.mid.specs.Grown use Sized };
ghost { from Rattle.mid.specs.TheConstants use BLOCKS };
ghost { from Rattle.mid.types use Otherwise, Term };
ghost { from RattleLemmas.Widths use bits };

use crate::emit;
use crate::switch::masks::{BASE_LIMIT, REACH, Set};
use crate::switch::{Switch, between, in_set, key, spans, test};
use ids::{Case, Label, Run};
use machine::{Size, Width};
use mid::{BinOp, Cond, Func, Otherwise, Reg, Term};
use mid_func::build;
use mid_func::operand::imm;
use support::word;

/// What stands before the switch.
#[derive(Clone, Copy)]
pub enum Guard {
    /// The low `w` bits of the sum with `by` are the new key.
    Wrap { w: Width, by: u64 },
    /// A mask of the keys.
    Mask,
}

/// Ends the open block `block` with the switch, behind the guard where that fits the keys.
pub fn choose(
    f: &Func,
    out: &mut Func,
    block: Label,
    on: Reg,
    cases: Run,
    otherwise: Otherwise,
    guard: Guard,
)
    requires {
        Sized f.now
        × Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (cases.first + cases.len ≤ f.now.ncases)
    }
    ensures {
        Sized out.new
        × Leaves out.old out.new block.id (end_of f.now (Term.Switch on cases otherwise))
    }
{
    let sorted = spans::sorted(f, cases, out);
    if out.full {
        return;
    }
    guard_sorted(out, block, on, sorted, otherwise, guard);
}

fn guard_sorted(
    out: &mut Func,
    block: Label,
    on: Reg,
    cases: Run,
    otherwise: Otherwise,
    guard: Guard,
)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
    }
    ensures {
        Sized out.new × Chooses out.old out.new block.id on.id otherwise cases 0 (2 ^ 64 - 1)
    }
{
    if cases.len == 0 {
        return plain(out, block, on, cases, otherwise);
    }
    let least = key(out, cases.first);
    let most = key(out, cases.first + cases.len - 1);
    match (guard, otherwise) {
        (Guard::Wrap { w, by }, _) if most <= word::mask(w) => {
            wrap(out, block, on, cases, otherwise, w, by)
        }
        (Guard::Mask, Otherwise::Goto { to }) if most - least < REACH && least < BASE_LIMIT => {
            sift(out, block, on, cases, to)
        }
        _ => plain(out, block, on, cases, otherwise),
    }
}

fn plain(out: &mut Func, block: Label, on: Reg, cases: Run, otherwise: Otherwise)
    requires { Sized out.old × (block.id < BLOCKS) × Begun out.old block.id × Rising out.old cases }
    ensures {
        Sized out.new × Chooses out.old out.new block.id on.id otherwise cases 0 (2 ^ 64 - 1)
    }
{
    let same = Term::Switch {
        on,
        cases,
        otherwise,
    };
    build::end(out, block, same);
}

/// Pushes the cases again, with the keys moved.
fn moved(out: &mut Func, cases: Run, w: Width, by: u64) -> Run
    requires { Sized out.old × (cases.first + cases.len ≤ out.old.ncases) }
    ensures { Sized out.new × Moved out.old out.new cases w by result }
{
    let first = out.ncases;
    for k in 0..cases.len {
        let Case { key, to } = out.cases[(cases.first + k) as usize];
        let key = word::low(w, word::add(key, by));
        build::push_case(out, Case { key, to });
    }
    support::run::from(first, out.ncases)
}

/// A number wider than `w` has no key. The walk drops that test where it knows the width.
fn wrap(out: &mut Func, block: Label, on: Reg, cases: Run, otherwise: Otherwise, w: Width, by: u64)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
        × (0 < cases.len)
        × (key_at out.old (cases.first + cases.len - 1) < 2 ^ bits (width w))
    }
    ensures {
        Sized out.new × Chooses out.old out.new block.id on.id otherwise cases 0 (2 ^ 64 - 1)
    }
{
    let rows = moved(out, cases, w, by);
    let sum = emit::bin(out, BinOp::Add, Size::S64, on, imm(by));
    let index = emit::low(out, w, sum);
    let jump = Term::Switch {
        on: index,
        cases: rows,
        otherwise,
    };
    let Otherwise::Goto { to } = otherwise else {
        return build::end(out, block, jump);
    };
    let inside = build::label(out);
    emit::branch(out, block, test(Cond::Ule, on, word::mask(w)), inside, to);
    build::start(out, inside);
    build::end(out, inside, jump);
}

fn is_key(f: &Func, cases: Run, key: u64) -> bool
    requires { Sized f.now × (cases.first + cases.len ≤ f.now.ncases) }
    ensures { result ≡ has_key (cases_of f.now cases) key }
{
    for row in cases.first..cases.first + cases.len {
        if f.cases[row as usize].key == key {
            return true;
        }
    }
    false
}

/// The numbers from `least` on that are keys.
fn mask_of_keys(f: &Func, cases: Run, least: u64) -> u64
    requires { Sized f.now × (cases.first + cases.len ≤ f.now.ncases) × (least < 2 ^ 63) }
    ensures { Marks 63 result (λ j. has_key (cases_of f.now cases) (least + j)) }
{
    let mut mask = 0;
    for k in 0..REACH {
        if is_key(f, cases, least + k) {
            mask |= 1u64 << k;
        }
    }
    mask
}

/// Only a key comes to the switch, which then needs no default.
fn sift(out: &mut Func, block: Label, on: Reg, cases: Run, to: Label)
    requires {
        Sized out.old
        × (block.id < BLOCKS)
        × Begun out.old block.id
        × (out.old.full ≡ false)
        × Rising out.old cases
        × (0 < cases.len)
        × Near out.old cases
    }
    ensures {
        Sized out.new
        × Chooses out.old out.new block.id on.id (Otherwise.Goto to) cases 0 (2 ^ 64 - 1)
    }
{
    let least = key(out, cases.first);
    let mask = mask_of_keys(out, cases, least);
    let sw = Switch {
        on,
        otherwise: Otherwise::Goto { to },
        first: None,
        kept: 0,
        has_begun: false,
        only_first: false,
        depth: 0,
    };
    let set = Set {
        least,
        mask,
        key: least,
    };
    let is_in = in_set(out, &sw, set, between(0, u64::MAX));
    let jump = Term::Switch {
        on,
        cases,
        otherwise: Otherwise::Stuck,
    };
    let inside = build::label(out);
    emit::branch(out, block, is_in, inside, to);
    build::start(out, inside);
    build::end(out, inside, jump);
}
