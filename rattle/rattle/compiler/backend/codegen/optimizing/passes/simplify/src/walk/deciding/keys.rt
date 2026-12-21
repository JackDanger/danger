// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variant's number is picked by a chain of selects, each of which tests the tag for one key. A
//! test or a switch of that number goes by the tag itself.

ghost { from Rattle.mid.types use Operand, Term };
ghost { from Rattle.simplify.specs.Rules.Ways use IsEquality, WayIs };
ghost {
  from Rattle.simplify.specs.Walk.Conditions.Keys use
    AreKeys, Avoids, HasNone, IsKeyFor, Links, Lists, Rekeys, order_for, rank_of
};
ghost { from Rattle.simplify.specs.Walk.Conditions.Tags use GrewCases };
ghost { from Rattle.simplify.specs.Walk.Ends use Switched };
ghost { from Rattle.simplify.specs.Walk.Told use Live, Readable as Readable_, TermRead };
ghost { from Rattle.simplify.types use walk-deciding-ways-Way as Way };
ghost { from Rattle.walk_rules.specs.Lemmas.Tests use tests };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use Passes as T };

use crate::walk::deciding::ways::Way;
use crate::walk::deciding::{tags, ways};
use crate::walk::state::Stage;
use crate::walk::tables::values::{Values, def, resolved};
use ids::{Case, Run};
use machine::Width;
use mid::{Cond, Func, Inst, LISTS, Operand, Otherwise, Reg, Term, Test};
use mid_func::build;
use mid_func::operand::{imm, reg, same};
use support::word;

/// The most links that are followed, and the most cases.
const MAX_LINKS: u32 = 2048;

/// The key of each number that has one.
type Keys = [Option<u64>; MAX_LINKS as usize];

/// `number` where `tag` holds `key`, and else `rest`.
#[derive(Clone, Copy)]
pub struct Link {
    tag: Reg,
    key: u64,
    number: u64,
    rest: Operand,
}

fn link(out: &Func, v: &Values, x: Operand) -> Option<Link>
    requires { Readable_ out.now v.now × Live out.now x }
    ensures { IfSome result (Links out.now v.now x) }
{
    let Inst::Select { test, yes, no, .. } = def(out, v, x) else {
        return None;
    };
    let Test::Int {
        cond: Cond::Eq,
        w,
        lhs: Operand::Reg { reg: tag },
        rhs,
    } = test
    else {
        return None;
    };
    let Operand::Imm { bits } = resolved(out, v, rhs) else {
        return None;
    };
    let Operand::Imm { bits: number } = resolved(out, v, yes) else {
        return None;
    };
    if !v.known_of(reg(tag)).fits(w) {
        return None;
    }
    Some(Link {
        tag,
        key: word::low(w, bits),
        number,
        rest: no,
    })
}

/// Whether the tests of the register are about to go by a tag.
pub fn starts_chain(out: &Func, v: &Values, on: Reg) -> bool
    requires { Readable_ out.now v.now × (on.id < out.now.nregs) }
{
    let Some(first) = link(out, v, reg(on)) else {
        return false;
    };
    match link(out, v, first.rest) {
        Some(second) => second.tag.id == first.tag.id,
        None => false,
    }
}

fn avoids(out: &Func, v: &Values, chain: Operand, number: u64) -> bool
    requires { Readable_ out.now v.now × Live out.now chain }
    ensures { T result → Avoids out.now v.now chain number }
{
    let mut x = chain;
    for counter in 0..MAX_LINKS {
        if let Operand::Imm { bits } = resolved(out, v, x) {
            return bits != number;
        }
        match link(out, v, x) {
            Some(it) if it.number != number => x = it.rest,
            _ => return false,
        }
    }
    false
}

/// The key of the first link that picks the number. It is only proposed.
fn propose(out: &Func, v: &Values, chain: Operand, number: u64) -> Option<u64>
    requires { Readable_ out.now v.now × Live out.now chain }
{
    let mut x = chain;
    for counter in 0..MAX_LINKS {
        let it = link(out, v, x)?;
        if it.number == number {
            return Some(it.key);
        }
        x = it.rest;
    }
    None
}

/// Whether the chain gives the number just where the tag holds the key.
fn is_key_for(out: &Func, v: &Values, chain: Operand, number: u64, tag: Reg, key: u64) -> bool
    requires { Readable_ out.now v.now × Live out.now chain }
    ensures { T result → IsKeyFor out.now v.now chain number tag key }
{
    let mut x = chain;
    for counter in 0..MAX_LINKS {
        let Some(it) = link(out, v, x) else {
            return false;
        };
        if it.tag.id != tag.id || (it.key == key) != (it.number == number) {
            return false;
        }
        if it.key == key {
            return avoids(out, v, it.rest, number);
        }
        x = it.rest;
    }
    false
}

fn test_of_tag(out: &Func, v: &Values, x: Operand, cond: Cond, w: Width, n: u64) -> Option<Test>
    requires { Readable_ out.now v.now × Live out.now x × IsEquality cond }
    ensures { IfSome result λ it. WayIs out.now v.now x (λ y. tests cond w y n) (Way.When it) }
{
    let (tag, number) = (link(out, v, x)?.tag, word::low(w, n));
    if !v.known_of(x).fits(w) {
        return None;
    }
    let key = propose(out, v, x, number)?;
    if !is_key_for(out, v, x, number, tag, key) {
        return None;
    }
    Some(Test::Int {
        cond,
        w: Width::W64,
        lhs: reg(tag),
        rhs: imm(key),
    })
}

fn order_for(cond: Cond) -> Cond
    ensures { result ≡ order_for cond }
{
    match cond {
        Cond::Eq => Cond::Uge,
        _ => Cond::Ult,
    }
}

/// A word that is held at `n` is `n` just where it was not below.
fn test_of_cap(out: &Func, v: &Values, x: Operand, cond: Cond, w: Width, n: u64) -> Option<Test>
    requires { Readable_ out.now v.now × Live out.now x × IsEquality cond }
    ensures { IfSome result λ it. WayIs out.now v.now x (λ y. tests cond w y n) (Way.When it) }
{
    let Inst::Select { test, yes, no, .. } = def(out, v, x) else {
        return None;
    };
    let Test::Int {
        cond: Cond::Ult,
        w: wide,
        lhs,
        rhs,
    } = test
    else {
        return None;
    };
    if !same(lhs, yes) || !same(rhs, imm(n)) || !same(no, imm(n)) {
        return None;
    }
    if n > word::mask(w) || n > word::mask(wide) || !v.known_of(lhs).fits(wide) {
        return None;
    }
    let (cond, w) = (order_for(cond), wide);
    Some(Test::Int { cond, w, lhs, rhs })
}

/// Where `x` passes a test for the number `n`, also past more selects than `ways` follows.
pub fn passes(out: &Func, v: &Values, x: Operand, cond: Cond, w: Width, n: u64) -> Way
    requires { Readable_ out.now v.now × Live out.now x × IsEquality cond }
    ensures { WayIs out.now v.now x (λ y. tests cond w y n) result }
{
    let way = ways::passes(out, v, x, cond, w, n);
    if let Way::Unknown = way
        && let Some(test) = test_of_tag(out, v, x, cond, w, n)
    {
        return Way::When { test };
    }
    if let Way::Unknown = way
        && let Some(test) = test_of_cap(out, v, x, cond, w, n)
    {
        return Way::When { test };
    }
    way
}

/// Where the key comes, if keys are to descend along the chain.
fn rank(key: u64, rises: bool) -> u64
    ensures { result ≡ rank_of key rises }
{
    if rises { u64::MAX - key } else { key }
}

fn keys_rise(out: &Func, v: &Values, first: Link) -> bool
    requires { Readable_ out.now v.now × Live out.now first.rest }
{
    matches!(link(out, v, first.rest), Some(second) if first.key < second.key)
}

/// Follows the chain once. It has to end in `last`, its numbers ascend, and its keys are in order.
fn index(out: &Func, v: &Values, on: Reg, first: Link, last: u64, keys: &mut Keys) -> bool
    requires live { Readable_ out.now v.now × (on.id < out.now.nregs) × Live out.now first.rest }
    requires empty { HasNone keys.old }
    ensures { T result → AreKeys out.now v.now on first.tag keys.new }
{
    let rises = keys_rise(out, v, first);
    let (mut x, mut least, mut higher) = (reg(on), 0, 1u128 << 64);
    for counter in 0..MAX_LINKS {
        let Some(it) = link(out, v, x) else { break };
        let place = rank(it.key, rises) as u128;
        if it.tag.id != first.tag.id || it.number < least || it.number == last || place >= higher {
            return false;
        }
        if it.number >= MAX_LINKS as u64 {
            return false;
        }
        keys[it.number as usize] = Some(it.key);
        (x, least, higher) = (it.rest, it.number + 1, place);
    }
    match resolved(out, v, x) {
        Operand::Imm { bits } => bits == last,
        _ => false,
    }
}

fn no_keys() -> Keys
    ensures { HasNone result × (length result ≡ 2048) }
{
    [None; MAX_LINKS as usize]
}

fn known_keys(out: &Func, v: &Values, on: Reg, first: Link, last: u64) -> Keys
    requires { Readable_ out.now v.now × (on.id < out.now.nregs) × Live out.now first.rest }
    ensures { AreKeys out.now v.now on first.tag result }
{
    let mut keys = no_keys();
    if index(out, v, on, first, last, &mut keys) {
        keys
    } else {
        no_keys()
    }
}

fn listed(keys: &Keys, number: u64) -> Option<u64>
    ensures { IfSome result (Lists keys.now number) }
{
    if number < MAX_LINKS as u64 {
        keys[number as usize]
    } else {
        None
    }
}

/// This follows the chain again.
fn searched(out: &Func, v: &Values, on: Reg, number: u64, tag: Reg) -> Option<u64>
    requires { Readable_ out.now v.now × (on.id < out.now.nregs) }
    ensures { IfSome result (IsKeyFor out.now v.now (Operand.Reg on) number tag) }
{
    let key = propose(out, v, reg(on), number)?;
    if is_key_for(out, v, reg(on), number, tag, key) {
        Some(key)
    } else {
        None
    }
}

/// Writes the rows again, each with the tag's key for its number.
fn rekey(out: &mut Func, v: &Values, on: Reg, cases: Run, tag: Reg, keys: &Keys) -> Option<Run>
    requires {
        Readable_ out.old v.now
        × (on.id < out.old.nregs)
        × (cases.first + cases.len ≤ out.old.ncases)
        × AreKeys out.old v.now on tag keys.now
    }
    ensures grew { GrewCases out.old out.new }
    ensures rows { IfSome result (Rekeys out.old out.new v.now on cases tag) }
{
    let first = out.ncases;
    for k in 0..cases.len {
        let Case { key: number, to } = out.cases[(cases.first + k) as usize];
        let key = match listed(keys, number) {
            Some(key) => key,
            None => searched(out, v, on, number, tag)?,
        };
        build::push_case(out, Case { key, to });
    }
    Some(support::run::from(first, out.ncases))
}

/// The number that the chain ends in, unless it is a case's, which has no key.
fn unnamed_end(out: &Func, v: &Values, on: Reg, cases: Run) -> Option<u64>
    requires {
        Readable_ out.now v.now
        × (on.id < out.now.nregs)
        × (cases.first + cases.len ≤ out.now.ncases)
    }
{
    let mut x = reg(on);
    for counter in 0..MAX_LINKS {
        let Some(it) = link(out, v, x) else { break };
        x = it.rest;
    }
    let Operand::Imm { bits } = resolved(out, v, x) else {
        return None;
    };
    for k in 0..cases.len {
        if out.cases[(cases.first + k) as usize].key == bits {
            return None;
        }
    }
    Some(bits)
}

/// Whether the table has room for the new rows, and for those that the walk may still copy.
fn has_room(out: &Func, to_copy: usize, count: u32) -> bool {
    count <= MAX_LINKS && out.ncases.saturating_add(to_copy) <= LISTS - MAX_LINKS as usize
}

/// The switch on the tag, where it is on a variant's number. `tags` has the numbers that are counted.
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
    let Some(first) = link(out, v, reg(on)) else {
        return tags::switch(out, v, stage, to_copy, on, cases, otherwise);
    };
    if !has_room(out, to_copy, cases.len) {
        return None;
    }
    let last = unnamed_end(out, v, on, cases)?;
    let keys = known_keys(out, v, on, first, last);
    let rows = rekey(out, v, on, cases, first.tag, &keys)?;
    if out.full {
        return None;
    }
    Some(Term::Switch {
        on: first.tag,
        cases: rows,
        otherwise,
    })
}
