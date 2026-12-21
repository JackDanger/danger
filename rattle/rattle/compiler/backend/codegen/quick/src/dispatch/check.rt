// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether the searches may be put before their chains.

ghost {
  from Rattle.flat.specs.Dispatching use
    AreFormed, AreStops, CanCheck, CanRun, HasTables, IsAimed, IsChain, IsFormed, IsRight, IsSuited,
    LeadsToStop, TestsKey, leaps, search_of, searches_of
};
ghost { from Rattle.flat.specs.Passes.Inserting use IsOnPath, IsTest, Suits, exit, key_at };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use super::plan::Plan;
use crate::builder::Builder;
use crate::improve::decide::bits_of;
use crate::table::Table;
use flat_ir::*;

/// The most operations or labels that later passes take.
const MOST: u32 = 1 << 31;

/// A search, and where it goes.
#[derive(Clone, Copy)]
pub struct Chain {
    start: u32,
    offset: u32,
    len: u32,
    value: Value,
    width: u8,
    base: u32,
    new_value: Value,
}

pub fn may_insert(b: &Builder, plan: &Plan, stops: &mut Table<u32>) -> bool
    requires { CanCheck b.now plan.now }
    ensures { IsTrue result → IsSuited b.now plan.now }
{
    if !has_room(b, plan) {
        return false;
    }
    stops.fill(plan.places.len(), NONE);
    for position in 0..b.position() {
        if !is_right(b, plan, stops, position) {
            return false;
        }
    }
    true
}

pub fn has_room(b: &Builder, plan: &Plan) -> bool
    requires { CanCheck b.now plan.now }
    ensures {
        IsTrue result
        → ((searches_of plan.now).shift 0 ≡ 0)
          × ((searches_of plan.now).shift (length b.now.ops) < 2 ^ 31)
          × (length b.now.targets + length plan.now.landings < 2 ^ 31)
          × (length plan.now.ops < 2 ^ 31)
    }
{
    plan.shifted(0) == 0
        && plan.shifted(b.position()) < MOST
        && plan.landings.len() < MOST - b.targets.len()
        && plan.ops.len() < MOST
}

/// The next position has moved by what its search takes, and this one's search suits its chain.
#[inline(always)]
fn is_right(b: &Builder, plan: &Plan, stops: &mut Table<u32>, position: u32) -> bool
    requires {
        CanCheck b.now plan.now
        × AreStops b.now plan.now stops.old
        × ((position < length b.now.ops) × (length plan.now.ops < 2 ^ 31))
    }
    ensures right { IsTrue result → IsRight b.now plan.now position }
    ensures stops { AreStops b.now plan.now stops.new }
{
    let (here, next) = (plan.shifted(position), plan.shifted(position + 1));
    if next as u64 != here as u64 + 1 + plan.len_at(position + 1) as u64 {
        return false;
    } else if plan.len_at(position) == 0 {
        return true;
    }
    let Some(chain) = chain_at(plan, position) else {
        return false;
    };
    suits(b, plan, stops, chain)
}

fn chain_at(plan: &Plan, start: u32) -> Option<Chain>
    requires {
        HasTables plan.now × (start < length plan.now.heads) × (length plan.now.ops < 2 ^ 31)
    }
    ensures { IfSome result λ it. IsChain plan.now it × (it.start ≡ start) }
{
    let (head, shifted) = (plan.head(start), plan.shifted(start));
    if head.value >= start || head.width > 8 || head.len > shifted {
        return None;
    } else if head.offset as u64 + head.len as u64 > plan.ops.len() as u64 {
        return None;
    }
    Some(Chain {
        start,
        offset: head.offset,
        len: head.len,
        value: head.value,
        width: head.width,
        base: shifted - head.len,
        new_value: plan.shifted(head.value),
    })
}

fn suits(b: &Builder, plan: &Plan, stops: &mut Table<u32>, chain: Chain) -> bool
    requires {
        CanCheck b.now plan.now × AreStops b.now plan.now stops.old × IsChain plan.now chain
    }
    ensures suits {
        IsTrue result
        → Suits (search_of plan.now chain) (program_of b.now) × AreFormed plan.now chain chain.len
    }
    ensures stops { AreStops b.now plan.now stops.new }
{
    let Some(_key) = key_tested(b, plan, chain, chain.start) else {
        return false;
    };
    if b.op(chain.value).class > 8 {
        return false;
    } else if !are_formed(plan, chain) {
        return false;
    }
    find_stops(b, plan, chain, stops);
    lead_to_stops(plan, chain, stops)
}

#[inline(always)]
fn op_at(plan: &Plan, chain: Chain, index: u32) -> Op
    requires { IsChain plan.now chain × (index < chain.len) }
    ensures { result ≡ (search_of plan.now chain).op index }
{
    plan.ops.item(chain.offset + index)
}

fn are_formed(plan: &Plan, chain: Chain) -> bool
    requires { IsChain plan.now chain }
    ensures { IsTrue result → AreFormed plan.now chain chain.len }
{
    for index in 0..chain.len {
        if !is_formed(plan, chain, index) {
            return false;
        }
    }
    true
}

fn is_formed(plan: &Plan, chain: Chain, index: u32) -> bool
    requires { IsChain plan.now chain × (index < chain.len) }
    ensures { IsTrue result → IsFormed plan.now chain index }
{
    let op = op_at(plan, chain, index);
    let is_bare = op.a == ANY && op.b == ANY && op.class <= 8;
    match op.kind {
        Kind::Constant => is_bare && bits_of(op) <= mask(op.class),
        Kind::Label => is_bare && plan.landing(op.c) == Some((chain.start, index)),
        Kind::Jump => is_bare && is_aimed(plan, chain, index, op.c),
        Kind::Branch => tests_key(plan, chain, index, op) && is_aimed(plan, chain, index, op.c),
        _ => false,
    }
}

fn tests_key(plan: &Plan, chain: Chain, index: u32, op: Op) -> bool
    requires { IsChain plan.now chain × (index < chain.len) }
    ensures { IsTrue result → TestsKey plan.now chain index op }
{
    op.a == chain.new_value
        && op.width == chain.width
        && matches!(op.x, ABOVE_OR_EQUAL | EQUAL | NOT_EQUAL)
        && op.b >= chain.base
        && op.b - chain.base < index
        && op_at(plan, chain, op.b - chain.base).kind == Kind::Constant
}

/// The label is an old one, or is ahead in the search.
fn is_aimed(plan: &Plan, chain: Chain, index: u32, label: Label) -> bool
    requires { IsChain plan.now chain }
    ensures { IsTrue result → IsAimed plan.now chain index label }
{
    if label < plan.first_label {
        return true;
    }
    match plan.landing(label) {
        Some((_, landing)) if index < landing && landing < chain.len => {
            let op = op_at(plan, chain, landing);
            op.kind == Kind::Label && op.c == label
        }
        _ => false,
    }
}

/// The key, if this is a test of the chain's value against a constant.
fn key_tested(b: &Builder, _plan: &Plan, chain: Chain, position: u32) -> Option<u64>
    requires { CanCheck b.now _plan.now × IsChain _plan.now chain × (position < length b.now.ops) }
    ensures {
        IfSome result λ key.
          IsTest (search_of _plan.now chain) (program_of b.now) position
          × (key ≡ key_at (search_of _plan.now chain) (program_of b.now) position)
    }
{
    let op = b.at(position);
    let key = b.op(op.b);
    if op.kind == Kind::Branch
        && op.a == chain.value
        && op.width == chain.width
        && op.b != ANY
        && key.kind == Kind::Constant
        && key.class <= 8
    {
        Some(bits_of(key) & mask(chain.width))
    } else {
        None
    }
}

/// Where the search sends this number.
fn exit(plan: &Plan, chain: Chain, number: u64) -> u32
    requires { CanRun plan.now chain }
    ensures { result ≡ exit (search_of plan.now chain) number }
{
    let mut index = 0;
    for step in 0..chain.len {
        if index >= chain.len {
            return chain.start;
        }
        let (label, is_taken) = (
            op_at(plan, chain, index).c,
            is_taken(plan, chain, index, number),
        );
        if is_taken && label < plan.first_label {
            return plan.places.item(label);
        }
        index = next_index(plan, chain, index, label, is_taken);
    }
    chain.start
}

#[inline(always)]
fn next_index(plan: &Plan, _chain: Chain, index: u32, label: Label, is_taken: bool) -> u32
    requires {
        (index + 1 < 2 ^ 32)
        × (is_taken ≡ true
            → (plan.now.first_label ≤ label)
              × (label - plan.now.first_label < length plan.now.landings))
    }
    ensures { result ≡ cond is_taken ((search_of plan.now _chain).landing label) (index + 1) }
{
    if is_taken {
        plan.landings.item(label - plan.first_label).1
    } else {
        index + 1
    }
}

#[inline(always)]
fn is_taken(plan: &Plan, chain: Chain, index: u32, number: u64) -> bool
    requires { IsChain plan.now chain × IsFormed plan.now chain index × (index < chain.len) }
    ensures { result ≡ leaps plan.now chain index number }
{
    let op = op_at(plan, chain, index);
    match op.kind {
        Kind::Jump => true,
        Kind::Branch => {
            let key = bits_of(op_at(plan, chain, op.b - chain.base)) & mask(chain.width);
            if op.x == ABOVE_OR_EQUAL {
                key <= number
            } else if op.x == EQUAL {
                number == key
            } else {
                number != key
            }
        }
        _ => false,
    }
}

/// Marks the labels that a number comes to if it is none of the keys so far.
fn find_stops(b: &Builder, plan: &Plan, chain: Chain, stops: &mut Table<u32>)
    requires { CanCheck b.now plan.now × CanRun plan.now chain × AreStops b.now plan.now stops.old }
    ensures { AreStops b.now plan.now stops.new }
{
    // A label alone goes nowhere.
    if chain.len < 2 {
        return;
    }
    let (mut position, last) = (chain.start, last_aimed_at(plan, chain));
    while position < b.position() && position <= last {
        note_stop(b, plan, chain, stops, position);
        let Some(next) = next_on_path(b, plan, chain, position) else {
            return;
        };
        position = next;
    }
}

/// The place of the last old label that the search jumps to. The path may go on through later chains.
fn last_aimed_at(plan: &Plan, chain: Chain) -> u32
    requires { IsChain plan.now chain × (length plan.now.places ≡ plan.now.first_label) }
{
    let mut last = 0;
    for index in 0..chain.len {
        let op = op_at(plan, chain, index);
        if matches!(op.kind, Kind::Jump | Kind::Branch) && op.c < plan.first_label {
            last = last.max(plan.places.item(op.c));
        }
    }
    last
}

fn note_stop(b: &Builder, plan: &Plan, chain: Chain, stops: &mut Table<u32>, position: u32)
    requires {
        (CanCheck b.now plan.now × IsChain plan.now chain)
        × AreStops b.now plan.now stops.old
        × IsOnPath (search_of plan.now chain) (program_of b.now) position
        × (position < length b.now.ops)
    }
    ensures { AreStops b.now plan.now stops.new }
{
    let op = b.at(position);
    if op.kind == Kind::Label && plan.places.item(op.c) == position {
        stops.put(op.c, chain.start);
    }
}

fn next_on_path(b: &Builder, plan: &Plan, chain: Chain, position: u32) -> Option<u32>
    requires { CanCheck b.now plan.now × CanRun plan.now chain × (position < length b.now.ops) }
    ensures {
        IsOnPath (search_of plan.now chain) (program_of b.now) position
        → IfSome result (IsOnPath (search_of plan.now chain) (program_of b.now))
    }
{
    let op = b.at(position);
    if matches!(op.kind, Kind::Nothing | Kind::Constant | Kind::Label) {
        return Some(position + 1);
    }
    let key = key_tested(b, plan, chain, position)?;
    if exit(plan, chain, key) > position {
        return None;
    } else if op.x == EQUAL {
        return Some(position + 1);
    }
    let to = plan.places.item(op.c);
    if op.x != NOT_EQUAL || to <= position || to >= b.position() {
        return None;
    }
    let label = b.op(to);
    if label.kind == Kind::Label && label.c == op.c {
        Some(to)
    } else {
        None
    }
}

fn lead_to_stops(plan: &Plan, chain: Chain, stops: &Table<u32>) -> bool
    requires { IsChain plan.now chain × (length stops.now ≡ plan.now.first_label) }
    ensures {
        IsTrue result → (index : ℕ) → index < chain.len → LeadsToStop plan.now chain stops.now index
    }
{
    for index in 0..chain.len {
        if !leads_to_stop(plan, chain, stops, index) {
            return false;
        }
    }
    true
}

fn leads_to_stop(plan: &Plan, chain: Chain, stops: &Table<u32>, index: u32) -> bool
    requires {
        IsChain plan.now chain × (length stops.now ≡ plan.now.first_label) × (index < chain.len)
    }
    ensures { IsTrue result → LeadsToStop plan.now chain stops.now index }
{
    let op = op_at(plan, chain, index);
    !matches!(op.kind, Kind::Jump | Kind::Branch)
        || op.c >= plan.first_label
        || stops.item(op.c) == chain.start
}
