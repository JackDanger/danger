// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Edits of a draft's statements that keep them nested.

ghost {
  from Rattle.elaborate.specs.Internal.Balance use
    IsFrom, IsPair, Nests, OpensPlainly, StillNests, between
};
ghost { from native.List use get_elem? as slice_get, length as vec_len };

use crate::draft::balance::{mark, pass};
use crate::op::{Name, Op};
use base::Span;
use stack::Stack;

type Entry = (Op, Span, Name);

/// Replaces whole statements with others.
pub(super) fn splice(ops: &mut Vec<Entry>, start: usize, end: usize, more: &[Entry])
    requires range { (start ≤ end) × (end ≤ vec_len ops.old) }
    requires whole { Nests (between ops.old start end) [] × Nests more.now [] }
    ensures nests { StillNests ops.old ops.new }
    ensures from { IsFrom ops.new ops.old more.now }
    ensures count { vec_len ops.new + end ≡ vec_len ops.old + start + length more.now }
{
    let later = ops.split_at(end).1.to_vec();
    ops.truncate(start);
    ops.extend_from_slice(more);
    ops.extend_from_slice(&later);
}

fn part(ops: &[Entry], start: usize, end: usize) -> &[Entry]
    requires { (start ≤ end) × (end ≤ length ops.now) }
    ensures value { result.now ≡ between ops.now start end }
    ensures from { IsFrom result.now ops.now [] }
    ensures count { length result.now + start ≡ end }
{
    ops.split_at(end).0.split_at(start).1
}

/// Where the whole statements from `start` on end, at `limit` or before.
fn whole_until(ops: &[Entry], start: usize, limit: usize) -> usize
    requires { (start ≤ limit) × (limit ≤ length ops.now) }
    ensures range { (start ≤ result) × (result ≤ limit) }
    ensures whole { Nests (between ops.now start result) [] }
{
    let (mut around, mut position, mut end) = (Stack::new(), start, start);
    while position < limit && pass(&mut around, mark(entry(ops, position).0)) {
        position += 1;
        if around.is_empty() {
            end = position;
        }
    }
    end
}

fn entry(ops: &[Entry], position: usize) -> Entry
    requires { position < length ops.now }
    ensures { slice_get ops.now position ≡ Some result }
{
    ops[position]
}

/// The position of the close of a statement without arms.
pub(super) fn close_of(ops: &[Entry], start: usize) -> usize
    requires nests { Nests ops.now [] }
    requires opens { OpensPlainly ops.now start }
    ensures range { (start < result) × (result < length ops.now) }
    ensures inner { Nests (between ops.now (start + 1) result) [] }
    ensures whole { Nests (between ops.now start (result + 1)) [] }
{
    let (mut around, mut position) = (Stack::new(), start + 1);
    while pass(&mut around, mark(entry(ops, position).0)) {
        position += 1;
    }
    position
}

/// Replaces a statement without arms by what is in it.
pub(super) fn unwrap(ops: &mut Vec<Entry>, start: usize)
    requires nests { Nests ops.old [] }
    requires opens { OpensPlainly ops.old start }
    ensures nests { StillNests ops.old ops.new }
    ensures from { IsFrom ops.new ops.old [] }
    ensures count { (vec_len ops.new + 2 ≡ vec_len ops.old) × (start ≤ vec_len ops.new) }
{
    let end = close_of(ops, start);
    let inner = part(ops, start + 1, end).to_vec();
    splice(ops, start, end + 1, &inner);
}

/// Takes out the whole statements from `start` to `end`. The closes of others stay.
fn take_out(ops: &mut Vec<Entry>, start: usize, end: usize) -> Vec<Entry>
    requires { (start ≤ vec_len ops.old) × (end ≤ vec_len ops.old) }
    ensures nests { StillNests ops.old ops.new × Nests result [] }
    ensures from { IsFrom ops.new ops.old [] × IsFrom result ops.old [] }
    ensures count {
        (vec_len ops.new + vec_len result ≡ vec_len ops.old) × (start ≤ vec_len ops.new)
    }
{
    let (mut taken, mut position, mut limit) = (Vec::new(), start, end);
    while position < limit {
        let stop = whole_until(ops, position, limit);
        taken.extend_from_slice(part(ops, position, stop));
        splice(ops, position, stop, &[]);
        limit -= stop - position;
        position += 1;
    }
    taken
}

/// Puts a new statement around the whole ones from `start` to `end`, and gives the position after it.
/// The closes of others then follow it.
pub(super) fn wrap(
    ops: &mut Vec<Entry>,
    start: usize,
    end: usize,
    first: Entry,
    last: Entry,
) -> usize
    requires range { (start ≤ vec_len ops.old) × (end ≤ vec_len ops.old) }
    requires pair { IsPair first.0 last.0 }
    ensures nests { StillNests ops.old ops.new }
    ensures from { IsFrom ops.new ops.old (first ∷ last ∷ []) }
    ensures count { (vec_len ops.new ≡ vec_len ops.old + 2) × (result ≤ vec_len ops.new) }
{
    let inner = take_out(ops, start, end);
    let mut whole = Vec::new();
    whole.push(first);
    whole.extend_from_slice(&inner);
    whole.push(last);
    splice(ops, start, start, &whole);
    start + whole.len()
}
