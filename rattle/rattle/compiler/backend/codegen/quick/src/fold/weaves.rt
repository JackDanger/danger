// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A vector that is put together from the bytes of one or two others.

ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.flat.specs.Passes.Weaving use ByteFrom, HasBytes, IsOrigin, Weaves, weave_of };
ghost { from Rattle.flat_ir.specs.Program use is_weave, woven_from };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::cells::is_on_half;
use crate::fold::origins::moves_down;
use flat_ir::*;

const MOST_STEPS: u32 = 16;

/// A byte of a vector or of a word.
#[derive(Clone, Copy)]
pub struct Origin {
    source: Value,
    is_word: bool,
    place: u8,
}

/// One that gives what `op` does, which may be `op`.
pub fn or_woven(b: &Builder, op: Op) -> Op
    requires { IsIndexed b.now × ValueExists b.now op.a × ValueExists b.now op.b }
    ensures meaning { (result ≡ op) ⊎ Weaves (program_of b.now) op result }
    ensures exists {
        (result.kind ≡ op.kind) × ValueExists b.now result.a × ValueExists b.now result.b
    }
{
    let inner = b.at(op.a);
    if !is_on_half(op, Kind::SetLane, 1) || !is_on_half(inner, Kind::SetLane, 0) {
        return op;
    } else if !is_made(b, inner.b) && !is_made(b, op.b) {
        return op;
    }
    let first = origin(b, inner.b, 0);
    let size = run_from(b, inner.b, first);
    let second = origin(b, if size < 8 { inner.b } else { op.b }, size % 8);
    let turns = weave(first.place / 8, size as u32, first, second);
    if has_bytes(b, inner.b, op.b, turns) {
        return turns;
    }
    let fours = weave(WEAVE_FOURS, order(b, inner.b, op.b, first), first, first);
    if has_bytes(b, inner.b, op.b, fours) {
        fours
    } else {
        op
    }
}

fn is_made(b: &Builder, word: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now word }
{
    matches!(b.at(word).kind, Kind::Insert | Kind::GetLane)
}

/// How many bytes seem to follow each other.
fn run_from(b: &Builder, word: Value, first: Origin) -> u8
    requires { IsIndexed b.now × ValueExists b.now word }
    ensures { (result ≡ 1) ⊎ (result ≡ 2) ⊎ (result ≡ 4) ⊎ (result ≡ 8) }
{
    if !follows(b, word, first, 1) {
        1
    } else if !follows(b, word, first, 2) {
        2
    } else if !follows(b, word, first, 4) {
        4
    } else {
        8
    }
}

fn follows(b: &Builder, word: Value, first: Origin, at: u8) -> bool
    requires { IsIndexed b.now × ValueExists b.now word × (at < 8) }
{
    let next = origin(b, word, at);
    next.source == first.source && next.place == first.place.wrapping_add(at)
}

fn order(b: &Builder, low: Value, high: Value, first: Origin) -> u32
    requires { IsIndexed b.now × ValueExists b.now low × ValueExists b.now high }
    ensures { result < 256 }
{
    let (second, third, last) = (origin(b, low, 4), origin(b, high, 0), origin(b, high, 4));
    lane(first) + 4 * lane(second) + 16 * lane(third) + 64 * lane(last)
}

#[total]
fn lane(it: Origin) -> u32
    ensures { result < 4 }
{
    (it.place / 4 % 4) as u32
}

fn weave(form: u8, d: u32, first: Origin, second: Origin) -> Op
    requires { form < 4 }
    ensures { result ≡ weave_of form d first second }
{
    let x = form + FIRST_IS_WORD * first.is_word as u8 + SECOND_IS_WORD * second.is_word as u8;
    Op {
        d,
        ..op(Kind::SetLane, WOVEN, x, FLOAT, first.source, second.source)
    }
}

fn has_bytes(b: &Builder, low: Value, high: Value, woven: Op) -> bool
    requires {
        IsIndexed b.now
        × ValueExists b.now low
        × ValueExists b.now high
        × (is_weave woven ≡ true)
    }
    ensures { IsTrue result → HasBytes (program_of b.now) low high woven 16 }
{
    for index in 0..16 {
        let found = origin(b, if index < 8 { low } else { high }, index % 8);
        let from = taken_from(woven, index);
        let (source, is_word) = if from < 16 {
            (woven.a, woven.x / FIRST_IS_WORD % 2 == 1)
        } else {
            (woven.b, woven.x / SECOND_IS_WORD == 1)
        };
        if found.source != source || found.is_word != is_word || found.place as u32 != from % 16 {
            return false;
        }
    }
    true
}

fn taken_from(woven: Op, index: u8) -> u32
    requires { (is_weave woven ≡ true) × (index < 16) }
    ensures { result ≡ woven_from woven index }
{
    let (form, index) = ((woven.x % 4) as u32, index as u32);
    if form == WEAVE_FOURS as u32 {
        let lane = match index / 4 {
            0 => woven.d,
            1 => woven.d / 4,
            2 => woven.d / 16,
            _ => woven.d / 64,
        };
        return lane % 4 * 4 + index % 4;
    }
    let lane = index / woven.d;
    lane % 2 * 16 + form * 8 + lane / 2 * woven.d + index % woven.d
}

fn origin(b: &Builder, word: Value, at: u8) -> Origin
    requires { IsIndexed b.now × ValueExists b.now word × (at < 8) }
    ensures found { IsOrigin (program_of b.now) word at result }
    ensures exists { ValueExists b.now result.source × (result.place < 16) }
{
    let mut from = (word, at);
    'steps: for _ in 0..MOST_STEPS {
        let Some(next) = earlier(b, from) else {
            break;
        };
        from = next;
    }
    let last = b.at(from.0);
    if matches!(last.kind, Kind::GetLane) && last.width == 8 && last.x <= 1 {
        Origin {
            source: last.a,
            is_word: false,
            place: last.x * 8 + from.1,
        }
    } else {
        Origin {
            source: from.0,
            is_word: true,
            place: from.1,
        }
    }
}

#[inline(always)]
fn earlier(b: &Builder, from: (Value, u8)) -> Option<(Value, u8)>
    requires { IsIndexed b.now × ValueExists b.now from.0 × (from.1 < 8) }
    ensures found {
        IfSome result λ next.
          (value at : ℕ)
          → ByteFrom (program_of b.now) value at from.0 from.1
          → ByteFrom (program_of b.now) value at next.0 next.1
    }
    ensures exists { IfSome result λ next. ValueExists b.now next.0 × (next.1 < 8) }
{
    let (word, at) = from;
    let op = b.at(word);
    let (start, end) = (op.x as u32, op.x as u32 + op.width as u32);
    if matches!(op.kind, Kind::Insert) {
        if start <= at as u32 && (at as u32) < end {
            Some((op.b, at - op.x))
        } else {
            Some((op.a, at))
        }
    } else if matches!(op.kind, Kind::Extend) && at < op.width {
        Some((op.a, at))
    } else if moves_down(op) && at as u32 + op.d / 8 < 8 {
        Some((op.a, at + byte(op.d / 8)))
    } else {
        None
    }
}
