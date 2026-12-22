// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Runs a span for one order of its pair, with constants alone.

ghost { from Rattle.flat.specs.Deciding use CanRun, EndsAs, Fits, IsUnderway, text_of };
ghost {
  from Rattle.flat.specs.Passes.Tracing use
    Answers, Computes, Does, IsFloatConstant, IsLike, IsWord, bits_of, cells_of, gives_word, held
};
ghost { from Rattle.flat.types use improve-decide-orders-Order as Orders };
ghost { from Rattle.flat_ir.specs.Program use is_label };
ghost { from RattleLemmas.Options use IfSome, MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from std.Option use none, some };

use super::orders::*;
use crate::builder::Builder;
use crate::fold::arithmetic::{folded, shifted};
use crate::fold::widened;
use crate::table::Table;
use flat_ir::*;

/// The function up to `start`, and then `len` operations of `ops`, from `offset` on.
#[derive(Clone, Copy)]
pub struct Span<'a> {
    pub b: &'a Builder,
    pub ops: &'a Table<Op>,
    pub offset: u32,
    pub start: u32,
    pub len: u32,
    pub pair: Pair,
}

impl<'a> Span<'a> {
    #[inline(always)]
    pub fn op(&self, position: u32) -> Op
        requires { Fits self.now × (position < self.now.start + self.now.len) }
        ensures { result ≡ (text_of self.now).op position }
    {
        if position < self.start {
            self.b.op(position)
        } else {
            self.ops.item(self.offset + (position - self.start))
        }
    }

    #[inline(always)]
    pub fn end(&self) -> u32
        requires { Fits self.now }
        ensures { result ≡ self.now.start + self.now.len }
    {
        self.start + self.len
    }
}

/// Leaves a cell for each operation up to the last that ran.
pub fn follow(span: &Span<'_>, order: Order, cells: &mut Table<Cell>) -> End
    requires { CanRun span.now }
    ensures ends { EndsAs span.now order cells.new result }
    ensures size { length cells.new ≤ span.now.len }
{
    cells.clear();
    'steps: while cells.len() < span.len {
        match effect(span, order, cells) {
            Effect::Gives(cell) => {
                cells.push(cell);
            }
            Effect::Jumps(label) => {
                let landing = landing(span, label, cells.len() + 1);
                if landing == span.len {
                    return End::Leaves(label);
                }
                cells.grow(landing, Cell::Empty);
            }
            Effect::Unknown => return End::Stops(cells.len()),
        }
    }
    End::Falls
}

/// How far from the start the label is, or the length if it isn't ahead.
fn landing(span: &Span<'_>, label: Label, from: u32) -> u32
    requires { Fits span.now × (from ≤ span.now.len) }
    ensures {
        (result ≡ span.now.len)
        ⊎ ((from ≤ result)
            × (result < span.now.len)
            × (is_label label ((text_of span.now).op (span.now.start + result)) ≡ true))
    }
{
    for index in from..span.len {
        let op = span.op(span.start + index);
        if op.kind == Kind::Label && op.c == label {
            return index;
        }
    }
    span.len
}

fn effect(span: &Span<'_>, order: Order, cells: &Table<Cell>) -> Effect
    requires { IsUnderway span.now cells.now }
    ensures { Does (text_of span.now) order (length cells.now) (cells_of cells.now) result }
{
    let op = span.op(span.start + cells.len());
    match op.kind {
        Kind::Nothing | Kind::Constant | Kind::Label => Effect::Gives(Cell::Empty),
        Kind::Jump => Effect::Jumps(op.c),
        Kind::Branch => match test(span, order, cells, op) {
            Some(true) => Effect::Jumps(op.c),
            Some(false) => Effect::Gives(Cell::Empty),
            None => Effect::Unknown,
        },
        Kind::Set if span.b.entry(op.c).is_float => Effect::Unknown,
        Kind::Set => match word(span, cells, op.a) {
            Some(bits) => Effect::Gives(Cell::Word(bits)),
            None => Effect::Unknown,
        },
        Kind::ToFloat if is_float_constant(span, op) => Effect::Gives(Cell::Float),
        _ => match result_of(span, order, cells, op) {
            Some(bits) if op.class <= 8 && bits <= mask(op.class) => Effect::Gives(Cell::Word(
                bits,
            )),
            _ => Effect::Unknown,
        },
    }
}

fn result_of(span: &Span<'_>, order: Order, cells: &Table<Cell>, op: Op) -> Option<u64>
    requires {
        IsUnderway span.now cells.now
        × (op ≡ (text_of span.now).op (span.now.start + length cells.now))
    }
    ensures meaning {
        IfSome result (Computes (text_of span.now) order (length cells.now) (cells_of cells.now) op)
    }
    ensures kind { IfSome result λ _. gives_word op.kind ≡ true }
{
    match op.kind {
        Kind::Compare => Some(test(span, order, cells, op)? as u64),
        Kind::Get if op.class == 8 && !span.b.entry(op.c).is_float => held(span, cells, op.c),
        Kind::Extend if op.x == 0 && matches!(op.width, 1 | 2 | 4) => {
            Some(word(span, cells, op.a)? & mask(op.width))
        }
        Kind::Address if op.b == ANY && op.x <= 3 => {
            Some(word(span, cells, op.a)?.wrapping_add(widened(op.d)))
        }
        _ if matches!(op.width, 4 | 8) => arithmetic(span, cells, op),
        _ => None,
    }
}

fn arithmetic(span: &Span<'_>, cells: &Table<Cell>, op: Op) -> Option<u64>
    requires {
        IsUnderway span.now cells.now
        × (op ≡ (text_of span.now).op (span.now.start + length cells.now))
        × ((op.width ≡ 4) ⊎ (op.width ≡ 8))
    }
    ensures meaning {
        (order : Orders)
        → IfSome result
            (Computes (text_of span.now) order (length cells.now) (cells_of cells.now) op)
    }
    ensures kind { IfSome result λ _. gives_word op.kind ≡ true }
{
    match op.kind {
        Kind::Alu if matches!(op.x, ADD | OR | AND | SUB | XOR) => {
            let (x, y) = (word(span, cells, op.a)?, word(span, cells, op.b)?);
            Some(folded(op.x, op.width, x, y))
        }
        Kind::Multiply => {
            let (x, y) = (word(span, cells, op.a)?, word(span, cells, op.b)?);
            Some(x.wrapping_mul(y) & mask(op.width))
        }
        Kind::Shift if op.x == SHL && op.b == ANY && op.d < 8 * op.width as u32 => {
            Some(shifted(SHL, op.width, word(span, cells, op.a)?, byte(op.d)))
        }
        _ => None,
    }
}

/// What the run has last set the variable to.
pub fn held(span: &Span<'_>, cells: &Table<Cell>, variable: Variable) -> Option<u64>
    requires { Fits span.now × (length cells.now ≤ span.now.len) }
    ensures {
        let found = held (text_of span.now) (cells_of cells.now) variable in
        MatchOption result (found ≡ none) λ bits. found ≡ some bits
    }
{
    let mut index = cells.len();
    while index > 0 {
        index -= 1;
        if let Cell::Word(bits) = cells.item(index) {
            let op = span.op(span.start + index);
            if op.kind == Kind::Set && op.c == variable {
                return Some(bits);
            }
        }
    }
    None
}

#[inline(always)]
pub fn bits_of(op: Op) -> u64
    ensures { result ≡ bits_of op }
{
    (op.d as u64) << 32 | op.c as u64
}

/// The word of a constant, or of a value that the run has computed.
#[inline(always)]
fn word(span: &Span<'_>, cells: &Table<Cell>, value: Value) -> Option<u64>
    requires { IsUnderway span.now cells.now × (value < span.now.start + length cells.now) }
    ensures meaning {
        (order : Orders)
        → IfSome result
            (IsWord (text_of span.now) order (length cells.now) (cells_of cells.now) value)
    }
    ensures exists { IfSome result λ _. 0 < value }
{
    let op = span.op(value);
    if value == ANY || op.class > 8 {
        return None;
    } else if op.kind == Kind::Constant {
        return Some(bits_of(op));
    } else if value < span.start || op.kind == Kind::Set {
        return None;
    }
    match cells.item(value - span.start) {
        Cell::Word(bits) => Some(bits),
        _ => None,
    }
}

#[inline(always)]
fn is_float_constant(span: &Span<'_>, op: Op) -> bool
    requires { Fits span.now × (op.a < span.now.start + span.now.len) }
    ensures { IsTrue result → IsFloatConstant (text_of span.now) op }
{
    let source = span.op(op.a);
    op.kind == Kind::ToFloat
        && op.class == FLOAT
        && matches!(op.width, 4 | 8)
        && op.a != ANY
        && source.kind == Kind::Constant
        && source.class <= 8
}

fn test(span: &Span<'_>, order: Order, cells: &Table<Cell>, op: Op) -> Option<bool>
    requires {
        IsUnderway span.now cells.now
        × (op ≡ (text_of span.now).op (span.now.start + length cells.now))
    }
    ensures {
        IfSome result (Answers (text_of span.now) order (length cells.now) (cells_of cells.now) op)
    }
{
    let pair = span.pair;
    if let (Some(x), Some(y)) = (word(span, cells, op.a), word(span, cells, op.b)) {
        if !matches!(op.width, 1 | 2 | 4 | 8) {
            return None;
        }
        let order = order_of(x & mask(op.width), y & mask(op.width));
        return answer(Family::Unsigned, order, op.x);
    } else if op.width != pair.width {
        return None;
    }
    if is_like(span, cells, op.a, pair.left) && is_like(span, cells, op.b, pair.right) {
        answer(pair.family, order, op.x)
    } else if is_like(span, cells, op.a, pair.right) && is_like(span, cells, op.b, pair.left) {
        answer(pair.family, swapped(order), op.x)
    } else {
        None
    }
}

/// Whether a value is this one of the pair, or a constant like it.
fn is_like(span: &Span<'_>, cells: &Table<Cell>, value: Value, own: Value) -> bool
    requires {
        IsUnderway span.now cells.now
        × (value < span.now.start + length cells.now)
        × ((own ≡ span.now.pair.left) ⊎ (own ≡ span.now.pair.right))
    }
    ensures {
        IsTrue result
        → (order : Orders)
        → IsLike (text_of span.now) order (length cells.now) (cells_of cells.now) value own
    }
{
    if value == own {
        return true;
    }
    let (op, other) = (span.op(value), span.op(own));
    if op.class != FLOAT {
        return match (word(span, cells, value), word(span, cells, own)) {
            (Some(x), Some(y)) => x == y,
            _ => false,
        };
    }
    if value < span.start || !is_float_constant(span, op) || !is_float_constant(span, other) {
        return false;
    }
    let (source, own_source) = (span.op(op.a), span.op(other.a));
    matches!(cells.item(value - span.start), Cell::Float)
        && op.width == other.width
        && source.c == own_source.c
        && source.d == own_source.d
}
