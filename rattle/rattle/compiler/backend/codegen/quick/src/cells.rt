// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bytes that are kept in variables.

ghost {
  from Rattle.flat.specs.Cells use
    AreCut, AreFloats, AreListed, ClearsCells, IsAccess, IsFew, IsJoined, IsOnHalf, IsPair,
    IsVector, JoinsCells, MayPeek, Peeks, ReadsCells, ReadsPart, ReadsVector, SplitsCells,
    WritesCells, WritesVector, cells_of
};
ghost { from Rattle.flat.specs.Open use Gets };
ghost {
  from Rattle.flat.specs.Internal.Existing use
    GivesExisting, IsIndexed, StaysIndexed, ValueExists, VariableExists
};
ghost {
  from Rattle.flat.specs.Internal.Fine use
    AreFine, IsPart, IsSide, IsStorable, IsWide, KeepsWords, Makes, Refines
};
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Pieces use
    IsPiece, KeepsLowBytes, PutsIn, ReadsVariable, TakesPart, WritesPiece
};
ghost { from Rattle.flat.specs.View use program_of };
ghost { from Rattle.limits.specs.TheConstants use MAX_FLAT_PROMOTED_BYTES };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::builder::Builder;
use crate::fold::{bytes, vectors};
use flat_ir::*;

/// Each variable has one word, or a half of one, or else each has a vector.
#[derive(Clone, Copy)]
pub struct Cells {
    pub first: Variable,
    pub size: u32,
    /// A bit for each word that has two variables.
    pub halved: u32,
    pub are_vectors: bool,
}

/// The bytes of an access that one variable has.
#[derive(Clone, Copy)]
struct Piece {
    variable: Variable,
    size: u8,
    start: u8,
    taken: u8,
}

impl Cells {
    /// The variable with this byte, and its width.
    #[inline(always)]
    pub fn find(self, offset: u32) -> (Variable, u8)
        requires { IsFew self × (offset < self.size) }
        ensures { result ≡ ((cells_of self).variable offset, (cells_of self).width offset) }
    {
        let word = offset / 8;
        if self.halved == 0 {
            return (self.first + word, 8);
        }
        let first = self.first + word + (self.halved & (bit(word) - 1)).count_ones();
        if !has(self.halved, word) {
            (first, 8)
        } else {
            (first + offset / 4 % 2, 4)
        }
    }

    #[inline(always)]
    fn piece(self, offset: u32, width: u8, done: u8) -> Piece
        requires { IsAccess self offset width × (done < width) }
        ensures { IsPiece (cells_of self) offset width done result }
    {
        let (variable, size) = self.find(offset + done as u32);
        let start = (byte(offset) + done) & (size - 1);
        let taken = (size - start).min(width - done);
        Piece {
            variable,
            size,
            start,
            taken,
        }
    }
}

#[inline(always)]
fn read_variable(b: &mut Builder, variable: Variable, size: u8) -> Value
    requires { IsIndexed b.old × VariableExists b.old variable }
    ensures meaning { (cells : _) → ReadsVariable b.old b.new cells variable size result }
    ensures fine {
        AreFine b.old
        → IsWide size × (variable < length b.old.variables)
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let whole = b.get(variable);
    bytes::to_word(b, whole, size)
}

/// Up to eight bytes, extended as in `extract`.
pub fn read_cells(b: &mut Builder, cells: Cells, offset: u32, width: u8, is_signed: bool) -> Value
    requires { IsIndexed b.old × IsAccess cells offset width × AreListed b.old cells }
    ensures meaning { ReadsCells b.old b.new cells offset width is_signed result }
    ensures fine {
        AreFine b.old
        → IsAccess cells offset width
        → AreListed b.old cells
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let (mut word, mut done) = (ANY, 0u8);
    for _round in 0..3u32 {
        let it = cells.piece(offset, width, done);
        let whole = read_variable(b, it.variable, it.size);
        if it.taken == width {
            if width == 8 {
                return whole;
            }
            return bytes::extract(b, whole, it.start, width, is_signed);
        }
        let part = bytes::extract(b, whole, it.start, it.taken, false);
        word = bytes::insert(b, word, done, it.taken, part, true);
        done += it.taken;
        if done == width {
            return bytes::extend(b, word, width, is_signed);
        }
    }
    unreachable!()
}

/// Whether the bit for these four bytes is set.
#[inline(always)]
pub fn has_place(places: u64, place: u32) -> bool {
    places >> (place % 64) & 1 == 1
}

/// Whether it loads from one half of what is likely to be a vector.
#[inline(always)]
pub fn may_peek(op: Op, room: Room, offset: u32) -> bool
    ensures { IsTrue result → Peeks op offset }
{
    matches!(op.kind, Kind::Load) && room.align >= 16 && offset % 8 + op.width as u32 <= 8
}

/// The same as `read_cells`, of words or of vectors.
pub fn read_part(b: &mut Builder, cells: Cells, offset: u32, width: u8, is_signed: bool) -> Value
    requires { IsIndexed b.old × IsAccess cells offset width × AreListed b.old cells }
    ensures meaning { ReadsPart b.old b.new cells offset width is_signed result }
    ensures fine {
        AreFine b.old
        → IsAccess cells offset width × MayPeek b.old cells offset width
        → AreListed b.old cells
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if !cells.are_vectors {
        return read_cells(b, cells, offset, width, is_signed);
    }
    let whole = get_vector(b, cells, offset);
    let half = vectors::get_lane(b, 8, byte(offset / 8 % 2), whole);
    bytes::extract(b, half, byte(offset % 8), width, is_signed)
}

#[inline(always)]
fn get_vector(b: &mut Builder, cells: Cells, offset: u32) -> Value
    requires { IsIndexed b.old × (IsFew cells × (offset < cells.size)) × AreListed b.old cells }
    ensures meaning { Gets b.old b.new (cells.first + offset / 16) result false }
    ensures fine { AreFine b.old → AreFloats b.old cells → Makes b.old b.new true result }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.get(cells.first.wrapping_add(offset / 16))
}

pub fn write_cells(b: &mut Builder, cells: Cells, offset: u32, width: u8, value: Value)
    requires {
        IsIndexed b.old
        × ValueExists b.old value
        × IsAccess cells offset width
        × AreListed b.old cells
    }
    ensures meaning { WritesCells b.old b.new cells offset width value }
    ensures fine {
        AreFine b.old
        → IsAccess cells offset width × IsStorable b.old width value
        → AreListed b.old cells
        → Refines b.old b.new
    }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { KeepsFlow b.old b.new }
{
    let (word, mut done) = (bytes::to_word(b, value, width), 0u8);
    for _round in 0..3u32 {
        let it = cells.piece(offset, width, done);
        write_piece(b, cells, offset, width, done, word, it);
        done += it.taken;
        if done == width {
            return;
        }
    }
    unreachable!()
}

#[inline(always)]
fn write_piece(
    b: &mut Builder,
    cells: Cells,
    offset: u32,
    width: u8,
    done: u8,
    word: Value,
    it: Piece,
)
    requires exist { IsIndexed b.old × ValueExists b.old word × VariableExists b.old it.variable }
    requires fits { (offset ≤ MAX_FLAT_PROMOTED_BYTES) × IsPart done it.taken × (it.start + it.taken ≤ 8) }
    ensures meaning { WritesPiece b.old b.new (cells_of cells) offset width done word it }
    ensures fine {
        AreFine b.old
        → IsSide b.old false word × IsPart done it.taken × IsPart it.start it.taken × IsWide it.size
        → it.variable < length b.old.variables
        → Refines b.old b.new
    }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { KeepsFlow b.old b.new }
{
    let part = part_of(b, word, width, done, it.taken);
    let end = offset + (done + it.taken) as u32;
    let whole = put_in(b, it, part, is_top(it, end, cells.size));
    let new = on_its_side(b, it.variable, whole, it.size);
    b.set(it.variable, new, false);
}

#[inline(always)]
fn part_of(b: &mut Builder, word: Value, width: u8, done: u8, taken: u8) -> Value
    requires exist { IsIndexed b.old × ValueExists b.old word }
    requires part { done < 8 }
    ensures meaning { (cells : _) → TakesPart b.old b.new cells word done taken result }
    ensures fine {
        AreFine b.old → IsSide b.old false word × IsPart done taken → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if done == 0 && taken == width {
        word
    } else {
        bytes::extract(b, word, done, taken, false)
    }
}

/// Whether the variable has no byte of the object above the piece.
#[inline(always)]
fn is_top(it: Piece, end: u32, size: u32) -> bool
    requires { it.start + it.taken ≤ 8 }
    ensures { IsTrue result → (it.start + it.taken ≡ it.size) ⊎ (size ≤ end) }
{
    it.start + it.taken == it.size || end >= size
}

#[inline(always)]
fn put_in(b: &mut Builder, it: Piece, part: Value, is_top: bool) -> Value
    requires exist { IsIndexed b.old × ValueExists b.old part × VariableExists b.old it.variable }
    requires part { it.start + it.taken ≤ 8 }
    ensures meaning { (cells : _) → PutsIn b.old b.new cells it part is_top result }
    ensures fine {
        AreFine b.old
        → IsSide b.old false part × IsPart it.start it.taken × IsWide it.size
        → it.variable < length b.old.variables
        → Makes b.old b.new false result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if it.taken >= it.size {
        return part;
    } else if it.start == 0 && is_top {
        return bytes::insert(b, ANY, it.start, it.taken, part, is_top);
    }
    let old = read_variable(b, it.variable, it.size);
    bytes::insert(b, old, it.start, it.taken, part, is_top)
}

#[inline(always)]
fn on_its_side(b: &mut Builder, variable: Variable, word: Value, size: u8) -> Value
    requires { IsIndexed b.old × ValueExists b.old word × VariableExists b.old variable }
    ensures meaning { (cells : _) → KeepsLowBytes b.old b.new cells word size result }
    ensures fine {
        AreFine b.old
        → IsSide b.old false word × IsWide size
        → Makes b.old b.new ((program_of b.new).is_float variable) result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    if b.known(variable).is_float {
        bytes::to_float(b, word, size)
    } else {
        word
    }
}

pub fn read_vector(b: &mut Builder, cells: Cells, offset: u32) -> Value
    requires { IsIndexed b.old × IsVector cells offset × AreListed b.old cells }
    ensures meaning { ReadsVector b.old b.new cells offset result }
    ensures fine {
        AreFine b.old
        → IsVector cells offset
        → AreListed b.old cells × AreFloats b.old cells
        → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    b.get(cells.first.wrapping_add(offset / 16))
}

pub fn write_vector(b: &mut Builder, cells: Cells, offset: u32, value: Value)
    requires {
        IsIndexed b.old × ValueExists b.old value × IsVector cells offset × AreListed b.old cells
    }
    ensures meaning { WritesVector b.old b.new cells offset value }
    ensures fine {
        AreFine b.old
        → IsVector cells offset × IsSide b.old true value
        → AreListed b.old cells × AreFloats b.old cells
        → Refines b.old b.new
    }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { KeepsFlow b.old b.new }
{
    b.set(cells.first.wrapping_add(offset / 16), value, false);
}

/// A vector of bytes that are kept as words.
pub fn join_cells(b: &mut Builder, cells: Cells, offset: u32) -> Value
    requires { IsIndexed b.old × IsPair cells offset × AreListed b.old cells }
    ensures meaning { JoinsCells b.old b.new cells offset result }
    ensures fine {
        AreFine b.old → IsPair cells offset → AreListed b.old cells → Makes b.old b.new true result
    }
    ensures exists { GivesExisting b.old b.new result }
    ensures flows { KeepsFlow b.old b.new }
{
    let low = read_cells(b, cells, offset, 8, false);
    let high = read_cells(b, cells, offset + 8, 8, false);
    if are_cut(b, low, high) {
        return b.at(low).a;
    }
    let half = vectors::set_lane(b, 8, 0, ANY, low);
    vectors::set_lane(b, 8, 1, half, high)
}

pub fn split_cells(b: &mut Builder, cells: Cells, offset: u32, value: Value)
    requires {
        IsIndexed b.old × ValueExists b.old value × IsPair cells offset × AreListed b.old cells
    }
    ensures meaning { SplitsCells b.old b.new cells offset value }
    ensures fine {
        AreFine b.old
        → IsPair cells offset × IsSide b.old true value
        → AreListed b.old cells
        → Refines b.old b.new
    }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { KeepsFlow b.old b.new }
{
    if is_joined(b, value) {
        let whole = b.at(value);
        let low = b.at(whole.a).b;
        write_cells(b, cells, offset, 8, low);
        write_cells(b, cells, offset + 8, 8, whole.b);
        return;
    }
    let low = vectors::get_lane(b, 8, 0, value);
    let high = vectors::get_lane(b, 8, 1, value);
    write_cells(b, cells, offset, 8, low);
    write_cells(b, cells, offset + 8, 8, high);
}

/// Whether the words are the halves of one vector.
fn are_cut(b: &Builder, low: Value, high: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now low × ValueExists b.now high }
    ensures { IsTrue result → AreCut b.now low high }
{
    let (low, high) = (b.at(low), b.at(high));
    is_on_half(low, Kind::GetLane, 0) && is_on_half(high, Kind::GetLane, 1) && low.a == high.a
}

/// Whether the vector was put together from two words.
fn is_joined(b: &Builder, vector: Value) -> bool
    requires { IsIndexed b.now × ValueExists b.now vector }
    ensures { IsTrue result → IsJoined b.now vector }
{
    let whole = b.at(vector);
    is_on_half(whole, Kind::SetLane, 1) && is_on_half(b.at(whole.a), Kind::SetLane, 0)
}

#[inline(always)]
pub fn is_on_half(op: Op, kind: Kind, half: u8) -> bool
    ensures { IsTrue result → IsOnHalf op kind half }
{
    op.kind == kind && op.width == 8 && op.x == half
}

/// Nothing is known of the bytes after this.
pub fn clear_cells(b: &mut Builder, cells: Cells)
    requires { IsIndexed b.old × IsFew cells × AreListed b.old cells }
    ensures meaning { ClearsCells b.old b.new cells }
    ensures fine { AreFine b.old → IsFew cells × AreListed b.old cells → Refines b.old b.new }
    ensures silent { KeepsWords b.old b.new × (b.new.is_reached ≡ b.old.is_reached) }
    ensures exists { StaysIndexed b.old b.new }
    ensures flows { KeepsFlow b.old b.new }
{
    let count = cells.size.div_ceil(8) + cells.halved.count_ones();
    for index in 0..count {
        b.set(cells.first + index, ANY, false);
    }
}
