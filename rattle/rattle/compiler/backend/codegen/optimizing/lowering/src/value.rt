// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values as ranges of bytes, wherever those are kept.

ghost { from Rattle.mid.specs.Meaning use operand };
ghost { from Rattle.mid.types use Base, Index, Operand as Word };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Grows, Has, HasAddress, HasAnyWord, HasEachPart, HasPiece, HasRun, HasValue, HasWords,
    IsAssignable, IsSound, Makes, MakesAddress, MakesLong, MakesRegister, MakesValue, largest_value
};
ghost {
  from Rattle.to_mid.specs.Internal.Gathering use
    Adds, CopiesApart, CopiesMemory, Extracts, Fills, FillsPieces, Gathers, IsOverlap, IsSlice,
    IsSmall, ReadsMemory, ReadsPieces, WritesAll, WritesParts, in_registers, of_pieces, shifted_by
};
ghost { from Rattle.to_mid.specs.Internal.Locals use IsSpilledNear };
ghost {
  from Rattle.to_mid.specs.Internal.Moves use
    Assigns, AssignsApart, Joins, Reads, ReadsLong, ReadsWords, Spills, Stores, StoresApart,
    StoresWhole
};
ghost { from Rattle.to_mid.specs.Internal.Temporaries use Gives, count };
ghost { from Rattle.to_mid.types use value-Source as Source };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as slice_get };

use crate::builder::{Builder, Word, number, word};
use crate::operator::long::{Long, long};
use crate::place::address;
use crate::scalar::{bytes_in, low_bytes, widest};
use ids::{Class, Run};
use machine::Width;
use mid::{Addr, Base, BinOp, Index, Inst, Operand, Reg};
use o3_graph::{EMPTY, between};

/// A register with 1, 2, 4 or 8 of a value's bytes.
#[derive(Clone, Copy)]
pub struct Piece {
    pub offset: u32,
    pub size: u32,
    pub reg: Reg,
}

#[derive(Clone, Copy)]
pub enum Source {
    Bits(u64),
    /// A run of `Builder::pieces`. Bytes outside them are uninitialized.
    Pieces(Run),
    Memory(Addr),
}

/// `size` bytes of a source, from `start` on.
#[derive(Clone, Copy)]
pub struct Value {
    pub source: Source,
    pub start: u32,
    pub size: u32,
}

/// A value, and its offset in a larger one.
pub type Part = (u32, Value);

impl Value {
    pub fn new(source: Source, size: u32) -> Value
        ensures { result ≡ record { source = source; start = 0; size = size } }
    {
        Value {
            source,
            start: 0,
            size,
        }
    }

    pub fn uninit(size: u32) -> Value
        ensures { result ≡ of_pieces (record { first = 0; len = 0 }) 0 size }
    {
        Value::new(Source::Pieces(EMPTY), size)
    }

    pub fn slice(self, offset: u32, size: u32) -> Value
        requires { self.start + offset < 2 ^ 32 }
        ensures { IsSlice self offset size result }
    {
        Value {
            source: self.source,
            start: self.start + offset,
            size,
        }
    }
}

/// A size or an offset within a local.
pub(crate) fn as_size(bytes: u64) -> u32
    requires { bytes ≤ largest_value }
    ensures { result ≡ bytes }
{
    bytes as u32
}

/// The start and the size of what two ranges share.
fn overlap(start: u32, size: u32, other_start: u32, other_size: u32) -> (u32, u32)
    requires { (start + size < 2 ^ 32) × (other_start + other_size < 2 ^ 32) }
    ensures { IsOverlap start size other_start other_size result.0 result.1 }
{
    let first = start.max(other_start);
    let end = (start + size).min(other_start + other_size);
    (first, end.saturating_sub(first))
}

pub(crate) fn piece(out: &Builder, run: Run, index: u32) -> Piece
    requires { HasRun out.now run × (index < run.len) }
    ensures found { slice_get out.now.pieces (run.first + index) ≡ Some result }
    ensures small { IsSmall result }
    ensures exists { HasPiece out.now result }
{
    out.pieces[run.first as usize + index as usize]
}

/// A value whose bytes are those of these words, in order.
pub(crate) fn from_words(out: &mut Builder, words: &[Word], size: u32) -> Value
    requires {
        HasWords out.old words.now
        × IsSound out.old
        × (length words.now ≤ 7)
        × (size ≤ largest_value)
    }
    ensures value { Joins out.old out.new words.now size result }
    ensures whole { (result.start ≡ 0) × (result.size ≡ size) }
    ensures exists { MakesValue out.old out.new result }
{
    let first = out.pieces.len();
    let mut offset: u32 = 0;

    for &each in words {
        let reg = any_register(out, each);
        out.pieces.push(Piece {
            offset,
            size: 8,
            reg,
        });
        offset += 8;
    }
    Value::new(Source::Pieces(between(first, out.pieces.len())), size)
}

fn any_register(out: &mut Builder, value: Word) -> Reg
    requires { Has out.old value }
    ensures value { Gives out.old out.new (Word.Reg result) λ regs. operand regs value }
    ensures origin { (count out.old ≤ result.id) ⊎ (value ≡ Word.Reg result) }
    ensures lists { out.new.pieces ≡ out.old.pieces }
    ensures exists { MakesRegister out.old out.new result }
{
    match value {
        Operand::Reg { reg } => reg,
        Operand::Imm { .. } => out.copy(Class::Int, value),
    }
}

/// A value of up to eight bytes as a word. A load goes straight to a register of this class.
pub(crate) fn read(out: &mut Builder, value: Value, class: Class) -> Word
    requires { HasValue out.old value }
    ensures value { Reads out.old out.new value result }
    ensures exists { Makes out.old out.new result }
{
    match value.source {
        Source::Bits(_) if value.start >= 8 => number(0),
        Source::Bits(bits) => number(bits >> (value.start * 8) & low_bytes(value.size)),
        Source::Pieces(run) => read_pieces(out, run, value.start, value.size),
        Source::Memory(address) => {
            let start = address::advance(out, address, value.start as u64);
            read_memory(out, start, value.size, class)
        }
    }
}

pub(crate) fn read_long(out: &mut Builder, value: Value) -> Long
    requires { HasValue out.old value }
    ensures value { ReadsLong out.old out.new value result }
    ensures exists { MakesLong out.old out.new result }
{
    let low = read(out, value.slice(0, value.size.min(8)), Class::Int);
    if value.size <= 8 {
        return long(low, number(0));
    }
    let high = read(out, value.slice(8, value.size - 8), Class::Int);
    long(low, high)
}

/// The words from the value's start on, as many as `total`.
pub(crate) fn read_words(out: &mut Builder, value: Value, total: u32) -> Vec<Word>
    requires { HasValue out.old value × (total ≤ 7) }
    ensures value { ReadsWords out.old out.new value result × (length result ≡ total) }
    ensures exists { Grows out.old out.new × HasWords out.new result }
{
    let mut words = Vec::new();
    for index in 0..total {
        let start = value.size.min(8 * index);
        let part = value.slice(start, (value.size - start).min(8));
        words.push(read(out, part, Class::Int));
    }
    words
}

fn read_pieces(out: &mut Builder, run: Run, start: u32, size: u32) -> Word
    requires { HasRun out.old run × (start + size < 2 ^ 32) }
    ensures value { ReadsPieces out.old out.new run start size run.len (Some result) }
    ensures exists { Makes out.old out.new result }
{
    let mut joined = None;

    for index in 0..run.len {
        let piece = piece(out, run, index);
        let (first, count) = overlap(start, size, piece.offset, piece.size);
        if count > 0 {
            let bytes = bytes_of(out, piece, first - piece.offset, count);
            joined = Some(join(out, joined, first - start, bytes));
        }
    }
    joined.unwrap_or(number(0))
}

fn bytes_of(out: &mut Builder, piece: Piece, skipped: u32, count: u32) -> Word
    requires { HasPiece out.old piece × (skipped + count ≤ piece.size) }
    ensures value { Extracts out.old out.new piece skipped count result }
    ensures exists { Makes out.old out.new result }
{
    let shifted = shift_by_bytes(out, BinOp::Shr, word(piece.reg), skipped);

    if skipped + count == piece.size {
        shifted
    } else if bytes_in(widest(count)) == count {
        out.truncate(widest(count), shifted)
    } else {
        out.whole(BinOp::And, shifted, number(low_bytes(count)))
    }
}

fn shift_by_bytes(out: &mut Builder, op: BinOp, value: Word, bytes: u32) -> Word
    requires { Has out.old value }
    ensures value { Gives out.old out.new result λ regs. shifted_by op (operand regs value) bytes }
    ensures exists { Makes out.old out.new result }
{
    if bytes == 0 {
        value
    } else {
        out.whole(op, value, number(8 * bytes as u64))
    }
}

/// Adds bytes to a word, at an offset.
fn join(out: &mut Builder, joined: Option<Word>, offset: u32, bytes: Word) -> Word
    requires { Has out.old bytes × HasAnyWord out.old joined }
    ensures value { Adds out.old out.new joined offset bytes result }
    ensures exists { Makes out.old out.new result }
{
    let placed = shift_by_bytes(out, BinOp::Shl, bytes, offset);
    match joined {
        Some(others) => out.whole(BinOp::Or, others, placed),
        None => placed,
    }
}

fn read_memory(out: &mut Builder, start: Addr, size: u32, class: Class) -> Word
    requires { HasAddress out.old start }
    ensures value { ReadsMemory out.old out.new start size size (Some result) }
    ensures exists { Makes out.old out.new result }
{
    if size == 4 || size == 8 {
        return out.load(class, widest(size), start);
    }

    let mut joined = None;
    let mut done: u32 = 0;
    while done < size {
        let width = widest(size - done);
        let address = address::advance(out, start, done as u64);
        let bytes = out.load(Class::Int, width, address);
        joined = Some(join(out, joined, done, bytes));
        done += bytes_in(width);
    }
    joined.unwrap_or(number(0))
}

pub(crate) fn write(out: &mut Builder, to: Addr, value: Value)
    requires { HasAddress out.old to × HasValue out.old value }
    ensures value { Stores out.old out.new to value }
    ensures exists { Grows out.old out.new }
{
    match value.source {
        Source::Bits(_) => write_by_words(out, to, value),
        Source::Pieces(run) => write_pieces(out, to, run, value),
        Source::Memory(address) => {
            let from = address::advance(out, address, value.start as u64);
            copy_memory(out, to, from, value.size);
        }
    }
}

/// No pointer reaches a local or a temporary, and only those are addressed from the area's start.
fn copy_memory(out: &mut Builder, dst: Addr, src: Addr, len: u32)
    requires { HasAddress out.old dst × HasAddress out.old src }
    ensures value { CopiesMemory out.old out.new dst src len }
    ensures exists { Grows out.old out.new }
{
    if is_same_place(dst, src) {
        return;
    }
    let apart = matches!(dst.base, Base::Area) != matches!(src.base, Base::Area);
    if len > 0 {
        out.push(Inst::Copy {
            dst,
            src,
            len,
            apart,
        });
    }
}

/// Like `write`, to memory that the value has no part of.
pub(crate) fn write_apart(out: &mut Builder, to: Addr, value: Value)
    requires { HasAddress out.old to × HasValue out.old value }
    ensures value { StoresApart out.old out.new to value }
    ensures exists { Grows out.old out.new }
{
    let Source::Memory(address) = value.source else {
        return write(out, to, value);
    };
    let from = address::advance(out, address, value.start as u64);
    copy_apart(out, to, from, value.size);
}

fn copy_apart(out: &mut Builder, dst: Addr, src: Addr, len: u32)
    requires { HasAddress out.old dst × HasAddress out.old src }
    ensures value { CopiesApart out.old out.new dst src len }
    ensures exists { Grows out.old out.new }
{
    if len > 0 {
        out.push(Inst::Copy {
            dst,
            src,
            len,
            apart: true,
        });
    }
}

fn is_same_place(first: Addr, second: Addr) -> bool
    ensures { IsTrue result → first ≡ second }
{
    let (Index::None, Index::None) = (first.index, second.index) else {
        return false;
    };
    let same_base = match (first.base, second.base) {
        (Base::Area, Base::Area) => true,
        (Base::Reg { reg }, Base::Reg { reg: other }) => reg.id == other.id,
        _ => false,
    };
    same_base && first.disp == second.disp
}

fn write_pieces(out: &mut Builder, to: Addr, run: Run, value: Value)
    requires { HasAddress out.old to × HasValue out.old value × HasRun out.old run }
    ensures value { value.source ≡ Source.Pieces run → WritesAll out.old out.new to value }
    ensures exists { Grows out.old out.new }
{
    for index in 0..run.len {
        let piece = piece(out, run, index);
        let (first, count) = overlap(value.start, value.size, piece.offset, piece.size);
        let offset = first - value.start;

        let address = address::advance(out, to, offset as u64);
        write_by_words(out, address, value.slice(offset, count));
    }
}

fn write_by_words(out: &mut Builder, to: Addr, value: Value)
    requires { HasAddress out.old to × HasValue out.old value }
    ensures value { WritesAll out.old out.new to value }
    ensures exists { Grows out.old out.new }
{
    let mut done: u32 = 0;
    while done < value.size {
        let width = widest(value.size - done);
        let bytes = read(out, value.slice(done, bytes_in(width)), Class::Int);
        let address = address::advance(out, to, done as u64);
        out.store(width, address, bytes);
        done += bytes_in(width);
    }
}

/// Where a value is in memory, which may take a temporary.
pub(crate) fn spill(out: &mut Builder, value: Value) -> Addr
    requires { HasValue out.old value }
    ensures value { Spills out.old out.new value result }
    ensures area {
        in_registers value ≡ true → (result.base ≡ Base.Area) × (result.index ≡ Index.None)
    }
    ensures near { IsSpilledNear value result }
    ensures exists { MakesAddress out.old out.new result }
{
    if let Source::Memory(address) = value.source {
        return address::advance(out, address, value.start as u64);
    }

    // A callee may be given the address, so it has to lie in the area.
    let temporary = out.allocate(value.size.max(1) as u64);
    if (value.size > 0) & (value.size <= 16) {
        write_whole_words(out, temporary, value);
    } else {
        write(out, temporary, value);
    }
    temporary
}

/// A call through a pointer loads a small value by whole words, which narrower stores would delay.
fn write_whole_words(out: &mut Builder, to: Addr, value: Value)
    requires { HasAddress out.old to × HasValue out.old value }
    ensures value { StoresWhole out.old out.new to value }
    ensures exists { Grows out.old out.new }
{
    let both = read_long(out, value);
    let next = address::advance(out, to, 8);
    out.store(Width::W64, to, both.low);
    if value.size > 8 {
        out.store(Width::W64, next, both.high);
    }
}

pub(crate) fn assign(out: &mut Builder, home: Value, value: Value)
    requires { HasValue out.old home × HasValue out.old value × IsAssignable home }
    ensures value { Assigns out.old out.new home [ (0, value) ] }
    ensures exists { Grows out.old out.new }
{
    assign_parts(out, home, &[(0, value)]);
}

/// Like `assign`, from memory that the home has no part of.
pub(crate) fn assign_apart(out: &mut Builder, home: Value, value: Value)
    requires { HasValue out.old home × HasValue out.old value × IsAssignable home }
    ensures value { AssignsApart out.old out.new home value }
    ensures exists { Grows out.old out.new }
{
    match home.source {
        Source::Memory(start) => write_apart(out, start, value),
        _ => assign(out, home, value),
    }
}

/// Replaces a local's value. Its bytes outside the parts become uninitialized.
pub(crate) fn assign_parts(out: &mut Builder, home: Value, parts: &[Part])
    requires { HasValue out.old home × HasEachPart out.old parts.now × IsAssignable home }
    ensures value { Assigns out.old out.new home parts.now }
    ensures exists { Grows out.old out.new }
{
    match home.source {
        Source::Bits(_) => unreachable!(),
        Source::Pieces(run) => fill_pieces(out, run, parts),
        Source::Memory(start) => write_parts(out, start, parts),
    }
}

/// A word with no part is 0 in a short value, since a choice between two of those is then no branch.
fn fill_pieces(out: &mut Builder, run: Run, parts: &[Part])
    requires { HasRun out.old run × HasEachPart out.old parts.now }
    ensures value { FillsPieces out.old out.new run parts.now run.len }
    ensures exists { Grows out.old out.new }
{
    for index in 0..run.len {
        fill(out, piece(out, run, index), parts, run.len > 2);
    }
}

fn write_parts(out: &mut Builder, start: Addr, parts: &[Part])
    requires { HasAddress out.old start × HasEachPart out.old parts.now }
    ensures value { WritesParts out.old out.new start parts.now (length parts.now) }
    ensures exists { Grows out.old out.new }
{
    for &(offset, value) in parts {
        let address = address::advance(out, start, offset as u64);
        write(out, address, value);
    }
}

/// The parts' bytes that fall in the piece, if there are any.
fn gather(out: &mut Builder, piece: Piece, parts: &[Part]) -> Option<Word>
    requires { HasPiece out.old piece × HasEachPart out.old parts.now }
    ensures value { Gathers out.old out.new piece parts.now (length parts.now) result }
    ensures exists { Grows out.old out.new × HasAnyWord out.new result }
{
    let mut joined = None;

    for &(offset, value) in parts {
        let (first, count) = overlap(piece.offset, piece.size, offset, value.size);
        if count > 0 {
            let shared = value.slice(first - offset, count);
            let bytes = read(out, shared, out.class_of(piece.reg));
            joined = Some(join(out, joined, first - piece.offset, bytes));
        }
    }
    joined
}

fn fill(out: &mut Builder, piece: Piece, parts: &[Part], may_be_blank: bool)
    requires { HasPiece out.old piece × HasEachPart out.old parts.now }
    ensures value { Fills out.old out.new piece parts.now }
    ensures exists { Grows out.old out.new }
{
    match gather(out, piece, parts) {
        Some(bytes) => out.set(piece.reg, bytes),
        None if may_be_blank && piece.size == 8 => out.push(Inst::Havoc { dst: piece.reg }),
        // Its high bits have to be zero, since it may be joined with a neighbor.
        None => out.set(piece.reg, number(0)),
    }
}
