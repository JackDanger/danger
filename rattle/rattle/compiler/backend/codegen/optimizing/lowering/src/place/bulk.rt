// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Operations on many bytes. A fill is a plain loop, which the optimizer widens.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use bulk_op_of, operand_of };
ghost {
  from Rattle.to_mid.specs.Internal.Builtins.Loops use
    AreRepeated, BeginsLoop, ComparesBytes, CopiesBytes, EndsLoop, FillsBytes, FillsMemory,
    LoadsByte, StartsAtZero, Transfers
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    CallsNothing, Closes, Grows, Has, HasAddress, HasRegister, HasValue, HasWords, IsOpen,
    IsSet as IsSet_, IsSound, IsWhole, Knows, Makes, MakesRegister, Opens, Stays, end_of_part,
    greatest, largest_value, named_by, needed_by_part, needed_by_value, pieces_needed_by,
    pieces_needed_by_part
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized, IsSized };
ghost { from Rattle.to_mid.specs.Internal.Statements use LowersStatement };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

mod words;

use crate::builder::{Builder, Word, number, test, word};
use crate::function::Lowering;
use crate::intrinsic::{answer, nth};
use crate::operator::integer;
use crate::place::address;
use crate::scalar::U8;
use crate::value::{Part, Source, Value};
use crate::{Declined, value};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{Addr, BinOp, Cond, Inst, Lengths, Reg, Work};
use mir::{BulkOp, List, Local, Operand};

/// A loop over the numbers below a count.
#[derive(Clone, Copy)]
pub(crate) struct Counted {
    pub(crate) index: Reg,
    pub(crate) start: Label,
    pub(crate) done: Label,
}

pub(crate) fn bulk<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    op: BulkOp,
    operands: List<'_, Operand>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (greatest named_by operands)
        × AreSized pass.old operands
    }
    ensures value {
        LowersStatement pass.old pass.new
          (Mir.bulk local (bulk_op_of op) (map operand_of operands))
    }
    ensures exists { Stays pass.old pass.new }
{
    if operands.len() < 3 {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    if !answer::are_words(pass, operands.clone()) {
        pass.out.decline(Declined::Long);
        return;
    }
    let ordering = transfer(&mut pass.out, op, &answer::words_of(operands));
    if let BulkOp::CompareBytes = op {
        pass.set_word(local, ordering);
    }
}

fn transfer<level l>(out: &mut Builder, op: BulkOp, words: &[Word]) -> Word
where
    l >= 1,
    logic l
    requires exist { HasWords out.old words.now × IsSound out.old }
    requires given { 3 ≤ length words.now }
    ensures value { Transfers out.old out.new (bulk_op_of op) words.now result }
    ensures exists { Makes out.old out.new result }
{
    let (first, second, count) = (nth(words, 0), nth(words, 1), nth(words, 2));

    match op {
        BulkOp::CopyBytes => copy_bytes(out, Work::Move, first, second, count),
        BulkOp::CopyNonoverlapping => copy_bytes(out, Work::Up, first, second, count),
        BulkOp::FillBytes => fill_bytes(out, first, second, count),
        BulkOp::CompareBytes => return compare_bytes(out, first, second, count),
    }
    number(0)
}

pub(crate) fn repeat<level l>(pass: &mut Lowering<'_>, local: Local, operand: Operand)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by operand)
        × IsSized pass.old operand
    }
    ensures value {
        (ty : Mir.Ty)
        → LowersStatement pass.old pass.new
            (Mir.assign local (Mir.intrinsic (Mir.Intrinsic.repeat ty) [ operand_of operand ]))
    }
    ensures exists { Stays pass.old pass.new }
{
    let home = pass.home(local);
    let element = pass.value(operand);
    let count = fitting(home.size, element.size);

    if let Source::Memory(start) = home.source {
        return fill_memory(&mut pass.out, start, element, number(count as u64));
    }
    value::assign_parts(&mut pass.out, home, &repeated(element, count));
}

pub(crate) fn fitting(total: u32, size: u32) -> u32
    ensures { result ≡ total / size }
{
    total.checked_div(size).unwrap_or(0)
}

fn repeated(element: Value, count: u32) -> Vec<Part>
    requires { IsWhole element × (count * element.size ≤ largest_value) }
    ensures value { AreRepeated element count result }
    ensures exists {
        (greatest needed_by_part result ≤ needed_by_value element)
        × (greatest pieces_needed_by_part result ≤ pieces_needed_by element)
        × (greatest end_of_part result ≤ largest_value)
    }
{
    let mut parts = Vec::new();
    for index in 0..count {
        parts.push((index * element.size, element));
    }
    parts
}

fn zero(out: &mut Builder) -> Reg
    ensures value { StartsAtZero out.old out.new result }
    ensures exists { MakesRegister out.old out.new result }
{
    let reg = out.fresh(Class::Int);
    out.set(reg, number(0));
    reg
}

pub(crate) fn begin_loop(out: &mut Builder, count: Word) -> Counted
    requires { Has out.old count × IsSound out.old }
    ensures value { BeginsLoop out.old out.new count result }
    ensures exists {
        Opens out.old out.new result.done
        × CallsNothing out.old out.new
        × HasRegister out.new result.index
    }
{
    let index = zero(out);
    let start = out.new_label();
    out.bind(start);
    let done = out.skip_unless(test(Cond::Ult, Width::W64, word(index), count));
    Counted { index, start, done }
}

fn end_loop(out: &mut Builder, counted: Counted)
    requires { HasRegister out.old counted.index × IsSound out.old × IsOpen out.old counted.done }
    ensures value { EndsLoop out.old out.new counted }
    ensures exists { Closes out.old out.new counted.done × CallsNothing out.old out.new }
{
    let next = out.whole(BinOp::Add, word(counted.index), number(1));
    out.set(counted.index, next);
    out.jump(counted.start);
    out.bind(counted.done);
}

fn copy_bytes(out: &mut Builder, work: Work, to: Word, from: Word, count: Word)
    requires { Has out.old to × Has out.old from × Has out.old count }
    ensures value { CopiesBytes out.old out.new work to from count }
    ensures exists { Grows out.old out.new }
{
    let dst = out.register(Class::Int, to);
    let src = out.register(Class::Int, from);
    let len = out.register(Class::Int, count);
    let within = Lengths {
        work,
        least: 0,
        most: u64::MAX / 2,
    };
    out.push(Inst::Bulk {
        dst,
        src,
        len,
        within,
    });
}

fn fill_bytes(out: &mut Builder, to: Word, byte: Word, count: Word)
    requires { Has out.old to × Has out.old byte × Has out.old count × IsSound out.old }
    ensures value { FillsBytes out.old out.new to byte count }
    ensures exists { Grows out.old out.new }
{
    let start = address::at(out, to);
    let element = value::from_words(out, &[byte], 1);
    fill_memory(out, start, element, count);
}

pub(crate) fn fill_memory(out: &mut Builder, start: Addr, element: Value, count: Word)
    requires { HasAddress out.old start × HasValue out.old element × Has out.old count }
    ensures value { FillsMemory out.old out.new start element count }
    ensures exists { Grows out.old out.new }
{
    let counted = begin_loop(out, count);
    let address = address::index(out, start, word(counted.index), element.size as u64);
    value::write(out, address, element);
    end_loop(out, counted);
}

fn compare_bytes(out: &mut Builder, left: Word, right: Word, count: Word) -> Word
    requires { Has out.old left × Has out.old right × Has out.old count × IsSound out.old }
    ensures value { ComparesBytes out.old out.new left right count result }
    ensures exists { Makes out.old out.new result }
{
    let ordering = zero(out);
    let done = out.new_label();
    words::compare_if_long(out, left, right, count, Size::S64, ordering, done);
    words::compare_if_long(out, left, right, count, Size::S32, ordering, done);

    let found = compare_singly(out, left, right, count);
    out.set(ordering, found);
    out.jump(done);
    out.bind(done);
    word(ordering)
}

fn compare_singly(out: &mut Builder, left: Word, right: Word, count: Word) -> Word
    requires { Has out.old left × Has out.old right × Has out.old count × IsSound out.old }
    ensures value { ComparesBytes out.old out.new left right count result }
    ensures exists { Makes out.old out.new result }
{
    let ordering = zero(out);
    let counted = begin_loop(out, count);
    let first = byte_at(out, left, counted.index);
    let second = byte_at(out, right, counted.index);

    let same = out.skip_unless(test(Cond::Ne, Width::W8, first, second));
    let found = integer::three_way(out, U8, first, second);
    out.set(ordering, found);
    out.jump(counted.done);

    out.bind(same);
    end_loop(out, counted);
    word(ordering)
}

fn byte_at(out: &mut Builder, pointer: Word, index: Reg) -> Word
    requires { Has out.old pointer × HasRegister out.old index }
    ensures value { LoadsByte out.old out.new pointer index result }
    ensures exists { Makes out.old out.new result }
{
    let start = address::at(out, pointer);
    let address = address::index(out, start, word(index), 1);
    out.load(Class::Int, Width::W8, address)
}
