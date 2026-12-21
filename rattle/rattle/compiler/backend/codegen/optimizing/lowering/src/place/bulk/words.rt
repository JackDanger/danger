// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compares bytes a word at a time. The last word may overlap the one before.

ghost {
  from Rattle.to_mid.specs.Internal.Builtins.Words use
    AreBefore, ComparesIfLong, ComparesWords, LoadsAt, LoadsPair, OrdersWords, Plans, bytes_of,
    int_of, shift_of
};
ghost { from Rattle.to_mid.specs.Internal.Existing use Grows, Has, HasRegister, IsSound, Makes };

use super::{begin_loop, end_loop, zero};
use crate::builder::{Builder, Word, number, test, word};
use crate::operator::integer;
use crate::place::address;
use crate::scalar::{Int, U32, U64};
use ids::{Class, Label};
use machine::{Size, Width};
use mid::{BinOp, Cond, Reg, UnOp};

/// Goes to `done` with the answer, if there are enough bytes for a word.
pub(super) fn compare_if_long(
    out: &mut Builder,
    left: Word,
    right: Word,
    count: Word,
    size: Size,
    ordering: Reg,
    done: Label,
)
    requires {
        AreBefore ordering left right count × HasRegister out.old ordering × IsSound out.old
    }
    ensures value { ComparesIfLong out.old out.new left right count ordering done }
    ensures exists { Grows out.old out.new }
{
    let least = number(bytes_of(size));
    let short = out.skip_unless(test(Cond::Uge, Width::W64, count, least));
    let found = compare(out, left, right, count, size);
    out.set(ordering, found);
    out.jump(done);
    out.bind(short);
}

fn compare(out: &mut Builder, left: Word, right: Word, count: Word, size: Size) -> Word
    requires { Has out.old left × Has out.old right × Has out.old count × IsSound out.old }
    ensures value { ComparesWords out.old out.new left right count size result }
    ensures exists { Makes out.old out.new result }
{
    let (last, turns) = plan(out, count, size);
    let ordering = zero(out);
    let counted = begin_loop(out, turns);
    let (first, second) = load_pair(out, left, right, counted.index, last, size);

    let same = out.skip_unless(test(Cond::Ne, Width::W64, first, second));
    let found = order(out, first, second, size);
    out.set(ordering, found);
    out.jump(counted.done);

    out.bind(same);
    end_loop(out, counted);
    word(ordering)
}

/// Where the last word starts, and how many words there are.
fn plan(out: &mut Builder, count: Word, size: Size) -> (Word, Word)
    requires { Has out.old count }
    ensures value { Plans out.old out.new count size result.0 result.1 }
    ensures exists { Makes out.old out.new result.0 × Has out.new result.1 }
{
    let last = out.whole(BinOp::Sub, count, number(bytes_of(size)));
    let end = out.whole(BinOp::Sub, count, number(1));
    let more = out.whole(BinOp::Shr, end, number(shift_of(size)));
    (last, out.whole(BinOp::Add, more, number(1)))
}

fn load_pair(
    out: &mut Builder,
    left: Word,
    right: Word,
    turn: Reg,
    last: Word,
    size: Size,
) -> (Word, Word)
    requires { Has out.old left × Has out.old right × HasRegister out.old turn × Has out.old last }
    ensures value { LoadsPair out.old out.new left right turn last size result.0 result.1 }
    ensures exists { Makes out.old out.new result.0 × Has out.new result.1 }
{
    let next = out.whole(BinOp::Shl, word(turn), number(shift_of(size)));
    let is_before = test(Cond::Ult, Width::W64, next, last);
    let offset = out.select(Class::Int, is_before, next, last);
    let first = load_at(out, left, offset, size);
    (first, load_at(out, right, offset, size))
}

fn load_at(out: &mut Builder, pointer: Word, offset: Word, size: Size) -> Word
    requires { Has out.old pointer × Has out.old offset }
    ensures value { LoadsAt out.old out.new pointer offset size result }
    ensures exists { Makes out.old out.new result }
{
    let start = address::at(out, pointer);
    let address = address::index(out, start, offset, 1);
    out.load(Class::Int, int_of(size).width, address)
}

fn order(out: &mut Builder, first: Word, second: Word, size: Size) -> Word
    requires { Has out.old first × Has out.old second }
    ensures value { OrdersWords out.old out.new first second size result }
    ensures exists { Makes out.old out.new result }
{
    let left = out.unary(UnOp::SwapBytes, size, first);
    let right = out.unary(UnOp::SwapBytes, size, second);
    integer::three_way(out, int_of(size), left, right)
}

fn int_of(size: Size) -> Int
    ensures { result ≡ int_of size }
{
    match size {
        Size::S32 => U32,
        Size::S64 => U64,
    }
}

fn shift_of(size: Size) -> u64
    ensures { result ≡ shift_of size }
{
    match size {
        Size::S32 => 2,
        Size::S64 => 3,
    }
}

fn bytes_of(size: Size) -> u64
    ensures { result ≡ bytes_of size }
{
    match size {
        Size::S32 => 4,
        Size::S64 => 8,
    }
}
