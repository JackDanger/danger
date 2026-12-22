// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Values of an open type that turns out to be a scalar, or small.

ghost {
  from Rattle.to_mid.specs.Internal.Existing use Grows, Has, HasAddress, HasWords, IsSound, Makes
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Tables.Scalars use
    LoadsIfSet, StoresIfSet, StoresWords, TellsScalar, TellsSmall
};
ghost { from Rattle.to_mid.specs.Internal.Temporaries use count, is_earlier };

use crate::builder::{Builder, Word, is_true, number, test, word};
use crate::generic;
use crate::place::address;
use ids::Class;
use machine::Width;
use mid::{Addr, BinOp, Cond};
use tables::{FLAGS, SCALAR, SIZE};

/// Whether the table's type is a scalar that takes a word. An empty one has no room.
pub(super) fn is_scalar(out: &mut Builder, table: Word) -> Word
    requires { Has out.old table }
    ensures tells { TellsScalar out.old out.new table result }
    ensures is_there { is_earlier (count out.new) result ≡ true }
    ensures exists { Makes out.old out.new result }
{
    let flags = generic::load_bits(out, Width::W8, table, FLAGS);
    let bit = out.whole(BinOp::And, flags, number(SCALAR as u64));
    let has_flag = out.flag(test(Cond::Ne, Width::W64, bit, number(0)));
    let size = out.load_word(table, SIZE);
    let last = out.whole(BinOp::Sub, size, number(1));
    let fits = out.flag(test(Cond::Ult, Width::W64, last, number(8)));
    out.whole(BinOp::And, has_flag, fits)
}

/// The size of the table's type if it fits seven words, and else 0.
pub(super) fn small_size(out: &mut Builder, table: Word) -> Word
    requires { Has out.old table }
    ensures tells { TellsSmall out.old out.new table result }
    ensures is_there { is_earlier (count out.new) result ≡ true }
    ensures exists { Makes out.old out.new result }
{
    let size = out.load_word(table, SIZE);
    let fits = test(Cond::Ult, Width::W64, size, number(57));
    out.select(Class::Int, fits, size, number(0))
}

/// The word at `start` if the flag is set, and otherwise its address.
pub(super) fn word_or_address(out: &mut Builder, flag: Word, start: Addr) -> Word
    requires { Has out.old flag × HasAddress out.old start × IsSound out.old }
    ensures loads { LoadsIfSet out.old out.new flag start result }
    ensures is_there { is_earlier (count out.new) result ≡ true }
    ensures exists { Makes out.old out.new result }
{
    let pointer = address::pointer(out, start);
    let passed = out.copy(Class::Int, pointer);

    let done = out.skip_unless(is_true(flag));
    let value = out.load(Class::Int, Width::W64, start);
    out.set(passed, value);
    out.bind(done);
    word(passed)
}

pub(super) fn store_if(out: &mut Builder, flag: Word, room: Addr, value: Word)
    requires { Has out.old flag × HasAddress out.old room × Has out.old value × IsSound out.old }
    ensures value { StoresIfSet out.old out.new flag room value }
    ensures exists { Grows out.old out.new }
{
    let done = out.skip_unless(is_true(flag));
    out.store(Width::W64, room, value);
    out.bind(done);
}

/// Stores the words that have bytes below `size`.
pub(super) fn store_words(out: &mut Builder, size: Word, room: Addr, words: &[Word])
    requires {
        Has out.old size
        × HasAddress out.old room
        × HasWords out.old words.now
        × IsSound out.old
        × (length words.now ≡ 7)
    }
    ensures value { StoresWords out.old out.new size room words.now 7 }
    ensures exists { Grows out.old out.new }
{
    for index in 0..7 {
        let offset = 8 * index as u64;
        let has_word = out.flag(test(Cond::Ugt, Width::W64, size, number(offset)));
        let place = address::advance(out, room, offset);
        store_if(out, has_word, place, words[index]);
    }
}
