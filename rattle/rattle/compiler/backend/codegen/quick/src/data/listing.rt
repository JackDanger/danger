// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A list of words in the frame, for a routine to read.

ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost {
  from Rattle.flat.specs.Internal.Holding use IsBacked, StaysListed, StaysListedWith, ValuesExist
};
ghost { from Rattle.flat.specs.Internal.Mir.Listing use AddsWords, ListsWords };

use super::LARGEST_SPLIT;
use crate::data::{Form, Lowerer, Type, WORD, parts};
use flat_ir::Value;
use limits::MAX_FLAT_VALUE_BYTES;

pub const MOST_WORDS: usize = MAX_FLAT_VALUE_BYTES as usize / 8;

/// Gives its address. A short list has some room to spare, since only a large value is in memory.
pub fn list<level l>(l: &mut Lowerer, words: &[Value]) -> Value
where
    l >= 1,
    logic l
    requires { IsBacked l.old × ValuesExist l.old words.now × (length words.now ≤ 2 ^ 21) }
    ensures meaning { ListsWords l.old l.new words.now result }
    ensures exists { StaysListedWith l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let ty = Type {
        form: Form::Memory,
        size: (8 * words.len() as u32).max(LARGEST_SPLIT + 8),
    };
    let room = l.variable(ty).at;
    add_words(l, words);
    parts::construct(l, ty, room);
    room
}

fn add_words(l: &mut Lowerer, words: &[Value])
    requires { IsBacked l.old × ValuesExist l.old words.now × (length words.now ≤ 2 ^ 21) }
    ensures meaning { AddsWords l.old l.new words.now (length words.now) }
    ensures exists { StaysListed l.old l.new }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    for index in 0..words.len() {
        parts::add_field(l, 8 * index as u32, WORD.at(words[index]));
    }
}
