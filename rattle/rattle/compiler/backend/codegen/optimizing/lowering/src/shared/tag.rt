// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Tags whose layout is in a table. The common cases are in line, and the routines do the rest.

ghost { from Rattle.machine.types use Width };
ghost { from Rattle.mid.types use Cond, Operand as Word, Test-Type as Test };
ghost { from Rattle.to_mid.specs.Internal.Branches use LeavesIf };
ghost { from Rattle.to_mid.specs.Internal.Code use Writes };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Calls, CallsFor, Grows, Has, HasAddress, HasOpen, HasRegister, IsAfter, IsSound, Makes,
    MakesAddress
};
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Tables.Tags use
    FindsSize, FindsTag, FindsWords, LoadsIf, StoresIf, WritesTag
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Tables.Terms use ReadsOpenVariant };

use super::equals;
use super::place::Located;
use crate::builder::{Builder, Word, number, test, word};
use crate::generic::{call_routine, load_bits};
use crate::place::address;
use crate::scalar::bytes_in;
use ids::{Class, Label};
use machine::Width;
use mid::{Addr, BinOp, Cond, Reg, Term, Test};
use tables::{EXPLICIT, FIELD_COUNT, FIRST_OFFSET, FLAGS, NICHE_OFFSET, Routine, TAG_SIZE};

// An enum's tag words, from where `tag_words` points.
const FIRST_TAG: i32 = FIRST_OFFSET;

const LOWEST: i32 = FIRST_OFFSET - 8;

const TAGGED_COUNT: i32 = LOWEST + 2;

const OTHER: i32 = LOWEST + 4;

fn tag_words(out: &mut Builder, table: Word) -> Word
    requires { Has out.old table }
    ensures value { FindsWords out.old out.new table result }
    ensures is_new { IsAfter out.old result }
    ensures exists { Makes out.old out.new result }
{
    let fields = load_bits(out, Width::W16, table, FIELD_COUNT);
    let depth = out.whole(BinOp::Shl, fields, number(3));
    out.whole(BinOp::Sub, table, depth)
}

/// The tag's size, or a larger number than any size if the discriminants are explicit.
fn plain_size(out: &mut Builder, table: Word) -> Word
    requires { Has out.old table }
    ensures value { FindsSize out.old out.new table result }
    ensures exists { Makes out.old out.new result }
{
    let size = load_bits(out, Width::W8, table, TAG_SIZE);
    let flags = load_bits(out, Width::W8, table, FLAGS);
    let explicit = out.whole(BinOp::And, flags, number(EXPLICIT as u64));
    out.whole(BinOp::Add, size, explicit)
}

fn tag_address(out: &mut Builder, table: Word, pointer: Word) -> Addr
    requires { Has out.old table × Has out.old pointer }
    ensures value { FindsTag out.old out.new table pointer result }
    ensures exists { MakesAddress out.old out.new result }
{
    let offset = out.load_word(table, NICHE_OFFSET);
    let start = address::at(out, pointer);
    address::index(out, start, offset, 1)
}

pub(super) fn read_open_variant<level l>(out: &mut Builder, table: Word, pointer: Word) -> Word
where
    l >= 1,
    logic l
    requires { Has out.old table × Has out.old pointer × IsSound out.old }
    ensures value { ReadsOpenVariant out.old out.new pointer table result }
    ensures exists { CallsFor out.old out.new result }
{
    let (variant, past) = (out.fresh(Class::Int), out.fresh(Class::Int));
    let (loaded, done) = (out.new_label(), out.new_label());
    let (size, words) = (plain_size(out, table), tag_words(out, table));
    let address = tag_address(out, table, pointer);
    load_tag_if(out, Width::W32, size, address, words, past, loaded);
    load_tag_if(out, Width::W64, size, address, words, past, loaded);
    load_tag_if(out, Width::W8, size, address, words, past, loaded);
    let found = call_routine(out, Routine::ReadVariant, &[table, pointer]);
    out.set(variant, found);
    out.jump(done);

    out.bind(loaded);
    let lowest = load_bits(out, Width::W16, words, LOWEST);
    let count = load_bits(out, Width::W16, words, TAGGED_COUNT);
    let other = load_bits(out, Width::W16, words, OTHER);
    let tagged = out.whole(BinOp::Add, lowest, word(past));
    let is_tagged = test(Cond::Ult, Width::W64, word(past), count);
    let either = out.select(Class::Int, is_tagged, tagged, other);
    out.set(variant, either);
    out.bind(done);
    word(variant)
}

/// Sets `past` to how far the tag is past the first one.
fn load_tag_if(
    out: &mut Builder,
    width: Width,
    size: Word,
    address: Addr,
    words: Word,
    past: Reg,
    loaded: Label,
)
    requires {
        Has out.old size
        × HasAddress out.old address
        × Has out.old words
        × HasRegister out.old past
        × IsSound out.old
    }
    ensures value { LoadsIf out.old out.new width size address words past loaded }
    ensures exists { Grows out.old out.new }
{
    let other = out.skip_unless(equals(size, bytes_in(width) as u64));
    let tag = out.load(Class::Int, width, address);
    let first = out.load_word(words, FIRST_TAG);
    let difference = out.whole(BinOp::Sub, tag, first);
    let wrapped = out.truncate(width, difference);
    out.set(past, wrapped);
    out.jump(loaded);
    out.bind(other);
}

/// Only a type with a tag and no explicit discriminants has tag words, so those are tested first.
pub(super) fn write_open_tag<level l>(out: &mut Builder, value: Located, variant: u32)
where
    l >= 1,
    logic l
    requires { HasOpen out.old value × IsSound out.old }
    ensures value { WritesTag out.old out.new value.pointer value.table variant }
    ensures exists { Calls out.old out.new }
{
    let (table, index) = (value.table, number(variant as u64));
    let (rare, done) = (out.new_label(), out.new_label());
    let size = plain_size(out, table);
    leave_if_zero(out, size, done);
    leave_if(out, test(Cond::Ugt, Width::W64, size, number(8)), rare);
    let words = tag_words(out, table);
    let other = load_bits(out, Width::W16, words, OTHER);
    leave_if(out, equals(other, variant as u64), done);

    let lowest = load_bits(out, Width::W16, words, LOWEST);
    let first = out.load_word(words, FIRST_TAG);
    let base = out.whole(BinOp::Sub, first, lowest);
    let tag = out.whole(BinOp::Add, base, index);
    let address = tag_address(out, table, value.pointer);
    store_tag_if(out, Width::W32, size, address, tag, done);
    store_tag_if(out, Width::W64, size, address, tag, done);
    store_tag_if(out, Width::W8, size, address, tag, done);

    out.bind(rare);
    call_routine(out, Routine::WriteTag, &[table, value.pointer, index]);
    out.bind(done);
}

fn leave_if_zero(out: &mut Builder, value: Word, done: Label)
    requires { IsSound out.old }
    ensures value {
        Writes out.old out.new (LeavesIf (Test.Int Cond.Eq Width.W64 value (Word.Imm 0)) done)
    }
    ensures exists { Grows out.old out.new }
{
    leave_if(out, equals(value, 0), done);
}

fn leave_if(out: &mut Builder, test: Test, done: Label)
    requires { IsSound out.old }
    ensures value { Writes out.old out.new (LeavesIf test done) }
    ensures exists { Grows out.old out.new }
{
    let rest = out.new_label();
    out.end(Term::Branch {
        test,
        yes: done,
        no: rest,
    });
    out.bind(rest);
}

fn store_tag_if(out: &mut Builder, width: Width, size: Word, address: Addr, tag: Word, done: Label)
    requires { Has out.old size × HasAddress out.old address × Has out.old tag × IsSound out.old }
    ensures value { StoresIf out.old out.new width size address tag done }
    ensures exists { Grows out.old out.new }
{
    let other = out.skip_unless(equals(size, bytes_in(width) as u64));
    out.store(width, address, tag);
    out.jump(done);
    out.bind(other);
}
