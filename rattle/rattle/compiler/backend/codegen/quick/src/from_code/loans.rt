// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Where large values may stay, and where they are built.

ghost { from Rattle.flat.specs.Adding use Finds, Has, known_value, reached };
ghost {
  from Rattle.flat.specs.Internal.Code.Entries use GoesOn, GoesOnTo, GoesOnWith, HoldsExisting
};
ghost { from Rattle.flat.specs.Internal.Code.Handle use tables_in };
ghost { from Rattle.flat.specs.Internal.Code.Lending use ended_by, last_use, positions };
ghost {
  from Rattle.flat.specs.Internal.Code.Loans use
    CannotOverlap, CopiesValue, FindsAtWord, FindsLastUse, FindsRoom, FindsSpared, FindsStay,
    IsAllOf, IsOpenIn, Notes, OnlyNotes, Settles, is_lent, owner_for
};
ghost {
  from Rattle.flat.specs.Internal.Code.Reading use IsAbout, Source, both, frame_in, value_at
};
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    AreNoted, CanRead, GivesValue, GoesOnFrom, IsRowAt, KeepsValues, MayPass, OwnsAnew, SameValues,
    TablesFit, row_total
};
ghost { from Rattle.flat.specs.Internal.Data use SameLists };
ghost { from Rattle.flat.specs.Internal.Existing use AddressExists, IsIndexed, ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Internal.Holding use DatumExists, IsBacked, YieldsExisting };
ghost { from Rattle.flat.types use data-Form as Form };
ghost { from Rattle.specializer.specs.Internal.Tables use instruction_of, op_of };
ghost { from Rattle.specializer.types use code-Op as Op };
ghost { from Rattle.specializer_rules.specs.Building use has_list };
ghost { from RattleLemmas.Options use MatchOption };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleSpecializer.Code use slice };
ghost { from RattleSpecializer.Meaning use at, operands_of };
ghost { from std.List use map };

use crate::builder::Builder;
use crate::calls;
use crate::data::{Datum, Form, Lowerer, memory};
use crate::fold::{Address, address};
use crate::from_code::{Owner, Reader, listed, ops, rooms, values};
use flat_ir::{ANY, Kind, SHARED, Value};
use specializer::Written;
use specializer::code::{CONSTANT, Instruction, Op};

/// How many instructions a large value may stay in someone else's memory for.
const LONGEST_LOAN: u32 = 48;

/// Copies a large value that can't stay where it is until its last use.
pub fn settle<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    value: Datum,
    it: Instruction,
    position: u32,
) -> Datum
where
    l >= 1,
    logic l
    requires exist {
        HoldsExisting r.old × DatumExists r.old.l value × (value.ty.form ≡ Form.Memory)
    }
    requires inside {
        TablesFit r.old s.old
        × (position < row_total r.old)
        × (it.op ≡ Op.Extract → it.a < row_total r.old)
    }
    requires named { it.op ≡ Op.Extract → GivesValue r.old s.old it.a }
    ensures meaning { Settles (both r.old s.old) (both r.new s.new) position it value result }
    ensures exists { GoesOnTo r.old r.new result }
    ensures same { SameValues r.old s.old r.new s.new × OwnsAnew r.old r.new position }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let owner = match lender(r, it) {
        Some(owner) => owner,
        None => {
            rooms::hold(r, s, position);
            return value;
        }
    };
    if can_stay(r, s, it, owner, position) {
        r.own.owners.put(position, owner);
        return value;
    }
    let copy = copied(&mut r.l, value);
    rooms::hold(r, s, position);
    copy
}

/// Unless it is in a room that was made for it.
#[inline(always)]
fn lender(r: &Reader, it: Instruction) -> Option<Owner>
    requires { it.op ≡ Op.Extract → it.a < length r.now.own.owners }
    ensures {
        MatchOption result
          (is_lent (op_of it.op) ≡ false)
          λ owner. (is_lent (op_of it.op) ≡ true) × (owner ≡ owner_for r.now (instruction_of it))
    }
{
    match it.op {
        Op::Load => Some(Owner::Program),
        Op::Get => Some(Owner::Variable(it.c)),
        Op::Extract => Some(r.own.owners.item(it.a)),
        _ => None,
    }
}

#[inline(always)]
fn can_stay<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    owner: Owner,
    position: u32,
) -> bool
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        TablesFit r.old s.old
        × (position < row_total r.old)
        × (it.op ≡ Op.Extract → it.a < row_total r.old)
    }
    requires named { it.op ≡ Op.Extract → GivesValue r.old s.old it.a }
    ensures meaning { FindsStay (both r.old s.old) (both r.new s.new) it owner position result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    match owner {
        Owner::Itself(_) => is_padded(r, s, it),
        Owner::Variable(_) => is_padded(r, s, it) && is_left_alone(r, s, false, position),
        Owner::Short(_, until) | Owner::Caller(until) => {
            is_padded(r, s, it) && last_use(r, s, position) <= until
        }
        Owner::Program => is_left_alone(r, s, true, position),
        Owner::Gone => false,
    }
}

/// A callee may use whole words of an argument's memory, so a field has to start at a word.
fn is_padded<level l>(r: &mut Reader, s: &mut Written<'_, '_>, it: Instruction) -> bool
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.old × (it.op ≡ Op.Extract → it.a < row_total r.old) }
    requires named { it.op ≡ Op.Extract → GivesValue r.old s.old it.a }
    ensures meaning { FindsAtWord (both r.old s.old) (both r.new s.new) it result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.old r.new s.new }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if let Op::Extract = it.op {
        let whole = r.at(s, it.a).ty;
        values::offset(r, s, whole, it.b >> 16, it.b & 0xffff) % 8 == 0
    } else {
        true
    }
}

fn is_left_alone<level l>(
    r: &mut Reader,
    s: &Written<'_, '_>,
    is_shared: bool,
    position: u32,
) -> bool
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.now × (position < row_total r.old) }
    ensures meaning { FindsSpared (both r.old s.now) (both r.new s.now) is_shared position result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.now r.new s.now }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let last = last_use(r, s, position);
    if last > position + LONGEST_LOAN {
        return false;
    }
    for later in position + 1..last {
        let it = r.at(s, later);
        match it.op {
            Op::Loop => return false,
            Op::Store | Op::Call | Op::Other | Op::EndStorage if is_shared => return false,
            Op::Set if !is_shared && r.variable(it.c).ty.form == Form::Memory => return false,
            _ => {}
        }
    }
    true
}

pub fn copied<level l>(l: &mut Lowerer, value: Datum) -> Datum
where
    l >= 1,
    logic l
    requires { IsBacked l.old × DatumExists l.old value × (value.ty.form ≡ Form.Memory) }
    ensures copies { CopiesValue l.old l.new value result }
    ensures lists { SameLists l.old l.new }
    ensures exists { YieldsExisting l.old l.new result }
    ensures flows { KeepsFlow l.old.b l.new.b }
{
    let room = l.room(value.ty.size);
    let to = address::address(&l.b, room);
    memory::store(l, to, value);
    value.ty.at(room)
}

/// Two places of one size are the same or apart, if either is a whole storage.
pub fn may_overlap(r: &Reader, to: Address, source: u32) -> bool
    requires exist {
        IsIndexed r.now.l.b
        × AddressExists r.now.l.b to
        × ValueExists r.now.l.b (value_at r.now source).at
    }
    requires inside { (source < length r.now.own.values) × (source < length r.now.own.owners) }
    ensures { result ≡ false → CannotOverlap r.now to source }
{
    let (value, b) = (r.own.values.item(source), &r.l.b);
    let is_plain = to.index == ANY && to.offset == 0;
    matches!(r.own.owners.item(source), Owner::Program)
        && !(is_plain && is_whole(b, to.base, value.ty.size))
        && !is_whole(b, value.at, value.ty.size)
}

/// Then the store has nothing to do, as when a future's parameter moves to a variable in its own field.
pub fn is_at(b: &Builder, pointer: Value, to: Address) -> bool
    requires { IsIndexed b.now × ValueExists b.now pointer }
    ensures { IsTrue result → Has b.now pointer → Finds b.now b.now (reached to) (known_value pointer) }
{
    let from = address::address(b, pointer);
    (from.base == to.base)
        & (from.index == to.index)
        & (from.scale == to.scale)
        & (from.offset == to.offset)
}

fn is_whole(b: &Builder, pointer: Value, size: u32) -> bool
    requires { IsIndexed b.now × ValueExists b.now pointer }
    ensures { IsTrue result → IsAllOf b.now pointer size }
{
    let op = b.at(pointer);
    if op.kind != Kind::Frame || op.d != 0 {
        return false;
    }
    b.objects.item(op.c).size == size && is_open(b, op.c)
}

fn is_open(b: &Builder, object: u32) -> bool
    requires { IsIndexed b.now }
    ensures { IsTrue result → IsOpenIn b.now object }
{
    let mut scope = b.scope;
    while scope < SHARED && scope > object {
        scope = b.objects.item(scope).outer;
    }
    scope == object
}

/// Where the next instruction would copy a large value to, if that is its only use.
pub fn destination<level l>(
    r: &mut Reader,
    s: &mut Written<'_, '_>,
    position: u32,
    may_set: bool,
    may_store: bool,
) -> Value
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside {
        TablesFit r.old s.old
        × (position < row_total r.old)
        × (IsTrue may_store → GoesOnFrom r.old s.old position)
    }
    ensures meaning {
        FindsRoom (both r.old s.old) (both r.new s.new) position may_set may_store result
    }
    ensures exists { GoesOnWith r.old r.new result }
    ensures same { MayPass r.old s.old r.new s.new position (¬ (result ≡ 0)) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if last_use(r, s, position) != position + 1 {
        return ANY;
    }
    let (ty, next) = (r.at(s, position).ty, r.at(s, position + 1));
    match next.op {
        Op::Return if r.code.result == ty => calls::result_room(&r.l),
        Op::Set if may_set && values::variable_type(r, s, next.c) == ty => {
            // No room is always right: the value is copied instead.
            let variable = r.variable(next.c);
            if variable.ty.form == Form::Memory {
                variable.at
            } else {
                ANY
            }
        }
        Op::Store if may_store && next.c == ty && next.a != position => values::word(
            r, s, next.a,
        ).at,
        _ => ANY,
    }
}

/// Of what begins a structure, where that ends.
pub fn last_use<level l>(r: &mut Reader, s: &Written<'_, '_>, value: u32) -> u32
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.now × (value < row_total r.old) }
    ensures meaning { FindsLastUse (both r.old s.now) (both r.new s.now) value result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.now r.new s.now × (result < row_total r.old) }
    ensures noted { AreNoted r.new.own.last_uses (row_total r.old) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if r.own.last_uses.is_empty() {
        note_all_uses(r, s);
    }
    r.own.last_uses.item(value)
}

pub fn note_all_uses<level l>(r: &mut Reader, s: &Written<'_, '_>)
where
    l >= 1,
    logic l
    requires { CanRead r.old s.now }
    ensures keeps { OnlyNotes r.old r.new }
    ensures notes {
        (source : Source)
        → IsAbout source (both r.old s.now)
        → r.new.own.last_uses ≡ map (last_use (frame_in source)) (positions (frame_in source))
    }
    ensures same { AreNoted r.new.own.last_uses (row_total r.old) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    r.own.last_uses.fill(r.code.instructions.len, 0);
    for position in 0..r.code.instructions.len {
        note_uses(r, s, position);
        note_end(r, s, position);
    }
}

#[inline(always)]
fn note_uses<level l>(r: &mut Reader, s: &Written<'_, '_>, position: u32)
where
    l >= 1,
    logic l
    requires {
        CanRead r.old s.now
        × AreNoted r.old.own.last_uses (row_total r.old)
        × (position < row_total r.old)
    }
    ensures keeps { OnlyNotes r.old r.new }
    ensures notes {
        (source : Source)
        → IsAbout source (both r.old s.now)
        → position < length (frame_in source).listing
        → Notes r.old.own.last_uses r.new.own.last_uses
            (operands_of (frame_in source) (at (frame_in source) position))
            position
    }
    ensures same { AreNoted r.new.own.last_uses (row_total r.old) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let it = r.at(s, position);
    if ops::reads_a(it.op) {
        note_use(r, it.a, position);
    }
    if ops::reads_b(it.op) {
        note_use(r, it.b, position);
    }
    if ops::reads_list(it.op) {
        note_list(r, s, it, position);
    }
}

#[inline(always)]
fn note_end<level l>(r: &mut Reader, s: &Written<'_, '_>, position: u32)
where
    l >= 1,
    logic l
    requires {
        CanRead r.old s.now
        × AreNoted r.old.own.last_uses (row_total r.old)
        × (position < row_total r.old)
    }
    ensures keeps { OnlyNotes r.old r.new }
    ensures notes {
        (source : Source)
        → IsAbout source (both r.old s.now)
        → position < length (frame_in source).listing
        → Notes r.old.own.last_uses r.new.own.last_uses
            (ended_by (at (frame_in source) position))
            position
    }
    ensures same { AreNoted r.new.own.last_uses (row_total r.old) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let it = r.at(s, position);
    if ops::closes(it.op) {
        note_use(r, it.c, position);
    }
}

fn note_list(r: &mut Reader, s: &Written<'_, '_>, it: Instruction, position: u32)
    requires {
        CanRead r.old s.now
        × IsRowAt r.old s.now position it
        × (has_list (op_of it.op) ≡ true)
        × AreNoted r.old.own.last_uses (row_total r.old)
    }
    ensures keeps { OnlyNotes r.old r.new }
    ensures notes {
        Notes r.old.own.last_uses r.new.own.last_uses
          (slice (tables_in s.now).lists it.a it.b)
          position
    }
    ensures same { AreNoted r.new.own.last_uses (row_total r.old) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    for index in 0..it.b {
        let source = listed(s, it.a + index);
        note_use(r, source, position);
    }
}

#[inline(always)]
fn note_use(r: &mut Reader, value: u32, position: u32)
    requires {
        (value < 2 ^ 31 → value < row_total r.old)
        × AreNoted r.old.own.last_uses (row_total r.old)
        × (position < row_total r.old)
    }
    ensures keeps { OnlyNotes r.old r.new }
    ensures notes { Notes r.old.own.last_uses r.new.own.last_uses [ value ] position }
    ensures same { AreNoted r.new.own.last_uses (row_total r.old) }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    if value < CONSTANT {
        r.own.last_uses.put(value, position);
    }
}
