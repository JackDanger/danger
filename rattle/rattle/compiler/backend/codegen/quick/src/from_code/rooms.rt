// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Large values take turns in the frame. A room is inside those that are open when it is made.

ghost { from Rattle.flat.specs.Internal.Code.Entries use GoesOn, HoldsExisting };
ghost {
  from Rattle.flat.specs.Internal.Code.Loans use FindsUntil, HoldsRoom, IsEnding, IsSpent, Releases
};
ghost { from Rattle.flat.specs.Internal.Code.Reading use both };
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    KeepsValues, OwnsAnew, SameValues, TablesFit, row_total
};
ghost { from Rattle.flat.specs.Internal.Existing use ValueExists };
ghost { from Rattle.flat.specs.Internal.Flow use KeepsFlow };
ghost { from Rattle.flat.specs.Open use marker };
ghost { from Rattle.flat_ir.types use Kind as Kinds };
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code };

use crate::data::{Form, padded};
use crate::from_code::{Owner, Reader, loans};
use crate::table::Table;
use flat_ir::{ANY, Kind, NONE, Object, Op, SHARED, Value};
use limits::{MAX_SPENT_ROOMS, MAX_STEPS_TO_A_LAST_USE, MAX_STEPS_TO_FIRST_LAST_USE};
use specializer::Written;
use specializer::code::{self, Instruction};

#[derive(Clone, Copy)]
pub struct Held {
    object: Object,
    until: u32,
}

#[derive(Drop)]
pub struct Rooms {
    /// The innermost comes last.
    held: Table<Held>,
    /// A room that was held until before this position may be free.
    released: u32,
}

impl Rooms {
    pub fn new() -> Rooms {
        Rooms {
            held: Table::new(),
            released: 0,
        }
    }

    pub fn clear(&mut self)
        ensures { (self.new.held ≡ []) × (self.new.released ≡ 0) }
    {
        self.held.clear();
        self.released = 0;
    }

    /// Gives the innermost room that stays open.
    #[inline(always)]
    pub fn release(&mut self, position: u32) -> Object
        ensures { Releases self.old self.new position result }
    {
        self.released = position;
        let mut count = self.held.len();
        while count > 0 {
            let last = self.held.item(count - 1);
            if last.until >= self.released {
                self.held.truncate(count);
                return last.object;
            }
            count -= 1;
        }
        self.held.clear();
        SHARED
    }

    /// Whether nothing needs what this object holds after this position.
    fn is_spent(&self, object: Object, position: u32) -> bool
        ensures { IsTrue result → IsSpent self.now.held object position }
    {
        let mut count = self.held.len();
        for _ in 0..MAX_SPENT_ROOMS {
            if count == 0 {
                return true;
            }
            let last = self.held.item(count - 1);
            if last.object != object || last.until > position {
                return last.object != object;
            }
            count -= 1;
        }
        false
    }
}

/// The innermost room, if it has this size, an argument starts it and this call is the last to need
/// it. `ANY` otherwise.
pub fn ending(r: &Reader, size: u32, position: u32) -> Value
    requires { HoldsExisting r.now × (size + 7 < 2 ^ 32) }
    ensures meaning { ¬ (result ≡ 0) → IsEnding r.now position result size }
    ensures exists { ValueExists r.now.l.b result }
{
    let object = r.l.inner;
    if object >= SHARED || !r.own.rooms.is_spent(object, position) {
        return ANY;
    }
    let room = r.l.b.objects.item(object);
    if room.size != padded(size) || room.align != 8 {
        return ANY;
    }
    for index in 0..r.l.arguments.len() {
        let (argument, _) = r.l.arguments.item(index);
        if argument.ty.form == Form::Memory
            && argument.at != NONE
            && makes(r.l.b.ops.item(argument.at), object)
        {
            return argument.at;
        }
    }
    ANY
}

fn makes(op: Op, object: Object) -> bool
    ensures { IsTrue result → op ≡ record (marker Kinds.Frame object) { x = 1 } }
{
    op.kind == Kind::Frame
        && (op.width, op.x, op.class) == (8, 1, 8)
        && (op.a, op.b, op.c, op.d) == (ANY, ANY, object, 0)
}

/// The value is in the room that was made last.
pub fn hold<level l>(r: &mut Reader, s: &Written<'_, '_>, position: u32)
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.now × (position < row_total r.old) }
    ensures meaning { HoldsRoom (both r.old s.now) (both r.new s.now) position }
    ensures exists { GoesOn r.old r.new }
    ensures same { SameValues r.old s.now r.new s.now × OwnsAnew r.old r.new position }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let object = r.l.inner;
    if object < SHARED {
        let until = until(r, s, position);
        r.own.rooms.held.push(Held { object, until });
        r.own.owners.put(position, Owner::Short(object, until));
    } else {
        r.own
            .owners
            .put(position, Owner::Itself(r.l.b.objects.len()));
    }
}

/// The value is needed to the end of each loop that uses it. Its fields needn't be copied if they
/// are done with by then.
fn until<level l>(r: &mut Reader, s: &Written<'_, '_>, position: u32) -> u32
where
    l >= 1,
    logic l
    requires exist { HoldsExisting r.old }
    requires inside { TablesFit r.old s.now × (position < row_total r.old) }
    ensures meaning { FindsUntil (both r.old s.now) (both r.new s.now) position result }
    ensures exists { GoesOn r.old r.new }
    ensures same { KeepsValues r.old s.now r.new s.now }
    ensures flows { KeepsFlow r.old.l.b r.new.l.b }
{
    let mut last = loans::last_use(r, s, position);
    let share = MAX_STEPS_TO_FIRST_LAST_USE / r.l.b.objects.len().max(1);
    let steps = share.max(MAX_STEPS_TO_A_LAST_USE);
    for later in position + 1..position.saturating_add(steps) {
        if later > last {
            return last;
        }
        if prolongs(r.at(s, later), position) {
            last = last.max(r.own.last_uses.item(later));
        }
    }
    NONE
}

#[inline(always)]
fn prolongs(it: Instruction, value: u32) -> bool
    ensures { op_of it.op ≡ Code.loop → result ≡ true }
{
    match it.op {
        code::Op::Loop => true,
        code::Op::Extract => it.a == value,
        _ => false,
    }
}
