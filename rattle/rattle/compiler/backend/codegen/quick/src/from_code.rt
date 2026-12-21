// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Reads a function from the specializer. It declines any that needs tables of its own.
//!
//! A large value stays where it is for as long as nothing can write there, and is built where it
//! is going.

ghost { from Rattle.flat.specs.Internal.Code.Computing use IsValueRow };
ghost {
  from Rattle.flat.specs.Internal.Code.Control use
    FirstExitsWell, IsAction, IsLeaf, IsRowOf, ReadsFirst, ReadsStatement, gives_no_value
};
ghost {
  from Rattle.flat.specs.Internal.Code.Entering use
    Clears, DeclaresVariables, Expects, KeepsParameters, ReadsParameters, ReadsWhole
};
ghost {
  from Rattle.flat.specs.Internal.Code.Entries use
    GoesOn, HasVariables, HoldsExisting, IsBetween, KnowsTypes
};
ghost { from Rattle.flat.specs.Internal.Code.Handle use IsKept, store_of, tables_in };
ghost { from Rattle.flat.specs.Internal.Code.Loans use IsNotedAsGone };
ghost { from Rattle.flat.specs.Internal.Code.Made use HaveArrived };
ghost {
  from Rattle.flat.specs.Internal.Code.Reading use HasItem, IsSmall, IsStoredAt, both, variable_at
};
ghost {
  from Rattle.flat.specs.Internal.Code.Sized use
    AreAimed, CanRead, HasLanded, IsFitting, IsRowAt, KeepsValues, MakesFor, NamesType,
    OperandExists, PassesOne, RowsFit, SameBelow, SameRows, SameSizes, SameText, SameValues,
    StillFits, TablesFit, row_total, rows_of
};
ghost { from Rattle.flat.specs.Internal.Existing use IsIndexed };
ghost { from Rattle.flat.specs.Internal.Flow use HasFlow, KeepsFlow, finished };
ghost {
  from Rattle.flat.specs.Internal.Holding use ArgumentsFit, DatumExists, HomeExists, IsBacked
};
ghost { from Rattle.flat.specs.Ready use IsReadIn };
ghost { from Rattle.flat.specs.View use IsCounted, program_of };
ghost { from Rattle.flat.types use data-Form as Form };
ghost { from Rattle.flat_ir.specs.Program use IsShaped };
ghost { from Rattle.flat_rules.specs.Knowing use AreAvailable };
ghost { from Rattle.specializer.specs.Handles use SameCode, specializer_in };
ghost { use Rattle.specializer.specs.Inside };
ghost { from Rattle.specializer.specs.Internal.Homes use HasScalars };
ghost { from Rattle.specializer.specs.Internal.Tables use op_of };
ghost { from Rattle.specializer.specs.Session use Names, Stays };
ghost { from Rattle.specializer_passes.specs.Needed use falls_through };
ghost { from Rattle.specializer_passes.specs.Nested use opens };
ghost { from Rattle.specializer_rules.specs.Building use can_be_read };
ghost { from Rattle.specializer_rules.specs.Source use closes };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { use RattleSpecializer.Code as Meant };
ghost { from native.List use get_or };

mod arrivals;
mod compute;
mod control;
mod forms;
mod lists;
mod loans;
mod ops;
mod others;
mod roads;
mod rooms;
mod values;
mod vectors;

use crate::calls::passing;
use crate::data::doubles::Doubles;
use crate::data::{Datum, EMPTY, Form, Lowerer, Type};
use crate::from_code::forms::Forms;
use crate::from_code::rooms::Rooms;
use crate::table::Table;
use crate::{calls, data};
use base::ItemId;
use flat_ir::{Kind, LASTING, NONE, Object, byte, marker, shifted_up};
use specializer::Written;
use specializer::code::{Code, Instruction, NO_CODE, Op};
use specializer::table::Span;
use vectors::Ahead;
use x64_backend::Passing;

/// Whose memory a large value is in.
#[derive(Clone, Copy)]
enum Owner {
    /// The caller's, or one of this many first objects.
    Itself(u32),
    /// A room that is open up to this position, or one around it.
    Short(Object, u32),
    /// The caller's, up to this position. It may be the place for the result.
    Caller(u32),
    Variable(u32),
    Program,
    /// It has been put where it was going. Of a block, that it has an exit.
    Gone,
}

/// No value has this type.
const MISSING: Type = Type {
    form: Form::Words,
    size: NONE,
};

#[derive(Clone, Copy)]
struct Known {
    ty: Type,
    doubles: Doubles,
}

/// What one function leaves for the next is only room, and the scalars' types.
#[derive(Drop)]
struct Buffers {
    types: Forms,
    /// A block or a loop has its label here.
    values: Table<Datum>,
    owners: Table<Owner>,
    variables: Table<Datum>,
    /// Empty until it is needed.
    last_uses: Table<u32>,
    rooms: Rooms,
}

impl Buffers {
    fn new() -> Buffers {
        Buffers {
            types: Forms::new(),
            values: Table::new(),
            owners: Table::new(),
            variables: Table::new(),
            last_uses: Table::new(),
            rooms: Rooms::new(),
        }
    }
}

/// It serves one function after another.
#[derive(Drop)]
pub struct Reader {
    pub l: Lowerer,
    own: Buffers,
    code: Code,
    has_doubles: bool,
    /// Whether it declined the latest code for that.
    pub needs_table: bool,
}

/// Says whether the function is supported.
pub fn read<level l>(s: &mut Written<'_, '_>, r: &mut Reader) -> bool
where
    l >= 1,
    logic l
    ensures keeps { IsKept s.old s.new }
    ensures reads {
        IsTrue result
        → IsReadIn (specializer_in s.old) (specializer_in s.new) s.old.code (program_of r.new.l.b) (
            IsShaped (program_of r.new.l.b)
            × IsCounted r.new.l.b
            × AreAvailable (program_of r.new.l.b))
    }
    ensures exists { IsTrue result → IsIndexed r.new.l.b }
{
    r.code = readable_code(s);
    store_is_small(s);
    r.own.types.forget();
    let (ahead, has_doubles) = vectors::look_ahead(r, s);
    r.needs_table = matches!(ahead, Ahead::Table);
    if r.needs_table {
        return false;
    }
    r.l.has_lanes = matches!(ahead, Ahead::Lanes);
    r.has_doubles = has_doubles;
    r.whole(s);
    r.l.has_succeeded()
}

fn readable_code<level l>(s: &mut Written<'_, '_>) -> Code
where
    l >= 1,
    logic l
    ensures same {
        (result ≡ s.old.code) × (specializer_in s.new ≡ specializer_in s.old) × IsKept s.old s.new
    }
    ensures is_readable { Inside.IsReadable (tables_in s.new) result }
    ensures scalars { HasScalars (tables_in s.new) }
{
    s.show();
    s.code()
}

/// Each table's length is a `u32`.
#[inline(always)]
fn store_is_small(s: &Written<'_, '_>)
    ensures meaning { IsSmall (store_of s.now) }
    ensures tables { Inside.IsSmall (tables_in s.now) }
{
    let store = s.store();
    let _lengths = (
        store.instructions.len(),
        store.lists.len(),
        store.arms.len(),
        store.keys.len(),
    );
}

impl Reader {
    pub fn new() -> Reader {
        Reader {
            l: Lowerer::new(),
            own: Buffers::new(),
            code: NO_CODE,
            has_doubles: false,
            needs_table: false,
        }
    }

    fn whole<level l>(&mut self, s: &mut Written<'_, '_>)
    where
        l >= 1,
        logic l
        requires exist { KnowsTypes self.old }
        requires inside { CanRead self.old s.old }
        ensures meaning { ReadsWhole (both self.old s.old) (both self.new s.new) }
        ensures exists { IsBacked self.new.l }
    {
        self.clear();
        self.parameters(s);
        self.variables(s);
        control::body(self, s, self.code.parameter_count, NONE);
        if self.l.b.is_reached {
            self.l.b.stop(marker(Kind::Unreachable, 0, 0));
        }
    }

    fn clear(&mut self)
        requires { KnowsTypes self.old }
        ensures meaning { Clears self.old self.new }
        ensures exists { HoldsExisting self.new × (self.new.l.arguments ≡ []) }
        ensures flows { HasFlow self.new.l.b finished }
        ensures between { IsBetween self.new }
    {
        let count = self.code.instructions.len;
        self.l.clear();
        // An instruction that gives no value keeps these.
        self.own.values.fill(count, MISSING.at(NONE));
        self.own.owners.fill(count, Owner::Itself(0));
        self.own.variables.clear();
        self.own.last_uses.clear();
        self.own.rooms.clear();
    }

    fn parameters<level l>(&mut self, s: &mut Written<'_, '_>)
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside { RowsFit self.old s.old × (self.old.l.arguments ≡ []) }
        requires made { HaveArrived self.old.own.values self.old.own.owners 0 }
        ensures meaning { ReadsParameters (both self.old s.old) (both self.new s.new) }
        ensures exists { GoesOn self.old self.new }
        ensures same {
            RowsFit self.new s.new
            × SameRows self.old s.old self.new s.new
            × (self.new.own.variables ≡ self.old.own.variables)
        }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
        ensures made {
            HaveArrived self.new.own.values self.new.own.owners self.old.code.parameter_count
        }
    {
        self.expect_parameters(s);
        let doubles = self.parameter_doubles(s);
        let returned = values::type_of(self, s, self.code.result);
        calls::receive_parameters(&mut self.l, returned, doubles);
        let may_overlap = calls::returning(returned) == Passing::Address;
        let until = arrivals::shared_until(self, s, may_overlap);
        self.keep_parameters(may_overlap && until == NONE, until);
        self.l.arguments.clear();
    }

    fn expect_parameters<level l>(&mut self, s: &mut Written<'_, '_>)
    where
        l >= 1,
        logic l
        requires exist { KnowsTypes self.old × ArgumentsFit self.old.l }
        requires inside { CanRead self.old s.old }
        ensures meaning {
            Expects (both self.old s.old) (both self.new s.new) self.old.code.parameter_count
        }
        ensures exists {
            ArgumentsFit self.new.l
            × (self.new ≡ record self.old {
              l.arguments = self.new.l.arguments;
              l.is_supported = self.new.l.is_supported;
              own.types = self.new.own.types;
            })
            × KnowsTypes self.new
        }
        ensures same {
            SameText s.old s.new
            × (length self.new.l.arguments
                ≡ length self.old.l.arguments + self.old.code.parameter_count)
        }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
    {
        for position in 0..self.code.parameter_count {
            let term = self.at(s, position).ty;
            let ty = values::type_of(self, s, term);
            self.l.arguments.push((ty.at(NONE), passing(ty)));
        }
    }

    /// A byte for each of the first eight.
    fn parameter_doubles(&self, s: &Written<'_, '_>) -> u64
        requires { CanRead self.now s.now }
    {
        let mut all = 0;
        if !self.has_doubles {
            return all;
        }
        for position in 0..self.code.parameter_count.min(8) {
            let own = values::doubles(self, self.at(s, position).ty);
            all |= shifted_up(own as u64, byte(position * 8));
        }
        all
    }

    /// The caller may have passed the place for the result.
    fn keep_parameters<level l>(&mut self, copies: bool, until: u32)
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside {
            (length self.old.l.arguments ≤ length self.old.own.values)
            × (length self.old.l.arguments ≤ length self.old.own.owners)
        }
        requires made { HaveArrived self.old.own.values self.old.own.owners 0 }
        ensures meaning {
            KeepsParameters self.old self.new copies until (length self.old.l.arguments)
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { SameSizes self.old self.new }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
        ensures made {
            HaveArrived self.new.own.values self.new.own.owners (length self.old.l.arguments)
        }
    {
        for index in 0..self.l.arguments.len() {
            let mut value = self.l.arguments.item(index).0;
            if copies && value.ty.form == Form::Memory {
                value = loans::copied(&mut self.l, value);
            }
            let owner = arrivals::first_owner(until, value.ty.form, self.l.b.objects.len());
            self.own.values.put(index, value);
            self.own.owners.put(index, owner);
        }
    }

    fn variables<level l>(&mut self, s: &mut Written<'_, '_>)
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside { RowsFit self.old s.old × (self.old.own.variables ≡ []) }
        ensures meaning {
            DeclaresVariables
              (both self.old s.old)
              (both self.new s.new)
              self.old.code.variables.len
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { StillFits self.old s.old self.new s.new }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
        ensures made {
            (self.new.own.values ≡ self.old.own.values)
            × (self.new.own.owners ≡ self.old.own.owners)
        }
    {
        for number in 0..self.code.variables.len {
            let term = values::variable_type(self, s, number);
            let ty = values::type_of(self, s, term);
            let kept = vectors::home_for(self, s, term, ty);
            let variable = self.l.variable(kept);
            self.own.variables.push(variable);
        }
    }

    #[inline(always)]
    fn at(&self, s: &Written<'_, '_>, position: u32) -> Instruction
        requires { CanRead self.now s.now × (position < row_total self.now) }
        ensures meaning { IsStoredAt (both self.now s.now) position result }
        ensures same { IsRowAt self.now s.now position result }
    {
        s.store()
            .instructions
            .item(self.code.instructions.start + position)
    }

    #[inline(always)]
    fn variable(&self, number: u32) -> Datum
        requires { HasVariables self.now × (number < length self.now.own.variables) }
        ensures is_listed { HasItem self.now.own.variables number result }
        ensures form { result.ty.form ≡ (variable_at self.now number).ty.form }
        ensures if_large { result.ty.form ≡ Form.Memory → number < length self.now.own.variables }
        ensures exists { HomeExists self.now.l result }
    {
        self.own.variables.item(number)
    }

    /// Gives the position after it.
    #[inline(always)]
    fn leaf<level l>(&mut self, s: &mut Written<'_, '_>, it: Instruction, position: u32) -> u32
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires between { IsBetween self.old }
        requires inside {
            IsFitting self.old s.old position it
            × AreAimed (rows_of self.old s.old) self.old position
            × (opens (op_of it.op) ≡ false)
        }
        requires made {
            HasLanded self.old s.old
            × ¬ (op_of it.op ≡ Meant.switch)
            × (closes (op_of it.op) ≡ false)
        }
        ensures meaning {
            ReadsFirst
              (both self.old s.old)
              (both self.new s.new)
              (IsLeaf it position)
              position result
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { PassesOne self.old s.old self.new s.new position result }
        ensures flows {
            FirstExitsWell (both self.old s.old) (both self.new s.new) (IsLeaf it position) position
        }
        ensures made { MakesFor self.old s.old self.new s.new result }
    {
        self.l.inner = self.own.rooms.release(position);
        let next = self.instruction(s, it, position);
        self.l.inner = LASTING;
        next
    }

    #[inline(always)]
    fn instruction<level l>(
        &mut self,
        s: &mut Written<'_, '_>,
        it: Instruction,
        position: u32,
    ) -> u32
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside {
            IsFitting self.old s.old position it
            × AreAimed (rows_of self.old s.old) self.old position
            × (opens (op_of it.op) ≡ false)
        }
        requires made {
            HasLanded self.old s.old
            × ¬ (op_of it.op ≡ Meant.switch)
            × (closes (op_of it.op) ≡ false)
        }
        ensures meaning {
            ReadsFirst
              (both self.old s.old)
              (both self.new s.new)
              (IsLeaf it position)
              position result
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { PassesOne self.old s.old self.new s.new position result }
        ensures flows {
            FirstExitsWell (both self.old s.old) (both self.new s.new) (IsLeaf it position) position
        }
        ensures made { MakesFor self.old s.old self.new s.new result }
    {
        if ops::gives_no_value(it.op) {
            self.act(s, it, position);
            position + 1
        } else {
            self.value(s, it, position)
        }
    }

    #[inline(always)]
    fn act<level l>(&mut self, s: &mut Written<'_, '_>, it: Instruction, position: u32)
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside {
            IsFitting self.old s.old position it
            × AreAimed (rows_of self.old s.old) self.old position
        }
        requires made { HasLanded self.old s.old × (gives_no_value (op_of it.op) ≡ true) }
        ensures meaning {
            ReadsFirst
              (both self.old s.old)
              (both self.new s.new)
              (IsAction it position)
              position
              (position + 1)
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { SameValues self.old s.old self.new s.new }
        ensures flows {
            FirstExitsWell
              (both self.old s.old)
              (both self.new s.new)
              (IsAction it position)
              position
        }
        ensures made { MakesFor self.old s.old self.new s.new (position + 1) }
    {
        match it.op {
            Op::Set => self.set(s, it, position),
            Op::Store => self.store(s, it, position),
            Op::Exit => control::exit(self, it.c),
            Op::Return => {
                let value = values::value(self, s, it.a);
                calls::return_value(&mut self.l, value);
            }
            Op::Abort(kind) => calls::abort(&mut self.l, kind),
            Op::Unreachable => self.l.b.stop(marker(Kind::Unreachable, 0, 0)),
            _ => {}
        }
    }

    #[inline(always)]
    fn set<level l>(&mut self, s: &mut Written<'_, '_>, it: Instruction, position: u32)
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside {
            TablesFit self.old s.old
            × OperandExists self.old s.old it.a
            × (it.c < self.old.code.variables.len)
        }
        ensures meaning {
            ReadsStatement
              (both self.old s.old)
              (both self.new s.new)
              (IsRowOf Meant.set it position)
              position
              (position + 1)
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { KeepsValues self.old s.old self.new s.new }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
    {
        let variable = self.variable(it.c);
        let is_vector = vectors::is_vector(self, s, it.c, variable);
        let is_pair = vectors::is_pair(self, s, it.c, variable);
        let value = values::value(self, s, it.a);
        if is_vector {
            return data::vectors::set(&mut self.l, variable.at, value);
        } else if is_pair {
            return data::halves::set(&mut self.l, variable, value);
        }
        self.l.set(variable, value);
    }

    #[inline(always)]
    fn store<level l>(&mut self, s: &mut Written<'_, '_>, it: Instruction, position: u32)
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside {
            TablesFit self.old s.old
            × OperandExists self.old s.old it.a
            × OperandExists self.old s.old it.b
        }
        requires named { NamesType self.old s.old it.c }
        ensures meaning {
            ReadsStatement
              (both self.old s.old)
              (both self.new s.new)
              (IsRowOf Meant.store it position)
              position
              (position + 1)
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { KeepsValues self.old s.old self.new s.new }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
    {
        let to = values::address(self, s, it.a);
        let mut value = values::value(self, s, it.b);
        let stored = values::ty(self, s, it.c);
        self.l.is_supported &= stored == value.ty;
        if value.ty.form == Form::Memory
            && value.at != NONE
            && loans::may_overlap(self, to, it.b)
            && !loans::is_at(&self.l.b, value.at, to)
        {
            value = loans::copied(&mut self.l, value);
        }
        data::halves::store(&mut self.l, to, value);
    }

    /// Gives the position after it, or after the next one if that has nothing left to do.
    #[inline(always)]
    fn value<level l>(&mut self, s: &mut Written<'_, '_>, it: Instruction, position: u32) -> u32
    where
        l >= 1,
        logic l
        requires exist { HoldsExisting self.old }
        requires inside {
            IsFitting self.old s.old position it
            × AreAimed (rows_of self.old s.old) self.old position
            × (opens (op_of it.op) ≡ false)
        }
        requires made { HasLanded self.old s.old × (falls_through (op_of it.op) ≡ true) }
        requires named { can_be_read (op_of it.op) ≡ true }
        ensures meaning {
            ReadsFirst
              (both self.old s.old)
              (both self.new s.new)
              (IsValueRow it position)
              position result
        }
        ensures exists { GoesOn self.old self.new }
        ensures same { PassesOne self.old s.old self.new s.new position result }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
        ensures made { MakesFor self.old s.old self.new s.new result }
    {
        let (value, is_placed) = compute::compute(self, s, it, position);
        if is_placed {
            let next = self.at(s, position + 1);
            if let Op::Return = next.op {
                calls::return_value(&mut self.l, value);
                self.note_placed(position, value);
                return position + 2;
            }
            self.note_placed(position, value);
            position + 2
        } else if value.ty.form == Form::Memory && self.l.is_supported {
            let kept = loans::settle(self, s, value, it, position);
            self.own.values.put(position, kept);
            position + 1
        } else {
            self.own.values.put(position, value);
            position + 1
        }
    }

    #[inline(always)]
    fn note_placed(&mut self, position: u32, value: Datum)
        requires exist { HoldsExisting self.old × DatumExists self.old.l value }
        requires inside {
            (position < length self.old.own.values) × (position < length self.old.own.owners)
        }
        ensures meaning { IsNotedAsGone self.old self.new position value }
        ensures exists { GoesOn self.old self.new }
        ensures same { SameSizes self.old self.new × SameBelow self.old self.new position }
        ensures flows { KeepsFlow self.old.l.b self.new.l.b }
    {
        self.own.owners.put(position, Owner::Gone);
        self.own.values.put(position, value);
    }
}

/// The function that a call names, and its generic arguments.
fn name_callee<level l>(
    r: &Reader,
    s: &mut Written<'_, '_>,
    it: Instruction,
    position: u32,
) -> (ItemId, Span)
where
    l >= 1,
    logic l
    requires { CanRead r.now s.old × IsRowAt r.now s.old position it × (op_of it.op ≡ Meant.call) }
    ensures same { SameCode s.old s.new }
    ensures stays { Stays s.old.session.old s.new.session.old }
    ensures names { Names s.old.session.old s.new.session.old it.c result.0 result.1.len }
{
    s.show();
    s.name_callee(it.c)
}

#[inline(always)]
fn listed(s: &Written<'_, '_>, index: u32) -> u32
    requires { index < length (tables_in s.now).lists }
    ensures { get_or (tables_in s.now).lists index 0 ≡ result }
{
    s.store().lists.item(index)
}
