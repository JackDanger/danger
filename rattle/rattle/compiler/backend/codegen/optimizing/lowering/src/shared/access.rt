// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Loads, stores and words that go by a type's table.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of, place_of, rvalue_of };
ghost { from Rattle.o3_tracking.specs.Admitting use inputs_are_closed };
ghost { from Rattle.o3_tracking.specs.Builtins.Tables use its_align, its_size };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Has, HoldsFrame, IsSet as IsSet_, Knows, Stays, named_by, named_by_place, named_by_rvalue
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Closing use Closes, WalksOpen };
ghost { from Rattle.to_mid.specs.Internal.Shared.Routing use InvolvesOpen, IsLoose, ReadsOpen };
ghost {
  from Rattle.to_mid.specs.Internal.Shared.Tables.Accesses use GivesWord, MeasuresTerm, is_by_table
};
ghost { use RattleLanguage.Syntax as Mir };

use super::{Shared, aggregate, assign, copy, leaves, place, tag, taking};
use crate::builder::Word;
use crate::function::Lowering;
use crate::loans::{Loan, Source};
use crate::place::address;
use crate::{Declined, generic, loans};
use mir::{Local, Operand, Place, Rvalue, Statement, TermIndex, Ty};
use tables::SIZE;

pub(super) fn load<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    place: Place<'_>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_place place)
    }
    requires loose { IsLoose shared.old local }
    ensures value {
        WalksOpen pass.old pass.new shared.old shared.new
          (Mir.assign local (Mir.load (place_of place)))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    let from = place::address(pass, place, true);
    let loan = Loan {
        local,
        source: Source::Memory,
        is_whole: false,
    };
    taking::take(pass, shared, from, loan);
}

pub(super) fn store<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    place: Place<'_>,
    value: Operand,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (named_by_place place)
        × Knows pass.old (named_by value)
    }
    ensures value {
        WalksOpen pass.old pass.new shared.old shared.new
          (Mir.store (place_of place) (operand_of value))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !assign::is_open_type(pass, place.ty) && !shared.is_open(pass, value) {
        return leaves::lower_closed(pass, shared, Statement::Store(place, value));
    }

    let to = place::address(pass, place, true);
    copy::write(pass, shared, to, Source::Memory, value);
    loans::forget(&mut pass.loans, Source::Memory);
}

pub(super) fn assign_word<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    local: Local,
    rvalue: Rvalue<'_>,
)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old
        × HoldsFrame pass.old shared.old
        × Knows pass.old (suc local)
        × Knows pass.old (named_by_rvalue rvalue)
    }
    requires open { InvolvesOpen pass.old shared.old local rvalue }
    ensures value {
        WalksOpen pass.old pass.new shared.old shared.new
          (Mir.assign local (rvalue_of rvalue))
    }
    ensures exists { Stays pass.old pass.new × HoldsFrame pass.new shared.new }
{
    if !is_by_table(&rvalue) || !leaves::is_closed(pass, shared, Operand::Copy(local)) {
        return pass.out.declined = Some(Declined::Generic);
    }

    let value = word_value(pass, shared, rvalue);
    crate::assign::set_short(pass, local, value);
}

fn is_by_table(rvalue: &Rvalue<'_>) -> bool
    ensures { result ≡ is_by_table (rvalue_of rvalue.now) }
{
    match rvalue {
        Rvalue::VariantOf(_) | Rvalue::VariantAt(_) | Rvalue::AddressOf(_) => true,
        Rvalue::SizeOf(_) | Rvalue::AlignOf(_) => true,
        _ => false,
    }
}

fn word_value<level l>(pass: &mut Lowering<'_>, shared: &mut Shared, rvalue: Rvalue<'_>) -> Word
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old × HoldsFrame pass.old shared.old × Knows pass.old (named_by_rvalue rvalue)
    }
    requires given { is_by_table (rvalue_of rvalue) ≡ true }
    requires open { ReadsOpen pass.old shared.old rvalue }
    ensures value {
        Closes pass.old shared.old true
          (λ is_open. inputs_are_closed is_open (rvalue_of rvalue))
        → GivesWord pass.old pass.new shared.old shared.new (rvalue_of rvalue) result
    }
    ensures exists {
        Stays pass.old pass.new × Has pass.new.out result × HoldsFrame pass.new shared.new
    }
{
    match rvalue {
        Rvalue::VariantOf(Operand::Copy(local)) => {
            let (value, _) = aggregate::locate_local(pass, shared, Operand::Copy(local));
            tag::read_open_variant(&mut pass.out, value.table, value.pointer)
        }
        Rvalue::VariantAt(place) => {
            let (pointer, table) = place::locate(pass, place);
            tag::read_open_variant(&mut pass.out, table, pointer)
        }
        Rvalue::AddressOf(place) => {
            let address = place::address(pass, place, false);
            address::pointer(&mut pass.out, address)
        }
        Rvalue::SizeOf(Ty::Term(term)) => size_of(pass, term),
        Rvalue::AlignOf(Ty::Term(term)) => align_of(pass, term),
        // No constant has a variant.
        Rvalue::VariantOf(_) => pass.out.decline(Declined::Generic),
        _ => unreachable!(),
    }
}

fn size_of<level l>(pass: &mut Lowering<'_>, term: TermIndex) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { MeasuresTerm pass.old pass.new term its_size result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let table = place::lay_out(pass, term);
    generic::load_slot(&mut pass.out, table, SIZE)
}

fn align_of<level l>(pass: &mut Lowering<'_>, term: TermIndex) -> Word
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { MeasuresTerm pass.old pass.new term its_align result }
    ensures exists { Stays pass.old pass.new × Has pass.new.out result }
{
    let table = place::lay_out(pass, term);
    generic::align_in(&mut pass.out, table)
}
