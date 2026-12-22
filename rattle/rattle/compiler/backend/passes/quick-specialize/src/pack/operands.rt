// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes the locals, operands and terms that a statement names.

ghost {
  from Rattle.specializer.specs.Internal.Homes use
    AreAtHand, AreListedHoused, GivesHome, IsAtHand, IsHoused, folds_of
};
ghost {
  from Rattle.specializer.specs.Internal.Packing use
    AreOperandsFor, CanWriteArguments, CanWriteListed, GivesLocal, IsOperandFor, StacksTerms,
    WritesArguments
};
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use CanWrite };
ghost { from std.List use reverse };

use crate::code::{CONSTANT, Store, Value};
use crate::pack::homes::Homes;
use crate::table::{NONE, Span, Table};
use crate::terms::{SCALAR_COUNT, TermId, Terms, output, scalar_at};
use mir::{GenericArg, Local, Operand, TermIndex, Ty};

#[never_panics]
pub(super) fn write_arguments<level l>(
    terms: &mut Terms<'_>,
    arguments: Span,
    out: &mut Vec<GenericArg>,
)
where
    l >= 1,
    logic l
    requires { CanWriteArguments terms.old arguments }
    ensures { WritesArguments terms.old terms.new arguments arguments.len out.new }
{
    out.clear();
    for index in 0..arguments.len {
        let argument = terms.arguments.item(arguments.at(index));
        out.push(GenericArg::Known(output::write(terms, argument)));
    }
}

#[never_panics]
pub(super) fn stack_operands(store: &Store<'_>, homes: &Homes, list: Span, out: &mut Table<Operand>)
    requires at_hand { AreAtHand store.now (length homes.now.values) list.start list.len }
    requires housed { AreListedHoused store.now homes.now.values list.start list.len }
    ensures { AreOperandsFor store.now homes.now.values list (reverse out.new) }
{
    out.clear();
    for later in 0..list.len {
        let value = store.lists.item(list.at(list.len - 1 - later));
        out.push(operand_of(store, homes, value));
    }
}

#[never_panics]
pub(super) fn stack_terms<level l>(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    list: Span,
    are_terms: bool,
    out: &mut Table<(Ty, TermIndex)>,
)
where
    l >= 1,
    logic l
    requires { CanWriteListed store.now terms.old list.start list.len }
    ensures stacks { StacksTerms store.now terms.old terms.new list list.len are_terms out.new }
    ensures count { length out.new ≡ list.len }
{
    out.clear();
    for later in 0..list.len {
        let term = store.lists.item(list.at(list.len - 1 - later));
        out.push(if are_terms {
            (Ty::Unit, output::write(terms, term))
        } else {
            (output::write_type(terms, term), 0)
        });
    }
}

#[inline]
#[never_panics]
pub(super) fn add_operands(store: &Store<'_>, homes: &Homes, list: Span, out: &mut Vec<Operand>)
    requires at_hand { AreAtHand store.now (length homes.now.values) list.start list.len }
    requires housed { AreListedHoused store.now homes.now.values list.start list.len }
    ensures { AreOperandsFor store.now homes.now.values list out.new }
{
    out.clear();
    for index in 0..list.len {
        let value = store.lists.item(list.at(index));
        out.push(operand_of(store, homes, value));
    }
}

#[inline(always)]
#[never_panics]
pub(super) fn operand_of(store: &Store<'_>, homes: &Homes, value: Value) -> Operand
    requires at_hand { IsAtHand store.now (length homes.now.values) value }
    requires housed { IsHoused homes.now.values value }
    ensures { IsOperandFor store.now homes.now.values value result }
{
    if value < CONSTANT {
        let home = homes.usage(value).home;
        let holds = home != NONE;
        prove! { holds ≡ true };
        return Operand::Copy(home);
    }
    let constant = store.constants.item(value - CONSTANT);
    Operand::Constant(scalar_at(constant.ty), constant.bits)
}

/// Values that aren't scalars take turns in a local, so that copies of a statement need only one.
#[inline]
#[never_panics]
pub(super) fn local_for<level l>(
    terms: &mut Terms<'_>,
    homes: &mut Homes,
    locals: &mut Table<Ty>,
    value: Value,
    ty: TermId,
) -> Local
where
    l >= 1,
    logic l
    requires { (value < length homes.old.values) × CanWrite terms.old ty }
    ensures folds { folds_of homes.new.values ≡ folds_of homes.old.values }
    ensures housed { GivesHome homes.old.values homes.new.values value }
    ensures gives {
        GivesLocal terms.old terms.new homes.old.values homes.new.values locals.old locals.new value
          ty result
    }
{
    let home = homes.usage(value).home;
    if home != NONE {
        return home;
    }
    if ty >= SCALAR_COUNT {
        if let Some(earlier) = homes.spares.exchange(&homes.values, value, ty) {
            let spare = homes.take_from(earlier);
            homes.give_own(value, spare, ty);
            return spare;
        }
    }
    let written = output::write_type(terms, ty);
    let local = locals.push(written);
    homes.give_own(value, local, ty);
    local
}
