// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls and returns of values that are in their own general registers.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from Rattle.to_mid.specs.Internal.Calls.Plain use AddsWords, AnswersIf, LowersIf };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasRegisters, HasWords, IsSet as IsSet_, Knows, Stays, greatest, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use AreSized, IsSized };
ghost {
  from Rattle.to_mid.specs.Internal.Statements use registers_for, types_of, word_for, words_for
};
ghost { from Rattle.to_mid.specs.Internal.Words.Pairs use IsShort };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from std.List use map };

use crate::builder::Word;
use crate::call::{callees, words};
use crate::function::Lowering;
use crate::pair;
use crate::pair::{is_slot, words_in};
use base::ItemId;
use mid::{Reg, Term};
use mir::{List, Local, Operand, Ty};
use o3_graph::Target;
use object::Symbol;

fn add_some<T: Copy>(list: &mut Vec<T>, total: u64, first: T, second: T)
    ensures { list.new ≡ list.old ++ take total [ first, second ] }
{
    if total == 0 {
        return;
    }
    list.push(first);
    if total > 1 {
        list.push(second);
    }
}

fn add_word(pass: &Lowering<'_>, words: &mut Vec<Word>, operand: Operand)
    requires {
        IsSet_ pass.now
        × HasWords pass.now.out words.old
        × Knows pass.now (named_by operand)
        × IsSized pass.now operand
    }
    ensures adds {
        words.new ≡ words.old
          ++ words_for pass.now.layouts.now (types_of pass.now) [ operand ]
    }
    ensures short { IsShort (word_for operand) }
    ensures exists { HasWords pass.now.out words.new }
{
    let pair = pair::pair(pass, operand);
    add_some(
        words,
        words_in(pass.layouts, pass.type_of(operand)),
        pair.low,
        pair.high,
    );
}

/// Adds the operands' words, and returns whether each takes a general register or none.
fn add_words(pass: &Lowering<'_>, words: &mut Vec<Word>, mut operands: List<'_, Operand>) -> bool
    requires {
        IsSet_ pass.now
        × HasWords pass.now.out words.old
        × Knows pass.now (greatest named_by operands)
        × AreSized pass.now operands
    }
    ensures value { AddsWords pass.now words.old words.new operands result }
    ensures exists { HasWords pass.now.out words.new }
{
    while let Some(operand) = operands.next() {
        if !pair::has_slot(pass, operand) {
            return false;
        }
        add_word(pass, words, operand);
    }
    true
}

fn registers(pass: &Lowering<'_>, local: Local) -> Vec<Reg>
    requires { IsSet_ pass.now × Knows pass.now (suc local) }
    ensures value { result ≡ registers_for pass.now.layouts.now (types_of pass.now) local }
    ensures exists { HasRegisters pass.now.out result }
{
    let mut registers = Vec::new();
    add_some(
        &mut registers,
        words_in(pass.layouts, pass.local_type(local)),
        Reg { id: local },
        pair::second_register(pass, local),
    );
    registers
}

/// Nothing has a part of the area here, so the callee may have all of it. A call of the function
/// itself keeps the first row, and calls that don't return keep one row for all.
fn may_leave(pass: &Lowering<'_>, id: ItemId, given: Ty) -> bool
    ensures { result ≡ true → pass.now.out.depth ≡ 0 }
{
    pass.out.depth == 0
        && !matches!(pass.layouts.fields(given), Some(shape) if shape.variant_count() == 0)
        && !callees::is_first(&pass.out, Target::Symbol(Symbol::Function(id)))
}

/// Returns whether the call is such a one.
pub(crate) fn call<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    id: ItemId,
    operands: List<'_, Operand>,
) -> bool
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
        LowersIf result pass.old pass.new
          (Mir.call local (Mir.function id []) (map operand_of operands))
    }
    ensures exists { Stays pass.old pass.new }
{
    let ty = pass.local_type(local);
    let mut words = Vec::new();
    let has_slot = is_slot(pass.layouts, ty);
    let have_slots = add_words(pass, &mut words, operands);
    if !has_slot || !have_slots {
        return false;
    }

    let returned = registers(pass, local);
    let leaves = may_leave(pass, id, ty);
    words::call_function(&mut pass.out, id, &words, &returned, leaves);
    pair::normalize(&mut pass.out, Reg { id: local }, ty);
    true
}

/// Makes such a call and returns its words as they come, since the bytes above a value are free.
/// Returns whether it could.
pub(crate) fn answer<level l>(
    pass: &mut Lowering<'_>,
    local: Local,
    id: ItemId,
    operands: List<'_, Operand>,
) -> bool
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
        AnswersIf result pass.old pass.new local
          (Mir.call local (Mir.function id []) (map operand_of operands))
    }
    ensures loans { pass.new.loans ≡ pass.old.loans }
    ensures exists { Stays pass.old pass.new }
{
    let ty = pass.local_type(local);
    let mut words = Vec::new();
    let has_slot = is_slot(pass.layouts, ty);
    let have_slots = add_words(pass, &mut words, operands);
    let returned = registers(pass, local);
    if !has_slot || !have_slots || pass.result_address.is_some() || returned.is_empty() {
        return false;
    }

    let leaves = may_leave(pass, id, ty);
    words::call_function(&mut pass.out, id, &words, &returned, leaves);
    let values = pass.out.list_words(&words::words_of(&returned));
    pass.out.end(Term::Return { values });
    true
}

/// Returns whether the value is such a one, and goes back in registers.
pub(crate) fn return_value<level l>(pass: &mut Lowering<'_>, operand: Operand) -> bool
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × Knows pass.old (named_by operand) × IsSized pass.old operand }
    ensures value { LowersIf result pass.old pass.new (Mir.return (operand_of operand)) }
    ensures exists { Stays pass.old pass.new }
{
    if pass.result_address.is_some() || !pair::has_slot(pass, operand) {
        return false;
    }

    let mut words = Vec::new();
    add_word(pass, &mut words, operand);
    let values = pass.out.list_words(&words);
    pass.out.end(Term::Return { values });
    true
}
