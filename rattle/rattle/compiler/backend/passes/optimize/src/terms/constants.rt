// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds where a witness keeps one of its trait's constants.

ghost { from Rattle.mir_optimizer.specs.Steps.Resolving use IsBelow, IsHeld, LeadsTo };
ghost { from Rattle.mir_optimizer.specs.Terms use Knows, count_of, value_of };
ghost { from RattleLanguage.Types use a_const };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as slice_get };
ghost { from std.Option use some };

use super::{Head, TermId, Terms};
use crate::table::nth;
use base::ItemId;
use mir::{ImplConstant, TermIndex};

#[derive(Clone, Copy)]
pub struct Wanted {
    pub witness: TermId,
    pub trait_id: ItemId,
    pub index: u32,
}

#[derive(Clone, Copy)]
pub enum Held {
    Static(ItemId),
    /// A const argument.
    Number(u64),
}

#[derive(Clone, Copy)]
pub enum Place {
    Here(Held),
    /// In one of the witness's arguments.
    Further(Wanted),
}

/// `None` if the impl or the constant isn't declared.
pub fn find_constant(terms: &Terms<'_>, first: Wanted) -> Option<Held>
    requires { first.witness < count_of terms.now }
    ensures { Knows terms.now λ c. IfSome result (IsHeld c first) }
{
    let mut wanted = first;
    'forwarding: loop {
        match look_up(terms, wanted)? {
            Place::Here(held) => return Some(held),
            Place::Further(next) => wanted = next,
        }
    }
}

fn look_up(terms: &Terms<'_>, wanted: Wanted) -> Option<Place>
    requires { wanted.witness < count_of terms.now }
    ensures leads { Knows terms.now λ c. IfSome result (LeadsTo c wanted) }
    ensures has { IfSome result (IsBelow (count_of terms.now)) }
{
    let node = terms.node(wanted.witness);
    let found = terms.implementation(node.head)?;
    if found.trait_id.to_bits() != wanted.trait_id.to_bits() {
        return None;
    }

    let arguments = node.arguments.as_slice();
    let constant = nth(found.constants.clone(), wanted.index)?;
    match constant {
        ImplConstant::InStatic(id) => Some(Place::Here(Held::Static(id))),
        ImplConstant::ConstParameter(parameter) => {
            let term = argument(arguments, parameter)?;
            let number = as_number(terms, term)?;
            Some(Place::Here(Held::Number(number)))
        }
        ImplConstant::Forwarded(parameter, trait_id, index) => {
            let witness = argument(arguments, parameter)?;
            Some(Place::Further(Wanted {
                witness,
                trait_id,
                index,
            }))
        }
    }
}

fn argument(arguments: &[TermId], parameter: TermIndex) -> Option<TermId>
    ensures { IfSome result λ it. slice_get arguments.now parameter ≡ Some it }
{
    Some(*arguments.get(parameter as usize)?)
}

fn as_number(terms: &Terms<'_>, term: TermId) -> Option<u64>
    requires { term < count_of terms.now }
    ensures value { Knows terms.now λ c. IfSome result λ n. value_of c term ≡ some (a_const n) }
    ensures fits { IfSome result λ n. n < 2 ^ 64 }
{
    match terms.head(term) {
        Head::Const(number) => Some(number),
        _ => None,
    }
}
