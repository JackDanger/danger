// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Small helpers that several passes share.

ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { from RattleLanguage.Syntax use copy };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };

use crate::table::Table;
use mir::{Element, List, Local, Operand, Ty};

#[inline]
pub fn local_of(operand: Operand) -> Option<Local>
    ensures { IfSome result λ local. operand_of operand ≡ copy local }
{
    match operand {
        Operand::Copy(local) => Some(local),
        _ => None,
    }
}

pub fn extend<T: Copy>(table: &mut Table<T>, more: &Table<T>, start: u32)
    ensures { table.new ≡ table.old ++ drop start more.now }
{
    'items: for index in start..more.len() {
        table.push(more.item(index));
    }
}

pub fn since<'a, T: Copy + Element<'a>>(table: &'a Table<T>, start: u32) -> List<'a, T>
    requires { start ≤ length table.now }
    ensures { result ≡ drop start table.now }
{
    let items = table.as_slice();
    List::new(&items[start as usize..])
}

/// Unlike `==`, this has a contract.
#[inline]
pub fn is_same_type(a: Ty, b: Ty) -> bool
    ensures { IsTrue result → a ≡ b }
{
    match (a, b) {
        (Ty::Term(first), Ty::Term(second)) => first == second,
        (Ty::Int(first), Ty::Int(second)) => first == second,
        (Ty::Float(first), Ty::Float(second)) => first == second,
        (Ty::MaybeNan(first), Ty::MaybeNan(second)) => first == second,
        (Ty::Unit, Ty::Unit)
        | (Ty::Bool, Ty::Bool)
        | (Ty::Usize, Ty::Usize)
        | (Ty::Isize, Ty::Isize) => true,
        (Ty::RawPointer, Ty::RawPointer) | (Ty::NonNull, Ty::NonNull) => true,
        _ => false,
    }
}
