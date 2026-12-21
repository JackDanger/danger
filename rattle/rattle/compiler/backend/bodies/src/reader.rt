// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Spots the function through which generic code reads a trait's constant.

ghost { from Rattle.mir_library.specs.Reader use IsReader };
ghost { from RattleLemmas.Options use IfSome };

use base::ItemId;
use mir::{Entry, Function, GenericArg, Operand, Statement, TermIndex, Ty};

/// The function reads the constant into local 0 and returns that. Local 1 is a spare pointer.
#[derive(Clone, Copy)]
pub struct Reader {
    pub ty: Ty,
    pub result: Ty,
    pub witness: TermIndex,
    pub trait_id: ItemId,
    pub index: u32,
}

pub fn as_reader(function: &Function<'_>) -> Option<Reader>
    ensures { IfSome result (IsReader function.now) }
{
    let mut body = function.body.clone();
    let Statement::ReadConstant(0, GenericArg::Known(witness), trait_id, index) = body.next()?
    else {
        return None;
    };
    let Statement::Return(Operand::Copy(0)) = body.next()? else {
        return None;
    };
    let Entry::Start = &function.entry else {
        return None;
    };
    if !body.is_empty() || function.parameters.len() != 0 {
        return None;
    }

    let mut variables = function.variables.clone();
    let ty = variables.next()?;
    let Ty::RawPointer = variables.next()? else {
        return None;
    };
    Some(Reader {
        ty,
        result: function.result,
        witness,
        trait_id,
        index,
    })
}
