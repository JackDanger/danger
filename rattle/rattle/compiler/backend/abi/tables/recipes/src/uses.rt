// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The copies that a function's recipe puts behind its callees' descriptors.

ghost { from Rattle.recipes.specs.Slots use as_known };
ghost { use Rattle.table_linking.specs.Written as spec };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfOk };
ghost { from RattleTables.Table use IsIn };

use crate::Error;
use crate::slots::known_terms;
use base::ItemId;
use mir::{GenericArg, List, TermIndex};
use std::marker::Model;

/// A plain function's ask for `callee` at these of its terms, which `copy` answers.
#[derive(Drop)]
pub struct Use {
    callee: ItemId,
    terms: Vec<TermIndex>,
    copy: ItemId,
}

impl Model for Use {
    ghost Value = { spec.Use };

    ghost Use = {
        λ callee terms copy. record { callee = callee; terms = terms; copy = copy }
    };
}

impl Use {
    pub fn new(callee: ItemId, terms: Vec<TermIndex>, copy: ItemId) -> Self
        ensures { result ≡ record { callee = callee; terms = terms; copy = copy } }
    {
        Use {
            callee,
            terms,
            copy,
        }
    }

    pub fn callee(&self) -> ItemId
        ensures { result ≡ self.now.callee }
    {
        self.callee
    }

    pub fn terms(&self) -> &[TermIndex]
        ensures { result.now ≡ self.now.terms }
    {
        &self.terms
    }

    pub fn copy(&self) -> ItemId
        ensures { result ≡ self.now.copy }
    {
        self.copy
    }
}

pub fn known_arguments(arguments: List<'_, GenericArg>) -> Result<Vec<TermIndex>, Error>
    ensures { IfOk result λ terms. arguments ≡ as_known terms }
{
    let terms = known_terms(arguments)?;
    Ok(terms.as_slice().to_vec())
}

pub(crate) fn find<'a>(uses: &'a [Use], callee: ItemId, terms: &[TermIndex]) -> Option<&'a Use>
    ensures {
        IfSome result λ it.
          IsIn it.now uses.now × (callee ≡ it.now.callee) × (terms.now ≡ it.now.terms)
    }
{
    for it in uses {
        if is_for(it, callee, terms) {
            return Some(it);
        }
    }
    None
}

fn is_for(it: &Use, callee: ItemId, terms: &[TermIndex]) -> bool
    ensures { result ≡ true → (callee ≡ it.now.callee) × (terms.now ≡ it.now.terms) }
{
    if callee.to_bits() != it.callee().to_bits() {
        return false;
    }
    terms == it.terms()
}
