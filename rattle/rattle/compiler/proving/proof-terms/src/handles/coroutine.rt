// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async` body, and the variables that have a slot in its frame.

ghost { from Rattle.body.specs.Ranges use IsInside };
ghost { from Rattle.body.specs.Storage use within };
ghost { from Rattle.proof_terms.specs.Internal.Frames use HasSlot, IsLike, lists, shares };
ghost { from Rattle.proof_terms.specs.Internal.Subject use body_of };
ghost { from RattleLemmas.Options use OnNone };
ghost { from RattleLemmas.Quantifiers use All };

use super::{Function, Ty, Variable};
use crate::futures::Items;
use body::RangedCoroutine;

#[derive(Drop)]
pub(crate) struct Frame<'a> {
    pub(crate) ranged: RangedCoroutine<'a>,
    pub(crate) erased: mir::Ty,
    /// Boxed, since every handle points at it.
    pub(crate) items: Box<Items<'a>>,
    pub(crate) admitted: Box<known::Coroutine<'a>>,
}

#[derive(Clone, Copy)]
pub(crate) struct Coroutine<'a> {
    of: Function<'a>,
    frame: &'a Frame<'a>,
    ghost is_like: { IsLike (body_of of) frame.now.ranged.coroutine.now },
}

impl<'a> Coroutine<'a> {
    pub(super) fn new(of: Function<'a>, frame: &'a Frame<'a>) -> Self
        requires { IsLike (body_of of) frame.now.ranged.coroutine.now }
        ensures { (result.of ≡ of) × (result.frame.now ≡ frame.now) }
    {
        Coroutine { of, frame }
    }

    pub(crate) fn items(self) -> &'a Items<'a> {
        &self.frame.items
    }

    /// The MIR that a statement has in `poll`.
    pub(super) fn lowered(self, point: body::Point) -> Option<mir::BodyBuf> {
        let admitted = *self.frame.admitted;
        if point.index() < admitted.body().function().on_cancel().end().index() {
            lower::Context::statement_of_coroutine(admitted, point).ok()
        } else {
            None
        }
    }

    pub(crate) fn erased_frame(self) -> mir::Ty {
        self.frame.erased
    }

    pub(crate) fn poll(self) -> Ty<'a> {
        Ty::new(self.of, self.frame.ranged.poll()).at(self.of.levels().poll())
    }

    pub(crate) fn shared(self) -> Vec<(Ty<'a>, Vec<Variable<'a>>)> {
        let mut shared = Vec::new();
        for (ty, sharing) in self.frame.ranged.shared() {
            let ty = Ty::new(self.of, *ty).at(self.of.levels().shared(shared.len()));
            shared.push((ty, Variable::each(self.of, sharing)));
        }
        shared
    }

    pub(crate) fn fields(self) -> Vec<Variable<'a>> {
        Variable::each(self.of, self.frame.ranged.fields())
    }

    pub(crate) fn await_count(self) -> usize {
        self.frame.ranged.awaits().len()
    }
}

#[derive(Clone, Copy)]
pub(crate) enum Slot {
    Field(usize),
    Shared(usize),
}

#[derive(Clone, Copy)]
pub(crate) struct Resident<'a> {
    coroutine: Coroutine<'a>,
    variable: body::Variable,
    ghost has_slot: { HasSlot coroutine.frame.now.ranged.coroutine.now variable.field-0 },
}

impl<'a> Resident<'a> {
    pub(super) fn new(coroutine: Coroutine<'a>, variable: body::Variable) -> Self
        requires { HasSlot coroutine.frame.now.ranged.coroutine.now variable.field-0 }
    {
        Resident {
            coroutine,
            variable,
        }
    }

    pub(crate) fn coroutine(self) -> Coroutine<'a> {
        self.coroutine
    }

    pub(crate) fn slot(self) -> Slot {
        let ranged = self.coroutine.frame.ranged;
        match shared_slot(ranged.shared(), self.variable) {
            Some(slot) => match parameter_of(ranged, slot) {
                Some(parameter) => Slot::Field(parameter),
                None => Slot::Shared(slot),
            },
            None => Slot::Field(position(ranged.fields(), self.variable).unwrap()),
        }
    }
}

/// The parameter in whose field a shared slot is.
fn parameter_of(ranged: RangedCoroutine<'_>, slot: usize) -> Option<usize> {
    let first = ranged.shared().get(slot)?.1.first()?.index();
    if first < ranged.function().parameter_count() {
        Some(first as usize)
    } else {
        None
    }
}

fn shared_slot(
    shared: &[(types::Ty, Vec<body::Variable>)],
    variable: body::Variable,
) -> Option<usize>
    ensures { OnNone result (shares shared.now variable.field-0 ≡ false) }
{
    for slot in 0..shared.len() {
        if position(&shared[slot].1, variable).is_some() {
            return Some(slot);
        }
    }
    None
}

fn position(all: &[body::Variable], variable: body::Variable) -> Option<usize>
    ensures { OnNone result (lists all.now variable.field-0 ≡ false) }
{
    for index in 0..all.len() {
        if all[index].index() == variable.index() {
            return Some(index);
        }
    }
    None
}

/// The variables that outlast an `await`.
#[derive(Clone, Copy)]
pub(crate) struct Kept<'a> {
    coroutine: Coroutine<'a>,
    variables: body::Variables,
    ghost are_listed: { IsInside (body_of coroutine.of).tables.variables variables.field-0 },
    ghost have_slots: {
        All
          (λ it. HasSlot coroutine.frame.now.ranged.coroutine.now it.field-0)
          (within (body_of coroutine.of).tables.variables variables.field-0)
    },
}

impl<'a> Kept<'a> {
    pub(super) fn new(coroutine: Coroutine<'a>, variables: body::Variables) -> Self
        requires listed { IsInside (body_of coroutine.of).tables.variables variables.field-0 }
        requires slots {
            All
              (λ it. HasSlot coroutine.frame.now.ranged.coroutine.now it.field-0)
              (within (body_of coroutine.of).tables.variables variables.field-0)
        }
    {
        Kept {
            coroutine,
            variables,
        }
    }

    pub(crate) fn coroutine(self) -> Coroutine<'a> {
        self.coroutine
    }

    pub(crate) fn residents(self) -> Vec<(Variable<'a>, Resident<'a>)> {
        let (of, mut all) = (self.coroutine.of, Vec::new());
        for variable in of.ranged().variables(self.variables) {
            all.push((
                Variable::new(of, *variable),
                Resident::new(self.coroutine, *variable),
            ));
        }
        all
    }
}
