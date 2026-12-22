// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statics that hold a pointer to a generic function, or a `dyn`.

ghost { from Rattle.specializer.specs.Internal.Ids use AreBelow, AreQuestions, IsQuestion };
ghost { from RattleLemmas.Options use IfSome };

use crate::lender::Lender;
use crate::policy::exposed::questions::{Head, Origin, Question};
use crate::terms::{TermId, Terms, own};
use base::ItemId;
use limits::MAX_EXPOSED_STATIC_PARTS;
use mir::{Constant, Declaration, List, Static, TermIndex};
use std::collections::{HashMap, HashSet};

#[derive(Drop)]
pub(super) struct Statics {
    /// Whether a static may lead to a callee, and has yet to get its trip.
    is_open: HashMap<ItemId, bool>,
    waiting: Vec<ItemId>,
}

impl Statics {
    #[never_panics]
    pub(super) fn new() -> Self {
        Statics {
            is_open: HashMap::new(),
            waiting: Vec::new(),
        }
    }

    /// A static gets a trip of its own instead, so that it doesn't matter who names it first.
    #[never_panics]
    pub(super) fn is_worth_asking(&mut self, lender: &Lender<'_, '_, '_>, head: Head) -> bool {
        let Head::Static(id) = head else {
            return true;
        };
        if self.leads_to_callee(lender, id) {
            self.waiting.push(id);
        }
        self.is_open.insert(id, false);
        false
    }

    #[never_panics]
    pub(super) fn next(&mut self) -> Option<ItemId> {
        self.waiting.pop()
    }

    /// If it doesn't, neither do those that it points to.
    #[never_panics]
    fn leads_to_callee(&mut self, lender: &Lender<'_, '_, '_>, first: ItemId) -> bool {
        let (mut pending, mut seen) = (vec![first], HashSet::new());
        while let Some(id) = pending.pop() {
            let is_open = match self.is_open.get(&id) {
                Some(known) => *known,
                None => holds_callee(lender, id, &mut pending, &mut seen),
            };
            if is_open {
                self.is_open.insert(id, true);
                return true;
            }
        }
        for id in seen {
            self.is_open.insert(id, false);
        }
        false
    }
}

#[never_panics]
pub(super) fn static_of<'a>(lender: &Lender<'_, '_, 'a>, id: ItemId) -> Option<Static<'a>> {
    match lender.declaration(id)?.declaration.get() {
        Declaration::Static(it) => Some(it),
        _ => None,
    }
}

/// Adds the statics that it points to.
#[never_panics]
fn holds_callee(
    lender: &Lender<'_, '_, '_>,
    id: ItemId,
    pending: &mut Vec<ItemId>,
    seen: &mut HashSet<ItemId>,
) -> bool {
    let Some(it) = static_of(lender, id) else {
        return false;
    };
    if let Constant::Aggregate(_, _, fields) = &it.initial
        && fields.as_bytes().is_some()
    {
        return false;
    }
    for part in it.initial.parts().take(MAX_EXPOSED_STATIC_PARTS) {
        match part {
            Constant::Function(_, arguments) if arguments.len() > 0 => return true,
            Constant::Table(_) => return true,
            Constant::Static(other, _) if seen.insert(other) => pending.push(other),
            _ => {}
        }
    }
    false
}

/// The static's terms have been read.
#[never_panics]
pub(super) fn raised_by(terms: &Terms<'_>, initial: &Constant<'_>, origin: Origin) -> Vec<Question>
    requires { origin.instance < length terms.now.nodes }
    ensures { AreQuestions result (length terms.now.nodes) }
{
    let mut questions = Vec::new();
    for part in initial.parts().take(MAX_EXPOSED_STATIC_PARTS) {
        if let Some(question) = question_of(terms, part, origin) {
            questions.push(question);
        }
    }
    questions
}

/// Each pointer counts as an instruction.
#[never_panics]
pub(super) fn price_of(questions: &[Question]) -> u32 {
    questions.len().min(MAX_EXPOSED_STATIC_PARTS) as u32
}

#[never_panics]
fn question_of(terms: &Terms<'_>, part: Constant<'_>, origin: Origin) -> Option<Question>
    requires { origin.instance < length terms.now.nodes }
    ensures { IfSome result (IsQuestion (length terms.now.nodes)) }
{
    let (head, arguments) = match part {
        Constant::Function(id, indices) if indices.len() > 0 => {
            (Head::Function(id), picked(terms, indices))
        }
        Constant::Table(index) => (Head::Witness(own::picked(terms, index)), Vec::new()),
        Constant::Static(id, _) => (Head::Static(id), Vec::new()),
        _ => return None,
    };
    Some(Question {
        head,
        arguments,
        origin,
    })
}

#[never_panics]
fn picked(terms: &Terms<'_>, indices: List<'_, TermIndex>) -> Vec<TermId>
    ensures { AreBelow result (length terms.now.nodes) }
{
    let mut all = Vec::new();
    for index in indices {
        all.push(own::picked(terms, index));
    }
    all
}
