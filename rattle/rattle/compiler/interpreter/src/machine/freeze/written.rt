// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How items write their types. A concrete type has `u64` for `usize`, which MIR's type checker tells
//! apart, so a static's terms follow these.

use super::Entry;
use crate::types::Types;
use base::ItemId;
use mir::{Declaration, List, Term, TermIndex, Ty};

#[derive(Clone, Copy)]
pub(super) enum Written {
    /// Only the concrete type says what it is.
    Plain,
    /// `usize` or `isize`.
    Word(Ty),
    /// One of the static's terms.
    Listed(TermIndex),
    /// One of the `Forms`.
    Form(usize),
}

impl Written {
    /// `scope` has an item's generic arguments, and then its terms.
    pub(super) fn of(scope: &[Written], ty: Ty) -> Written {
        match ty {
            Ty::Usize | Ty::Isize => Written::Word(ty),
            Ty::Term(index) => nth(scope, index as usize),
            _ => Written::Plain,
        }
    }

    pub(super) fn word(self) -> Option<Ty> {
        match self {
            Written::Word(ty) => Some(ty),
            _ => None,
        }
    }
}

pub(super) fn nth(all: &[Written], index: usize) -> Written {
    all.get(index).copied().unwrap_or(Written::Plain)
}

pub(super) fn listed(indices: &[TermIndex]) -> Vec<Written> {
    let mut all = Vec::new();
    for index in indices {
        all.push(Written::Listed(*index));
    }
    all
}

fn select(scope: &[Written], indices: List<'_, TermIndex>) -> Vec<Written> {
    let mut all = Vec::new();
    for index in indices {
        all.push(nth(scope, index as usize));
    }
    all
}

/// An item's term, at some arguments.
#[derive(Drop)]
enum Form {
    /// With its element or its arguments.
    Type(Vec<Written>),
    Witness(ItemId, Vec<Written>),
    Part(Written, u32),
    Apply(Written, Vec<Written>),
}

#[derive(Drop)]
pub(super) struct Forms {
    all: Vec<Form>,
    /// A type can be written in exponentially many parts, so each is followed for only this many steps.
    max_steps: u32,
    steps_left: u32,
}

impl Forms {
    pub(super) fn new(max_steps: u32) -> Self {
        Forms {
            all: Vec::new(),
            max_steps,
            steps_left: max_steps,
        }
    }

    pub(super) fn start_type(&mut self) {
        self.steps_left = self.max_steps;
    }

    pub(super) fn len(&self) -> usize {
        self.all.len()
    }

    pub(super) fn truncate(&mut self, length: usize) {
        self.all.truncate(length);
    }

    /// Adds an item's terms to its arguments.
    pub(super) fn instantiate(
        &mut self,
        arguments: Vec<Written>,
        terms: List<'_, Term<'_>>,
    ) -> Vec<Written> {
        let mut scope = arguments;
        for term in terms {
            let written = self.add_term(&scope, term);
            scope.push(written);
        }
        scope
    }

    fn add_term(&mut self, scope: &[Written], term: Term<'_>) -> Written {
        let form = match term {
            Term::Type(ty) => return Written::of(scope, ty),
            Term::Const(_) => return Written::Plain,
            Term::FixedArray(part, _) | Term::FixedSimd(part, _) | Term::MaybeUninit(part) =>
                Form::Type(vec![Written::of(scope, part)]),
            Term::Array(part, _) | Term::Simd(part, _) => Form::Type(
                vec![nth(scope, part as usize)],
            ),
            Term::Named(_, arguments) => Form::Type(select(scope, arguments)),
            Term::Impl(id, arguments) => Form::Witness(id, select(scope, arguments)),
            Term::Part(witness, index) => Form::Part(nth(scope, witness as usize), index),
            Term::Apply(witness, more) => Form::Apply(
                nth(scope, witness as usize),
                select(scope, more),
            ),
        };
        self.add(form)
    }

    fn add(&mut self, form: Form) -> Written {
        let index = self.all.len();
        self.all.push(form);
        Written::Form(index)
    }

    fn get(&self, written: Written) -> Option<&Form> {
        match written {
            Written::Form(index) => self.all.get(index),
            _ => None,
        }
    }

    /// The element or the arguments of what `resolve` gave.
    pub(super) fn parts_of(&self, written: Written) -> Vec<Written> {
        match self.get(written) {
            Some(Form::Type(parts) | Form::Witness(_, parts)) => parts.clone(),
            _ => Vec::new(),
        }
    }

    /// Follows a witness's part to what its impl writes for it. Gives `None` once the steps run out.
    pub(super) fn resolve(
        &mut self,
        types: &Types<'_>,
        entries: &[Entry],
        whole: Written,
    ) -> Option<Written> {
        let (mut written, mut waiting) = (whole, Vec::new());
        loop {
            if let Written::Form(_) = written {
                self.steps_left = self.steps_left.checked_sub(1)?;
            }

            if let Some(witness) = self.witness_in(written) {
                waiting.push(written);
                written = witness;
            } else if let Some(outer) = waiting.pop() {
                let (id, arguments) = self.as_witness(entries, written)?;
                written = self.reduce(types, outer, id, arguments)?;
            } else {
                return Some(written);
            }
        }
    }

    /// The witness that it is a part of, or that it applies.
    fn witness_in(&self, written: Written) -> Option<Written> {
        match self.get(written)? {
            Form::Part(witness, _) | Form::Apply(witness, _) => Some(*witness),
            _ => None,
        }
    }

    fn as_witness(&self, entries: &[Entry], written: Written) -> Option<(ItemId, Vec<Written>)> {
        if let Written::Listed(index) = written {
            let entry = entries.get(index as usize)?;
            return Some((entry.impl_id?, listed(&entry.parts)));
        }
        match self.get(written)? {
            Form::Witness(id, arguments) => Some((*id, arguments.clone())),
            _ => None,
        }
    }

    /// What `outer` stands for, if the witness in it is this impl.
    fn reduce(
        &mut self,
        types: &Types<'_>,
        outer: Written,
        id: ItemId,
        mut arguments: Vec<Written>,
    ) -> Option<Written> {
        match self.get(outer)? {
            Form::Apply(_, more) => {
                arguments.extend_from_slice(more);
                Some(self.add(Form::Witness(id, arguments)))
            }
            &Form::Part(_, index) => {
                let Declaration::Impl(item) = types.declaration(id)? else {
                    return None;
                };
                let scope = self.instantiate(arguments, item.generics.terms.clone());
                Some(nth(&select(&scope, item.parts.clone()), index as usize))
            }
            _ => None,
        }
    }
}
