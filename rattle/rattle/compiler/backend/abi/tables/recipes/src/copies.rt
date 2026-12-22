// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specialized copies, by the callees that they stand for. A link checks what this finds.

use crate::error::Error;
use crate::slots::{Slots, Wanted, known_terms};
use crate::uses::Use;
use base::ItemId;
use limits::MAX_USED_COPIES;
use mir::{Format, GenericArg, Generics, List, Term, TermIndex, Ty};
use std::collections::HashMap;

/// Terms that are written alike get one number, whichever item has them.
#[derive(Drop)]
pub struct Copies {
    numbers: HashMap<Vec<u64>, u64>,
    by_callee: HashMap<u64, ItemId>,
}

impl Copies {
    pub fn new() -> Self {
        Copies {
            numbers: HashMap::new(),
            by_callee: HashMap::new(),
        }
    }

    /// `generics` are the description's, which has no parameters.
    pub fn add(
        &mut self,
        generics: &Generics<'_>,
        callee: ItemId,
        arguments: List<'_, GenericArg>,
        copy: ItemId,
    ) -> Result<(), Error> {
        let arguments = known_terms(arguments)?;
        let terms = self.number_terms(generics)?;
        let key = self.number_callee(callee, arguments.as_slice(), &terms)?;
        self.by_callee.insert(key, copy);
        Ok(())
    }

    /// What a function with these terms and slots may use.
    pub fn uses(&self, generics: &Generics<'_>, slots: &Slots) -> Vec<Use> {
        let mut uses = Vec::new();
        if generics.parameter_count > 0 || self.by_callee.is_empty() || !asks_for_callee(slots) {
            return uses;
        }
        let terms = self.known_terms(generics);
        for ask in &slots.own.asks {
            let arguments = ask.arguments.as_slice();
            if uses.len() < MAX_USED_COPIES
                && let Wanted::Callee(callee) = ask.wanted
                && let Some(copy) = self.find(callee, arguments, &terms)
            {
                uses.push(Use::new(callee, arguments.to_vec(), copy));
            }
        }
        uses
    }

    fn find(&self, callee: ItemId, arguments: &[TermIndex], terms: &[Option<u64>]) -> Option<ItemId> {
        let written = with_terms(vec![0, callee.to_bits()], List::new(arguments), terms).ok()?;
        self.by_callee.get(self.numbers.get(&written)?).copied()
    }

    /// A term that no description has gets no number.
    pub fn known_terms(&self, generics: &Generics<'_>) -> Vec<Option<u64>> {
        let mut numbers = Vec::new();
        for term in generics.terms.clone() {
            numbers.push(self.known_term(term, &numbers));
        }
        numbers
    }

    fn known_term(&self, term: Term<'_>, earlier: &[Option<u64>]) -> Option<u64> {
        self.numbers.get(&spell(term, earlier).ok()?).copied()
    }

    fn number_terms(&mut self, generics: &Generics<'_>) -> Result<Vec<Option<u64>>, Error> {
        if generics.parameter_count > 0 {
            return Err(Error::TermOutOfScope);
        }
        let mut numbers = Vec::new();
        for term in generics.terms.clone() {
            let written = spell(term, &numbers)?;
            numbers.push(Some(self.number(written)));
        }
        Ok(numbers)
    }

    fn number_callee(
        &mut self,
        callee: ItemId,
        arguments: &[TermIndex],
        terms: &[Option<u64>],
    ) -> Result<u64, Error> {
        let written = with_terms(vec![0, callee.to_bits()], List::new(arguments), terms)?;
        Ok(self.number(written))
    }

    fn number(&mut self, written: Vec<u64>) -> u64 {
        let next = self.numbers.len() as u64;
        *self.numbers.entry(written).or_insert(next)
    }
}

fn asks_for_callee(slots: &Slots) -> bool {
    for ask in &slots.own.asks {
        if let Wanted::Callee(_) = ask.wanted {
            return true;
        }
    }
    false
}

fn spell(term: Term<'_>, earlier: &[Option<u64>]) -> Result<Vec<u64>, Error> {
    match term {
        Term::Type(ty) => with_type(vec![1], ty, earlier),
        Term::FixedArray(ty, length) => with_type(vec![2, length], ty, earlier),
        Term::FixedSimd(ty, count) => with_type(vec![3, count as u64], ty, earlier),
        Term::MaybeUninit(ty) => with_type(vec![4], ty, earlier),
        Term::Named(id, more) => with_terms(vec![5, id.to_bits()], more, earlier),
        Term::Const(n) => Ok(vec![6, n]),
        Term::Array(a, b) => with_terms(vec![7], List::new(&[a, b]), earlier),
        Term::Simd(a, b) => with_terms(vec![8], List::new(&[a, b]), earlier),
        Term::Impl(id, more) => with_terms(vec![9, id.to_bits()], more, earlier),
        Term::Part(a, index) => with_terms(vec![10, index as u64], List::new(&[a]), earlier),
        Term::Apply(a, more) => with_terms(vec![11, number_at(a, earlier)?], more, earlier),
    }
}

fn with_terms(
    mut written: Vec<u64>,
    terms: List<'_, TermIndex>,
    earlier: &[Option<u64>],
) -> Result<Vec<u64>, Error> {
    for term in terms {
        written.push(number_at(term, earlier)?);
    }
    Ok(written)
}

fn with_type(mut written: Vec<u64>, ty: Ty, earlier: &[Option<u64>]) -> Result<Vec<u64>, Error> {
    let (kind, detail) = match ty {
        Ty::Unit => (0, 0),
        Ty::Bool => (1, 0),
        Ty::Usize => (2, 0),
        Ty::Isize => (3, 0),
        Ty::RawPointer => (4, 0),
        Ty::NonNull => (5, 0),
        Ty::Int(int) if int.is_signed() => (6, int.width() as u64),
        Ty::Int(int) => (7, int.width() as u64),
        Ty::Float(format) => (8, matches!(format, Format::Binary64) as u64),
        Ty::MaybeNan(format) => (9, matches!(format, Format::Binary64) as u64),
        Ty::Term(term) => (10, number_at(term, earlier)?),
    };
    written.push(kind);
    written.push(detail);
    Ok(written)
}

fn number_at(term: TermIndex, earlier: &[Option<u64>]) -> Result<u64, Error> {
    match earlier.get(term as usize) {
        Some(Some(number)) => Ok(*number),
        _ => Err(Error::TermOutOfScope),
    }
}
