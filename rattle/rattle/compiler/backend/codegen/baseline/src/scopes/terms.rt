// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms that the current statement can name.

ghost { from Rattle.mir.specs.Items use generics_of };
ghost { from Rattle.mir.specs.Meaning use term_of };
ghost { from Rattle.mir.specs.Types.Items.ItemGenerics use Generics as item_Generics_ };
ghost { from Rattle.x64_backend.specs.Places use Allows, form_at };
ghost { from Rattle.x64_backend.specs.Frames.Terms use Describe, in_force };
ghost { from Rattle.x64_refinement.specs.Internal.Forms use form_of };
ghost { use Rattle.x64_refinement.specs.Internal.Witness as spec };
ghost { from RattleLemmas.Results use IfOk };
ghost { from std.List use map };

use crate::place::open::Form;
use crate::refusal::Refusal;
use limits::MAX_UNINDEXED_TERMS;
use mir::{Generics, List, Term, TermBuf, Ty};
use std::marker::Model;

#[derive(Drop)]
pub struct Terms<'a> {
    function: &'a Generics<'a>,
    /// Inside a `with_witness`, these stand in for the function's.
    scope: Option<TermBuf>,
    /// Those of all the terms if there are many, and otherwise none.
    forms: Vec<Form>,
    ghost invariant: {
        Describe (map term_of (in_force function.now scope).terms) forms
    },
}

impl<'a> Model for Terms<'a> {
    ghost Value = { item_Generics_ };

    ghost Terms = {
        λ function scope forms. in_force function.now scope
    };
}

impl<'a> Terms<'a> {
    pub fn of(function: &'a Generics<'a>) -> Terms<'a>
        ensures { result ≡ function.now }
    {
        Terms {
            function,
            scope: None,
            forms: forms_if_many(function.terms.clone()),
        }
    }

    #[inline]
    pub fn get(&self) -> Generics<'_>
        ensures { result ≡ self.now }
    {
        match &self.scope {
            None => Generics {
                parameter_count: self.function.parameter_count,
                terms: self.function.terms.clone(),
            },
            Some(terms) => Generics {
                parameter_count: 0,
                terms: terms.as_list(),
            },
        }
    }

    #[inline]
    pub fn parameter_count(&self) -> u32
        ensures { result ≡ self.now.parameter_count }
    {
        match &self.scope {
            None => self.function.parameter_count,
            Some(_) => 0,
        }
    }

    #[inline]
    pub fn terms(&self) -> List<'_, Term<'_>>
        ensures { result ≡ self.now.terms }
    {
        let Generics { terms, .. } = self.get();
        terms
    }

    /// The form of the first variant of the term at this position, which doesn't count parameters.
    pub fn form(&self, position: u32) -> Form
        ensures { Allows (form_at (map term_of self.now.terms) position) 0 result }
    {
        if (position as usize) < self.forms.len() {
            return self.forms[position as usize];
        }
        read_form(self.terms(), position)
    }

    #[inline]
    pub fn are_of_scope(&self) -> bool {
        self.scope.is_some()
    }

    pub fn is_empty(&self) -> bool {
        self.parameter_count() == 0 && self.terms().len() == 0
    }

    /// The parameters and then the terms, as one list. A parameter is a term that names itself.
    pub fn flat(&self) -> TermBuf
        ensures { map term_of result ≡ spec.flat_terms (generics_of self.now) }
    {
        let mut terms = parameter_terms(self.parameter_count());
        push_all(&mut terms, self.terms());
        terms
    }

    /// Those inside a scope, where the witness is one more parameter.
    pub fn opened<'b>(&self, own: List<'b, Term<'b>>) -> Result<Terms<'a>, Refusal>
        ensures {
            IfOk result λ it.
              (it.parameter_count ≡ 0)
              × (map term_of it.terms
                  ≡ spec.opened_terms (generics_of self.now) (map term_of own))
        }
    {
        let mut terms = self.flat();
        let witness = terms.as_list().len();
        if witness > u32::MAX as usize {
            return Err(Refusal::LargeTable);
        }

        push_given(&mut terms, witness as u32);
        push_all(&mut terms, own);
        Ok(Terms {
            function: self.function,
            forms: forms_if_many(terms.as_list()),
            scope: Some(terms),
        })
    }
}

fn parameter_terms(count: u32) -> TermBuf
    ensures { map term_of result ≡ spec.given_terms count }
{
    let mut terms = TermBuf::new();
    for index in 0..count {
        push_given(&mut terms, index);
    }
    terms
}

fn push_given(terms: &mut TermBuf, index: u32)
    ensures { map term_of terms.new ≡ map term_of terms.old ++ [ spec.given_term index ] }
{
    terms.push(&Term::Type(Ty::Term(index)));
}

fn push_all<'a>(terms: &mut TermBuf, mut more: List<'a, Term<'a>>)
    ensures { map term_of terms.new ≡ map term_of terms.old ++ map term_of more }
{
    while let Some(term) = more.next() {
        terms.push(&term);
    }
}

fn forms_if_many<'a>(mut terms: List<'a, Term<'a>>) -> Vec<Form>
    ensures { Describe (map term_of terms) result }
{
    let mut forms = Vec::new();
    if terms.len() <= MAX_UNINDEXED_TERMS {
        return forms;
    }

    forms.reserve(terms.len());
    while let Some(term) = terms.next() {
        forms.push(first_form(&term));
    }
    forms
}

fn read_form<'a>(mut terms: List<'a, Term<'a>>, mut position: u32) -> Form
    ensures { Allows (form_at (map term_of terms) position) 0 result }
{
    while let Some(term) = terms.next() {
        if position == 0 {
            return first_form(&term);
        }
        position -= 1;
    }
    Form::Unknown
}

fn first_form(term: &Term<'_>) -> Form
    ensures { Allows (form_of (term_of term.now)) 0 result }
{
    match term {
        Term::Named(_, _) => Form::Named,
        Term::FixedArray(_, _) => Form::Elements,
        Term::FixedSimd(_, _) => Form::Elements,
        Term::Array(_, _) => Form::Elements,
        Term::Simd(_, _) => Form::Elements,
        Term::Const(value) => Form::Const(*value),
        _ => Form::Unknown,
    }
}
