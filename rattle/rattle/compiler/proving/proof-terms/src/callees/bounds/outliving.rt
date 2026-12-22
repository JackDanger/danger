// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Shows that a type outlives its witness's hidden lifetime, as a bound by an `unsafe trait` asks.
//!
//! Only the logic knows where a type's name has its lifetimes. So this gives it the name again, with a mark in
//! place of each lifetime and type variable, and a proof for each mark.

use super::Need;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::meets::Part;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use crate::terms::naming::GENERICS;
use crate::walks::Preorder;
use antt::{SubtermsMut, Term};
use base::ItemPath;
use statements::{Form, Sort};

const UNKNOWN_LIFE: &str =
    "an impl of an `unsafe trait` for a type with a parameter that has no bound by one";

/// A type variable, with the name of its slot.
#[derive(Drop)]
struct Variable<'a> {
    name: String,
    ty: Type<'a>,
}

impl<'a> Builder<'a> {
    pub(super) fn show_self_outlives(
        &mut self,
        witness: &Type<'a>,
        ty: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, parts) = (self.exprs, self.hidden_parts(witness)?);
        let (hidden, variables) = (self.meet_of(&parts), self.type_variables_in(ty)?);

        let (mut lives, mut proofs) = (Vec::new(), Vec::new());
        for part in &parts {
            lives.push(part.term);
            proofs.push(self.show_outlived(hidden, part.term)?);
        }
        for it in &variables {
            lives.push(self.lifetimes_lemma("life_of", &[self.type_name(&it.ty)]));
            proofs.push(self.show_variable_outlives(hidden, &it.ty)?);
        }

        let (name, marked) = (
            self.type_name(ty),
            self.marked_name(ty, &parts, &variables)?,
        );
        let (lives, each) = (x.list(&lives), x.nested(&proofs, x.unit()));
        Ok(self.lifetimes_lemma("by_marks", &[hidden, name, marked, lives, x.refl(), each]))
    }

    fn lifetimes_lemma(&self, name: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        x.apply(x.global(&lemmas(), name), arguments)
    }

    fn type_variables_in(&self, ty: &Type<'a>) -> Result<Vec<Variable<'a>>, Unsupported> {
        let (mut walk, mut found) = (Preorder::of(ty), Vec::new());
        while let Some(it) = walk.next() {
            if !self.is_assumed(it) {
                walk.enter(&it.parts);
            } else if let Some(name) = self.slot_of_variable(it)? {
                found.push(Variable {
                    name,
                    ty: it.clone(),
                });
            }
        }
        Ok(found)
    }

    /// It is `None` for a witness or a const parameter, which has no lifetime.
    fn slot_of_variable(&self, assumed: &Type<'a>) -> Result<Option<String>, Unsupported> {
        let (_, value, _) = self.in_own_scope(assumed)?;
        match value.form() {
            Form::Variable(slot) if slot.sort == Sort::Type => Ok(Some(slot.name.clone())),
            Form::Variable(slot) if slot.sort == Sort::Const => Ok(None),
            Form::Assumed(_) => Ok(None),
            _ => self.unsupported(UNKNOWN_LIFE),
        }
    }

    /// By the function's own bound on it.
    fn show_variable_outlives(
        &mut self,
        hidden: Expr<'a>,
        variable: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let Some((position, witness)) = self.own_outliving(variable) else {
            return self.unsupported(UNKNOWN_LIFE);
        };

        let (x, own) = (self.exprs, self.meet_of(&self.hidden_parts(&witness)?));
        let within = self.show_outlived(hidden, own)?;
        let position = x.number(count(position));
        let given = self.lifetimes_lemma(
            "given_outlives",
            &[
                self.own_givens(),
                own,
                self.type_name(variable),
                position,
                x.refl(),
            ],
        );
        Ok(x.call("within_in_turn", &[within, given]))
    }

    /// The position of that constraint, and its witness.
    fn own_outliving(&mut self, variable: &Type<'a>) -> Option<(usize, Type<'a>)> {
        let all = self.find_own_needs()?;
        for (position, (need, _)) in all.iter().enumerate() {
            if let Need::SelfOutlives(witness, subject) = need
                && self.is_same_type(subject, variable)
            {
                return Some((position, witness.clone()));
            }
        }
        None
    }

    /// The marks number the parts, and then the variables.
    fn marked_name(
        &self,
        ty: &Type<'a>,
        parts: &[Part<'a>],
        marked: &[Variable<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let (mut terms, value, all) = self.in_own_scope(ty)?;
        let mut source = self.stated(terms.source(&value))?;
        mark_variables(&mut source, parts.len(), marked);

        let mut variables = self.first_variables();
        for lifetime in all.iter().skip(variables.len()) {
            variables.push(self.marked_lifetime(*lifetime, parts));
        }
        Ok(self.exprs.field(self.import(&source, &variables), "name"))
    }

    /// One that isn't a part is only in a witness, where it doesn't count.
    fn marked_lifetime(&self, lifetime: Expr<'a>, parts: &[Part<'a>]) -> Expr<'a> {
        let x = self.exprs;
        for (mark, part) in parts.iter().enumerate() {
            if part.term == lifetime {
                return x.list(&[x.number(count(mark))]);
            }
        }
        lifetime
    }
}

fn lemmas() -> ItemPath {
    ItemPath::root("RattleGlue")
        .child("Proofs")
        .child("Lifetimes")
}

fn mark_variables(source: &mut Term, first_mark: usize, marked: &[Variable<'_>]) {
    let mut subterms = SubtermsMut::of(source);
    while let Some(subterm) = subterms.next() {
        match position_among(subterm, marked) {
            Some(position) => add_mark(subterm, first_mark.saturating_add(position)),
            None => subterms.enter(subterm),
        }
    }
}

fn position_among(term: &Term, variables: &[Variable<'_>]) -> Option<usize> {
    if let Term::Project(record, field) = term
        && let Term::Local(level) = &**record
        && *level == GENERICS
    {
        for (position, it) in variables.iter().enumerate() {
            if it.name.as_str() == field.as_str() {
                return Some(position);
            }
        }
    }
    None
}

fn add_mark(variable: &mut Term, mark: usize) {
    let source = std::mem::replace(variable, Term::Number(0));
    *variable = Term::global(&lemmas(), "as_mark")
        .apply(Term::Number(mark as u64))
        .apply(source);
}
