// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Finds a generic future that holds itself, unless it does so through an associated type.
//!
//! Laying it out wouldn't, since that stops at a field whose size depends on an argument.

use crate::back::own_mir::OwnMir;
use crate::batch::Kind;
use crate::checked::Checked;
use crate::error::{Error, Failure};
use crate::outputs::{Errors, errors_of};
use crate::{Session, results};
use base::ItemId;
use mir::{Declaration, Term, TermIndex, Ty, TypeDefinition};
use pool::Pool;
use std::collections::{HashMap, HashSet};
use std::sync::Arc;

pub fn check_frames(session: &mut Session, pool: &Pool) -> Result<(), Errors>
    ensures { session.new.engine.inputs ≡ session.old.engine.inputs }
{
    let made_up = results::made_up(session, pool)?;
    let ids = session.batches_of(&[Kind::AsyncFunctions]);
    let batches = results::mir(session, &ids, pool)?;

    let mut opened = HashSet::new();
    let outcome = check_all(&OwnMir::new(session, made_up), &batches, &mut opened);
    session.in_frames = opened;
    outcome.map_err(|failure| errors_of(session, failure))
}

/// `opened` gets each type that this looks into.
fn check_all(
    own: &OwnMir<'_>,
    batches: &[Arc<Checked>],
    opened: &mut HashSet<ItemId>,
) -> Result<(), Failure> {
    let mut finished = HashMap::new();
    for batch in batches {
        for declaration in batch.unit.declarations() {
            if is_generic_type(&declaration.item().get()) {
                check(own, declaration.id(), opened, &mut finished)?;
            }
        }
    }
    Ok(())
}

fn is_generic_type(declaration: &Declaration<'_>) -> bool {
    matches!(declaration, Declaration::Type(it) if it.generics.parameter_count > 0)
}

fn check(
    own: &OwnMir<'_>,
    id: ItemId,
    opened: &mut HashSet<ItemId>,
    finished: &mut HashMap<ItemId, Held>,
) -> Result<(), Failure> {
    if finished.contains_key(&id) {
        return Ok(());
    }

    // Each open type holds the next. The others that were opened are finished.
    let mut open = vec![Open::new(own, id)];
    opened.insert(id);

    while let Some(mut last) = open.pop() {
        if let Some(inner) = last.follow(finished) {
            if !opened.insert(inner) {
                return Err(Failure::at_item(inner, Error::InfiniteType));
            }
            open.push(last);
            open.push(Open::new(own, inner));
        } else if last.held.levels > own.session.passes.limits.max_type_depth() {
            return Err(Failure::at_item(id, Error::TypeTooLarge));
        } else {
            let Open { id: done, held, .. } = last;
            finished.insert(done, held);
        }
    }
    Ok(())
}

/// What a type holds by value.
#[derive(Drop)]
struct Held {
    parameters: Vec<TermIndex>,
    /// How many levels of other types.
    levels: u32,
}

/// A type whose fields are being followed.
#[derive(Drop)]
struct Open {
    id: ItemId,
    parameter_count: u32,
    terms: Vec<Contents>,
    pending: Vec<TermIndex>,
    seen: HashSet<TermIndex>,
    held: Held,
}

impl Open {
    fn new(own: &OwnMir<'_>, id: ItemId) -> Self {
        let (mut parameter_count, mut terms, mut pending) = (0, Vec::new(), Vec::new());

        if let Some(declaration) = own.any_declaration(id)
            && let Declaration::Type(definition) = declaration.item().get()
        {
            parameter_count = definition.generics.parameter_count;
            terms = terms_of(&definition);
            pending = fields_of(&definition);
        }

        Open {
            id,
            parameter_count,
            terms,
            pending,
            seen: HashSet::new(),
            held: Held {
                parameters: Vec::new(),
                levels: 0,
            },
        }
    }

    /// Stops at a type that has to be finished first, and gives it.
    fn follow(&mut self, finished: &HashMap<ItemId, Held>) -> Option<ItemId> {
        while let Some(index) = self.pending.pop() {
            if self.seen.contains(&index) {
                continue;
            }

            match index.checked_sub(self.parameter_count) {
                None => self.held.parameters.push(index),
                Some(position) => {
                    if let Some(inner) = self.add_contents(position, finished) {
                        self.pending.push(index);
                        return Some(inner);
                    }
                }
            }
            self.seen.insert(index);
        }
        None
    }

    /// Likewise for one term.
    fn add_contents(&mut self, position: u32, finished: &HashMap<ItemId, Held>) -> Option<ItemId> {
        match self.terms.get(position as usize)? {
            Contents::Nothing => {}
            Contents::Element(element) => self.pending.push(*element),
            Contents::Named(id, arguments) => {
                let Some(inner) = finished.get(id) else {
                    return Some(*id);
                };

                self.held.levels = self.held.levels.max(inner.levels.saturating_add(1));
                add_arguments(&inner.parameters, arguments, &mut self.pending);
            }
        }
        None
    }
}

fn add_arguments(parameters: &[TermIndex], arguments: &[TermIndex], out: &mut Vec<TermIndex>) {
    for parameter in parameters {
        out.extend(arguments.get(*parameter as usize).copied());
    }
}

/// What a term holds by value.
#[derive(Drop)]
enum Contents {
    Nothing,
    Element(TermIndex),
    Named(ItemId, Vec<TermIndex>),
}

/// What an associated type holds depends on the arguments, so it counts as nothing.
fn terms_of(definition: &TypeDefinition<'_>) -> Vec<Contents> {
    let mut terms = Vec::new();
    for term in definition.generics.terms.clone() {
        terms.push(match term {
            Term::Type(Ty::Term(element))
            | Term::FixedArray(Ty::Term(element), _)
            | Term::MaybeUninit(Ty::Term(element))
            | Term::Array(element, _) => Contents::Element(element),
            Term::Named(id, arguments) => Contents::Named(id, arguments.collect()),
            _ => Contents::Nothing,
        });
    }
    terms
}

fn fields_of(definition: &TypeDefinition<'_>) -> Vec<TermIndex> {
    let mut fields = Vec::new();
    for variant in definition.variants.clone() {
        for ty in variant {
            if let Ty::Term(index) = ty {
                fields.push(index);
            }
        }
    }
    fields
}
