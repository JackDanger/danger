// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Defines what a bound says of one method once, for all the contracts that have such a bound.
//!
//! It is written in the trait's own scope, as a function of the trait's slots. A contract cites it only if
//! that unfolds to the very term that it would have had.

use super::Constraint;
use crate::names::{Library, Named, apply_all, logic};
use crate::opaque::opaque_types_under;
use crate::scope::Value;
use crate::scope::implicit::{has_levels, signature_with};
use crate::stating::Written;
use crate::terms::{Selection, Terms};
use crate::{Error, Summaries};
use antt::{Definition, Fields, Level, Subterms, Term};
use base::{ItemPath, Name};
use std::collections::BTreeMap;
use types::FunctionRef;

/// A contract has two variables, the declarations and its generics.
pub(crate) const IN_CONTRACT: usize = 2;

/// The definitions so far, by their names. One that can't be written is `None`.
#[derive(Drop)]
pub struct Shared {
    found: BTreeMap<String, Option<Part>>,
}

#[derive(Drop)]
struct Part {
    definition: Definition,
    is_private: bool,
    is_cited: bool,
}

impl Shared {
    pub(crate) fn new() -> Self {
        Shared {
            found: BTreeMap::new(),
        }
    }

    fn cited(&self, name: &String) -> Option<&Definition> {
        match self.found.get(name) {
            Some(Some(it)) if it.is_cited => Some(&it.definition),
            _ => None,
        }
    }

    /// Whether each name that both cite stands for the same term.
    pub(crate) fn agrees_with(&self, other: &Shared) -> bool {
        for name in other.found.keys() {
            if let (Some(one), Some(another)) = (self.cited(name), other.cited(name))
                && !are_same(&one.body, &another.body)
            {
                return false;
            }
        }
        true
    }

    /// Of two cited ones with one name, the earlier stays. So they have to agree.
    pub(crate) fn append(&mut self, later: Shared) {
        let Shared { found } = later;
        for (name, part) in found {
            if self.cited(&name).is_none() {
                self.found.insert(name, part);
            }
        }
    }

    /// Those that are cited, each with whether it is for the private contracts.
    pub(crate) fn into_cited(self) -> Vec<(bool, Definition)> {
        let (Shared { found }, mut cited) = (self, Vec::new());
        for (_, part) in found {
            if let Some(
                Part {
                    definition,
                    is_private,
                    is_cited: true,
                },
            ) = part
            {
                cited.push((is_private, definition));
            }
        }
        cited
    }

    /// `term` is the constraint, in a contract in `library`.
    pub(crate) fn cite_in<'a>(
        &mut self,
        written: &Written<'a>,
        library: Library,
        terms: &mut Terms<'a>,
        constraint: &Constraint<'a>,
        term: &mut Term,
    ) {
        let (Constraint::Method(witness, _, method)
        | Constraint::GenericMethod(witness, _, method)) = constraint
        else {
            return;
        };
        let library = library.of_item(written.item);
        let is_private = match library {
            Library::Contracts => false,
            Library::PrivateContracts => true,
            _ => return,
        };
        let (Some(arguments), Some(said)) = (arguments_of(terms, witness), said_in(term)) else {
            return;
        };

        let sort = if is_private { "private" } else { "public" };
        let name = format!("crate-bound-{}-{sort}", method.id().to_bits());
        if !self.found.contains_key(&name) {
            let part = match define(written.summaries, &name, *method) {
                Ok(Some(definition)) => Some(Part {
                    definition,
                    is_private,
                    is_cited: false,
                }),
                _ => None,
            };
            self.found.insert(name.clone(), part);
        }
        if let Some(Some(part)) = self.found.get_mut(&name)
            && unfolds_to(&part.definition.body, &arguments, said)
        {
            // An error in it is reported at the first function that cites it.
            if !part.is_cited {
                part.definition.location = Some(written.location());
            }
            part.is_cited = true;
            let path = library.path(written.item.krate());
            *said = apply_all(Term::global(&path, &name), arguments);
        }
    }
}

/// The declarations, and what stands for each of the trait's slots.
fn arguments_of<'a>(terms: &mut Terms<'a>, witness: &Value<'a>) -> Option<Vec<Term>> {
    let (of, at) = terms.scope.bound_of(witness).ok()?;
    if !witness.given().is_empty() || has_levels(terms.item) || has_levels(of.item()) {
        return None;
    }

    let mut arguments = vec![Term::Local(terms.declarations)];
    for (_, argument) in terms.instantiate(of.item(), &at, Selection::All).ok()? {
        if !binds_nothing(&argument) {
            return None;
        }
        arguments.push(argument);
    }
    Some(arguments)
}

/// Such a term means the same under more binders.
fn binds_nothing(term: &Term) -> bool {
    Subterms::of(term).all(|it| match it {
        Term::Local(level) => *level < IN_CONTRACT,
        Term::Global(..) | Term::Number(_) | Term::Apply(..) | Term::Project(..) => true,
        _ => false,
    })
}

/// The last argument of `method_is` or `for_any_picked`, which may be under `relaxed`.
fn said_in(term: &mut Term) -> Option<&mut Term> {
    let plain = if head_of(term) == "relaxed" {
        last_argument(term)?
    } else {
        term
    };
    if matches!(head_of(plain), "method_is" | "for_any_picked") {
        last_argument(plain)
    } else {
        None
    }
}

fn head_of(mut term: &Term) -> &str {
    while let Term::Apply(function, _) = term {
        term = &**function;
    }
    match term {
        Term::Global(_, name) => name.as_str(),
        _ => "",
    }
}

fn last_argument(term: &mut Term) -> Option<&mut Term> {
    match term {
        Term::Apply(_, argument) => Some(&mut **argument),
        _ => None,
    }
}

fn define<'a>(
    summaries: &Summaries,
    name: &str,
    method: FunctionRef<'a>,
) -> Result<Option<Definition>, Error> {
    let types::OwnerRef::Trait(of, index) = method.owner() else {
        return Ok(None);
    };
    if has_levels(method.item()) || !opaque_types_under(summaries, method.item()).is_empty() {
        return Ok(None);
    }

    let mut terms = Terms::new(of.item())?;
    let binders = Named::new()
        .with("this-declarations", logic("Declarations"))
        .then(terms.bind(Selection::All, 1)?);
    let Some(witness) = terms.scope.own().values.last().cloned() else {
        return Ok(None);
    };

    let (constraint, ty) = if crate::is_generic_method(method) {
        let picked = described(&["Generics", "Picked"], "Picked");
        let instance = described(&["Function"], "PickedInstance");
        let constraint = Constraint::GenericMethod(witness, index, method);
        (constraint, Term::pi("_", picked, instance))
    } else {
        let constraint = Constraint::Method(witness, index, method);
        (constraint, described(&["Callable"], "Callable"))
    };
    let mut term = terms.constraint(summaries, &constraint, binders.len())?;
    let Some(said) = said_in(&mut term) else {
        return Ok(None);
    };

    let body = binders.lambdas(std::mem::replace(said, Term::Number(0)));
    Ok(Some(Definition {
        name: Name::new(name),
        ty: binders.into_pis(ty),
        body,
        is_opaque: false,
        location: None,
        signature: signature_with(method.item(), method.item()),
    }))
}

fn described(modules: &[&str], item: &str) -> Term {
    let mut path = ItemPath::root("RattleDescriptions");
    for module in modules {
        path = path.child(module);
    }
    Term::global(&path, item)
}

/// Whether `function` gives `wanted` at these arguments, where `wanted` is right inside a contract's variables.
fn unfolds_to(mut function: &Term, arguments: &[Term], wanted: &Term) -> bool {
    let mut parameters = Vec::new();
    for _ in arguments {
        let Term::Lambda(name, body) = function else {
            return false;
        };
        parameters.push(name);
        function = &**body;
    }

    let mut rest = Subterms::of(wanted);
    for node in Subterms::of(function) {
        let is_next = match node {
            // It might mean the parameter.
            Term::Variable(name) if parameters.contains(&name) => false,
            Term::Local(level) => match arguments.get(*level) {
                Some(argument) => starts_with(&mut rest, argument),
                None => {
                    let inner = level.saturating_sub(arguments.len());
                    matches!(rest.next(), Some(Term::Local(it)) if *it == inner.saturating_add(IN_CONTRACT))
                }
            },
            _ => rest.next().is_some_and(|it| is_same_node(node, it)),
        };
        if !is_next {
            return false;
        }
    }
    rest.next().is_none()
}

fn are_same(first: &Term, second: &Term) -> bool {
    let mut rest = Subterms::of(second);
    starts_with(&mut rest, first) && rest.next().is_none()
}

fn starts_with(rest: &mut Subterms<'_>, argument: &Term) -> bool {
    for node in Subterms::of(argument) {
        if !rest.next().is_some_and(|it| is_same_node(node, it)) {
            return false;
        }
    }
    true
}

/// It doesn't look at their children, but the same nodes have as many. The other forms are never the same.
fn is_same_node(first: &Term, second: &Term) -> bool {
    match (first, second) {
        (Term::Global(path, name), Term::Global(other_path, other)) => *name == *other
            && *path == *other_path,
        (Term::GlobalAt(path, name, levels), Term::GlobalAt(other_path, other, other_levels)) =>
            *name == *other && *path == *other_path && are_same_levels(levels, other_levels),
        (Term::Local(index), Term::Local(other)) => *index == *other,
        (Term::Number(value), Term::Number(other)) => *value == *other,
        (Term::Variable(name), Term::Variable(other))
        | (Term::Lambda(name, _), Term::Lambda(other, _))
        | (Term::Let(name, ..), Term::Let(other, ..))
        | (Term::Project(_, name), Term::Project(_, other)) => *name == *other,
        (Term::Apply(..), Term::Apply(..)) | (Term::Pair(..), Term::Pair(..)) => true,
        (Term::Record(fields), Term::Record(others))
        | (Term::Telescope(fields), Term::Telescope(others)) => have_same_names(fields, others),
        _ => false,
    }
}

fn have_same_names(mut first: &Fields, mut second: &Fields) -> bool {
    while let (Fields::Field(name, _, rest), Fields::Field(other, _, other_rest)) = (first, second)
    {
        if *name != *other {
            return false;
        }
        (first, second) = (&**rest, &**other_rest);
    }
    matches!((first, second), (Fields::Empty, Fields::Empty))
}

fn are_same_levels(first: &[Level], second: &[Level]) -> bool {
    first.len() == second.len()
        && first.iter().zip(second).all(|(one, other)| {
            one.is_blank() == other.is_blank()
                && one.constant() == other.constant()
                && one.above_logic() == other.above_logic()
                && one.above_further().is_empty()
                && other.above_further().is_empty()
        })
}
