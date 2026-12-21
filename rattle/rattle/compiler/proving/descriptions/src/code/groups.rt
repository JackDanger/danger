// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Traits whose methods mention each other's `dyn`s. A `dyn` of one cites the signatures of all.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };

use super::{DYN_CONTEXT, Subject, methods_at};
use crate::clauses::Clauses;
use crate::generics::Generics;
use crate::implicit::subjects_of;
use crate::terms::{call, library, list, name_of, variable, word};
use crate::traits::signature_of;
use crate::values::{Arguments, Node, Region, Value, Values};
use crate::writing::{Draft, description, draft, draft_list};
use crate::{Error, Written};
use antt::Term;
use types::{FunctionRef, Group, HeadRef, Level, PartRef, TraitRef};

/// The trait's `Signatures` as a function of its parameters, after its type. Its methods can't have clauses.
pub fn describe_signatures<'a>(
    of: TraitRef<'a>,
    methods: &[(Written<'a>, FunctionRef<'a>)],
) -> Result<(Term, Term), Error>
    panics_only_if { AnttMayPanic }
{
    let (mut generics, _) = Generics::of_trait(of)?;
    let (arguments, witness) = generics.values.enter_group(of)?;
    generics.own.regions.clear();
    generics.own.regions.extend_from_slice(&arguments.regions);
    generics.own.values.clear();
    generics.own.values.extend_from_slice(&arguments.values);
    generics.own.values.push(witness.clone());

    let mut all = Vec::new();
    for (index, &(method, function)) in methods.iter().enumerate() {
        let clauses = Clauses::new(method, function)?;
        clauses.allow_only(&[])?;
        all.push(if function.is_stated_by_a_dyn() {
            let signature = signature_of(&mut generics, &clauses, (of, index), &witness)?;
            word("some").apply(Term::lambda("this-dyn-type", signature))
        } else {
            word("none")
        });
    }

    let (mut ty, mut body) = (word("Signatures"), list(all));
    let (mut lifetimes, mut types) = parameter_names(of);
    while let Some(name) = types.pop() {
        ty = Term::pi("_", word("Ty"), ty);
        body = Term::lambda(&format!("{name}-type"), body);
    }
    while let Some(name) = lifetimes.pop() {
        ty = Term::pi("_", word("Region"), ty);
        body = Term::lambda(&format!("{name}-region"), body);
    }
    let mut chosen = generics.values.chosen.clone();
    while let Some((subject, name)) = chosen.pop() {
        ty = Term::pi("_", generics.values.new_choice(&subject)?.1, ty);
        body = Term::lambda(&name, body);
    }
    Ok((ty, body))
}

/// Each of a trait's lifetimes, and then each of its types after `Self`.
fn parameter_names(of: TraitRef<'_>) -> (Vec<String>, Vec<String>) {
    let (mut lifetimes, mut types) = (Vec::new(), Vec::new());
    for index in 0..of.item().generics().lifetimes().len() {
        lifetimes.push(format!("this-group-{index}"));
    }
    for index in 1..of.split_parameters().0.len() {
        types.push(format!("this-group-{index}"));
    }
    (lifetimes, types)
}

impl<'a> Values<'a> {
    /// Gives the trait's arguments and its witness, as a `dyn` has them.
    fn enter_group(&mut self, of: TraitRef<'a>) -> Result<(Arguments<'a>, Value<'a>), Error> {
        self.in_group_of = Some(of.id());
        let subject = self.add(Node::Type(String::from("this-dyn")));
        let (lifetimes, types) = parameter_names(of);

        let mut arguments: Arguments<'a> = Arguments::none();
        for index in 0..base::checked::to_u32(of.item().generics().levels().len()) {
            arguments.levels.push(Level::declared(index));
        }
        arguments.values.push(subject.clone());
        for name in lifetimes {
            arguments.regions.push(Region::Named(name));
        }
        for name in types {
            arguments.values.push(self.add(Node::Type(name)));
        }

        let no_types: Vec<Value<'a>> = Vec::new();
        let witness = self.defaulted_in_dyn(of, &subject, &arguments, &no_types)?;
        Ok((arguments, witness))
    }

    pub(super) fn draft_in_group(
        &mut self,
        bound: &Value<'a>,
        group: &Group<'a>,
        subject: Subject,
    ) -> Result<Draft<'a>, Error> {
        let Node::Built(HeadRef::Bound { of, binds: 0, .. }, written) = self.node(bound) else {
            return Err(Error::NotDescribedYet);
        };

        let mut signatures = Vec::new();
        for member in &group.traits {
            signatures.push(signatures_at(self, *member, &written));
        }
        let whole = match self.in_group_of {
            Some(id) if group.has(id) && has_own_parameters(of, &written) => draft(word(
                "own_group",
            )),
            Some(id) if group.has(id) => return Err(Error::NotDescribedYet),
            _ => draft(word("group_of")).apply(draft_list(signatures)),
        };
        let (rule, last) = match subject {
            Subject::Receiver => (word("listed_in_group"), None),
            Subject::Hidden { .. } => (word("promised_in_group"), Some(promised_parts(of))),
            Subject::Part { .. } => return Err(Error::NotDescribedYet),
        };
        let listed = draft(rule)
            .apply(whole)
            .apply(Term::Number(group.position as u64))
            .apply(Term::Number(of.id().to_bits()))
            .apply(methods_at(of, &[], subject));
        Ok(match last {
            Some(parts) => listed.apply(parts),
            None => listed,
        })
    }
}

/// A group's mark stands for it at its own parameters. `Group` can't see levels, or a `dyn` that an impl's
/// associated type brings in.
fn has_own_parameters(of: TraitRef<'_>, written: &Arguments<'_>) -> bool {
    let (lifetimes, types) = parameter_names(of);
    if written.regions.len() != lifetimes.len() || written.values.len() != types.len() {
        return false;
    }

    for (region, own) in written.regions.iter().zip(lifetimes.iter()) {
        if !matches!(region, Region::Named(name) if *name == *own) {
            return false;
        }
    }
    for (value, own) in written.values.iter().zip(types.iter()) {
        if !matches!(value.as_added(), Node::Type(name) if *name == *own) {
            return false;
        }
    }
    for index in 0..base::checked::to_u32(of.item().generics().levels().len()) {
        if written.levels.get(index as usize).copied() != Some(Level::declared(index)) {
            return false;
        }
    }
    true
}

/// The index of each part but a marker's.
fn promised_parts(of: TraitRef<'_>) -> Term {
    let (parts, mut indexes) = (of.parts(), Vec::new());
    for (index, part) in parts.iter().enumerate() {
        if !matches!(part, PartRef::Witness(it) if it.of.get().is_marker()) {
            indexes.push(Term::Number(index as u64));
        }
    }
    list(indexes)
}

/// Each argument is read where the `dyn` is, and each type is quoted.
fn signatures_at<'a>(
    values: &mut Values<'a>,
    of: TraitRef<'a>,
    written: &Arguments<'a>,
) -> Draft<'a> {
    let name = format!("{}-dyn-signatures", name_of(of.item().get()));
    let cited = Term::global(&library(of.item().krate()), &name);

    let mut applied = draft(cited.at_levels(written.describe_levels()));
    applied = values.pass_choices(applied, &mut subjects_of(of.item()), written);
    for region in written.describe_regions() {
        applied = applied.apply(call(word("region_at"), vec![variable(DYN_CONTEXT), region]));
    }
    for value in &written.values {
        let outer = draft(word("type_at").apply(variable(DYN_CONTEXT))).apply(description(value));
        applied = applied.apply(draft(word("quoted")).apply(outer));
    }
    applied
}
