// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A trait's generic methods. A bound has one at any arguments that meet the method's own bounds.
//! The method's clauses can name only the ghost members that it is for all of.

ghost { from Rattle.antt.specs.Panics use AnttMayPanic };
ghost { from Rattle.descriptions.specs.Internal.Binders use Grows };
ghost { from RattleLemmas.Results use IfOk };

use super::binding::asked;
use super::exact_clones::{exact_names, with_equality};
use super::{Assumed, Binder, Generics};
use crate::clauses::Clauses;
use crate::functions::{Method, describe_signature};
use crate::terms::{call, lets, library, list, name_of, opening, record, variable, word};
use crate::traits::picking::has_picked_ghosts;
use crate::traits::{declared_members, ending_with, hiding_one, no_guarantee};
use crate::values::{Arguments, Region, Value, Values};
use crate::{Error, Written};
use antt::Term;
use types::{FunctionRef, Head, ItemRef, ParameterRef, TraitImplRef, TraitRef};

pub fn is_generic_method(method: ItemRef<'_>) -> bool {
    method.generics().parameters().len() > method.generics().inherited() as usize
}

/// The generic methods that an impl may mark as total or as never panicking. Each has two members.
pub fn markable_methods<'a>(of: TraitRef<'a>) -> Vec<FunctionRef<'a>> {
    let mut markable = Vec::new();
    for method in of.methods() {
        if is_markable(of, method) {
            markable.push(method);
        }
    }
    markable
}

/// Whether one of a method's own bounds is for all lifetimes, and names `Self`.
fn binds_around_self(method: FunctionRef<'_>) -> bool {
    let inherited = method.item().generics().inherited() as usize;
    for parameter in method.item().parameters().into_iter().skip(inherited) {
        if let ParameterRef::Witness(bound) = parameter
            && bound.binds > 0
        {
            let mut walk = bound.ty.parts();
            while let Some(part) = walk.next() {
                if matches!(part.head(), Head::Parameter(0)) {
                    return true;
                }
            }
        }
    }
    false
}

/// The trait's generic method that an item is or implements.
fn as_generic_method<'a>(item: ItemRef<'a>) -> Option<FunctionRef<'a>> {
    match item.kind() {
        types::KindRef::Function(function) if is_generic_method(item) => function.in_its_trait(),
        _ => None,
    }
}

pub fn is_markable(of: TraitRef<'_>, method: FunctionRef<'_>) -> bool {
    is_generic_method(method.item()) && !of.get().is_unsafe()
}

/// The type and the body of a function from all of its generics to a `Method`.
pub fn describe_generic_method<'a>(
    method: Written<'a>,
    function: FunctionRef<'a>,
    member: (TraitRef<'a>, u32),
    owner: Written<'a>,
) -> Result<(Term, Term), Error>
    panics_only_if { AnttMayPanic }
{
    let (of, index) = member;
    let (mut generics, clauses) = (generics_of(method)?, Clauses::new(method, function)?);
    let ghosts: Vec<&str> = declared_members(of, owner.syntax)?
        .iter()
        .map(|it| it.name)
        .collect();
    clauses.check_names(&generics, &ghosts)?;
    clauses.allow_only(&["ghost", "requires", "ensures"])?;
    let is_marked_default = method.never_panics()
        && function.get().has_body()
        && is_markable(of, function);
    if !is_marked_default && (method.has_mark("total") || method.has_mark("never_panics")) {
        return Err(Error::NoPlace);
    }

    let mut triple = opening(
        &format!("Self-{}", owner.item.name()),
        &ghosts,
        clauses.triple(),
    );
    for (name, assumed) in generics.own_bounds() {
        triple = if has_picked_ghosts(assumed.of) {
            let read = generics
                .values
                .of_trait(&assumed.at, &assumed.witness, "-only-ghosts")?;
            Term::let_in(
                &name,
                read.apply(generics.values.members(&assumed.witness)?),
                triple,
            )
        } else {
            hiding_one(&name, triple)
        };
    }

    let own = generics.own.clone();
    let witness = own
        .values
        .get(owner.item.generics().parameters().len().saturating_sub(1))
        .cloned()
        .ok_or(Error::NoPlace)?;
    let itself = Method {
        of,
        declared: function,
        index: index as usize,
        witness,
    };
    let mut described = record(vec![
        (
            "signature",
            describe_signature(&mut generics, &clauses, &own, &Some(itself))?
        ),
        ("triple", triple),
        ("without_ghosts", word("none")),
        ("starred", word("none")),
        ("demanded", word("none")),
        ("total_if", no_guarantee(function, "Never")),
        ("allows", no_guarantee(function, "any_effects")),
    ]);
    if is_marked_default || is_markable(of, function) && !function.get().has_body() {
        let mut own = Vec::new();
        for (_, assumed) in generics.own_bounds() {
            let bound = generics.values.of_trait(&assumed.at, &assumed.witness, "")?;
            let members = generics.values.members(&assumed.witness)?;
            own.push(call(word("marked_methods"), vec![bound, members]));
        }
        let member = |keyword: &str| {
            Term::project(
                variable(&format!("Self-{}", owner.item.name())),
                &format!("{}-{keyword}", method.item.name()),
            )
        };
        described = call(
            word("as_marked"),
            vec![member("total_if"), member("allows"), list(own), described],
        );
    }
    Ok(generics.into_function(word("Method"), described))
}

/// The same, from its trait's generics and a `Picked` to a `PickedMethod`.
pub fn describe_picked_method(
    method: Written<'_>,
    owner: ItemRef<'_>,
) -> Result<(Term, Term), Error> {
    let mut generics = generics_of(method)?;
    let own = generics.own.clone();
    let at_own = generics.values.generic_method_at(method.item, &own)?;

    let inherited = generics.inherited;
    let later = generics.binders.split_off(inherited);
    let mut binders = take_own_lifetimes(&mut generics.binders, owner.generics().lifetimes().len());
    for (offset, binder) in later.into_iter().enumerate() {
        if !generics
            .passed_over
            .contains(&inherited.saturating_add(offset))
        {
            binders.push(binder);
        }
    }

    let given = generics.given(&binders, true, true)?;
    let outlives = match method.item.kind() {
        types::KindRef::Function(it) => generics.own_type_bounds(it)?,
        _ => Vec::new(),
    };
    let exact = exact_names(&generics.values, &generics.cloning);
    let described = record(vec![
        (
            "passed",
            generics.passed(
                own.values
                    .get(owner.generics().parameters().len()..)
                    .unwrap_or(&[])
            )?
        ),
        ("outlives", list(outlives)),
        ("Ghosts", generics.values.type_of_ghosts(&binders, &exact)?),
        ("given", generics.values.over_ghosts(&binders, &exact, given)?),
        ("method", generics.values.over_ghosts(&binders, &exact, at_own)?),
    ]);
    let body = over_picked(picked_arguments(&binders)?, described);
    Ok(generics.into_function(Term::pi("_", word("Picked"), word("PickedMethod")), body))
}

/// Every lifetime is bound before any type, and a method's own come after its trait's.
fn take_own_lifetimes<'a>(
    binders: &mut Vec<(String, Binder<'a>)>,
    mut of_trait: usize,
) -> Vec<(String, Binder<'a>)> {
    let (mut own, mut is_leading) = (Vec::new(), true);
    for binder in std::mem::replace(binders, Vec::new()) {
        is_leading = is_leading && matches!(binder.1, Binder::Lifetime);
        if is_leading && of_trait == 0 {
            own.push(binder);
        } else {
            binders.push(binder);
        }
        of_trait = of_trait.saturating_sub(1);
    }
    own
}

fn generics_of<'a>(method: Written<'a>) -> Result<Generics<'a>, Error>
    ensures { IfOk result λ it. it.inherited ≤ length it.binders }
{
    let late = method
        .choices
        .late_lifetimes
        .get(&method.item.id())
        .ok_or(Error::NoPlace)?;
    let mut generics = Generics::with_parameters(method.item, late, Vec::new())?;

    // A bound has the method only at closures with no precondition, so it needs no law about those.
    generics.bind_laws(false)?;
    Ok(generics)
}

impl<'a> Values<'a> {
    pub fn generic_method_at(
        &mut self,
        method: ItemRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Term, Error> {
        let mut early = at.clone();
        early
            .regions
            .retain(|region| !matches!(region, Region::OfCall(_)));
        let name = format!("{}-as-declared", name_of(method.get()));
        self.applied(
            Term::global(&library(method.krate()), &name),
            method,
            &early,
        )
    }

    /// What a bound asks of each generic method. `at` ends with the witness, which has this name.
    fn generic_methods(
        &mut self,
        name: &str,
        of: TraitRef<'a>,
        binds: usize,
        at: &Arguments<'a>,
        bounded: Option<FunctionRef<'a>>,
    ) -> Result<Vec<Term>, Error> {
        let mut all = Vec::new();
        for (index, it) in of.methods().iter().enumerate() {
            let method = it.item().get();
            if is_generic_method(it.item())
                && !matches!(bounded, Some(outer) if it.leads_to(outer))
            {
                // Its own bounds are outside the call, which is what binds those lifetimes.
                if binds > 0 && it.has_bound_on_arguments(of) {
                    return Err(Error::NotDescribedYet);
                }
                // Such a bound would capture them.
                if binds_around_self(*it) && self.binds_in_self(at) {
                    return Err(Error::NotDescribedYet);
                }
                let picked = Term::global(
                    &library(method.krate()),
                    &format!("{}-picked", name_of(method)),
                );
                let asked = call(
                    word("generic_method"),
                    vec![
                        variable(&format!("{name}-witness")),
                        Term::Number(of.item().id().to_bits()),
                        Term::Number(index as u64),
                        Term::Number(binds as u64),
                        self.applied(picked, of.item(), at)?,
                    ],
                );
                all.push(asked);
            }
        }
        Ok(all)
    }

    fn binds_in_self(&self, at: &Arguments<'a>) -> bool {
        let mut subject = at.clone();
        subject.regions.clear();
        subject.values.truncate(1);
        self.bound_count(&subject) > 0
    }

    /// A record with a field for each bound, and one more.
    fn type_of_ghosts(
        &mut self,
        binders: &[(String, Binder<'a>)],
        exact: &[String],
    ) -> Result<Term, Error> {
        let (mut fields, mut position) = (Vec::new(), 0u64);
        for (_, binder) in binders {
            let Binder::Bound { assumed, .. } = binder else {
                continue;
            };
            if self.is_later_route(&assumed.witness) {
                continue;
            }
            if assumed.of.has_no_members() {
                position = position.saturating_add(1);
                continue;
            }
            let make = self.of_trait(&assumed.at, &assumed.witness, "-at-ghosts")?;
            let ty = word("DataAndLaws").apply(make.apply(picked_conditions(position)));
            let earlier = self.picked_members(binders, exact, Some(position))?;
            fields.push((format!("of-bound-{position}"), lets(earlier, ty)));
            position = position.saturating_add(1);
        }
        Ok(Term::Telescope(ending_with(fields, "is-small", word("⊤"))))
    }

    fn over_ghosts(
        &mut self,
        binders: &[(String, Binder<'a>)],
        exact: &[String],
        body: Term,
    ) -> Result<Term, Error> {
        Ok(Term::lambda(
            "these-ghosts",
            lets(self.picked_members(binders, exact, None)?, body),
        ))
    }

    /// Each bound's members. With `before`, only those of the earlier bounds, inside that record's type.
    fn picked_members(
        &mut self,
        binders: &[(String, Binder<'a>)],
        exact: &[String],
        before: Option<u64>,
    ) -> Result<Vec<(String, Term)>, Error> {
        let (mut names, mut position) = (Vec::new(), 0u64);
        for (name, binder) in binders {
            let Binder::Bound { assumed, .. } = binder else {
                continue;
            };
            if self.is_later_route(&assumed.witness) {
                continue;
            }
            let field = format!("of-bound-{position}");
            let ghosts = match before {
                Some(end) if position >= end => break,
                Some(_) => variable(&field),
                None => Term::project(variable("these-ghosts"), &field),
            };

            let members = if assumed.of.has_no_members() {
                self.default_members(&assumed.at, &assumed.witness)?
            } else {
                let make = self.of_trait(&assumed.at, &assumed.witness, "-at-ghosts")?;
                call(make, vec![picked_conditions(position), ghosts])
            };
            names.push((name.clone(), members));
            if exact.contains(name) {
                names.push((name.clone(), with_equality(name)));
            }
            position = position.saturating_add(1);
        }
        Ok(names)
    }
}

impl<'a> Generics<'a> {
    /// A generic method's, each with its name. A witness that another of them fixes is no bound.
    fn own_bounds(&self) -> Vec<(String, Assumed<'a>)> {
        let mut all = Vec::new();
        for (index, (name, binder)) in self.binders.iter().enumerate().skip(self.inherited) {
            if let Binder::Bound { assumed, .. } = binder
                && !self.passed_over.contains(&index)
            {
                all.push((name.clone(), assumed.clone()));
            }
        }
        all
    }

    /// `at` ends with the witness, which has this name.
    pub(super) fn ask_generic_methods(
        &mut self,
        name: &str,
        of: TraitRef<'a>,
        binds: usize,
        lifetimes: usize,
        witness: &Value<'a>,
        at: &Arguments<'a>,
    ) -> Result<(), Error>
        ensures { Grows self.old self.new }
    {
        let is_own = self.own.values.len() >= self.item.generics().inherited() as usize;
        let bounded = if is_own {
            as_generic_method(self.item)
        } else {
            None
        };
        for asked in self.values.generic_methods(name, of, binds, at, bounded)? {
            self.binders.push((
                String::from("_"),
                Binder::ForAnyPicked(witness.clone(), at_any_lifetimes(lifetimes, asked)),
            ));
        }
        Ok(())
    }

    /// The trait's `Method`, for this one of an impl. `witness` is that impl.
    pub fn declared_method(
        &mut self,
        declared: FunctionRef<'a>,
        it: TraitImplRef<'a>,
        witness: &Value<'a>,
    ) -> Result<Term, Error> {
        let of_impl = self.arguments_of_impl(it.implementation);
        let mut at = self.values.arguments_of(it.bound.ty, &of_impl)?;
        at.values.push(witness.clone());
        for value in self.own.values.iter().skip(of_impl.values.len()) {
            at.values.push(value.clone());
        }
        for region in self.own.regions.iter().skip(of_impl.regions.len()) {
            at.regions.push(region.clone());
        }
        self.values.generic_method_at(declared.item(), &at)
    }

    /// What MIR passes for these.
    pub(crate) fn passed(&mut self, own: &[Value<'a>]) -> Result<Term, Error>
        ensures { Grows self.old self.new }
    {
        let mut passed = Vec::new();
        for value in own {
            if !self.values.is_marker(value) {
                passed.push(self.values.in_mir(value)?);
            }
        }
        Ok(list(passed))
    }

    /// A family's arguments and their bounds' members, which are the defaults.
    pub(super) fn picked_names(
        &mut self,
        binders: &[(String, Binder<'a>)],
    ) -> Result<Vec<(String, Term)>, Error>
        ensures { Grows self.old self.new }
    {
        let mut names = picked_arguments(binders)?;
        for (name, binder) in binders {
            if let Binder::Bound { assumed, .. } = binder {
                let members = self.values.default_members(&assumed.at, &assumed.witness)?;
                names.push((name.clone(), members));
            }
        }
        Ok(names)
    }

    fn also_given(&mut self, bound: &Assumed<'a>, is_relaxed: bool) -> Result<Term, Error>
        ensures { Grows self.old self.new }
    {
        if is_relaxed {
            return self.also_said(bound);
        }
        Ok(list(Vec::new()))
    }

    /// What those have to meet. A family's bounds aren't relaxed, and only a method needs their tokens.
    pub(super) fn given(
        &mut self,
        binders: &[(String, Binder<'a>)],
        is_relaxed: bool,
        has_tokens: bool,
    ) -> Result<Term, Error>
        ensures { Grows self.old self.new }
    {
        let (mut alive, mut others) = (Vec::new(), Vec::new());
        for (name, binder) in binders {
            match binder {
                Binder::Constant(None) => alive.push(word("being_a_usize").apply(variable(name))),
                Binder::Constant(Some(limit)) => {
                    let below = word("being_below").apply(Term::Number(*limit));
                    alive.push(below.apply(variable(name)));
                }
                Binder::Lifetime | Binder::Life => alive.push(word("being_alive").apply(variable(
                    &format!("{name}-region"),
                ))),
                Binder::Bound {
                    binds,
                    arguments,
                    assumed,
                    ..
                } => {
                    let also = self.also_given(assumed, is_relaxed)?;
                    let bound = asked(
                        assumed.cite(&mut self.values, "")?,
                        *binds,
                        *arguments,
                        (self.implied_in(assumed)?, also),
                    );
                    let met = call(
                        word("meeting"),
                        vec![
                            bound,
                            variable(&format!("{name}-witness")),
                            self.values.members(&assumed.witness)?
                        ],
                    );
                    others.push(met_at_any_lifetimes(*arguments, met));

                    let mut at = assumed.at.clone();
                    at.values.push(assumed.witness.clone());
                    let bounded = as_generic_method(self.item);
                    let methods = self
                        .values
                        .generic_methods(name, assumed.of, *binds, &at, bounded)?;
                    // A method's own bound is inside its pick, which these lifetimes would be outside.
                    if is_relaxed && *arguments > 0 && !methods.is_empty() {
                        return Err(Error::NotDescribedYet);
                    }
                    for method in methods {
                        others.push(
                            at_any_lifetimes(*arguments, method)
                                .apply(self.implied_in(assumed)?)
                                .apply(self.also_given(assumed, is_relaxed)?),
                        );
                    }
                }
                Binder::Marked(marker, ty) => others.push(word(&format!("being_{marker}")).apply(
                    self.values.describe(ty)?,
                )),
                _ => {}
            }
        }
        alive.append(&mut others);
        for (name, binder) in binders {
            if has_tokens && matches!(binder, Binder::Type { .. }) {
                alive.push(self.token_of(name));
            }
        }
        Ok(list(alive))
    }
}

/// Takes each of these variables from `this-picked`.
fn picked_arguments(binders: &[(String, Binder<'_>)]) -> Result<Vec<(String, Term)>, Error> {
    let (mut names, mut lifetimes, mut types, mut witnesses) = (Vec::new(), 0u64, 0u64, 0u64);
    let mut constants = 0u64;
    for (name, binder) in binders {
        match binder {
            Binder::Constant(_) => {
                names.push((name.clone(), next_picked("picked_constant", &mut constants)))
            }
            Binder::Lifetime | Binder::Life => names.push((
                format!("{name}-region"),
                next_picked("picked_region", &mut lifetimes),
            )),
            Binder::Type { .. } => names.push((
                format!("{name}-type"),
                next_picked("picked_type", &mut types),
            )),
            Binder::Bound { assumed, .. } if assumed.of.can_spell_out_members() => names.push((
                format!("{name}-witness"),
                next_picked("picked_witness", &mut witnesses),
            )),
            Binder::Bound { .. } => return Err(Error::AtSearchLimit),
            Binder::Marked(..) | Binder::Fixed | Binder::ForAnyPicked(..) => {}
            _ => return Err(Error::NotDescribedYet),
        }
    }
    Ok(names)
}

pub(super) fn over_picked(names: Vec<(String, Term)>, body: Term) -> Term {
    Term::lambda("this-picked", lets(names, body))
}

/// `asked` takes what else is said of its bound's type, which takes this many lifetimes.
fn at_any_lifetimes(count: usize, asked: Term) -> Term {
    if count == 0 {
        return asked;
    }
    word("asked_at_any_lifetimes")
        .apply(Term::Number(count as u64))
        .apply(asked)
}

fn met_at_any_lifetimes(count: usize, met: Term) -> Term {
    if count == 0 {
        return met;
    }
    word("at_any_lifetimes")
        .apply(Term::Number(count as u64))
        .apply(met)
}

fn picked_conditions(position: u64) -> Term {
    Term::project(variable("this-picked"), "conditions").apply(Term::Number(position))
}

fn next_picked(sort: &str, used: &mut u64) -> Term
    requires { used.old < 18446744073709551615 }
    ensures { used.new ≡ used.old + 1 }
{
    let term = call(
        word(sort),
        vec![variable("this-picked"), Term::Number(*used)],
    );
    *used += 1;
    term
}
