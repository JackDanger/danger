// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How terms cite a type, by the names that `statements` gives.

use crate::Unsupported;
use crate::builder::Builder;
use crate::handles::{Point, Ty};
use crate::items::Callable;
use crate::terms::evaluated::Evaluated;
use crate::terms::expr::{Binder, Braces, Expr, Node};
use crate::terms::instances::Type;
use crate::terms::recalled::Recalled;
use crate::terms::refusals::{Flaw, refusal_for};
use crate::terms::sources::share_a_source;
use crate::terms::stated::About;
use crate::walks::{Fold, Pending, Preorder, Visit};
use antt::Term;
use statements::{Arguments, Level, Library, Region, Selection, Slot, Terms, tuple_id};
use types::{DataRef, Head, HeadRef};

/// The first variables of a term that `statements` writes. The choices follow them, and then lifetimes.
pub(crate) const DECLARATIONS: usize = 0;

pub(crate) const GENERICS: usize = 1;

const GHOSTS: usize = 2;

pub(crate) const POINTER_MEASURE: usize = 3;

/// For a lifetime that a bound or a function pointer binds, in a type that is cited without that binder.
pub(crate) const UNBOUND: usize = 4;

const BOUNDS: usize = 5;

pub(crate) const BY_KEY: usize = 6;

pub(crate) const FIRST_CHOICE: usize = 7;

/// A function's scope, as its own proof sees it.
pub(crate) fn own_scope<'a>(
    plan: &goals::Plan<'a>,
    planned: &goals::Planned,
    own: Callable<'a>,
    point: Point<'a>,
) -> Result<Terms<'a>, Unsupported> {
    let mut terms = Terms::new(own.item()).map_err(|error| refusal_for(point, error))?;

    terms.binding = statements::Binding::Record(GENERICS);
    terms.declarations = DECLARATIONS;
    terms.unassumed = statements::unassumed_in(plan.summaries(), own.declared);
    terms.leave_out_unused(plan.summaries());
    terms.outliving = plan.summaries().outliving(own.id());
    terms.summaries = Some(plan.summaries());
    terms.changing = plan.changing_closures(planned.uses());
    terms.own_ghosts = Some(GHOSTS);
    terms.regions = (UNBOUND, 0);
    terms.the_call = statements::Region::Local(BOUNDS);
    Ok(terms)
}

/// One of a struct's or an enum's definitions, at these levels.
pub(crate) fn cite_type(data: DataRef<'_>, part: &str, levels: &[types::Level]) -> Term {
    let cited = Library::Contracts.cite(data.item(), part);
    goals::at_levels(cited, levels)
}

fn evaluate_levels(ty: &Type<'_>) -> Vec<Level> {
    let mut levels = Vec::new();
    for level in &ty.levels {
        levels.push(match level {
            Some(it) => Level::own(*it),
            None => statements::unwritten_level(&ty.named),
        });
    }
    levels
}

impl<'a> Builder<'a> {
    /// Its `Name`.
    pub(crate) fn type_name(&self, ty: &Type<'a>) -> Expr<'a> {
        self.exprs.field(self.source_type(ty), "name")
    }

    /// What a goal sees of its values. It mentions no lifetime.
    pub(crate) fn value_type(&self, ty: &Type<'a>) -> Expr<'a> {
        let wanted = self.wanted(About::ValueType, &[], &[], std::slice::from_ref(ty));
        if let Some(known) = self.already_stated(wanted) {
            return known;
        }
        let Ok((mut terms, value, variables)) = self.in_own_scope(ty) else {
            return self.unstated();
        };

        let term = self.import_stated(terms.value_type(&value), &variables);
        self.keep_stated(wanted, term)
    }

    pub(crate) fn decode(&self, ty: &Type<'a>, model: Expr<'a>) -> Expr<'a> {
        self.exprs.apply(self.reader(ty), &[model])
    }

    pub(crate) fn reader(&self, ty: &Type<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.apply(x.field(self.source_type(ty), "decode"), &[x.ends()])
    }

    pub(crate) fn constructor(&self, ty: &Type<'a>, variant: u32) -> Expr<'a> {
        let Ok(data) = self.data(ty) else {
            return self.unstated();
        };
        let Ok(made) = self.variant_in(data.get(), variant) else {
            return self.unstated();
        };
        let takes_given = data.get().takes_given();
        let prefix = if takes_given { "given-" } else { "" };
        let name = format!("{prefix}make-{}", made.name());

        let Ok((mut terms, value, variables)) = self.in_own_scope(ty) else {
            return self.unstated();
        };
        let at = value.arguments();
        let make = self.import_stated(
            terms.cite(
                Library::Contracts,
                data.item(),
                &name,
                &at,
                Selection::Types,
            ),
            &variables,
        );
        if !takes_given {
            return make;
        }
        let given = self.import_stated(terms.given_of_type(data, &at), &variables);
        self.exprs.apply(make, &[given])
    }

    /// One of its definitions that takes its parameters' values.
    pub(crate) fn part_of_type(&self, ty: &Type<'a>, part: &str) -> Expr<'a> {
        let Some(cited) = self.cite_part_of_type(ty, part) else {
            return self.unstated();
        };
        if self.has_invariant(ty.head)
            && let Some(written) = self.cite_part_of_type(ty, &format!("{part}-as-written"))
        {
            self.exprs.note_raised(cited, written);
        }
        cited
    }

    pub(crate) fn cite_part_of_type(&self, ty: &Type<'a>, part: &str) -> Option<Expr<'a>> {
        let (Ok((mut terms, value, variables)), Ok(data)) = (self.in_own_scope(ty), self.data(ty))
        else {
            return None;
        };
        let at = value.arguments();
        let cited = terms.cite(
            Library::Contracts,
            data.item(),
            part,
            &at,
            Selection::Values,
        );
        let cited = self.import_stated(cited, &variables);
        if part.starts_with("invariant") {
            return Some(self.with_bounds(ty, cited));
        }
        Some(cited)
    }

    /// Where the function uses a type at several lists of levels, a rule finds the first unless it is told.
    pub(crate) fn givens_about(&self, ty: &Type<'a>) -> Expr<'a> {
        let givens = self.own_givens();
        if let Head::Named(id) = ty.head
            && !ty.levels.is_empty()
            && let Some(number) = self.plan.number_of(self.planned, id, &ty.decided_levels())
            && number > 0
        {
            let key = self.import(&goals::local_key(id, number), &[]);
            return self.exprs.call("preferring", &[key, givens]);
        }
        givens
    }

    pub(crate) fn declared(&self, ty: &Type<'a>) -> Expr<'a> {
        let givens = self.givens_about(ty);
        let declared = self.declared_as(
            givens,
            self.description(ty),
            self.type_name(ty),
            self.mir_agrees(givens, ty),
        );
        self.with_stated_invariant(ty, declared)
    }

    pub(crate) fn declared_as(
        &self,
        givens: Expr<'a>,
        description: Expr<'a>,
        name: Expr<'a>,
        agrees: Expr<'a>,
    ) -> Expr<'a> {
        let x = self.exprs;
        let proof = x.call(
            "data_declared",
            &[givens, description, name, x.refl(), agrees],
        );
        if !self.has_one_entry() {
            return proof;
        }
        let data = self.logic("RattleTyping.Items", "datatype_at", &[description, name]);
        self.found_once(("RattleTyping.Holders.Data", "IsDeclared"), &[data], proof)
    }

    /// Its `DataType`.
    pub(crate) fn description(&self, ty: &Type<'a>) -> Expr<'a> {
        self.description_of(ty.named, &ty.decided_levels(), ty.parts.len())
    }

    /// Only a tuple's depends on `arity`.
    pub(crate) fn description_of(
        &self,
        head: HeadRef<'a>,
        levels: &[types::Level],
        arity: usize,
    ) -> Expr<'a> {
        let (id, description) = match head {
            HeadRef::Named(it) => (it.id(), cite_type(it, "type", levels)),
            _ if head.get() == Head::Never => (statements::never_id(), goals::never_type()),
            _ if head.get() != Head::Tuple => return self.no_term(Flaw::IllTyped),
            _ => (
                tuple_id(arity),
                quote::cite("RattleDescriptions", "Tuple", "tuple_type")
                    .apply(quote::quote_id(tuple_id(arity)))
                    .apply(Term::Number(arity as u64)),
            ),
        };
        match self.plan.declared(id) {
            Some(declared) => self.import(&description.apply(declared.mir()), &[]),
            None => self.no_term(Flaw::NoMir),
        }
    }

    /// An error refuses the function.
    pub(crate) fn term_of(&self, ty: Ty<'a>) -> Result<u32, Unsupported> {
        self.found(self.term_here(ty), Flaw::NoTerm)
    }

    /// Its type in the function's MIR, which has a term only for the types that it mentions.
    pub(crate) fn mir_type(&self, ty: &Type<'a>) -> Option<Expr<'a>> {
        match ty.head {
            Head::Scalar(scalar) => return Some(self.scalar_ty(scalar)),
            Head::Reference(_) => return Some(self.import(&quote::constructor("non_null"), &[])),
            _ => {}
        }
        Some(self.import(&quote::quote_ty(self.ty_here(self.in_table(ty)?)?), &[]))
    }

    fn in_table(&self, ty: &Type<'a>) -> Option<mir::Ty> {
        let places = self.function.places();
        for place in places.all() {
            if let Some(found) = self.found_in(ty, places.ty(place)) {
                return Some(found);
            }
        }
        self.found_in(
            ty,
            match self.future {
                Some(future) => future.coroutine.poll(),
                None => self.function.result(),
            },
        )
    }

    fn found_in(&self, ty: &Type<'a>, whole: Ty<'a>) -> Option<mir::Ty> {
        let mut walk = Pending::of(whole);
        while let Some(part) = walk.next() {
            if let Some(erased) = part.named_type()
                && self.erases_to(ty, part)
            {
                return Some(erased);
            }
            walk.enter(self.function.table().children(part));
        }
        None
    }

    fn erases_to(&self, ty: &Type<'a>, other: Ty<'a>) -> bool {
        let table = self.function.table();
        let (mut parts, mut others) = (Preorder::of(ty), Pending::of(other));
        while let (Some(part), Some(other)) = (parts.next(), others.next()) {
            // A body has the library's impl for a header's built-in witness, which follows from the types.
            if matches!(
                (part.head, table.head(other)),
                (Head::BuiltIn(_), Head::Impl(_)) | (Head::Impl(_), Head::BuiltIn(_))
            ) {
                continue;
            }
            let children = table.children(other);
            if without_binder(part.head) != without_binder(table.head(other))
                || part.parts.len() != children.len()
            {
                return false;
            }
            parts.enter(&part.parts);
            others.enter(children);
        }
        true
    }

    /// A definition of a function that takes none of its generic arguments but its levels.
    pub(crate) fn cite_function(&self, callee: Callable<'a>, part: &str) -> Expr<'a> {
        let item = callee.seen.item();
        self.at_levels_of(callee, callee.summary().library().cite(item, part))
    }

    pub(crate) fn at_levels_of(&self, callee: Callable<'a>, global: Term) -> Expr<'a> {
        self.import(&goals::at_levels(global, callee.levels), &[])
    }

    /// A definition of a function, at these generic arguments.
    pub(crate) fn cite_at(
        &self,
        callee: Callable<'a>,
        part: &str,
        arguments: &[Type<'a>],
    ) -> Expr<'a> {
        self.cite_beside(callee, callee.item(), part, arguments)
    }

    /// The same for a definition of `item`, which is that function or its impl.
    pub(crate) fn cite_beside(
        &self,
        callee: Callable<'a>,
        item: types::ItemRef<'a>,
        part: &str,
        arguments: &[Type<'a>],
    ) -> Expr<'a> {
        let about = About::Definition(callee.id(), item.id(), self.exprs.word(part));
        let wanted = self.wanted(about, callee.levels, &[], arguments);
        if let Some(known) = self.already_stated(wanted) {
            return known;
        }

        let (mut terms, mut variables) = (self.terms(), self.first_variables());
        let lifetimes = vec![self.exprs.list(&[]); callee.seen.item().generics().lifetimes().len()];
        let levels = callee.levels;
        let Ok(at) = self.evaluate_all(&mut terms, &lifetimes, levels, arguments, &mut variables)
        else {
            return self.unstated();
        };

        self.hide_from_goals(&mut variables);

        let library = callee.summary().library();
        let cited = terms.cite(library, item, part, &at, Selection::Plain);
        self.keep_stated(wanted, self.import_stated(cited, &variables))
    }

    /// A type's decoder, as a goal can name it. One with an `isize` needs a target.
    pub(crate) fn goal_decoder(
        &self,
        ty: &Type<'a>,
        target: Option<Expr<'a>>,
    ) -> Result<Expr<'a>, crate::Unsupported> {
        self.decoder_seeing(ty, None, target)
    }

    pub(crate) fn decoder_seeing(
        &self,
        ty: &Type<'a>,
        sees_hidden: Option<bool>,
        target: Option<Expr<'a>>,
    ) -> Result<Expr<'a>, crate::Unsupported> {
        let (mut terms, value, mut variables) = self.in_own_scope(ty)?;
        self.hide_from_goals(&mut variables);
        if let Some(is_seen) = sees_hidden {
            terms.sees_hidden = Some((is_seen, variables.len()));
            variables.push(self.exprs.the("own-tag"));
        }
        if let (Some(it), Some(declarations)) = (target, variables.get_mut(DECLARATIONS)) {
            *declarations = self.exprs.call("at_target", &[*declarations, it]);
        }

        match self.tried(terms.source(&value)) {
            Some(source) => {
                let mut whole = self.import(&source, &variables);
                if sees_hidden.is_none() {
                    whole = self.at_named_tags(whole);
                }
                Ok(self.exprs.field(whole, "decode"))
            }
            None => self.unsupported("a type that has no statement"),
        }
    }

    /// A witness's ghost members, as a goal can name them.
    pub(crate) fn goal_members(&self, witness: &Type<'a>) -> Expr<'a> {
        let wanted = self.wanted(About::GoalMembers, &[], &[], std::slice::from_ref(witness));
        if let Some(known) = self.already_stated(wanted) {
            return known;
        }
        let Ok((mut terms, value, mut variables)) = self.in_own_scope(witness) else {
            return self.unstated();
        };
        self.hide_from_goals(&mut variables);
        let term = self.import_stated(terms.members(&value), &variables);
        self.keep_stated(wanted, term)
    }

    /// A decoder is cited through its type's source, but depends on none of these, which goals can't name.
    fn hide_from_goals(&self, variables: &mut Vec<Expr<'a>>) {
        let (x, first_lifetime) = (self.exprs, self.first_variables().len());
        for (level, variable) in variables.iter_mut().enumerate() {
            if level == DECLARATIONS {
                *variable = self.import(
                    &quote::cite("RattleGlue", "Linking", "no_declarations"),
                    &[],
                );
            } else if level == GENERICS && !self.is_generic() {
                *variable = self.no_generics();
            } else if level >= first_lifetime {
                *variable = x.list(&[]);
            }
        }
    }

    /// If the function isn't generic, its goals don't take its generics, and this stands for them.
    pub(crate) fn no_generics(&self) -> Expr<'a> {
        self.import(&statements::logic("no_generics"), &[])
    }

    /// What MIR passes for a type or a witness.
    pub(crate) fn concrete(&self, ty: &Type<'a>) -> Expr<'a> {
        let wanted = self.wanted(About::Concrete, &[], &[], std::slice::from_ref(ty));
        if let Some(known) = self.already_stated(wanted) {
            return known;
        }
        let Ok((mut terms, value, variables)) = self.in_own_scope(ty) else {
            return self.unstated();
        };

        let term = self.import_stated(terms.concrete(&value), &variables);
        self.keep_stated(wanted, term)
    }

    /// A const argument's value.
    pub(crate) fn constant(&self, argument: &Type<'a>) -> Expr<'a> {
        let Ok((terms, value, variables)) = self.in_own_scope(argument) else {
            return self.unstated();
        };
        self.import_stated(terms.constant(&value), &variables)
    }

    /// A witness's ghost members.
    pub(crate) fn members(&self, witness: &Type<'a>) -> Expr<'a> {
        let wanted = self.wanted(About::Members, &[], &[], std::slice::from_ref(witness));
        if let Some(known) = self.already_stated(wanted) {
            return known;
        }
        let Ok((mut terms, value, variables)) = self.in_own_scope(witness) else {
            return self.unstated();
        };
        let term = self.import_stated(terms.members(&value), &variables);
        self.keep_stated(wanted, term)
    }

    /// A definition of a witness's trait that takes its members, if they can be stated.
    pub(crate) fn cite_of_members(&self, witness: &Type<'a>, part: &str) -> Option<Expr<'a>> {
        let (mut terms, value, mut variables) = self.in_own_scope(witness).ok()?;
        self.hide_from_goals(&mut variables);
        let cited = self.tried(terms.cite_trait(&value, part))?;
        let members = self.tried(terms.members(&value))?;
        Some(self.import(&cited.apply(members), &variables))
    }

    /// A callee's `Generics`.
    pub(crate) fn generics_of(&self, called: &crate::callees::bounds::Called<'a>) -> Expr<'a> {
        let (function, about) = (called.function, About::Generics(called.function.id()));
        let wanted = self.wanted(about, function.levels, &called.lifetimes, &called.arguments);
        if let Some(known) = self.already_stated(wanted) {
            return known;
        }
        match self.passed_for(
            function,
            &called.lifetimes,
            &called.arguments,
            Selection::All,
        ) {
            Ok(fields) => self.keep_stated(wanted, self.exprs.record(Braces::Value, &fields)),
            Err(_) => self.unstated(),
        }
    }

    /// What a function's selected slots are, at these generic arguments.
    pub(crate) fn passed_for(
        &self,
        callee: Callable<'a>,
        lifetimes: &[Expr<'a>],
        arguments: &[Type<'a>],
        selection: Selection,
    ) -> Result<Vec<(Binder<'a>, Expr<'a>)>, Unsupported> {
        let (mut terms, mut variables, mut fields) = (
            self.terms(),
            self.first_variables(),
            Vec::new(),
        );
        let at = self.evaluate_all(
            &mut terms,
            lifetimes,
            callee.levels,
            arguments,
            &mut variables,
        )?;

        for (slot, term) in &self.stated(terms.instantiate(callee.item(), &at, selection))? {
            fields.push((self.exprs.common(slot), self.import(term, &variables)));
        }
        Ok(fields)
    }

    /// The function's own scope.
    pub(crate) fn terms(&self) -> Terms<'a> {
        let mut terms = self.picked_scope();
        terms.opened_lives = self.opened_lives();
        terms
    }

    pub(crate) fn own_slots(&self) -> &[Slot] {
        self.own_scope.scope.slots()
    }

    /// Goes on in this function's scope, with a variable for each choice so far.
    pub(crate) fn enter_scope(&mut self, own: Callable<'a>) -> Result<(), Unsupported> {
        let planned = self.found(self.plan.function(own.id()), Flaw::NoMir)?;
        let mut terms = own_scope(self.plan, planned, own, self.walk.point)?;
        terms.closures = self.own_scope.closures;
        self.note_opened_types(&mut terms)?;
        self.note_choices(&mut terms)?;

        if own.id() != self.own.id() {
            self.planned = planned;
        }
        self.own = own;
        self.own_scope = terms;
        self.recalled = Recalled::new();
        self.calling.own_needs = None;
        self.reused.own_facts.clear();
        self.calling.own_taken = None;
        self.calling.own_witnesses = None;
        self.pick_again();
        Ok(())
    }

    /// They end with the lifetimes of each witness whose generic member is being shown.
    pub(crate) fn first_variables(&self) -> Vec<Expr<'a>> {
        let mut variables = self.own_variables();
        if let Some(innermost) = self.calling.picking.last() {
            variables.extend_from_slice(&innermost.lifetimes);
        }
        variables
    }

    pub(crate) fn own_variables(&self) -> Vec<Expr<'a>> {
        let mut variables = vec![
            self.exprs.the("declarations"),
            self.exprs.the("generics"),
            self.own_ghosts(),
            self.exprs.call("own_pointer_measure", &[self.own_givens()]),
            self.exprs.library("no_regions"),
            self.bounds_lifetime(),
            self.exprs.call("region_at", &[self.exprs.the("entry")]),
        ];
        for choice in &self.asked.choices {
            variables.push(self.exprs.bound(choice.binder));
        }
        variables
    }

    pub(crate) fn source_type(&self, ty: &Type<'a>) -> Expr<'a> {
        if !self.calling.picking.is_empty() {
            return self.state_type(ty);
        }
        if let Some(known) = self.recalled.sources.find(ty) {
            return known;
        }

        let term = self.state_type(self.as_in_its_row(ty));
        if self.check_stated().is_ok() {
            self.recalled.sources.add(ty, term);
        }
        term
    }

    /// Rows go by name, and outlast a change of scope. So a type keeps the spelling that its row has.
    fn as_in_its_row<'t>(&'t self, ty: &'t Type<'a>) -> &'t Type<'a> {
        for row in &self.tables.types {
            if share_a_source(&row.general, ty) {
                return &row.general;
            }
        }
        ty
    }

    fn state_type(&self, ty: &Type<'a>) -> Expr<'a> {
        let Ok((mut terms, value, variables)) = self.in_own_scope(ty) else {
            return self.unstated();
        };

        self.import_stated(terms.source(&value), &variables)
    }

    /// Gives that scope, the type there, and what each variable of its terms stands for.
    pub(crate) fn in_own_scope(
        &self,
        ty: &Type<'a>,
    ) -> Result<(Terms<'a>, statements::Value<'a>, Vec<Expr<'a>>), Unsupported> {
        let (mut terms, mut variables) = (self.terms(), self.first_variables());
        if let (Some(list), Some(generics)) = (ty.fixed, variables.get_mut(GENERICS)) {
            *generics = self.generics_fixing(list);
        }
        let value = self.evaluate(&mut terms, ty, &mut variables)?;
        Ok((terms, value, variables))
    }

    /// Adds a variable for each lifetime.
    pub(crate) fn evaluate_all(
        &self,
        terms: &mut Terms<'a>,
        lifetimes: &[Expr<'a>],
        levels: &[types::Level],
        types: &[Type<'a>],
        variables: &mut Vec<Expr<'a>>,
    ) -> Result<Arguments<'a>, Unsupported> {
        let (regions, mut values) = (self.evaluate_lifetimes(lifetimes, variables), Vec::new());
        for ty in types {
            values.push(self.evaluate(terms, ty, variables)?);
        }
        Ok(Arguments {
            values,
            regions,
            levels: levels.iter().map(|it| Level::own(*it)).collect(),
        })
    }

    fn evaluate_lifetimes(
        &self,
        lifetimes: &[Expr<'a>],
        variables: &mut Vec<Expr<'a>>,
    ) -> Vec<Region> {
        let mut regions = Vec::new();
        for lifetime in lifetimes {
            regions.push(match self.exprs.node(*lifetime) {
                Node::HigherRanked(depth, index) => Region::Bound { depth, index },
                _ => Region::Local(variables.len()),
            });
            variables.push(*lifetime);
        }
        regions
    }

    pub(crate) fn evaluate(
        &self,
        terms: &mut Terms<'a>,
        ty: &Type<'a>,
        variables: &mut Vec<Expr<'a>>,
    ) -> Result<statements::Value<'a>, Unsupported> {
        let (mut fold, mut visit, earlier) = (Fold::new(), Visit::Enter(ty), Evaluated::new());
        loop {
            visit = match visit {
                Visit::Enter(ty) if let Some(known) = earlier.find(ty) => fold.value(known),
                Visit::Enter(ty) => fold.after(
                    ty.parts.iter().collect(),
                    (ty, self.evaluate_lifetimes(&ty.lifetimes, variables)),
                ),
                Visit::Leave(waiting, values) => {
                    let (ty, regions) = waiting;
                    let all = Arguments {
                        values,
                        regions,
                        levels: evaluate_levels(ty),
                    };
                    let value = self.evaluate_head(terms, ty.named, all)?;
                    if terms.shares_parts {
                        earlier.add(ty, &value);
                    }
                    fold.value(value)
                }
                Visit::Done(value) => return Ok(value),
            };
        }
    }

    fn evaluate_head(
        &self,
        terms: &mut Terms<'a>,
        head: HeadRef<'a>,
        arguments: Arguments<'a>,
    ) -> Result<statements::Value<'a>, Unsupported> {
        if let Head::Parameter(index) = head.get() {
            let own = self.stated(terms.scope.own().value(index as usize))?;
            return Ok(terms.scope.at_lifetimes(&own, &arguments.regions));
        }
        self.stated(terms.scope.reduce(head, arguments))
    }
}

/// MIR has no lifetimes, so a function pointer's type is the same whichever it binds.
fn without_binder(head: Head) -> Head {
    match head {
        Head::Function { is_unsafe, .. } => Head::Function {
            binds: 0,
            is_unsafe,
        },
        _ => head,
    }
}
