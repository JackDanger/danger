// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Ghost parameters, and the generics that source doesn't declare.
//!
//! The author gives a call's ghost arguments, and each choice that the function has no slot for. Those may
//! depend on the function's generics and on its own ghosts. A call's may also depend on its plain arguments,
//! whose types have no lifetime or type parameter. So may the members of a trait with no methods, where a call
//! passes `Brand` for it. `calls/picks.rt` lets a call's read the other arguments.
//!
//! In a partial, unconfined function with no `io` clauses, a type's ghost parameters are `⊤` until the
//! author gives something. A type that binds levels has no such default.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::recursion::replaced;
use crate::certificate::entry::Original;
use crate::handles::{Callee, CalleeId, Rvalue, Statement, Ty};
use crate::items::members_of;
use crate::ownership::values::Typed;
use crate::terms::expr::{Binder, Braces, Expr, Node, plus};
use crate::terms::instances::{Type, with_all_parts};
use crate::terms::naming::{FIRST_CHOICE, POINTER_MEASURE};
use crate::{Role, Unsupported};
use base::ItemId;
use statements::{Library, Sort, Terms};
use types::{Head, HeadRef, TraitRef};

const BRANDED_VALUE: &str =
    "a value that is keyed by `Brand`, in the function that picks its members";

/// The contract of some code, a type's ghost parameters, or an impl's members.
#[derive(Clone, Drop)]
pub(crate) struct Choice<'a> {
    pub(crate) subject: Type<'a>,
    pub(crate) binder: Binder<'a>,
    is_total_pointer: bool,
    members: Option<Pick<'a>>,
}

/// Something that the author gives, at the function's arguments.
#[derive(Clone, Copy)]
pub(crate) struct Pick<'a> {
    given: Expr<'a>,
    /// As goals name them.
    pub(crate) known: Typed<'a>,
    /// From the function's entry alone.
    pub(crate) at_entry: Expr<'a>,
}

impl<'a> Pick<'a> {
    pub(crate) fn fixed(given: Expr<'a>) -> Self {
        Pick {
            given,
            known: Typed::fixed(given),
            at_entry: given,
        }
    }
}

pub(crate) fn is_of_closure(terms: &Terms<'_>) -> bool {
    statements::is_of_closure(terms.item.path())
}

impl<'a> Builder<'a> {
    // The function's own

    pub(crate) fn has_ghosts(&self) -> bool {
        !self.own.clauses().ghosts.is_empty()
    }

    /// As its clauses take them. An author's `ghosts` are as they are written.
    pub(crate) fn own_ghosts(&self) -> Expr<'a> {
        if self.has_ghosts() {
            self.exprs.lifted(self.exprs.the("ghosts"))
        } else {
            self.exprs.unit()
        }
    }

    pub(crate) fn own_ghosts_type(&self) -> Expr<'a> {
        let mut terms = self.terms();
        let (library, own) = (self.own.summary().library(), terms.scope.own());
        let item = terms.item;
        self.import_stated(
            terms.cite(
                library,
                item,
                "Ghosts-as-written",
                &own,
                statements::Selection::Plain,
            ),
            &self.first_variables(),
        )
    }

    /// Whether it is a closure's method, in a function that has ghosts.
    pub(crate) fn has_outer_ghosts(&self) -> bool {
        is_of_closure(&self.own_scope)
            && matches!(self.own_scope.scope.enclosing(), Some(outer) if self.callable(outer).is_ok_and(|it| !it.clauses().ghosts.is_empty()))
    }

    pub(crate) fn has_implicit_generics(&self) -> bool {
        self.has_outer_ghosts()
            || self.own_slots().iter().any(
                |slot| matches!(slot.sort, Sort::Contract | Sort::TypeGhosts),
            )
    }

    /// Whether the author gives something for the function.
    pub(crate) fn has_given(&self) -> bool {
        matches!(self.written, Some(it) if it.has_given)
    }

    // Choices

    /// For each type with ghost parameters that the body mentions. No type that holds one can be cited before this.
    pub(crate) fn choose_for_types(&mut self) -> Result<(), Unsupported> {
        let table = self.function.table();
        let leveled = self.function.leveled_types();
        for ty in table.all() {
            if matches!(self.definition(table.named(ty)), Some(it) if it.has_ghost_parameters()) {
                let mut uses: Vec<Ty<'a>> = leveled
                    .iter()
                    .filter(|it| **it == ty)
                    .copied()
                    .collect();
                if uses.is_empty() && !has_levels(&self.plain_type(ty)) {
                    uses.push(ty);
                }
                for it in uses {
                    let subject = self.plain_type(it);
                    self.choose(&subject)?;
                }
            } else if let HeadRef::Named(it) = table.named(ty)
                && it.takes_ghosts()
            {
                self.choose_held(it)?;
            } else if let HeadRef::Bound { of, .. } = table.named(ty) {
                self.choose_for_trait(of)?;
            } else if let HeadRef::Named(it) = table.named(ty)
                && matches!(it.get().origin(), types::Origin::Coroutine(_))
            {
                let future = self.plain_type(ty);
                self.choose_for_item(it.item(), &future)?;
            } else if let HeadRef::Impl(it) = table.named(ty)
                && mentions_ghosts(it.item())
            {
                let witness = self.plain_type(ty);
                self.choose_for_item(it.item(), &witness)?;
            }
        }
        Ok(())
    }

    /// For each kind of pointer or `dyn` that the body makes.
    pub(crate) fn choose_for_code(&mut self) -> Result<(), Unsupported> {
        // A pointer's default contract serves, unless the author gives something for the function.
        let (table, body) = (self.function.table(), self.function.body());
        for point in body.points() {
            if let Statement::Assign(variable, Rvalue::ToPointer(..)) = self
                .function
                .statement(point)
                && self.has_given()
            {
                let subject = self.plain_type(self.function.declaration(variable).ty);
                self.choose_contract(&subject)?;
            }

            if let Statement::Assign(variable, Rvalue::BorrowStatic(id)) = self
                .function
                .statement(point)
                && self.has_given()
            {
                self.choose_for_promoted(id, variable)?;
            }

            if let Statement::Assign(variable, Rvalue::ToTable(..)) = self.function.statement(point)
            {
                for object in table
                    .children(self.function.declaration(variable).ty)
                    .iter()
                    .skip(1)
                {
                    self.choose_for_object(*object)?;
                }
            }
        }
        Ok(())
    }

    fn choose_held(&mut self, ty: types::DataRef<'a>) -> Result<(), Unsupported> {
        let (mut terms, variables, own) = (self.terms(), self.first_variables(), self.itself());
        for (_, value) in &self.stated(terms.scope.held_by(ty))? {
            let subject = self.translate(&mut terms, value, &own, &variables);
            self.choose(&subject)?;
        }
        Ok(())
    }

    fn choose_for_trait(&mut self, of: TraitRef<'a>) -> Result<(), Unsupported> {
        for source in of.ghost_sources() {
            let (mut terms, variables, own) = (self.terms(), self.first_variables(), self.itself());
            let value = terms.scope.plain_source(source);
            let subject = self.translate(&mut terms, &value, &own, &variables);
            self.choose(&subject)?;
        }
        Ok(())
    }

    /// An impl's associated type or a future's output may have ghost parameters, though the body doesn't mention it.
    fn choose_for_item(
        &mut self,
        item: types::ItemRef<'a>,
        instance: &Type<'a>,
    ) -> Result<(), Unsupported> {
        let (other, own) = (self.stated(Terms::new(item))?, self.itself());
        for slot in other.scope.slots() {
            if slot.sort == Sort::TypeGhosts {
                let (mut terms, whole, variables) = self.in_own_scope(instance)?;
                let at = whole.arguments();
                let value = self.stated(terms.subject_at(&other.scope, &slot.path, &at))?;

                let subject = self.translate(&mut terms, &value, &own, &variables);
                self.choose(&subject)?;
            }
        }
        Ok(())
    }

    /// A trait's defaults serve, unless the author gives something for the function.
    fn choose_for_object(&mut self, object: Ty<'a>) -> Result<(), Unsupported> {
        let (items, table) = (self.plan.items(), self.function.table());
        for bound in &table.children(object) {
            if let HeadRef::Bound { of, .. } = table.named(*bound)
                && statements::has_a_contract(of)
                && !is_unconditional(items, table, object)
                && (self.has_given() || of.ghosts() == types::GhostMembers::SomeLackDefaults)
            {
                let subject = self.plain_type(*bound);
                self.choose_contract(&subject)?;
            }
        }
        Ok(())
    }

    pub(crate) fn choose_contract(&mut self, subject: &Type<'a>) -> Result<(), Unsupported> {
        for defaulted in &self.defaulted_in_body()? {
            if self.is_same_type(defaulted, subject) {
                return Ok(());
            }
        }
        self.choose(subject)
    }

    /// A callee's bound may mention a type with ghost parameters that the body doesn't.
    fn choose_for_callee(&mut self, called: &Called<'a>) -> Result<(), Unsupported> {
        let (other, own) = (self.scope_of(called.function)?, self.itself());
        for slot in other.scope.slots() {
            if slot.sort == Sort::TypeGhosts {
                let (mut terms, mut variables) = (self.terms(), self.first_variables());
                let at = self.evaluate_all(
                    &mut terms,
                    &called.lifetimes,
                    called.function.levels,
                    &called.arguments,
                    &mut variables,
                )?;
                let value = self.stated(terms.subject_at(&other.scope, &slot.path, &at))?;

                let subject = self.translate(&mut terms, &value, &own, &variables);
                self.choose(&subject)?;
            }
        }
        Ok(())
    }

    fn choose(&mut self, subject: &Type<'a>) -> Result<(), Unsupported> {
        let (mut terms, value, variables) = self.in_own_scope(subject)?;
        if terms.scope.slot_for(&value).is_some() {
            return Ok(());
        }
        for (chosen, _) in &terms.chosen {
            if chosen.is_same_type(&value) {
                return Ok(());
            }
        }

        let name = match subject.named {
            HeadRef::Named(it) => format!("{}-ghosts", it.item().name()),
            HeadRef::Bound { of, .. } => format!("dyn-{}", of.item().name()),
            _ => String::from("the-fn"),
        };
        let ty = self.import_stated(terms.type_of_choice(&value), &variables);
        let binder = self.add_given(&name, ty);
        let is_total_pointer = self.makes_total_pointers(&value);
        self.asked.choices.push(Choice {
            subject: subject.clone(),
            binder,
            is_total_pointer,
            members: None,
        });
        self.enter_scope(self.own)
    }

    /// Their variables follow the first ones.
    pub(crate) fn note_choices(&self, terms: &mut Terms<'a>) -> Result<(), Unsupported> {
        for choice in &self.asked.choices {
            let value = self.evaluate(terms, &choice.subject, &mut Vec::new())?;
            if choice.is_total_pointer {
                terms.total_pointers.push((value.clone(), POINTER_MEASURE));
            }
            terms
                .chosen
                .push((value, FIRST_CHOICE + terms.chosen.len()));
        }
        Ok(())
    }

    /// What each choice is, outside the record that declares it.
    pub(crate) fn chosen(&self) -> Vec<(Binder<'a>, Expr<'a>)> {
        let own = self.written_function().summary();
        let has_defaults = own.is_unconfined && !own.has_io && self.has_trivial_invariants();

        let mut chosen = Vec::new();
        for choice in &self.asked.choices {
            let value = match choice.subject.named {
                HeadRef::Named(it)
                    if has_defaults && it.item().get().generics().levels().is_empty() => {
                    let defaults = Library::Values.cite(it.item(), "default_ghosts");
                    self.import(&defaults, &[])
                }
                _ if let Some(members) = choice.members => members.known.term,
                _ => self.as_given(choice.binder),
            };
            chosen.push((choice.binder, value));
        }
        chosen
    }

    /// A repeated name gets a count.
    fn add_given(&mut self, name: &str, ty: Expr<'a>) -> Binder<'a> {
        let (mut binder, mut repeats) = (self.exprs.common(name), 1u32);
        while self.asked.givens.iter().any(|it| it.0.name == binder.name) {
            repeats = plus(repeats, 1);
            binder = self.exprs.common(&format!("{name}-{repeats}"));
        }

        self.asked.givens.push((binder, ty));
        binder
    }

    fn as_given(&self, binder: Binder<'a>) -> Expr<'a> {
        let x = self.exprs;
        x.field(
            self.at_generics(x.global(&self.modules.invariants, self.name)),
            &x.text(binder.name),
        )
    }

    // A call's

    pub(crate) fn choose_for_call(&mut self, called: &Called<'a>) -> Result<(), Unsupported> {
        self.check_callee_contracts(called)?;
        self.choose_for_callee(called)?;
        for argument in &called.arguments {
            if self.is_for_brand(argument) {
                self.choose_members(argument)?;
            }
        }
        self.note_members_paths();
        Ok(())
    }

    /// Its ghost arguments stay in `call_ghosts` until the statement is done.
    pub(crate) fn prepare_call(
        &mut self,
        callee: CalleeId<'a>,
        name: &str,
    ) -> Result<(), Unsupported> {
        let Some(called) = self.find_called(callee)? else {
            return Ok(());
        };

        self.choose_for_call(&called)?;
        if !called.function.clauses().ghosts.is_empty() {
            let ghosts = self.cite_at(called.function, "Ghosts-as-written", &called.arguments);
            let name = format!("{name}-ghosts");
            let written = if self.is_picked_apart(&name) {
                self.pick_apart(&name, ghosts)
            } else {
                self.add_pick(&name, ghosts)
            };
            self.calling.call_ghosts = Pick {
                given: written.given,
                known: Typed {
                    term: self.exprs.lifted(written.known.term),
                    path: self.exprs.lifted(written.known.path),
                },
                at_entry: self.exprs.lifted(written.at_entry),
            };
        }
        Ok(())
    }

    /// A callee holds at any members of a trait with no methods, since no code has to meet them.
    fn is_for_brand(&mut self, witness: &Type<'a>) -> bool {
        matches!(witness.named, HeadRef::Impl(it) if it.trait_of().is_some_and(has_only_ghosts))
            && match self.trait_of(witness) {
                Some((_, types)) => types
                    .iter()
                    .take(1)
                    .any(|it| is_brand(self.plan.items(), it)),
                None => false,
            }
    }

    pub(crate) fn forget_picks(&mut self) {
        self.calling.call_ghosts = Pick::fixed(self.exprs.unit());
        self.calling.members_paths.clear();
    }

    /// One choice serves all the function's calls.
    fn choose_members(&mut self, witness: &Type<'a>) -> Result<(), Unsupported> {
        let Some((of, _types)) = self.trait_of(witness) else {
            return Ok(());
        };
        let (mut terms, value, variables) = self.in_own_scope(witness)?;
        if terms.choice_for(&value).is_some() {
            return Ok(());
        }
        if self.has_branded_variable() {
            return self.unsupported(BRANDED_VALUE);
        }

        let name = format!("Brand-{}", of.item().name());
        let ty = self.import_stated(terms.type_of_choice(&value), &variables);
        let members = Some(self.add_pick(&name, ty));
        self.asked.choices.push(Choice {
            subject: witness.clone(),
            binder: self.exprs.fresh(&name),
            is_total_pointer: false,
            members,
        });
        self.enter_scope(self.own)
    }

    /// Its type would have the impl's members, where the callee's has the picked ones.
    fn has_branded_variable(&mut self) -> bool {
        for variable in self.function.all_variables() {
            let ty = self.plain_type(self.function.declaration(variable).ty);
            for part in &with_all_parts(&ty) {
                if self.is_for_brand(part) {
                    return true;
                }
            }
        }
        false
    }

    fn note_members_paths(&mut self) {
        let choices = self.asked.choices.clone();
        for choice in &choices {
            if let Some(members) = choice.members {
                let known = self.pick_at_arguments(members.given).known;
                if known.path != known.term {
                    self.calling.members_paths.push((choice.binder, known.path));
                }
            }
        }
    }

    /// After a join, goals know the arguments only by a path, and so what the call picks from them.
    pub(crate) fn along_picks(&self, claim: Typed<'a>) -> Typed<'a> {
        let (x, ghosts, mut path) = (self.exprs, self.calling.call_ghosts.known, claim.path);
        if ghosts.path != ghosts.term {
            path = replaced(x, path, &[(ghosts.term, ghosts.path)]);
        }
        for (binder, members) in &self.calling.members_paths {
            path = x.add(Node::Given(*binder, *members, path));
        }
        Typed {
            term: claim.term,
            path,
        }
    }

    /// A callee's meaning is outside the goals.
    pub(crate) fn with_members_at_entry(&self, mut meaning: Expr<'a>) -> Expr<'a> {
        for choice in &self.asked.choices {
            if let Some(members) = choice.members {
                meaning = self
                    .exprs
                    .add(Node::Given(choice.binder, members.at_entry, meaning));
            }
        }
        meaning
    }

    /// A callee is fixed before any borrow's last value is, so a pick can read only these.
    fn plain_parameters(&mut self) -> Vec<(Binder<'a>, Original<'a>)> {
        let (parameters, mut plain) = (self.state.parameters.clone(), Vec::new());
        for it in &parameters {
            let ty = self.variable_type(it.variable, &[]);
            if cannot_borrow(&ty) && !self.is_async() {
                let field = self.exprs.fresh(&self.parameter_name(it.variable));
                plain.push((field, it.original));
            }
        }
        plain
    }

    /// It is a function of the plain parameters, if there are any.
    fn add_pick(&mut self, name: &str, mut ty: Expr<'a>) -> Pick<'a> {
        let (x, mut fields) = (self.exprs, Vec::new());
        for (field, it) in &self.plain_parameters() {
            fields.push((*field, it.ty));
        }
        if !fields.is_empty() && self.asked.plain_parameters.is_none() {
            self.asked.plain_parameters = Some(self.declare_plain(
                "plain_parameters",
                Role::Given,
                x.add(Node::UniverseAboveLevel(0)),
                x.record(Braces::Declared, &fields),
            ));
        }
        if let Some(plain) = self.asked.plain_parameters {
            ty = x.arrow(plain, ty);
        }

        let binder = self.add_given(name, ty);
        self.pick_at_arguments(self.as_given(binder))
    }

    fn pick_at_arguments(&mut self, given: Expr<'a>) -> Pick<'a> {
        let (mut terms, mut paths, mut decoded) = (Vec::new(), Vec::new(), Vec::new());
        for (field, it) in &self.plain_parameters() {
            terms.push((*field, it.typed.term));
            paths.push((*field, it.typed.path));
            decoded.push((*field, it.decoded));
        }
        if terms.is_empty() {
            return Pick::fixed(given);
        }

        let x = self.exprs;
        let any_ends = x.constantly(x.the("arguments"));
        let at_entry = x.given("ends", any_ends, x.record(Braces::Value, &decoded));
        Pick {
            given,
            known: Typed {
                term: x.apply(given, &[x.record(Braces::Value, &terms)]),
                path: x.apply(given, &[x.record(Braces::Value, &paths)]),
            },
            at_entry: x.apply(given, &[at_entry]),
        }
    }

    pub(crate) fn find_called(
        &mut self,
        callee: CalleeId<'a>,
    ) -> Result<Option<Called<'a>>, Unsupported> {
        Ok(match self.function.callee(callee) {
            Callee::Function(declared, given) => Some(self.at_any_lifetimes(
                self.called_function(declared, callee)?,
                &self.function.terms(given),
            )),
            Callee::Method {
                witness,
                member,
                arguments,
                ..
            } => {
                let witness = self.general_witness(witness, member);
                self.general_method(&witness, member, &self.function.terms(arguments))
            }
            _ => None,
        })
    }
}

fn cannot_borrow(ty: &Type<'_>) -> bool {
    with_all_parts(ty).iter().all(|it| it.lifetimes.is_empty()
        && !matches!(it.head, Head::Parameter(_) | Head::Part(_)))
}

fn has_only_ghosts(of: TraitRef<'_>) -> bool {
    of.ghosts() != types::GhostMembers::Absent && members_of(of).is_empty()
}

fn is_brand(items: &types::Items, ty: &Type<'_>) -> bool {
    let HeadRef::Named(it) = ty.named else {
        return false;
    };
    let module = ItemId::root(it.item().krate()).child("marker");
    it.item().id() == module.child("Brand")
        && items.lang(types::LangItem::PhantomData) == Some(module.child("PhantomData"))
}

fn has_levels(ty: &Type<'_>) -> bool {
    with_all_parts(ty).iter().any(|it| !it.levels.is_empty())
}

/// Whether a `dyn` lists `Unconditional`, and so has its traits' default members.
fn is_unconditional<'a>(
    items: &types::Items,
    table: crate::handles::Table<'a>,
    object: Ty<'a>,
) -> bool {
    let marker = items.lang(types::LangItem::Unconditional);
    table.children(object).iter().any(
        |bound| matches!(table.head(*bound), Head::Bound { trait_id, .. } if marker == Some(trait_id)),
    )
}

/// Whether its header has a type or a trait that takes ghost parameters.
fn mentions_ghosts(item: types::ItemRef<'_>) -> bool {
    for ty in item.types() {
        match ty.head_ref() {
            HeadRef::Named(it) if it.takes_ghosts() => return true,
            HeadRef::Bound { of, .. } if !of.ghost_sources().is_empty() => return true,
            _ => {}
        }
    }
    false
}
