// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calls.

mod allowed;
mod by_fields;
mod clones;
mod debugs;
mod defaults;
mod derived;
mod drops;
mod failures;
mod inherited;
mod methods;
mod named_bounds;
mod paths;
mod picks;
mod required;
mod returns;

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::recursion::Reached;
use crate::certificate::tables::CalleeRow;
use crate::futures::reads_poll;
use crate::handles::steps::{Rule, Step};
use crate::handles::{Callee, CalleeId, Operand, Operands, Place, Ty, Variable};
use crate::items::Callable;
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, Node, plus};
use crate::terms::instances::Type;
use base::ItemId;
use statements::Summary;
use types::{Access, ContentRef, Head, Lifetime, Scalar, TypeRef};

#[derive(Drop)]
struct Resolved<'a> {
    /// The function whose clauses apply.
    called: Called<'a>,
    /// Its `FunctionRef`.
    code: Expr<'a>,
    /// Its `CalleeMeaning`.
    meaning: Expr<'a>,
}

/// Whether it has a plain contract or one about IO, and no starred clauses.
pub(crate) fn is_simple(summary: &Summary, with_io: bool) -> bool {
    (summary.is_plain || with_io) && !summary.has_starred
}

/// Each of an item's bounds between lifetimes, by position. The second outlives the first.
pub(crate) fn lifetime_bounds(function: Callable<'_>) -> Vec<(u32, u32)> {
    let mut bounds = Vec::new();
    for (shorter, longer) in &function.seen.related_lifetimes() {
        if !statements::is_of_owner(function.declared, *shorter, *longer) {
            bounds.push((position(*shorter), position(*longer)));
        }
    }
    bounds
}

fn position(lifetime: Lifetime) -> u32 {
    match lifetime {
        Lifetime::Declared(index) => plus(index, 1),
        _ => 0,
    }
}

/// A contract's clauses, unless none has a name.
fn named(fields: &[base::Name]) -> &[base::Name] {
    if fields
        .iter()
        .all(|field| field.as_str().starts_with("unnamed-"))
    {
        &fields[..0]
    } else {
        fields
    }
}

impl<'a> Builder<'a> {
    pub(crate) fn clause(
        &self,
        callee: Callable<'a>,
        keyword: &str,
        arguments: &[Type<'a>],
        values: &[Typed<'a>],
    ) -> Typed<'a> {
        let ghosts = self.calling.call_ghosts.known.term;
        self.clause_with(ghosts, callee, keyword, arguments, values)
    }

    /// Lifts a proof of `f-KEYWORD-as-written` to one of `f-KEYWORD`, where the two differ.
    pub(crate) fn at_level(
        &self,
        function: Callable<'a>,
        keyword: &str,
        proof: Expr<'a>,
    ) -> Expr<'a> {
        if self.is_raised(function, keyword) {
            self.exprs.lifted(proof)
        } else {
            proof
        }
    }

    pub(crate) fn is_raised(&self, function: Callable<'a>, keyword: &str) -> bool {
        let found = statements::is_raised(self.plan.summaries(), function.declared, keyword);
        matches!(self.stated(found), Ok(true))
    }

    pub(crate) fn clause_with(
        &self,
        ghosts: Expr<'a>,
        callee: Callable<'a>,
        keyword: &str,
        arguments: &[Type<'a>],
        values: &[Typed<'a>],
    ) -> Typed<'a> {
        self.suffixed_clause(ghosts, callee, keyword, "", arguments, values)
    }

    /// The same, from the definitions whose names have this suffix.
    pub(crate) fn suffixed_clause(
        &self,
        ghosts: Expr<'a>,
        callee: Callable<'a>,
        keyword: &str,
        suffix: &str,
        arguments: &[Type<'a>],
        values: &[Typed<'a>],
    ) -> Typed<'a> {
        let cited = self.cite_at(callee, &format!("{keyword}{suffix}"), arguments);
        let (x, mut clause) = (self.exprs, cited);
        if keyword.starts_with("requires")
            || keyword.starts_with("ensures")
            || matches!(
                self.stated(statements::guarantees_see_ghosts(
                    self.plan.summaries(),
                    callee.declared,
                )),
                Ok(true)
            )
        {
            clause = x.apply(clause, &[ghosts]);
        }
        self.note_clause(clause, callee, keyword);
        if self.is_raised(callee, keyword) {
            let mut written = self.cite_at(
                callee,
                &format!("{keyword}-as-written{suffix}"),
                arguments,
            );
            if let Node::Apply(_, last) = x.node(clause)
                && clause != cited
            {
                written = x.apply(written, &[last]);
            }
            self.note_clause(written, callee, keyword);
            x.note_raised(clause, written);
        }

        let this_call = if keyword.ends_with("_if")
            || keyword == "allows"
            || reads_poll(callee.summary(), keyword)
        {
            self.guaranteed_call()
        } else {
            self.state.this_call.typed
        };
        let mut all = vec![self.call_under_locks(callee, this_call)];
        all.extend_from_slice(values);
        self.along_picks(Typed::apply(x, clause, &all))
    }

    // Calls

    pub(crate) fn call(
        &mut self,
        variable: Variable<'a>,
        callee: CalleeId<'a>,
        operands: Operands<'a>,
        step: &Step<'a>,
    ) -> Result<(), Unsupported> {
        let Rule::Call(chosen, lifetimes) = step.rule() else {
            return self.unsupported("this call");
        };
        let name = self.name_of(step)?;
        self.begin_callee();
        if let Some(hidden) = self.opened_by(callee) {
            let ty = self.assigned_type(variable, &self.regions(lifetimes));
            return self.begin_opening(
                hidden,
                variable,
                &ty,
                &self.function.operands(operands),
                name,
            );
        }

        if let Callee::Indirect(pointer) = self.function.callee(callee) {
            let ty = self.assigned_type(variable, &self.regions(lifetimes));
            return self.call_pointer(
                variable,
                &ty,
                pointer,
                &self.function.operands(operands),
                self.regions(chosen),
                name,
            );
        }

        if let Callee::DynMethod { trait_id, index } = self.function.callee(callee) {
            let ty = self.assigned_type(variable, &self.regions(lifetimes));
            let passed = &self.function.operands(operands);
            return self.call_object(
                (variable, ty),
                (trait_id, index),
                passed,
                &self.regions(chosen),
                name,
                self.is_starred_call(step),
            );
        }

        self.call_by_name(variable, callee, operands, step)
    }

    fn call_by_name(
        &mut self,
        variable: Variable<'a>,
        callee: CalleeId<'a>,
        operands: Operands<'a>,
        step: &Step<'a>,
    ) -> Result<(), Unsupported> {
        let Rule::Call(chosen, lifetimes) = step.rule() else {
            return self.unsupported("this call");
        };
        let (x, name, mut regions) = (self.exprs, self.name_of(step)?, self.regions(chosen));
        self.calling.described = crate::callees::relaxed::CallLifetimes::new(&regions);
        self.calling.assumed = Some(Vec::new());
        let Resolved {
            called,
            code,
            meaning,
        } = self.resolve(callee)?;
        let meaning = self.with_members_at_entry(meaning);
        self.check_assumed(&called)?;
        let is_locking = called.function.summary().is_locking
            && !called.function.summary().is_plain;

        let caller = self.written_function().summary();
        if called.function.summary().is_unconfined
            && !self.calls_with_io(called.function)
            && (!caller.is_unconfined || self.does_io())
        {
            return self.unsupported("a call that may do any IO, under a contract that forbids it");
        }

        let is_starred = self.is_starred_call(step);
        let rest = if is_starred {
            self.may_have_hands()?;
            self.resources.hands.current_rest
        } else {
            None
        };
        if is_starred && (self.calling.passed_in_place.is_some() || rest.is_none()) {
            return self.unsupported("an owning reference, with starred clauses");
        }
        if self.calling.passed_in_place.is_some() {
            if self.calls_with_io(called.function) {
                return self.unsupported(crate::resources::io::IO_IN_PLACE);
            }
            if self.changes_account(called.function) {
                return self.unsupported("a call of a `pin self` method that changes the account");
            }
        }
        self.check_lifetimes_last(&called)?;
        let info = self.callee_info(code, &called)?;
        let row = CalleeRow {
            info: self.with_own_lifetimes(info, &mut regions),
            meaning,
        };
        self.check_related(&called, &regions)?;

        let (in_place, mut values, mut decoded) = (
            self.calling.passed_in_place.take(),
            Vec::new(),
            Vec::new(),
        );
        if let Some((_, place)) = in_place {
            let ty = self.type_of(place);
            values.push(self.value_at(place).typed);
            decoded.push(self.decode(&ty, self.value_at(place).model));
        }

        let (mut arguments, mut each) = (Vec::new(), Vec::new());
        for operand in &self.function.operands(operands) {
            if let (Some((borrow, _)), Operand::Copy(it) | Operand::Move(it)) = (in_place, operand)
                && borrow == *it
            {
                continue;
            }
            let (argument, value) = self.argument(*operand)?;
            arguments.push(argument);

            let ty = self.plain_type(self.function.operand_type(*operand));
            let it = crate::resources::starred::Passed {
                ty: ty.clone(),
                model: value.model,
                value: value.typed,
                decoded: self.decode(&ty, value.model),
            };
            values.push(it.value);
            decoded.push(it.decoded);
            each.push(it);
        }

        let passed = x.list(&arguments);
        let ty = self.assigned_type(variable, &self.regions(lifetimes));
        if let Some(before) = rest {
            return Ok(self.call_starred(
                (variable, ty),
                &called,
                row,
                name,
                [x.list(&regions), passed],
                &each,
                before,
            ));
        }
        if let Some(io) = self.state.io
            && called.function.summary().has_io
        {
            let call = self.io_step(variable, &ty, row);
            self.add_step(x.apply(call, &[x.list(&regions), passed]));
            return Ok(self.finish_io_call(io, variable, &ty, &called, name, &values, &decoded));
        }

        if self.changes_account(called.function) {
            let operands = [x.list(&regions), passed];
            return self.call_changing((variable, ty), &called, row, name, operands, &each);
        }

        let number = self.callee_number(row);
        let rest = [x.number(number), x.list(&regions), passed];
        match in_place {
            Some((address, place)) => self.call_in_place(address, place, variable, &ty, &rest)?,
            None => self.setting_step("call", variable, &ty, &rest),
        }
        if is_locking {
            self.note_returned(&ty);
        }
        if !self.keeps_numbers {
            let mut types = Vec::new();
            if let Some((_, place)) = in_place {
                let ty = self.type_of(place);
                types.push(self.value_type(&ty));
            }
            for it in &each {
                types.push(self.value_type(&it.ty));
            }
            self.calling.passed_types = types;
        }
        self.show_call(&called, name, &values, &decoded);
        self.calling.passed_types.clear();
        let is_pin_field = matches!(in_place, Some((_, place)) if self.is_pin_field(place));
        self.receive_result(variable, &ty, &called, name, operands, values, is_pin_field)
    }

    fn receive_result(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        called: &Called<'a>,
        name: &str,
        operands: Operands<'a>,
        mut values: Vec<Typed<'a>>,
        is_pin_field: bool,
    ) -> Result<(), Unsupported> {
        let x = self.exprs;
        let (model, ensured) = (self.assume("returned"), self.assume("ensured"));
        let ensured = self.plainly_ensured(called.function, ensured);
        self.note_asked(called);

        if let Some(term) = self.constant_returned(&called) {
            if called.function.item().as_trait_constant().is_none() {
                self.walk.constant_values.push((term, called.function.id()));
            }
            let typed = Typed {
                term,
                path: x.on(x.lowered(ensured)),
            };
            self.define(variable, ty, Value { model, typed });
            return self.note_new_facts(name, &[self.function.places().of(variable)]);
        }

        let entry = self.begin_entry(name);
        let mut value = self.add_unknown(entry, "result", ty, model);
        if is_pin_field {
            // That step gives the variable a literal `()`.
            value.model = x.call("number", &[x.number(0)]);
        }
        if called.function.clauses().has_ensures && !self.calls_blindly(called) {
            let arguments = values.clone();
            values.push(value.typed);
            let claim = self.clause(called.function, "ensures", &called.arguments, &values);
            let ensured = self.carry_across(called, &arguments, value, ensured);
            let fact = if called.function.signature().is_async() {
                self.add_fact(entry, "ensures", claim, ensured)
            } else {
                let names = &called.function.clauses().ensures_fields;
                self.add_ensured(entry, names, claim, ensured)
            };
            if called.function.item().lang() == Some(types::LangItem::CheckedIndex)
                && let Some(is_below) = self.known_proof(claim.term)
            {
                self.state
                    .note_checked(&self.function.operands(operands), &arguments, is_below);
            }
            if called.function.signature().is_async() {
                let lone = if called.function.summary().has_lone_ensures() {
                    Some(self.cite_at(called.function, "awaited", &called.arguments))
                } else {
                    None
                };
                self.note_promise(
                    self.cite_at(called.function, "clauses", &called.arguments),
                    lone,
                    &arguments,
                    value.typed,
                    fact,
                );
            }
            value = self.note_split(entry, called, &arguments, value, claim.term);
        }

        self.define(variable, ty, value);
        self.note_facts(entry, "range", variable, ty, value);
        Ok(())
    }

    fn call_in_place(
        &mut self,
        address: Variable<'a>,
        place: Place<'a>,
        variable: Variable<'a>,
        ty: &Type<'a>,
        rest: &[Expr<'a>],
    ) -> Result<(), Unsupported> {
        if (self.is_pin_field(place) || self.is_pinned(place))
            && ty.head == Head::Scalar(Scalar::Unit)
            && let [number, regions, passed] = rest
            && *passed == self.exprs.list(&[])
        {
            return self.finish_pinned(address, place, variable, ty, [*number, *regions]);
        }

        let (x, found, kind) = (self.exprs, self.reach(place, 0)?, self.kind(ty));
        self.add_step(x.apply(
            x.call(
                "call_in_place",
                &[found, self.local(address), self.local(variable), kind],
            ),
            rest,
        ));

        self.set_value(place, self.value_at(place));
        Ok(self.note_moved(place))
    }

    fn resolve(&mut self, callee: CalleeId<'a>) -> Result<Resolved<'a>, Unsupported> {
        match self.function.callee(callee) {
            Callee::Function(declared, given) => {
                self.fix_bound_lifetimes(&self.function.terms(given));
                let (id, function) = (declared.id(), self.called_function(declared, callee)?);
                let called = self.at_any_lifetimes(function, &self.function.terms(given));
                Ok(Resolved {
                    code: self.function_ref(id, &self.function.terms(given)),
                    meaning: self.function_meaning(&called)?,
                    called,
                })
            }
            Callee::Method {
                witness,
                of,
                member,
                arguments,
            } => {
                let given = self.function.terms(arguments);
                self.fix_bound_lifetimes(&[witness]);
                self.fix_bound_lifetimes(&given);
                self.resolve_method(witness, (of, member), &given)
            }
            Callee::Constant => self.unsupported("a constant that has no statement"),
            _ => self.unsupported("a call through a `dyn`"),
        }
    }

    /// The lifetimes go by position, with the function's own before those in its arguments.
    pub(crate) fn at_any_lifetimes(
        &mut self,
        callee: Callable<'a>,
        given: &[Ty<'a>],
    ) -> Called<'a> {
        let lifetimes = self.call_lifetimes(0..callee.seen.item().generics().lifetimes().len());
        let mut arguments = self.general_arguments(
            callee.seen.item().generics(),
            0,
            given,
            lifetimes.len(),
        );

        self.fit_witnesses(callee.item(), &lifetimes, callee.levels, &mut arguments);
        Called {
            function: callee,
            lifetimes,
            arguments,
            bound: None,
        }
    }

    /// For the parameters from `first` on. The types' lifetimes go by position, after the first `used`.
    pub(crate) fn general_arguments(
        &mut self,
        generics: &types::Generics,
        first: usize,
        given: &[Ty<'a>],
        mut used: usize,
    ) -> Vec<Type<'a>> {
        let (mut arguments, mut parameters) = (
            Vec::new(),
            generics.parameters().iter().skip(first),
        );
        for ty in given {
            let mut supply = self.supply(&[]);
            let argument = self.own_type(*ty, &mut supply);
            let is_witness = matches!(parameters.next(), Some(types::Parameter::Witness(_)));
            arguments.push(if is_witness {
                argument
            } else {
                self.at_next_positions(&argument, &mut used)
            });
        }
        arguments
    }

    pub(crate) fn generic_arg(&self, ty: Ty<'a>) -> antt::Term {
        match self.term_of(ty) {
            Ok(term) => quote::constructor("known").apply(quote::quote_index(term)),
            Err(_) => quote::nil(),
        }
    }

    fn generic_args(&self, given: &[Ty<'a>]) -> antt::Term {
        let mut known = quote::nil();
        for ty in given.iter().rev() {
            if !ty.is_marker() {
                known = quote::cons(self.generic_arg(*ty), known);
            }
        }
        known
    }

    pub(crate) fn function_ref(&self, id: ItemId, given: &[Ty<'a>]) -> Expr<'a> {
        self.import(
            &quote::constructor("function")
                .apply(quote::quote_id(id))
                .apply(self.generic_args(given)),
            &[],
        )
    }

    /// Those of its witnesses, and then its own.
    fn call_bounds(&mut self, called: &Called<'a>) -> Vec<Expr<'a>> {
        let (x, mut bounds) = (
            self.exprs,
            std::mem::take(&mut self.calling.described.bounds),
        );
        for (shorter, longer) in &lifetime_bounds(called.function) {
            bounds.push(x.pair(
                self.position_given(called, *shorter),
                self.position_given(called, *longer),
            ));
        }
        bounds
    }

    /// Of a declared lifetime, counted from 1, or of `'static`.
    pub(crate) fn position_given(&self, called: &Called<'a>, declared: u32) -> Expr<'a> {
        if declared == 0 {
            self.exprs.number(0)
        } else {
            self.position_of(self.lifetime_at(&called.lifetimes, declared as usize - 1))
        }
    }

    /// Of a method that uses up its receiver where it lies.
    fn in_place_info(
        &mut self,
        code: Expr<'a>,
        called: &Called<'a>,
        receiver: &Type<'a>,
        returned: &Type<'a>,
    ) -> Expr<'a> {
        let info = self.exprs.call(
            "drop_info",
            &[
                code,
                self.scheme_in_call(receiver),
                self.scheme_in_call(returned),
            ],
        );
        let bounds = self.call_bounds(called);
        self.exprs
            .call("with_bounds", &[self.exprs.list(&bounds), info])
    }

    fn callee_info(
        &mut self,
        code: Expr<'a>,
        called: &Called<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut parameters, mut bounds) = (self.exprs, Vec::new(), self.call_bounds(called));
        let signature = called.function.seen.signature();
        let returned = self.stated_result(called)?;
        let result = self.scheme_in_call(&returned);

        let mut receiver = None;
        for ty in signature.parameters() {
            let mut passed = ty;
            if let Some(ContentRef::Reference(access, owned)) = ty.content()
                && matches!(access, Access::Owning | Access::OwningPinned)
            {
                let is_drop = statements::is_drop(called.function.declared);
                receiver = Some(x.truth(is_drop || access == Access::OwningPinned));
                passed = owned;
            }
            parameters.push(self.scheme_at(passed, called));
        }
        let merges = self.add_hidden_bounds(called, &mut bounds)?;

        let mut info = x.call(
            "callee_info",
            &[code, x.list(&parameters), result, x.list(&bounds)],
        );
        if !merges.is_empty() {
            info = x.call("with_merges", &[x.list(&merges), info]);
        }
        Ok(match receiver {
            Some(may_be_pinned) => x.call("taking_in_place", &[may_be_pinned, info]),
            None => info,
        })
    }

    /// Of a type in the callee's signature.
    fn scheme_at(&mut self, ty: TypeRef<'a>, called: &Called<'a>) -> Expr<'a> {
        let written = self.type_of_callee(ty, &called);
        let instance = self.normalized(&written);
        self.scheme_in_call(&instance)
    }

    pub(crate) fn picked(&self, called: &Called<'a>) -> Expr<'a> {
        self.exprs.function(&["regions"], self.picked_here(called))
    }

    /// The same, with `regions` free.
    pub(crate) fn picked_here(&self, called: &Called<'a>) -> Expr<'a> {
        // A lifetime that the call picks may be one that a bound fixes.
        let (x, mut all) = (self.exprs, self.exprs.the("regions"));
        if !self.calling.described.is_plain() {
            all = x.call("fixing", &[self.fixed_lifetimes(), all]);
        }
        let regions = x.call(
            "picked",
            &[
                all,
                x.call("scheme", &[x.number(0), self.positions(called)]),
            ],
        );
        x.pair(regions, self.offered_ghosts(called.function))
    }

    pub(crate) fn positions(&self, called: &Called<'a>) -> Expr<'a> {
        let mut positions = Vec::new();
        for lifetime in self
            .late_lifetimes(called)
            .iter()
            .chain(self.calling.described.higher_ranked(self.exprs).iter())
        {
            positions.push(self.position_of(*lifetime));
        }
        self.exprs.list(&positions)
    }

    fn function_meaning(&mut self, called: &Called<'a>) -> Result<Expr<'a>, Unsupported> {
        if called.function.summary().is_locking && !called.function.summary().is_plain {
            return self.locking_meaning(called);
        }
        self.check_has_log(called.function)?;
        let summary = called.function.summary();
        if !is_simple(summary, self.calls_with_io(called.function))
            && !(summary.is_plain && summary.has_starred)
        {
            return self.unsupported("a callee with no plain contract");
        }
        let meaning = self.plain_meaning(called)?;
        Ok(self.erased(meaning, called))
    }

    fn plain_meaning(&mut self, called: &Called<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, givens) = (self.exprs, self.own_givens());
        let is_second = self.calls_with_io(called.function) && called.function.summary().is_plain;
        let index = self.offered_index(called.function);
        self.check_unconditional(called)?;
        let reach = self.reach_of(called.function)?;
        if !reach.is_lower() {
            self.rule_out_debts();
        }
        let is_lower = reach.is_lower();
        let rule = match reach {
            Reached::Lower if is_second => x.library("lower_callee_at"),
            Reached::Partial if is_second => x.library("partial_callee_at"),
            Reached::Lower => x.library("lower_callee"),
            Reached::Partial => x.library("partial_callee"),
            Reached::Cycle(planned) => return self.callee_in_cycle(called, planned),
        };

        let (generics, picked) = (self.limited_generics(called), self.picked(called));
        let here = self.offered_generics(called.function, self.generics_for_models(generics));
        let generics = x.function(&["regions"], self.at_bound_lifetimes(here));
        self.reused.is_in_call = !self.keeps_numbers;
        let needs = self.show_needs(called);
        let needs = needs.map(|it| self.reusable_needs(called.function, here, it));
        self.reused.is_in_call = false;
        let needs = needs?;
        let needs = self.at_bound_lifetimes(needs);
        self.place_hidden_bounds(called)?;
        if !self.calling.described.is_plain() {
            let rule = if reach.is_lower() {
                x.library("lower_callee_within")
            } else {
                x.library("partial_callee_within")
            };
            let (bounds, shown) = (
                x.list(&self.calling.described.bounds),
                x.function(&["regions", "during", "lasts", "outlive"], needs),
            );
            return Ok(x.apply(
                rule,
                &[
                    givens,
                    self.offered_contract(called.function),
                    generics,
                    picked,
                    self.positions(called),
                    self.fixed_lifetimes(),
                    bounds,
                    shown,
                    index,
                    self.is_called_at(called.function, is_second, is_lower),
                    self.may_roam(called.function),
                ],
            ));
        }

        let shown = x.function(&["regions", "during", "lasts"], needs);
        let mut callee = x.apply(
            rule,
            &[
                givens,
                self.offered_contract(called.function),
                generics,
                picked,
                self.positions(called),
            ],
        );
        if is_second {
            callee = x.apply(callee, &[index]);
        }
        let used = self.is_called_at(called.function, is_second, is_lower);
        Ok(x.apply(callee, &[used, self.may_roam(called.function), shown]))
    }

    fn is_called_at(&self, callee: Callable<'a>, is_second: bool, is_lower: bool) -> Expr<'a> {
        if is_second {
            self.is_offered(callee)
        } else {
            self.is_called(callee, self.offered_contract(callee), is_lower)
        }
    }
}
