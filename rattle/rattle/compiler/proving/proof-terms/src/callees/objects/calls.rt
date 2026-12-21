// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Calling through a `dyn`.

use super::{Listed, Picked};
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::calls::lifetime_bounds;
use crate::callees::relaxed::CallLifetimes;
use crate::certificate::known::Entry;
use crate::certificate::tables::CalleeRow;
use crate::handles::{Operand, Variable};
use crate::ownership::places::{CURSOR, TABLE, UNIT};
use crate::ownership::values::{Typed, Value};
use crate::resources::starred::Passed;
use crate::terms::expr::{Expr, Hole, count};
use crate::terms::forms::Draft;
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use base::ItemId;

impl<'a> Builder<'a> {
    pub(crate) fn call_object(
        &mut self,
        (variable, ty): (Variable<'a>, Type<'a>),
        (trait_id, index): (ItemId, u32),
        operands: &[Operand<'a>],
        given: &[Expr<'a>],
        name: &str,
        is_starred: bool,
    ) -> Result<(), Unsupported> {
        let Some(Operand::Move(receiver) | Operand::Copy(receiver)) = operands.first() else {
            return self.unsupported("a call through a `dyn` with no receiver");
        };
        let (x, pointer) = (self.exprs, self.binding(*receiver).ty);
        let relies = self.relies_on_tag(&pointer);
        if self.is_total() && !relies {
            return self.unsupported(
                "a total call through a `dyn` that takes a box, or whose caller limits its effects",
            );
        }

        let object = self.object(&pointer)?;
        let all = self.listed_methods(object)?;
        let Some((number, listed)) = all
            .iter()
            .enumerate()
            .find(|it| it.1.of.id() == trait_id && it.1.index == index)
        else {
            return self.unsupported("a call of a method that its `dyn` doesn't list");
        };
        if self.has_default_members(&listed.bound, listed.is_unconditional)
            && listed.of.ghosts() == types::GhostMembers::SomeLackDefaults
        {
            return self.unsupported("a `dyn` whose ghost members nothing gives");
        }

        self.rule_out_debts();
        let mut regions = self.picked_by_call(listed, object, given);
        let (row, starred) = self.object_row(&pointer, listed, count(number))?;
        let lent = self.lent_lifetimes(listed, &Picked::of(listed, &regions));
        self.check_lent_by_dyn(&lent, self.outer_lifetime(object)?)?;
        regions.extend_from_slice(&self.lifetimes_in(object));
        self.check_code_lasts(object, &regions)?;
        let mut is_same = None;
        let is_unique = matches!(self.object_access(&pointer), Ok(true));
        if !is_unique && (relies || !self.says_nothing(listed)) {
            is_same = Some(self.recall_tag(*receiver, &pointer));
        }
        let (passed, arguments) = self.arguments(operands)?;
        let mut values = vec![self.call_seen_by(listed.method)];
        values.extend(arguments.iter().map(|it| it.typed));
        if let (Some(equation), Some(own)) = (is_same, values.get_mut(1)) {
            *own = self.after_equation(equation, *own);
        }

        if is_starred {
            let before = self.rest_for_object(&pointer)?;
            let both = [x.list(&regions), passed];
            let step = self.starred_step(variable, &ty, (row.info, starred), name, both, before);
            let each = self.each_passed(operands, &arguments);
            let goals = self.object_goals(listed, &pointer, &values, name)?;

            let outcome = self.show_starred(goals, name, &each, &ty);
            values.push(outcome.value.typed);
            self.note_object_ensures(listed, outcome.entry, &values, outcome.ensured)?;
            let takes = listed.method.summary().has_starred_requires;
            return Ok(self.finish_starred((variable, ty), step, outcome, name, &each, takes));
        }

        let callee = x.number(self.callee_number(row));
        self.setting_step("call", variable, &ty, &[callee, x.list(&regions), passed]);
        let goals = self.object_goals(listed, &pointer, &values, name)?;
        self.show_with_debts(name, goals);

        let (model, ensured, entry) = (
            self.assume("returned"),
            self.assume("ensured"),
            self.begin_entry(name),
        );
        let value = self.add_unknown(entry, "result", &ty, model);
        values.push(value.typed);
        self.note_object_ensures(listed, entry, &values, ensured)?;
        self.define(variable, &ty, value);
        self.note_facts(entry, "range", variable, &ty, value);
        Ok(())
    }

    /// What the function holds before a call with starred clauses.
    fn rest_for_object(&mut self, pointer: &Type<'a>) -> Result<Hole, Unsupported> {
        if self.relies_on_tag(pointer) {
            return self.unsupported(
                "a call with starred clauses through a `dyn`, if it has to end or mustn't panic",
            );
        }

        self.may_have_hands()?;
        match self.resources.hands.current_rest {
            Some(rest) if self.freeing(pointer).is_none() => Ok(rest),
            _ => self.unsupported("a call with starred clauses that uses up a boxed `dyn`"),
        }
    }

    fn each_passed(&mut self, operands: &[Operand<'a>], values: &[Value<'a>]) -> Vec<Passed<'a>> {
        let mut each = Vec::new();
        for (operand, value) in operands.iter().zip(values.iter()) {
            let ty = self.plain_type(self.function.operand_type(*operand));
            let decoded = self.decode(&ty, value.model);
            each.push(Passed {
                ty,
                model: value.model,
                value: value.typed,
                decoded,
            });
        }
        each
    }

    /// `values` ends with the result.
    fn note_object_ensures(
        &mut self,
        listed: &Listed<'a>,
        entry: Entry<'a>,
        values: &[Typed<'a>],
        ensured: Expr<'a>,
    ) -> Result<(), Unsupported> {
        if listed.method.summary().has_ensures && !self.says_nothing(listed) {
            let clause = self.object_clause(listed, "ensures")?;
            self.add_ensured(
                entry,
                &listed.method.summary().ensures_fields,
                Typed::apply(self.exprs, clause, values),
                ensured,
            );
        }
        Ok(())
    }

    /// `given` has the method's lifetimes, and then those in `Self` and the trait's arguments.
    fn picked_by_call(
        &mut self,
        listed: &Listed<'a>,
        object: &Type<'a>,
        given: &[Expr<'a>],
    ) -> Vec<Expr<'a>> {
        let marks = self.lifetimes_picked(listed, Some("picked"));
        let mut all = self.method_lifetimes(listed, &marks);
        for argument in self.bound_arguments(listed, object, &marks).0 {
            all.append(&mut self.lifetimes_in(&argument));
        }

        let mut picked = Vec::new();
        for mark in &marks.all {
            picked.push(match all.iter().position(|it| it == mark) {
                Some(position) => self.lifetime_at(given, position),
                None => self.exprs.list(&[]),
            });
        }
        picked
    }

    /// The `picked` lifetimes of a call come before the `dyn`'s. It also gives the `StarredCallee`.
    fn object_row(
        &mut self,
        pointer: &Type<'a>,
        given: &Listed<'a>,
        number: u32,
    ) -> Result<(CalleeRow<'a>, Expr<'a>), Unsupported> {
        let (x, written) = (self.exprs, self.object(pointer)?);
        let freeing = self.freeing(pointer);
        let is_mut = freeing.is_none() && self.object_access(pointer)?;
        self.calling.described = CallLifetimes::new(&[]);
        let own = self.lifetimes_picked(given, Some("regions"));
        let mut used = own.all.len();
        let object = self.at_next_positions(written, &mut used);
        let all = self.listed_methods(&object)?;
        let listed = self.found(all.get(number as usize), Flaw::IllTyped)?;
        let method = self.object_method(listed, &object, &own)?;
        if self.needs_erasing(&method.others) {
            return self.unsupported(
                "a call through a `dyn` that passes a parameter's generic associated type",
            );
        }

        let (head, mut lifetimes) = (pointer.named, Vec::new());
        if freeing.is_none() {
            lifetimes.push(self.outer_lifetime(&method.receiver)?);
        }
        let receiver = self.instance(Draft {
            head,
            lifetimes,
            levels: pointer.levels.clone(),
            parts: vec![object.clone()],
        });
        let mut parameters = vec![self.scheme(&receiver)];
        for parameter in &method.others {
            parameters.push(self.scheme(parameter));
        }

        let code = x.call(
            "object_call",
            &[
                x.number(self.scratch(CURSOR)),
                x.number(self.scratch(TABLE)),
                x.number(listed.part),
                self.import(&quote::quote_id(listed.of.id()), &[]),
                x.number(listed.index),
            ],
        );
        let dispatch = x.call(
            "a_dispatch",
            &[
                self.type_name(&receiver),
                x.truth(is_mut),
                x.truth(pointer.is_pinned_object()),
                self.object_term(&object)?,
                x.number(number),
            ],
        );
        let positions = self.each_position(&own.all);
        let is_written = x.constantly(x.constantly(x.refl()));
        let called = [
            x.function(&["regions"], dispatch),
            code,
            self.position_of(self.outer_lifetime(&object)?),
            x.list(&positions),
        ];

        let (described, rule, uses) = if let Some(it) = freeing {
            let (unit, free) = (
                x.number(self.scratch(UNIT)),
                self.import(&quote::quote_id(it.function.id()), &[]),
            );
            let does = x.field(self.boxes_lemma(it.function), "does");
            let is_a_box = x.function(&["regions"], self.is_a_box(&receiver, it)?);
            (
                x.call("box_call_info", &[code, unit, free]),
                x.apply(
                    x.apply(x.call("box_callee", &[self.own_givens()]), &called),
                    &[unit, free, does, is_a_box],
                ),
                x.refl(),
            )
        } else {
            let rule = if self.relies_on_tag(pointer) {
                x.call("relying_callee", &[self.own_givens(), x.refl()])
            } else {
                x.call("object_callee", &[self.own_givens()])
            };
            (
                x.call("object_call_info", &[code]),
                x.apply(rule, &called),
                x.pair(x.refl(), x.refl()),
            )
        };

        let unbounded = x.apply(
            described,
            &[x.list(&parameters), self.scheme(&method.result)],
        );
        let during = self.position_of(self.outer_lifetime(&object)?);
        let info = x.call(
            "with_bounds",
            &[self.method_bounds(listed, &own, during)?, unbounded],
        );
        let fits = x.nested(&[x.refl(), uses, x.refl()], is_written);
        let meaning = x.apply(rule, &[x.constantly(fits)]);
        let exchanging = x.apply(x.call("starred_object", &[self.own_givens()]), &called);
        let starred = x.apply(exchanging, &[x.constantly(fits)]);
        Ok((CalleeRow { info, meaning }, starred))
    }

    /// By position. The `dyn`'s own lifetime, at `during`, stands for its hidden one.
    fn method_bounds(
        &self,
        listed: &Listed<'a>,
        picked: &Picked<'a>,
        during: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (callee, mut lifetimes) = (listed.method, self.method_lifetimes(listed, picked));
        let (x, mut bounds) = (self.exprs, Vec::new());
        for (shorter, longer) in self.related_at(listed, &picked.of_bound)? {
            bounds.push(x.pair(self.position_of(shorter), self.position_of(longer)));
        }

        lifetimes.insert(0, x.list(&[]));
        for (shorter, longer) in lifetime_bounds(callee) {
            bounds.push(x.pair(
                self.position_of(self.lifetime_at(&lifetimes, shorter as usize)),
                self.position_of(self.lifetime_at(&lifetimes, longer as usize)),
            ));
        }

        for shorter in self.lent_lifetimes(listed, picked) {
            bounds.push(x.pair(self.position_of(shorter), during));
        }
        Ok(x.list(&bounds))
    }

    /// Whether the caller needs the value's tag to promise that the call ends, or that it doesn't panic.
    fn relies_on_tag(&self, pointer: &Type<'a>) -> bool {
        (self.is_total() || self.own.summary().never_panics)
            && !self.bans_more()
            && self.freeing(pointer).is_none()
    }

    /// The receiver's `dyn`, before the call.
    fn object_in(
        &self,
        pointer: &Type<'a>,
        values: &[Typed<'a>],
    ) -> Result<Typed<'a>, Unsupported> {
        let field = if self.object_access(pointer)? {
            "old"
        } else {
            "now"
        };
        Ok(
            self.found(values.get(1), Flaw::IllTyped)?
                .field(self.exprs, field),
        )
    }

    /// Unless it relies on the tag, such a call may not end, and may panic if its method's limit allows that.
    fn object_goals(
        &mut self,
        listed: &Listed<'a>,
        pointer: &Type<'a>,
        values: &[Typed<'a>],
        name: &str,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut allowed) = (self.exprs, self.anything_allowed());
        let mut required = self.at_level(listed.method, "requires", x.unit());
        if listed.method.summary().has_requires && !self.says_nothing(listed) {
            let clause = self.object_clause(listed, "requires")?;
            required = self.ask(&format!("{name}-requires"), Typed::apply(x, clause, values));
        }
        let vacuous = x.function(&["never"], x.call("from_never", &[x.the("never")]));
        let (mut ends, mut smaller) = (vacuous, vacuous);
        self.note_this_poll();
        if self.relies_on_tag(pointer) {
            let object = self.object_in(pointer, values)?;
            if self.is_total() {
                let claim = Typed::apply(
                    x,
                    x.library("CallsEnd"),
                    &[self.guaranteed_call(), object],
                );
                let shown = self.ask_if_total(&format!("{name}-ends"), claim);
                ends = x.function(&["total", "within"], x.lifted(shown));
            }
            smaller = x.constantly(x.unit());

            let mut cause = Typed::apply(x, x.library("CallsMayPanic"), &[object]);
            let mut shown = x.field(x.the("cause"), "0");
            if listed.method.summary().has_limit {
                let both = [cause, self.object_panics(listed, values)?];
                (cause, shown) = (Typed::apply(x, x.library("Both"), &both), x.the("cause"));
            }
            let passes = x.apply(self.ask_passes_panic(name, cause), &[shown]);
            allowed = self.by_panics(x.function(&["cause"], passes));
        } else if self.bans_more() {
            allowed = self.object_within_limit(listed, pointer, values, name)?;
        } else if !self.may_always_panic()
            && listed.method.summary().has_limit
            && self.freeing(pointer).is_none()
        {
            let cause = self.object_panics(listed, values)?;
            let passes = self.ask_passes_panic(name, cause);
            allowed = self.by_panics(passes);
        } else if !self.may_always_panic() {
            let claim = self.own_clause("panics_only_if", None);
            let may_panic = self.ask(&format!("{name}-allowed"), claim);
            allowed = self.by_panics(x.constantly(may_panic));
        }

        let goals = [
            ("requires", required),
            ("is_total", ends),
            ("allowed", allowed),
            ("smaller", smaller),
        ];
        Ok(x.value(&goals))
    }

    /// When the method's own limit has a panic.
    fn object_panics(
        &self,
        listed: &Listed<'a>,
        values: &[Typed<'a>],
    ) -> Result<Typed<'a>, Unsupported> {
        let allows = self.object_clause(listed, "allows")?;
        Ok(self.panics(Typed::apply(self.exprs, allows, values)))
    }

    fn object_within_limit(
        &mut self,
        listed: &Listed<'a>,
        pointer: &Type<'a>,
        values: &[Typed<'a>],
        name: &str,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        if self.freeing(pointer).is_none() {
            let effects = Typed::apply(x, self.object_clause(listed, "allows")?, values);
            return Ok(self.ask_within_limit(name, effects));
        }

        // No goal can name what freeing a box does.
        let anything = self.ask_within_limit(name, Typed::fixed(x.library("any_effects")));
        let given = [x.the("operation"), x.the("bannable"), x.unit()];
        Ok(self.for_each_operation(x.apply(anything, &given)))
    }
}
