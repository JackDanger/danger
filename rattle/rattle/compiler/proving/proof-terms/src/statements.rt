// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements that move, copy, borrow and write.

use crate::Unsupported;
use crate::builder::{Binding, Builder};
use crate::flow::branches::Arms;
use crate::flow::control::{Fork, Scope};
use crate::flow::loops::Loop;
use crate::futures::awaits::Canceling;
use crate::handles::steps::{Rule, Step};
use crate::handles::{Body, Operand, Place, Point, Rvalue, Statement, Variable, Walk};
use crate::ownership::values::{Typed, Value, mut_value};
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use body::Note;
use borrowck::Atom;
use std::sync::Arc;
use types::Access;

/// A statement that waits for the end of one of its bodies.
#[derive(Drop)]
enum Open<'a> {
    Scope(Scope<'a>),
    /// With how many `dyn`s are open around it.
    Step(Statement<'a>, Box<&'a Step<'a>>, Inside<'a>, usize),
}

#[derive(Drop)]
enum Inside<'a> {
    Arm(Box<Arms<'a>>),
    Block(Box<Fork<'a>>),
    Loop(Arc<Loop<'a>>),
    Cancel(Box<Canceling<'a>>),
}

fn in_arm<'a>(arm: Option<(Body<'a>, Arms<'a>)>) -> Option<(Body<'a>, Inside<'a>)> {
    let (body, arms) = arm?;
    Some((body, Inside::Arm(Box::new(arms))))
}

fn clears_flags_first<'a>(statement: Statement<'a>) -> bool {
    matches!(
        statement,
        Statement::Assign(_, Rvalue::Borrow(Access::Owning | Access::OwningPinned, _)),
    )
}

impl<'a> Builder<'a> {
    pub(crate) fn body(&mut self, body: Body<'a>) -> Result<(), Unsupported> {
        let mut bodies = Walk::new(body);
        loop {
            let inner = if self.walk.is_reachable
                && let Some(point) = bodies.next_point()
            {
                self.statement(point)?
            } else if let Some(open) = bodies.leave() {
                self.after_body(open)?
            } else {
                return self.end_openings(0);
            };
            if let Some((next, open)) = inner {
                bodies.enter(next, open);
            }
        }
    }

    /// Gives the statement's next body, if it has one.
    fn after_body(&mut self, open: Open<'a>) -> Result<Option<(Body<'a>, Open<'a>)>, Unsupported> {
        let (statement, boxed, inside, depth) = match open {
            Open::Scope(scope) => {
                self.end_scope(scope)?;
                return Ok(None);
            }
            Open::Step(statement, step, inside, depth) => (statement, step, inside, depth),
        };
        let step = Box::into_inner(boxed);

        self.openings.ending_after = Some(depth);
        self.close_body()?;
        self.end_openings(depth)?;
        let mut next = None;
        match inside {
            Inside::Arm(arms) => next = in_arm(self.after_arm(Box::into_inner(arms), step)?),
            Inside::Block(fork) => self.end_block(Box::into_inner(fork), step)?,
            Inside::Loop(it) => self.end_loop(&it)?,
            Inside::Cancel(canceling) => self.end_cancel_at(Box::into_inner(canceling))?,
        }
        self.enter_or_end(statement, step, next)
    }

    /// Gives the statement's first body, if it has one.
    fn statement(&mut self, point: Point<'a>) -> Result<Option<(Body<'a>, Open<'a>)>, Unsupported> {
        self.check_stated()?;
        self.check_has_facts()?;
        self.walk.point = point;
        let statement = self.function.statement(point);
        if self.is_left_to_author(point) {
            self.ghost_steps(None)?;
            self.number_step();
            let step = self.next_step()?;
            let after = if let Rule::ByHand(Some(join)) = step.rule() {
                Some(join)
            } else {
                None
            };
            self.by_hand(point, after, self.name_of(step)?)?;
            self.note_all_new_facts(self.name_of(step)?)?;
            return Ok(None);
        }

        match statement {
            Statement::Scope(variables, body) if !point.is_checked_operator() => {
                let scope = self.begin_scope(self.function.variables(variables));
                return Ok(Some((body, Open::Scope(scope))));
            }
            Statement::Note(Note::Find(variable)) => {
                self.find_again(variable);
                return Ok(None);
            }
            Statement::Note(note) if !matches!(note, Note::Prove(_)) => return Ok(None),
            _ => {}
        }

        self.ghost_steps(None)?;
        self.leave_rest_before(point);
        self.cut_if_long();
        self.number_step();
        let step = self.next_step()?;
        self.check_lengthened(statement, step.rule())?;
        if clears_flags_first(statement) {
            self.update_flags(statement);
        }
        self.open_used(step.rule())?;
        self.open_elements(statement, step.rule())?;
        self.pass_variants(statement);
        let first = self.begin_statement(statement, step)?;
        self.enter_or_end(statement, step, first)
    }

    fn begin_statement(
        &mut self,
        statement: Statement<'a>,
        step: &'a Step<'a>,
    ) -> Result<Option<(Body<'a>, Inside<'a>)>, Unsupported> {
        Ok(match (statement, step.rule()) {
            (Statement::Branch(condition, on_true, on_false), _) => {
                let arms = self.branch(condition, on_true, on_false)?;
                in_arm(self.next_arm(arms, step)?)
            }
            (Statement::Switch(place, arms, otherwise), _) => {
                let arms = self.switch(place, self.function.arms(arms), otherwise)?;
                in_arm(self.next_arm(arms, step)?)
            }
            (Statement::Await(it, _), _) if !self.has_all(&self.function.variables(it.kept)) =>
                self.unsupported(
                    "an `await` while a spent reference is in scope; move that loop or branch into an `async fn` of its own",
                )?,
            (Statement::Await(it, on_cancel), _) => match self.await_future(it, step)? {
                Some(canceling) => Some((on_cancel, Inside::Cancel(Box::new(canceling)))),
                None => None,
            },
            (Statement::Block(body), _) => Some((
                body,
                Inside::Block(Box::new(self.begin_block())),
            )),
            (Statement::Loop(body), Rule::Loop(head)) => {
                let it = self.begin_loop(body, head, self.name_of(step)?)?;
                Some((body, Inside::Loop(it)))
            }
            _ => {
                self.plain_statement(statement, step)?;
                self.name_large_result(statement);
                None
            }
        })
    }

    /// A statement that has no body.
    fn plain_statement(
        &mut self,
        statement: Statement<'a>,
        step: &'a Step<'a>,
    ) -> Result<(), Unsupported> {
        match (statement, step.rule()) {
            (
                Statement::Assign(
                    variable,
                    Rvalue::Borrow(Access::Owning | Access::OwningPinned, place),
                ),
                _,
            ) => self.calling.passed_in_place = Some((variable, place)),
            (Statement::Assign(variable, value), _) => self.assign(variable, value, step)?,
            (Statement::Write(place, operand), Rule::Write(lifetimes)) => {
                self.write(place, operand, &self.regions(lifetimes))?
            }
            (Statement::Call(variable, callee, operands), _) => {
                match self.pure_intrinsic(callee, operands) {
                    Some(intrinsic) => self.intrinsic(intrinsic, variable, step)?,
                    None => {
                        self.prepare_call(callee, self.name_of(step)?)?;
                        self.call(variable, callee, operands, step)?;
                        self.forget_picks();
                    }
                }
            }
            (Statement::Scope(temporaries, body), _) => {
                self.checked_operator(temporaries, body, step)?
            }
            (Statement::Drop(place, witness), _) => self.drop_if_full(place, witness, step)?,
            (Statement::Replace(place, operand, witness), _) => {
                self.replace(place, operand, witness)?
            }
            (Statement::Unpack(..), _) => {}
            (Statement::Exit(depth), _) => self.exit(depth)?,
            (Statement::Return(operand), _) => {
                self.check_returned(operand)?;
                self.check_none_left_repinned(None)?;
                self.unpin_receiver()?;
                self.give_back(operand, step)?;
            }
            (Statement::Note(Note::Prove(number)), _) => {
                self.prove_claim(number, self.name_of(step)?)?
            }
            (Statement::Unreachable, _) => {
                let goal = match self.never_called() {
                    Some(proof) => proof,
                    None => self.ask(
                        self.name_of(step)?,
                        Typed::fixed(self.exprs.library("Never")),
                    ),
                };
                self.last_step("unreachable", &[]);
                self.conclude(goal);
            }
            _ => self.unsupported("this kind of statement")?,
        }
        Ok(())
    }

    fn enter_or_end(
        &mut self,
        statement: Statement<'a>,
        step: &'a Step<'a>,
        next: Option<(Body<'a>, Inside<'a>)>,
    ) -> Result<Option<(Body<'a>, Open<'a>)>, Unsupported> {
        if let Some((body, inside)) = next {
            return Ok(Some((
                body,
                Open::Step(statement, Box::new(step), inside, self.openings.depth()),
            )));
        }
        self.end_statement(statement)?;
        Ok(None)
    }

    fn end_statement(&mut self, statement: Statement<'a>) -> Result<(), Unsupported> {
        self.close_elements()?;
        self.receive_variants(statement);
        self.follow_guards(statement);
        if !clears_flags_first(statement) {
            self.update_flags(statement);
        }
        if let Statement::Assign(
            variable,
            Rvalue::Read(from) | Rvalue::Take(from) | Rvalue::Borrow(_, from),
        ) = statement
            && self.measured(from).is_none()
        {
            let whole = self.function.places().of(variable);
            let named = if self.variable_name(variable).is_empty() {
                from
            } else {
                whole
            };
            self.note_new_facts(&self.place_name(named), &[whole])?;
        }
        Ok(())
    }

    /// With a limit, it takes only the steps for statements before that.
    pub(crate) fn ghost_steps(&mut self, limit: Option<body::Point>) -> Result<(), Unsupported> {
        while let Some(step) = self.peek_step()
            && !matches!(limit, Some(end) if step.point().index() >= end.index())
        {
            match *step.rule() {
                Rule::BeginLifetime(local) => {
                    let key = self.key(Some(Atom::Local(local)));
                    if let Some(depth) = self.depth_that_fixes(key) {
                        // It waits for the scopes inside that opening to end.
                        if limit.is_some() {
                            break;
                        }
                        self.end_openings_early(depth)?;
                    }
                    self.begin_lifetime(key)
                }
                Rule::EndLifetime(local) => {
                    self.end_lifetime(self.key_number(Some(Atom::Local(local))), step.point())?
                }
                Rule::Pin(variable) => self.pin(variable),
                Rule::Discard(variable) => {
                    self.give_up_pin(variable)?;
                    self.give_up_variable(variable)?;
                }
                Rule::DiscardPart(place) if self.function.owns(place) => {
                    self.give_up_undropped(place)?
                }
                // Behind a reference nothing may be left empty, so the write that follows does this.
                Rule::DiscardPart(_) => {}
                Rule::KeepPastScope(variable) => self.keep_past_scope(variable)?,
                // The end of the lifetime does this.
                Rule::Release(..) => {}
                Rule::RestoreInvariant(place) => {
                    self.restore_invariant(place, self.name_of(step)?)?
                }
                Rule::Shorten(variable, lifetimes) => {
                    self.shorten(variable, &self.regions(lifetimes))
                }
                // The statement asks for an index's bounds, and shows each variant that it goes through.
                Rule::ShowExists(_) => {}
                Rule::GiveToCaller(local) => {
                    self.leave_to_caller(self.key(Some(Atom::Local(local))))?
                }
                _ => break,
            }
            self.next_step()?;
        }
        Ok(())
    }

    /// So that a refusal says which statement it is about.
    fn number_step(&mut self) {
        let (x, rest) = (self.exprs, self.exprs.hole());
        x.fill(
            self.state.rest.steps,
            x.call("numbered", &[x.number(self.walk.point.index()), x.at(rest)]),
        );
        self.state.rest.steps = rest;
    }

    // Giving up a `&mut`

    /// A variable in memory stays until its scope ends.
    pub(crate) fn discard(&mut self, variable: Variable<'a>) {
        let (whole, number) = (self.function.places().of(variable), self.local(variable));
        let ty = match self.state.binding(variable) {
            Some(it) if self.is_in_local(variable) => it.ty.clone(),
            _ => return,
        };
        let is_spent = self.may_be_moved(whole) || self.first_has_ended(&ty);
        if let Some(it) = self.as_unique(whole, &ty)
            && !is_spent
        {
            if self.is_projecting(whole) {
                self.release_pinning(variable);
                self.step("discard", &[number]);
            } else {
                self.step("release", &[number]);
            }
            self.learn_last_value(whole, &it.target);
        } else {
            self.step("discard", &[number]);
        }
        self.forget(variable);
    }

    /// It is the value that the reference has now.
    pub(crate) fn learn_last_value(&mut self, place: Place<'a>, referent: &Type<'a>) {
        let (x, fact, value) = (self.exprs, self.assume("ended"), self.value_at(place).typed);
        let entry = self.begin_entry(&format!("end-{}", self.place_name(place)));
        let claim = self.equation(
            self.value_type(referent),
            value.field(x, "new"),
            value.field(x, "old"),
        );
        self.add_fact(entry, "", claim, x.along(self.decode(referent, x.on(fact))));
    }

    /// The same, for a variable that may have references inside it.
    pub(crate) fn give_up_variable(&mut self, variable: Variable<'a>) -> Result<(), Unsupported> {
        let whole = self.function.places().of(variable);
        if self.is_saved(variable) {
            return self.give_up(whole);
        }
        let last = self.last_binding(variable);
        if matches!(self.state.binding(variable), Some(it) if it.has_value)
            && !(self.is_mut(whole) && self.is_in_local(variable))
        {
            self.give_up(whole)?;
        }
        self.discard(variable);
        self.state.note_unused(last);
        Ok(())
    }

    fn end_lifetime(&mut self, ended: u32, before: Point<'a>) -> Result<(), Unsupported> {
        let (key, mut outlasting) = (self.exprs.number(ended), Vec::new());
        for it in self.state.variables.clone().iter().rev() {
            if it.has_value && self.mentions(&it.ty, key) {
                if let Some(found) = self.outlasting(it, key) {
                    outlasting.push(found);
                } else if self.is_past_saving(it, key, before) {
                    self.give_up(self.function.places().of(it.variable))?;
                    self.discard(it.variable);
                } else if self.is_still_held(it) {
                    self.retire(it, ended)?;
                } else if self.is_in_local(it.variable) || !self.row(&it.ty).entered.is_empty() {
                    self.give_up_variable(it.variable)?;
                }
            }
        }

        if outlasting.is_empty() {
            self.step("end_lifetime", &[key]);
        } else {
            self.end_releasing(ended, &outlasting)?;
        }
        let mut returned = Vec::new();
        for loan in &self.state.loans {
            if loan.key == key {
                returned.push(self.array_around(loan.place).unwrap_or(loan.place));
            }
        }
        self.note_ended(key);
        for place in &returned {
            self.note_new_facts(&format!("returned-{}", self.place_name(*place)), &[*place])?;
        }
        Ok(())
    }

    /// Whether the derivation keeps it past the end of a lifetime, which is the next step.
    pub(crate) fn is_still_held(&self, binding: &Binding<'a>) -> bool {
        self.is_saved(binding.variable) || self.is_released(binding)
    }

    pub(crate) fn is_released(&self, binding: &Binding<'a>) -> bool {
        // It only says so at the first of them to end.
        for region in &self.lifetimes_in(&binding.ty) {
            if self.has_retired_key(*region) {
                return true;
            }
        }

        for step in self
            .derivation
            .steps()
            .iter()
            .take(self.walk.step_count)
            .rev()
        {
            match *step.rule() {
                Rule::Release(other) if other == binding.variable => return true,
                Rule::Release(..) | Rule::Discard(_) | Rule::RestoreInvariant(_) => {}
                _ => break,
            }
        }
        false
    }

    fn has_all(&self, variables: &[Variable<'a>]) -> bool {
        for variable in variables {
            if self.state.binding(*variable).is_none() {
                return false;
            }
        }
        true
    }

    pub(crate) fn shorten(&mut self, variable: Variable<'a>, regions: &[Expr<'a>]) {
        let ty = self.variable_type(variable, regions);
        let ty = self.retire_ended(variable, &ty, &self.state.alive.clone());
        self.step(
            "shorten",
            &[
                self.local(variable),
                self.exprs.list(&self.all_lifetimes(&ty)),
            ],
        );
        let mut it = self.binding(variable);
        it.ty = ty;
        self.rebind(&it);
    }

    pub(crate) fn mentions(&self, ty: &Type<'a>, key: Expr<'a>) -> bool {
        for region in &self.lifetimes_in(ty) {
            if self.keys_in(*region).contains(&key) {
                return true;
            }
        }
        false
    }

    // Operands

    /// Gives it as an `Argument`, and its value.
    pub(crate) fn argument(
        &mut self,
        operand: Operand<'a>,
    ) -> Result<(Expr<'a>, Value<'a>), Unsupported> {
        let x = self.exprs;
        match operand {
            Operand::Copy(variable) => {
                let it = self.binding(variable);
                self.note_copied(&it.ty);
                Ok((x.call("copy_of", &[self.local(variable)]), it.value))
            }
            Operand::Move(variable) => {
                self.repin_moved(variable);
                let value = self.value_of(&self.state, variable);
                self.forget(variable);
                Ok((x.call("move_of", &[self.local(variable)]), value))
            }
            Operand::Constant(ty, bits) => self.literal(ty, bits),
        }
    }

    pub(crate) fn arguments(
        &mut self,
        operands: &[Operand<'a>],
    ) -> Result<(Expr<'a>, Vec<Value<'a>>), Unsupported> {
        let (mut arguments, mut values) = (Vec::new(), Vec::new());
        for operand in operands {
            let (argument, value) = self.argument(*operand)?;
            arguments.push(argument);
            values.push(value);
        }
        Ok((self.exprs.list(&arguments), values))
    }

    // Assignments

    /// A step that sets a variable. A `&mut` that it still has is given up first.
    pub(crate) fn setting_step(
        &mut self,
        name: &str,
        variable: Variable<'a>,
        ty: &Type<'a>,
        arguments: &[Expr<'a>],
    ) {
        let mut all = vec![self.local(variable), self.kind(ty)];
        all.extend_from_slice(arguments);
        if self.is_mut(self.function.places().of(variable)) {
            self.discard(variable);
        }
        self.step(name, &all);
    }

    pub(crate) fn define(&mut self, variable: Variable<'a>, ty: &Type<'a>, value: Value<'a>) {
        let ty = self.unpin_assigned(variable, ty);
        self.forget(variable);
        self.state.variables.push(Binding {
            variable,
            ty,
            value,
            has_value: true,
        });
    }

    fn assign(
        &mut self,
        variable: Variable<'a>,
        value: Rvalue<'a>,
        step: &Step<'a>,
    ) -> Result<(), Unsupported> {
        let (Rule::Read(list)
        | Rule::Take(list)
        | Rule::Compute(list)
        | Rule::Borrow {
            lifetimes: list,
            ..
        }) = step.rule()
        else {
            return self.unsupported("this assignment");
        };
        let ty = self.assigned_type(variable, &self.regions(list));
        let value = match (value, step.rule()) {
            (Rvalue::Operand(operand), _) => self.copy_or_move(variable, &ty, operand)?,
            (Rvalue::WideConstant(bits), _) => self.wide_literal(variable, &ty, bits)?,
            (Rvalue::Read(place), _) => self.read(variable, &ty, place)?,
            (Rvalue::Take(place), _) => self.take(variable, &ty, place)?,
            (Rvalue::VariantOf(place), _) => self.read_variant(
                variable,
                &ty,
                place,
                self.name_of(step)?,
            )?,
            (
                Rvalue::Borrow(Access::Pinned, place),
                Rule::Borrow {
                    is_like_move: true,
                    ..
                },
            ) => self.pass_on_pinned(variable, &ty, self.function.places().root(place))?,
            (Rvalue::Borrow(Access::Pinned, place), Rule::Borrow { local, .. }) => {
                self.borrow_pinned(
                    variable,
                    &ty,
                    self.key(local.map(Atom::Local)),
                    place,
                    step.name().unwrap_or("borrow"),
                )?
            }
            (
                Rvalue::Borrow(_, place),
                Rule::Borrow {
                    is_like_move: true,
                    ..
                },
            ) if self.is_in_local(self.function.places().root(place)) => self.pass_on(
                variable, &ty, place,
            )?,
            (Rvalue::Borrow(Access::Unique, place), Rule::Borrow { local, .. }) => {
                self.borrow(
                    variable,
                    &ty,
                    self.key(local.map(Atom::Local)),
                    place,
                    step.name().unwrap_or("borrow"),
                )?
            }
            (Rvalue::Borrow(Access::Shared, place), Rule::Borrow { local, .. }) => self.share(
                variable,
                &ty,
                self.key(local.map(Atom::Local)),
                place,
            )?,
            (Rvalue::Repeat(operand, _), _) => self.repeat_value(variable, &ty, operand)?,
            (Rvalue::ToSlice(operand, _), _) => self.to_slice(variable, &ty, operand)?,
            (Rvalue::Reborrow(place), Rule::Borrow { local, .. }) => {
                let loan = (
                    self.key(local.map(Atom::Local)),
                    step.name().unwrap_or("borrow"),
                );
                self.copy_slice(variable, &ty, place, loan)?
            }
            _ => self.compute(value, &ty, variable, step)?,
        };
        self.define(variable, &ty, value);
        Ok(())
    }

    pub(crate) fn copy_or_move(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        operand: Operand<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let (argument, value) = self.argument(operand)?;
        self.setting_step("assign", variable, ty, &[argument]);
        Ok(value)
    }

    pub(crate) fn read(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        place: Place<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        if self.is_whole_local(place) {
            return self.copy_or_move(
                variable,
                ty,
                Operand::Copy(self.function.places().root(place)),
            );
        }
        if let Some(slice) = self.measured(place) {
            return self.read_length(variable, ty, slice);
        }
        if self.is_only_seen(place) {
            self.seen_step("read_seen", self.local_of(variable), ty, place, &[])?;
        } else {
            let found = self.reach(place, self.local_of(variable))?;
            self.setting_step("read", variable, ty, &[found]);
        }

        let value = self.value_at(place);
        self.note_copied(ty);
        Ok(value)
    }

    fn take(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        place: Place<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        if self.is_whole_local(place) {
            return self.copy_or_move(
                variable,
                ty,
                Operand::Move(self.function.places().root(place)),
            );
        }
        self.discard(variable);
        self.break_above(place)?;
        let (found, value) = (
            self.reach(place, self.local_of(variable))?,
            self.value_at(place),
        );
        self.setting_step("take", variable, ty, &[found]);
        self.set_value(place, value);
        self.note_moved(place);
        Ok(value)
    }

    fn write(
        &mut self,
        place: Place<'a>,
        operand: Operand<'a>,
        regions: &[Expr<'a>],
    ) -> Result<(), Unsupported> {
        let variable = self.function.places().root(place);
        if self.function.places().split(place).is_none() {
            let ty = self.assigned_type(variable, regions);
            if self.is_in_local(variable) {
                let value = self.copy_or_move(variable, &ty, operand)?;
                return Ok(self.define(variable, &ty, value));
            }
            let mut binding = self.binding(variable);
            binding.ty = ty;
            binding.has_value = true;
            self.rebind(&binding);
            self.state.forget_unused(variable);
        }

        self.check_not_repinned(place)?;
        let (ty, (argument, value)) = (self.type_of(place), self.argument(operand)?);
        self.break_above(place)?;
        self.give_up_overwritten(place)?;
        let (found, kind) = (self.reach(place, 0)?, self.kind(&ty));
        if let Some(it) = self.as_mut(place, &ty)
            && !self.may_be_moved(place)
        {
            self.enter_reference(place);
            self.step("release_and_write", &[found, kind, argument]);
            self.learn_last_value(place, &it.target);
        } else {
            self.step("write", &[found, kind, argument]);
        }
        self.note_filled(place);
        self.set_value(place, value);
        self.drop_idle_guards()
    }

    // Borrows

    pub(crate) fn borrow(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        key: Expr<'a>,
        place: Place<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        self.discard(variable);
        self.break_above(place)?;
        self.note_lent(place, Access::Unique, key);
        let (x, found) = (self.exprs, self.reach(place, 0)?);
        self.setting_step("borrow", variable, ty, &[key, found]);
        self.lent_value(ty, place, name)
    }

    /// The value of a unique reference of this type, whose step has just lent the place.
    pub(crate) fn lent_value(
        &mut self,
        ty: &Type<'a>,
        place: Place<'a>,
        name: &str,
    ) -> Result<Value<'a>, Unsupported> {
        let x = self.exprs;
        let (ghost_name, now, entry) = (
            self.assume("name"),
            self.value_at(place),
            self.begin_entry(name),
        );
        let referent = &self.borrowed(ty)?.target;
        let last = self.add_unknown(entry, "new", referent, x.apply(x.ends(), &[ghost_name]));
        self.set_value(place, last);
        Ok(mut_value(x, ghost_name, now, last.typed))
    }

    /// A reborrow of all that a dead reference has is that reference, so goals get no new last value.
    fn pass_on(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        referent: Place<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let old = self.function.places().root(referent);
        let (_, value) = self.argument(Operand::Move(old))?;
        self.setting_step("pass_on", variable, ty, &[self.local(old)]);
        Ok(value)
    }
}
