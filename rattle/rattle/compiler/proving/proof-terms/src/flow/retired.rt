// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A variable that is still to be dropped has a retired key for each of its lifetimes that has ended.
//!
//! The ways into a join or a loop have to agree on its type, so a way may retire a key that it doesn't end.

use crate::Unsupported;
use crate::builder::{Binding, Builder, State};
use crate::handles::steps::{Join, Rule};
use crate::handles::{Statement, Variable};
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use types::Variance;

const FIXED_BY_PATH: &str =
    "an invariant or partly lent variable that is returned early, and later borrows a local in only one arm; use a second variable";

impl<'a> Builder<'a> {
    pub(crate) fn retire(&mut self, it: &Binding<'a>, number: u32) -> Result<(), Unsupported> {
        let key = self.exprs.number(number);
        if !self.may_retire(it, key) {
            return self.unsupported(
                "a `&mut` whose lifetime ends while it is lent, or in a partly moved local",
            );
        }

        self.enter_what_is_lent(it, key);
        let retired = self.retired_key(it.variable, number);
        self.step("retire", &[self.local(it.variable), key, retired]);
        self.note_retired(it.variable, number);
        Ok(())
    }

    /// For one of these ways into a join.
    pub(crate) fn retire_for_join(&mut self, ways: &[State<'a>]) -> Result<(), Unsupported> {
        for own in &self.state.variables.clone() {
            let (variable, mut types) = (own.variable, Vec::new());
            for way in ways {
                types.extend(self.type_if_full(way, variable));
            }
            let mut has_retired = false;
            for ty in &types {
                has_retired = has_retired || self.retired_count(ty) > 0;
            }
            if has_retired {
                let wanted = self.with_all_keys(variable, &types);
                self.convert(variable, &wanted)?;
            } else if self.differs_by_path(variable, ways, &types) {
                self.settle_unread(variable, ways, &types)?;
            } else if own.has_value
                && !self.may_be_full(&self.state, own)
                && let Some(ty) = types.first().cloned()
            {
                // This way has moved it, so the checker takes another's type.
                self.rebind(&Binding { ty, ..*own });
            }
        }
        Ok(())
    }

    /// Whether every way has it, but not at the same lifetimes. Then nothing reads its value again.
    fn differs_by_path(
        &self,
        variable: Variable<'a>,
        ways: &[State<'a>],
        types: &[Type<'a>],
    ) -> bool {
        let [first, others @ ..] = types else {
            return false;
        };
        for other in others {
            if self.lifetimes_in(other) != self.lifetimes_in(first) {
                return ways.iter().all(|way| way.binding(variable).is_some());
            }
        }
        false
    }

    /// Each way gives up such a variable, or else shortens it to the keys of all these types.
    fn settle_unread(
        &mut self,
        variable: Variable<'a>,
        ways: &[State<'a>],
        types: &[Type<'a>],
    ) -> Result<(), Unsupported> {
        let is_dropped = self.is_ever_dropped(variable);
        if !is_dropped && self.is_in_local(variable) && !self.is_saved(variable) {
            self.restore_inside(self.function.places().of(variable), None)?;
            return self.give_up_variable(variable);
        }

        let wanted = self.with_all_keys(variable, types);
        if self.may_shorten(variable, &wanted) {
            return self.convert(variable, &wanted);
        }
        if is_dropped || ways.iter().all(|way| self.lends_from(way, variable)) {
            return self.unsupported(FIXED_BY_PATH);
        }
        // The checker keeps one way's type, and empties the variable on the others.
        Ok(())
    }

    fn may_shorten(&self, variable: Variable<'a>, wanted: &Type<'a>) -> bool {
        let mut own = Vec::new();
        if let Some(ty) = &self.type_if_full(&self.state, variable) {
            self.variances_in(ty, Variance::Covariant, &mut own);
        }
        let is_lent = self.lends_from(&self.state, variable);
        for (&(region, variance), &other) in own.iter().zip(self.lifetimes_in(wanted).iter()) {
            if region != other && (is_lent || variance != Variance::Covariant) {
                return false;
            }
        }
        true
    }

    fn lends_from(&self, state: &State<'a>, variable: Variable<'a>) -> bool {
        let places = self.function.places();
        state
            .loans
            .iter()
            .any(|loan| places.root(loan.place) == variable)
    }

    fn is_ever_dropped(&self, variable: Variable<'a>) -> bool {
        for point in self.function.body().points() {
            let statement = self.function.statement(point);
            if let Statement::Drop(place, _) | Statement::Replace(place, ..) = statement
                && self.function.places().root(place) == variable
            {
                return true;
            }
        }
        false
    }

    /// At a loop's head, a variable keeps only the keys of its lifetimes that no turn has ended.
    pub(crate) fn retire_for_head(&mut self, head: &Join<'a>) -> Result<(), Unsupported> {
        for it in &self.state.variables.clone() {
            let variable = it.variable;
            if !head.has(variable) || head.has_value(variable) || self.is_in_local(variable) {
                continue;
            }
            let mut types = self.types_in_loop(variable);
            types.extend(self.type_if_full(&self.state, variable));
            if types.is_empty() {
                continue;
            }

            let (ty, mut kept) = (self.with_all_keys(variable, &types), Vec::new());
            for (position, region) in self.lifetimes_in(&ty).iter().enumerate() {
                if head.lifetime(variable, position).is_some() {
                    kept.extend_from_slice(&self.keys_in(*region));
                }
            }
            let ty = self.retire_ended(variable, &ty, &kept);
            self.convert(variable, &ty)?;
            self.rebind(&Binding { ty, ..*it });
        }
        Ok(())
    }

    pub(crate) fn retire_for_next_turn(&mut self, head: &State<'a>) -> Result<(), Unsupported> {
        for it in &head.variables {
            if let Some(wanted) = self.type_if_full(head, it.variable)
                && self.retired_count(&wanted) > 0
            {
                self.convert(it.variable, &wanted)?;
            }
        }
        Ok(())
    }

    /// Those that this loop gives the variable. They differ only if a loan is followed path by path.
    fn types_in_loop(&mut self, variable: Variable<'a>) -> Vec<Type<'a>> {
        let (whole, mut types) = (self.function.places().of(variable), Vec::new());
        let end = self.function.end_of(self.walk.point);
        for step in self.derivation.steps().iter().skip(self.walk.step_count) {
            if step.point().index() >= end.index() {
                break;
            }
            let lifetimes = match (step.rule(), self.function.statement(step.point())) {
                (Rule::Write(lifetimes), Statement::Write(place, _)) if place == whole =>
                    *lifetimes,
                (Rule::Shorten(other, lifetimes), _) if *other == variable => *lifetimes,
                _ => continue,
            };
            types.push(self.variable_type(variable, &self.regions(lifetimes)));
        }
        types
    }

    /// Each lifetime has the keys that it has in any of these types. A key is retired if it is in any.
    fn with_all_keys(&mut self, variable: Variable<'a>, types: &[Type<'a>]) -> Type<'a> {
        let (mut regions, mut ended): (Vec<Expr<'a>>, Vec<u32>) = (Vec::new(), Vec::new());
        for ty in types {
            let mut earlier = std::mem::take(&mut regions).into_iter();
            for region in &self.lifetimes_in(ty) {
                let mut keys = self.keys_in(earlier.next().unwrap_or(self.exprs.list(&[])));
                for mut key in self.keys_in(*region) {
                    if let Some(number) = self.retired_number(key) {
                        key = self.exprs.number(number);
                        ended.push(number);
                    }
                    if !keys.contains(&key) {
                        keys.push(key);
                    }
                }
                regions.push(self.exprs.list(&keys));
            }
        }
        let ty = self.variable_type(variable, &regions);
        self.with_retired(variable, &ty, &ended)
    }

    /// An empty variable needs no step, since the checker gives it any type.
    fn convert(&mut self, variable: Variable<'a>, wanted: &Type<'a>) -> Result<(), Unsupported> {
        self.retire_late(variable, wanted)?;
        if self.type_if_full(&self.state, variable).is_none() {
            return Ok(());
        }
        for key in &self.state.alive.clone() {
            let it = self.binding(variable);
            if let Some(number) = self.local_key(*key)
                && self.mentions(&it.ty, *key)
                && self.mentions(wanted, self.retired_key(variable, number))
            {
                self.retire(&it, number)?;
            }
        }

        let (own, regions) = (self.binding(variable).ty, self.lifetimes_in(wanted));
        if self.lifetimes_in(&own) != regions {
            self.shorten(variable, &regions);
        }
        Ok(())
    }

    /// The checker counts a variable that is only in memory as full, and another way may still lend from it.
    /// So it retires the keys that have ended, if that is all that keeps it from the wanted type.
    fn retire_late(
        &mut self,
        variable: Variable<'a>,
        wanted: &Type<'a>,
    ) -> Result<(), Unsupported> {
        let Some(it) = self.state.binding(variable).cloned() else {
            return Ok(());
        };
        if !self.may_be_full(&self.state, &it)
            || !self.is_outlived(&self.state, &it)
            || !self.row(&it.ty).entered.is_empty()
        {
            return Ok(());
        }

        let (all_retired, wanted) = (
            self.retire_ended(variable, &it.ty, &[]),
            self.retire_ended(variable, wanted, &[]),
        );
        let mut regions = self.lifetimes_in(&wanted).into_iter();
        for region in &self.lifetimes_in(&all_retired) {
            let keys = self.keys_in(regions.next().unwrap_or(self.exprs.list(&[])));
            if !self.keys_in(*region).iter().all(|key| keys.contains(key)) {
                return Ok(());
            }
        }

        for region in &self.lifetimes_in(&it.ty) {
            for key in &self.keys_in(*region) {
                let now = self.binding(variable);
                if let Some(number) = self.local_key(*key)
                    && !self.state.alive.contains(key)
                    && self.mentions(&now.ty, *key)
                {
                    self.retire(&now, number)?;
                }
            }
        }
        Ok(())
    }

    /// There is none unless some of the variable is surely there, or a flag may call for its drop.
    fn type_if_full(&self, state: &State<'a>, variable: Variable<'a>) -> Option<Type<'a>> {
        let it = state.binding(variable)?;
        if self.may_be_full(state, it) && !self.is_outlived(state, it) {
            Some(it.ty.clone())
        } else {
            None
        }
    }

    /// A reference in memory keeps its words once it is spent. Its ended lifetime begins again, which empties
    /// each variable that has it.
    pub(crate) fn empty_released(&mut self) {
        for it in &self.state.variables.clone() {
            if self.is_in_local(it.variable) {
                continue;
            }
            for region in &self.lifetimes_in(&it.ty) {
                for key in &self.keys_in(*region) {
                    if self.is_local_key(*key)
                        && !self.state.alive.contains(key)
                        && !self.is_in_a_locals_type(*key)
                    {
                        self.begin_lifetime(*key);
                        self.step("end_lifetime", &[*key]);
                        self.note_ended(*key);
                    }
                }
            }
        }
    }

    fn is_in_a_locals_type(&self, key: Expr<'a>) -> bool {
        self.state.variables.iter().any(|it| self.is_in_local(it.variable)
            && self.mentions(&it.ty, key))
    }

    fn may_be_full(&self, state: &State<'a>, it: &Binding<'a>) -> bool {
        let (places, clear, variable) = (
            self.function.places(),
            self.exprs.truth(false),
            it.variable,
        );
        it.has_value
            && (self.is_in_local(variable)
                || !state.maybe_moved.contains(&places.of(variable))
                || state.flags.iter().any(|flag| places.root(flag.0.place) == variable
                    && flag.1.term != clear))
    }

    /// Whether it is only in memory still: one of its lifetimes has ended, and it wasn't kept past that.
    fn is_outlived(&self, state: &State<'a>, it: &Binding<'a>) -> bool {
        if self.is_in_local(it.variable) {
            return false;
        }
        for region in &self.lifetimes_in(&it.ty) {
            for key in &self.keys_in(*region) {
                if self.is_local_key(*key) && !state.alive.contains(key) {
                    return true;
                }
            }
        }
        false
    }
}
