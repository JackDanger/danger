// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The hidden lifetime of a trait whose methods lend from `self`, which `statements` explains.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::calls::lifetime_bounds;
use crate::certificate::entry::Bound;
use crate::handles::Operand;
use crate::terms::expr::{Expr, Node, count, plus};
use borrowck::Atom;
use statements::{Constraint, Region, Sort, Terms, constraints_of};
use types::{Head, Lifetime, Outlives, Variance};

impl<'a> Builder<'a> {
    /// Their keys follow the lifetime parameters', in the order of the function's constraints.
    pub(crate) fn note_hidden_slots(&mut self) {
        let (mut terms, mut hidden) = (self.terms(), Vec::new());
        for slot in terms.scope.slots() {
            if slot.sort == Sort::HiddenLifetime && !terms.scope.is_forgotten(slot.index) {
                hidden.push(slot.index);
            }
        }
        for constraint in &self
            .tried(constraints_of(&mut self.terms()))
            .unwrap_or(Vec::new())
        {
            if let Constraint::TypeLives(it, None) = constraint
                && it.slot.sort == Sort::Type
            {
                hidden.push(it.slot.index);
            } else if let Ok(Some(slot)) = self.stated(terms.family_with_token(constraint))
                && self.declared_span(&mut terms, constraint).is_none()
            {
                hidden.push(slot);
            }
        }
        self.hidden_slots = hidden;
        self.has_bounds_key = !self.is_async() && self.may_pass_on_a_bound();
    }

    /// Those of each `T: 'a`, so that `T` outlives any lifetime that stays in the call.
    fn add_outlived_keys(&self, keys: &mut Vec<Expr<'a>>) {
        let dangling = self.dangling_parameters();
        for outlives in self.own.item().get().generics().outlives() {
            if let Outlives::Type(_, Lifetime::Declared(index)) = *outlives
                && !self.is_async()
                && !dangling.iter().any(|it| it.0 == index)
            {
                let key = self.key(Some(Atom::Parameter(index)));
                if key != self.key(None) && !keys.contains(&key) {
                    keys.push(key);
                }
            }
        }
    }

    pub(crate) fn hidden_key(&self, slot: usize) -> Option<u32> {
        let offset = self.hidden_slots.iter().position(|it| *it == slot)?;
        let lasting = self
            .is_early
            .len()
            .saturating_sub(self.dangling_parameters().len());
        Some(plus(plus(count(lasting), count(offset)), 1))
    }

    /// The keys that a lifetime which stays in the call ends with.
    pub(crate) fn add_call_keys(&self, keys: &mut Vec<Expr<'a>>) {
        for slot in &self.hidden_slots {
            if self
                .own_scope
                .scope
                .slots()
                .get(*slot)
                .is_some_and(|it| it.sort == Sort::HiddenLifetime)
            {
                keys.push(self.exprs.number(self.hidden_key(*slot).unwrap_or(0)));
            }
        }
        self.add_outlived_keys(keys);
        if self.has_shortened {
            for index in 0..count(self.is_early.len()) {
                let key = self.key(Some(Atom::Parameter(index)));
                if key != self.key(None)
                    && !keys.contains(&key)
                    && !self.dangling_parameters().iter().any(|it| it.0 == index)
                {
                    keys.push(key);
                }
            }
        }
    }

    /// Those of them that a lifetime can have and still outlive each of these keys. It needs none
    /// that outlives `'static`.
    pub(crate) fn add_keys_outliving(&self, reached: &[Expr<'a>], keys: &mut Vec<Expr<'a>>) {
        let mut of_call = Vec::new();
        self.add_call_keys(&mut of_call);
        for key in &of_call {
            if !keys.contains(key)
                && !self.is_implied_key(self.key(None), *key)
                && self.outlives_each(reached, *key)
            {
                keys.push(*key);
            }
        }
    }

    fn outlives_each(&self, shorter: &[Expr<'a>], longer: Expr<'a>) -> bool {
        for key in shorter {
            if !self.is_implied_key(*key, longer) {
                return false;
            }
        }
        true
    }

    pub(crate) fn is_implied_key(&self, shorter: Expr<'a>, longer: Expr<'a>) -> bool {
        shorter == longer
            || self
                .implied_keys
                .iter()
                .any(|it| it.0 == shorter && it.1 == longer)
    }

    /// What its signature's bounds on hidden lifetimes give. They come after `first` others.
    pub(crate) fn own_hidden_bounds(&self, first: usize) -> Vec<Bound<'a>> {
        let (x, mut terms, mut bounds) = (self.exprs, self.terms(), Vec::new());
        let own = terms.scope.own();
        let stated = self
            .tried(terms.type_bounds(self.own.declared, &own))
            .unwrap_or(Vec::new());

        for (offset, (shorter, longer)) in stated.iter().enumerate() {
            let position = x.number(count(first.saturating_add(offset)));
            bounds.push(Bound {
                keys: (self.key_of(&terms, *shorter), self.key_of(&terms, *longer)),
                proof: x.call("outlives_at", &[x.the("entry"), position]),
            });
        }
        bounds
    }

    /// A `dyn` has to outlive each region that its method lends for.
    pub(crate) fn check_lent_by_dyn(
        &self,
        lent: &[Expr<'a>],
        during: Expr<'a>,
    ) -> Result<(), Unsupported> {
        for region in lent {
            for key in &self.keys_in(during) {
                if !self.ends_with(*region, *key)? {
                    return self.unsupported(
                        "a result that needs a bound between lifetimes which its trait doesn't have",
                    );
                }
            }
        }
        Ok(())
    }

    /// What its constraints give, for a method.
    pub(crate) fn impl_bounds(&self) -> Result<Vec<Bound<'a>>, Unsupported> {
        let (x, mut terms, mut bounds) = (self.exprs, self.own_scope.clone(), Vec::new());
        for (position, constraint) in self.stated(constraints_of(&mut terms))?.iter().enumerate() {
            if let Constraint::OutlivedBy(shorter, longer) = constraint
                && !is_ignored(&terms, *shorter)
                && !is_ignored(&terms, *longer)
            {
                bounds.push(Bound {
                    keys: (self.key_of(&terms, *shorter), self.key_of(&terms, *longer)),
                    proof: x.call(
                        "outlives_by",
                        &[x.the("entry"), x.number(count(position)), x.refl()],
                    ),
                });
            }
        }
        Ok(bounds)
    }

    pub(crate) fn ignores_any(&self, regions: &[Region]) -> bool {
        regions.iter().any(|it| is_ignored(&self.own_scope, *it))
    }

    pub(crate) fn ends_with(&self, region: Expr<'a>, key: Expr<'a>) -> Result<bool, Unsupported> {
        let (x, keys, bounds) = (self.exprs, self.keys_in(region), self.own_bounds()?);
        Ok(
            keys.contains(&key)
                || bounds.iter().any(|it| {
                    x.number(it.keys.1) == key
                        && (it.keys.0 == 0 || keys.contains(&x.number(it.keys.0)))
                }),
        )
    }

    /// The borrow checker assumes every bound that a signature implies, but a method's contract has only
    /// its trait's. So it may lack one that a callee assumes.
    pub(crate) fn check_related(
        &self,
        called: &Called<'a>,
        regions: &[Expr<'a>],
    ) -> Result<(), Unsupported> {
        for (shorter, longer) in lifetime_bounds(called.function) {
            self.check_outlived(
                self.region_given(called, regions, shorter),
                self.region_given(called, regions, longer),
            )?;
        }
        Ok(())
    }

    /// The same for two regions.
    pub(crate) fn check_outlived(
        &self,
        shorter: Expr<'a>,
        longer: Expr<'a>,
    ) -> Result<(), Unsupported> {
        for key in &self.keys_in(longer) {
            if !self.is_local_key(*key) && !self.ends_with(shorter, *key)? {
                return self.unsupported(
                    "a call that needs a bound between lifetimes which the caller's trait doesn't have; write the bound in the trait",
                );
            }
        }
        Ok(())
    }

    fn region_given(&self, called: &Called<'a>, regions: &[Expr<'a>], declared: u32) -> Expr<'a> {
        if let Node::Number(position) = self.exprs.node(self.position_given(called, declared))
            && let Some(index) = position.checked_sub(1)
            && let Some(region) = regions.get(index as usize)
        {
            return *region;
        }
        self.exprs.list(&[])
    }

    /// The same for one that its result needs.
    pub(crate) fn check_returned(&mut self, operand: Operand<'a>) -> Result<(), Unsupported> {
        let (Operand::Copy(variable) | Operand::Move(variable)) = operand else {
            return Ok(());
        };
        let (result, mut variances) = (self.own_result()?, Vec::new());
        self.variances_in(&result, Variance::Covariant, &mut variances);
        let returned = self.binding(variable);
        let (found, wanted) = (self.lifetimes_in(&returned.ty), self.lifetimes_in(&result));

        if matches!(result.head, Head::Function { .. }) && found != wanted {
            return self.unsupported("a lifetime that varies inside a function's type");
        }
        for position in 0..variances.len() {
            if let Some((_, Variance::Covariant)) = variances.get(position)
                && let (Some(own), Some(region)) = (found.get(position), wanted.get(position))
            {
                for key in &self.keys_in(*own) {
                    if !self.is_local_key(*key) && !self.ends_with(*region, *key)? {
                        return self.unsupported(
                            "a result that needs a bound between lifetimes which its trait doesn't have",
                        );
                    }
                }
            }
        }
        Ok(())
    }
}

/// The key of a lifetime that a closure ignores stands for `'static`, of which its bounds say nothing.
fn is_ignored(terms: &Terms<'_>, region: Region) -> bool {
    let Region::Slot(index) = region else {
        return false;
    };
    let slot = terms.scope.slots().get(index);
    slot.is_some_and(|it| terms.lasting_region(it) == Region::Static)
}
