// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The arguments that a generic member's caller picks, while an impl is shown to have that member.

use crate::builder::Builder;
use crate::callees::generic::Picking;
use crate::terms::expr::{Binder, Expr, Node, count, plus};
use crate::terms::instances::Type;
use statements::Terms;
use types::ItemRef;

impl<'a> Builder<'a> {
    pub(crate) fn picked_scope(&self) -> Terms<'a> {
        let mut scope = match self.calling.picking.last() {
            Some(innermost) => innermost.scope.clone(),
            None => self.own_scope.clone(),
        };
        scope.shares_parts = !self.keeps_numbers;
        scope
    }

    fn next_picking(&self, member: ItemRef<'a>, witness: &Type<'a>) -> Picking<'a> {
        let (mut scope, mut variables) = (self.picked_scope(), self.first_variables());
        if let Ok(value) = self.evaluate(&mut scope, witness, &mut variables)
            && let Some((_, at)) = self.tried(scope.scope.bound_of(&value))
        {
            self.tried(scope.pick(member, at));
        }
        Picking {
            member,
            witness: witness.clone(),
            scope,
            lifetimes: statements::take_from(&mut variables, self.own_variables().len()),
        }
    }

    /// After the function's own scope has changed.
    pub(crate) fn pick_again(&mut self) {
        let all = std::mem::replace(&mut self.calling.picking, Vec::new());
        for it in &all {
            let again = self.next_picking(it.member, &it.witness);
            self.calling.picking.push(again);
        }
    }

    pub(crate) fn picked_count(&self) -> u32 {
        let mut all = 0;
        for it in &self.calling.picking {
            let (items, generics) = (self.plan.items(), it.member.generics());
            all = plus(
                all,
                count(match items.as_family(it.member.id()) {
                    Some(family) => family.parameters().len(),
                    None => generics
                        .parameters()
                        .len()
                        .saturating_sub(generics.inherited() as usize),
                }),
            );
        }
        all
    }

    /// Gives the variable for the logic's `Picked`, and the member's own arguments.
    pub(crate) fn begin_picking(
        &mut self,
        member: ItemRef<'a>,
        witness: &Type<'a>,
    ) -> (Binder<'a>, Vec<Type<'a>>) {
        let first = self.itself().arguments.len();
        let picking = self.next_picking(member, witness);
        self.calling.picking.push(picking);
        (
            self.exprs
                .common(&statements::picked_variable(self.calling.picking.len())),
            statements::take_from(&mut self.itself().arguments, first),
        )
    }

    fn picked_lifetime(&self, depth: usize, position: usize) -> Expr<'a> {
        let x = self.exprs;
        let picked = x.bound(x.common(&statements::picked_variable(depth)));
        x.apply(x.field(picked, "lifetimes"), &[x.number(count(position))])
    }

    /// Whether it is one of those, or the one that a picked bound has in place of its type's.
    pub(crate) fn is_picked_later(&self, lifetime: Expr<'a>) -> bool {
        let Node::Apply(all, _) = self.exprs.node(lifetime) else {
            return false;
        };
        for depth in 1..=self.calling.picking.len() {
            if matches!(self.exprs.node(self.picked_lifetime(depth, 0)), Node::Apply(it, _) if it == all)
            {
                return true;
            }
        }
        false
    }

    /// The checker can't test a bound on a lifetime that only a later call picks.
    pub(crate) fn check_not_picked(&self, lifetime: Expr<'a>) {
        let mut picked = Vec::new();
        self.add_picked_lifetimes(&mut picked);
        if picked.contains(&lifetime) {
            self.refuse(
                "passing a generic impl whose method has `T: 'a` for its own `'a` and the impl's `T`",
            );
        }
    }

    /// Those of every open picking, which follow the function's own.
    pub(crate) fn add_picked_lifetimes(&self, lifetimes: &mut Vec<Expr<'a>>) {
        for (earlier, picking) in self.calling.picking.iter().enumerate() {
            for position in 0..statements::picked_lifetimes(picking.member).len() {
                lifetimes.push(self.picked_lifetime(earlier.saturating_add(1), position));
            }
        }
    }

    /// Gives a method the innermost picking's.
    pub(super) fn put_picked_lifetimes(&self, method: ItemRef<'_>, lifetimes: &mut Vec<Expr<'a>>) {
        for (position, &index) in statements::picked_lifetimes(method).iter().enumerate() {
            let picked = self.picked_lifetime(self.calling.picking.len(), position);
            if index < lifetimes.len() {
                lifetimes[index] = picked;
            }
        }
    }
}
