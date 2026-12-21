// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Why a bound fails. Only messages depend on this, and it sets none of the caller's unknowns.

ghost { from Rattle.traits.specs.Solving use Continues, IsReady };
ghost { from Rattle.types.specs.Known use IsTrait };
ghost { from Rattle.types.specs.Ranges use HasGoal, HasGoals };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use super::{Found, Progress, Solver};
use crate::bounds::{as_bound, open, with_fresh_unknowns};
use crate::impls::is_fallback;
use base::{ItemId, SmallVec};
use types::proved::Inference;
use types::{Goal, Head, LangItem, Ty, UnknownKind};

impl<'a> Solver<'a> {
    /// The innermost bound that this one needs and that fails.
    pub fn cause(&self, inference: &mut Inference, bound: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table bound }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let mut innermost = self.failed_condition(inference, bound)?;
        for _ in 0..self.items().limits().search_depth() {
            let Some(inner) = self.failed_condition(inference, innermost) else {
                return Some(innermost);
            };
            innermost = inner;
        }
        None
    }

    /// The bound that a type has the trait at any arguments, if that has a cause.
    pub fn near_miss(&self, inference: &mut Inference, trait_id: ItemId, ty: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let mut arguments = SmallVec::new();
        arguments.push(ty);
        let count = self.items().known(trait_id).generics().parameters().len();
        while arguments.len() < count.saturating_sub(1) {
            arguments.push(inference.fresh(UnknownKind::Any));
        }

        let bound = inference.make(
            Head::Bound {
                trait_id,
                binds: 0,
                has_self: true,
            },
            &[],
            arguments.as_slice(),
        );
        self.cause(inference, bound)?;
        Some(bound)
    }

    fn failed_condition(&self, inference: &mut Inference, asked: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table asked }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        if inference.is_too_large(asked, self.items().limits()) {
            return None;
        }
        let copy = with_fresh_unknowns(inference, asked);
        let bound = open(inference, copy);
        let (trait_id, subject) = as_bound(inference, bound)?;
        let (witness, mut goals) = (inference.fresh(UnknownKind::Any), Vec::new());
        let finding = self.find_or_confirm(None, inference, bound, witness, &mut goals);
        match self.finish_finding(inference, finding, &mut goals) {
            Found::Nothing => self.failed_field(inference, trait_id, subject),
            Found::Witness(found) if !self.is_last_resort(inference.head(found)) =>
                self.first_failed(inference, &goals),
            _ => None,
        }
    }

    /// That a type isn't `Copy` doesn't explain why it isn't `Clone` or `Drop`, and so on.
    fn is_last_resort(&self, witness: Head) -> bool {
        match witness {
            Head::BuiltIn(id) => self.items().lang(LangItem::Drop) == Some(id),
            Head::Impl(id) if let Some(item) = self.items().find(id) => is_fallback(item)
                && !matches!(
                        item.lang(),
                        Some(LangItem::IntoByFrom | LangItem::BoxFromError)
                    ),
            _ => false,
        }
    }

    fn first_failed(&self, inference: &mut Inference, goals: &[Goal]) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { HasGoals inference.old.table goals.now }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        for &goal in goals {
            if let Some(bound) = self.solve_unless_failed(inference, goal) {
                return Some(bound);
            }
        }
        None
    }

    /// Gives the goal's bound if that fails. Otherwise later goals may need the types that it decides.
    fn solve_unless_failed(&self, inference: &mut Inference, goal: Goal) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { HasGoal inference.old.table goal }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        if let Goal::Holds { bound, .. } = goal
            && self.attempt(inference, bound) == Progress::Failed
        {
            return Some(bound);
        }
        self.solve(inference, goal, &mut Vec::new());
        None
    }

    /// For `Send`, `Sync` or `Unpin`, and a type of the item's own crate.
    fn failed_field(&self, inference: &mut Inference, trait_id: ItemId, ty: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        requires is_trait { IsTrait self.now.items.now trait_id }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasAny inference.new.table result }
    {
        let items = self.items();
        let (Head::Named(id), children) = inference.node(ty) else {
            return None;
        };
        if !self.goes_by_fields(trait_id) || items.known(id).krate() != self.item().krate() {
            return None;
        }

        let (table, arguments) = (items.known(id).table(), SmallVec::from_slice(children));
        let variants = items.known_definition(id).variants();
        for variant in 0..variants.len() {
            let fields = variants[variant].fields();
            for field in 0..fields.len() {
                // A field that holds the type again fails only because the type does.
                if table.contains_at(fields[field].ty(), Head::Named(id)) {
                    continue;
                }
                let held = inference.instantiate(
                    table,
                    fields[field].ty(),
                    arguments.as_slice(),
                    &mut Vec::new(),
                );
                let bound = inference.bound(self.items(), trait_id, &[held]);
                if self.attempt(inference, bound) == Progress::Failed {
                    return Some(bound);
                }
            }
        }
        None
    }
}
