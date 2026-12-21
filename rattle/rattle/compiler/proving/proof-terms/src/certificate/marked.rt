// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! That a type is `Send` or `Sync`, by the rule of each type in it.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Need;
use crate::certificate::markers::BOUNDED_ELSEWHERE;
use crate::terms::expr::Expr;
use crate::terms::forms::Form;
use crate::terms::instances::Type;
use crate::terms::refusals::Flaw;
use crate::walks::{Fold, Preorder, Visit};
use types::{Access, DataRef, Head, HeadRef};

const UNSENT_FUTURE: &str =
    "sending this future, which at an `await` may borrow from a value that isn't `Sync`, or hold a type that proofs can't send; if it awaits a bound's method, declare that as `-> impl Future + Send`";

/// A type, and whether it has to be `Sync` rather than `Send`.
#[derive(Drop)]
struct Wanted<'a>(bool, Type<'a>);

type Marking<'a> = Fold<Wanted<'a>, Expr<'a>, Expr<'a>>;

impl<'a> Builder<'a> {
    /// The logic's `HasMarker`.
    pub(crate) fn has_marker(
        &mut self,
        is_sync: bool,
        ty: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let marked = self.is_marked(is_sync, ty)?;
        Ok(self.exprs.field(marked, "has"))
    }

    /// The checker's `IsMarkedAs`.
    pub(crate) fn is_marked(
        &mut self,
        is_sync: bool,
        ty: &Type<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut fold) = (self.exprs, Fold::new());
        let mut visit = Visit::Enter(Wanted(is_sync, ty.clone()));
        let (mut has_future, mut lacks_bound) = (false, false);
        for _ in 0..self.plan.items().limits().max_goal_types() {
            visit = match visit {
                Visit::Enter(Wanted(is_sync, ty)) => {
                    has_future |=
                        matches!(ty.named, HeadRef::Named(it) if statements::is_future(it));
                    let need = Need::IsMarked(is_sync, ty.clone());
                    lacks_bound |= self.bound_elsewhere(&need).is_some();
                    match self.mark_of(&mut fold, is_sync, &ty) {
                        Err(_) if has_future => return self.unsupported(UNSENT_FUTURE),
                        Err(_) if lacks_bound => return self.unsupported(BOUNDED_ELSEWHERE),
                        next => next?,
                    }
                }
                Visit::Leave(rule, each) => fold.value(x.apply(rule, &[x.nested(&each, x.unit())])),
                Visit::Done(proof) => return Ok(proof),
            };
        }
        self.unsupported(
            "a `Send` or `Sync` bound on a type that is too large for `--search-depth`",
        )
    }

    fn mark_of(
        &mut self,
        fold: &mut Marking<'a>,
        is_sync: bool,
        ty: &Type<'a>,
    ) -> Result<Visit<Wanted<'a>, Expr<'a>, Expr<'a>>, Unsupported> {
        let (x, givens) = (self.exprs, self.own_givens());
        if let Some(proof) = self.assumed_marker(is_sync, ty) {
            return Ok(fold.value(proof));
        }
        if !is_sync
            && let Some(proof) = self.assumed_marker(true, ty)
        {
            return Ok(fold.value(x.call("marked_as_sync", &[givens, proof])));
        }
        if let Some(proof) = self.marked_elsewhere(is_sync, ty) {
            return Ok(fold.value(x.value(&[("has", x.field(proof, "has"))])));
        }

        let marker = x.library(if is_sync {
            "the_sync_marker"
        } else {
            "the_send_marker"
        });
        let rule = x.call(
            "marked_by_rule",
            &[self.givens_about(ty), marker, self.type_name(ty), x.refl()],
        );
        if let Form::Dyn(_) = ty.form()
            && !self.may_lack_marker(is_sync, ty)
        {
            let listed = x.call("marked_as_listed", &[givens, x.refl()]);
            return Ok(fold.value(x.apply(rule, &[x.pair(listed, x.unit())])));
        }
        Ok(fold.after(self.asked_by_rule(is_sync, ty)?, rule))
    }

    fn assumed_marker(&mut self, is_sync: bool, ty: &Type<'a>) -> Option<Expr<'a>> {
        if let Some(proof) = self.asked_by_own_rule(is_sync, ty) {
            return Some(proof);
        }

        let (x, givens, need) = (
            self.exprs,
            self.own_givens(),
            Need::IsMarked(is_sync, ty.clone()),
        );
        let position = self.position_of_need(&need)?;
        Some(match &self.own_instance(position, &need) {
            Some(lifetimes) => x.call(
                "assumed_marked_at",
                &[givens, position, x.list(lifetimes), x.refl()],
            ),
            None => x.call("assumed_marked", &[givens, position, x.refl()]),
        })
    }

    /// By a bound at other lifetimes. The marks are the same, unless an associated type takes a lifetime.
    fn marked_elsewhere(&mut self, is_sync: bool, ty: &Type<'a>) -> Option<Expr<'a>> {
        let mut parts = Preorder::of(ty);
        while let Some(part) = parts.next() {
            if matches!(part.head, Head::Part(_)) && !self.lifetimes_in(part).is_empty() {
                return None;
            }
            parts.enter(&part.parts);
        }

        let (x, givens) = (self.exprs, self.own_givens());
        if let Some(position) = self.bound_elsewhere(&Need::IsMarked(is_sync, ty.clone())) {
            return Some(x.call("assumed_marked", &[givens, position, x.refl()]));
        }
        let position = self.bound_elsewhere(&Need::IsMarked(true, ty.clone()))?;
        let synced = x.call("assumed_marked", &[givens, position, x.refl()]);
        Some(x.call("marked_as_sync", &[givens, synced]))
    }

    /// In the order that the type's rule has them.
    fn asked_by_rule(
        &mut self,
        is_sync: bool,
        ty: &Type<'a>,
    ) -> Result<Vec<Wanted<'a>>, Unsupported> {
        Ok(match ty.form() {
            Form::Reference(access, it) => vec![Wanted(
                is_sync || *access == Access::Shared,
                it.target.clone()
            )],
            Form::Slice { is_mut, elements } =>
                vec![Wanted(is_sync || !*is_mut, elements.target.clone())],
            Form::Array { element, .. } => vec![Wanted(is_sync, element.clone())],
            Form::Function { .. } => Vec::new(),
            _
                if matches!(ty.head, Head::Scalar(_) | Head::Never)
                    || self.pointer_scalar(ty).is_some() => Vec::new(),
            _ if ty.head == Head::Tuple => {
                let mut each = Vec::new();
                for part in &ty.parts {
                    each.push(Wanted(is_sync, part.clone()));
                }
                each
            }
            _
                if let HeadRef::Named(data) = ty.named
                    && let Some(asks) = &statements::marker_asks(
                        self.plan.summaries(),
                        data,
                        is_sync,
                    ) => {
                let all = self.asked_types(data, ty)?;
                let mut each = Vec::new();
                for (index, needs_sync) in asks {
                    let part = self.found(all.get(*index).cloned(), Flaw::NoArgument)?;
                    each.push(Wanted(*needs_sync, part));
                }
                each
            }
            _ => {
                return self.unsupported("a `Send` or `Sync` bound that no contract or impl gives");
            }
        })
    }

    /// Those that a named type's rule counts through.
    fn asked_types(
        &mut self,
        data: DataRef<'a>,
        ty: &Type<'a>,
    ) -> Result<Vec<Type<'a>>, Unsupported> {
        if statements::is_opaque(self.plan.items(), data.id()) {
            return self.future_types(data, &ty.parts);
        }

        let mut all = ty.parts.clone();
        for part in &self.seen(data).inner_parts() {
            let witness = self.found(all.get(part.owner).cloned(), Flaw::NoArgument)?;
            let inner = self.inner_part_of(ty, &witness, part);
            all.push(self.normalized_part(&inner));
        }
        Ok(all)
    }
}
