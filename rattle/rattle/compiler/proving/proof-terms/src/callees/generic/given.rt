// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a generic member is given: its arguments' methods, with no promises.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Need;
use crate::callees::generic::{GivenTo, Weakened};
use crate::callees::higher_ranked::Ranked;
use crate::callees::pointer_methods::as_closure;
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::items::Member;
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use base::ItemPath;
use types::{FunctionRef, LangItem, OwnerRef, ParameterRef};

impl<'a> Builder<'a> {
    /// A proof of one of the function's own constraints, and then what its arguments have to meet.
    pub(crate) fn show_with_given(
        &mut self,
        own: Expr<'a>,
        to: GivenTo,
        given: &[(Need<'a>, Span<'a>)],
        ranked: &[Option<Ranked<'a>>],
        are_exact: &[bool],
    ) -> Showing<'a> {
        let mut goals = Vec::new();
        for (index, (need, span)) in given.iter().enumerate() {
            goals.push(match (ranked.get(index), need) {
                (Some(Some(it)), _) => Goal::Ranked(it.as_given(to), *span),
                (_, Need::Method(witness, member)) if matches!(are_exact.get(index), Some(true)) =>
                    Goal::GivenExact(witness.clone(), *member, *span),
                _ => Goal::Given(need.clone(), *span, to),
            });
        }
        Ok(Next::After(goals, Then::WithGiven(own)))
    }

    /// A generic member asks for its arguments' methods with no promises.
    pub(crate) fn show_given(
        &mut self,
        need: &Need<'a>,
        span: Span<'a>,
        to: GivenTo,
    ) -> Showing<'a> {
        match need {
            Need::Method(witness, member) => self.show_given_method(witness, *member, span, to),
            Need::GenericMethod(witness, member) => self.show_unmarked(witness, *member, span),
            Need::TypeLives(_) => self.show_relaxed(need, span),
            _ if to == GivenTo::Family && span != Span::TheCall => self.show_relaxed(need, span),
            _ => self.show_need(need),
        }
    }

    /// Weakening keeps a method's bounds between lifetimes, so those change first.
    fn show_given_method(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        span: Span<'a>,
        to: GivenTo,
    ) -> Showing<'a> {
        let (given, own) = (
            self.assumed_by_bound(witness, member)?,
            self.assumed_by_code(witness, member)?,
        );
        let Some(rule) = self.by_implied(member, &given, &own)? else {
            return self.show_weakened(witness, member, &[], span, to, false);
        };
        let need = Need::Method(witness.clone(), self.assuming(member, &own));
        Ok(Next::After(vec![Goal::Given(need, span, to)], Then::Apply(rule)))
    }

    /// A generic method is given another only as one that may run forever.
    fn show_unmarked(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        span: Span<'a>,
    ) -> Showing<'a> {
        let (x, need) = (self.exprs, Need::GenericMethod(witness.clone(), member));
        let ensured = self.ensured_when_given(witness, member)?;
        let allowed = self.allowed_when_given(witness, member.declared);
        let serves = self.without_marks(ensured, allowed);
        let Some((position, constraint)) = self.own_constraint(&need) else {
            return self.show_by_impl(witness, member, span, serves, None);
        };
        let own = self.show_own(position, &constraint, span)?;
        let unmarked = x.call(
            "own_unmarked",
            &[
                position,
                x.refl(),
                x.refl(),
                x.constantly(x.constantly(serves)),
                own,
            ],
        );
        Ok(Next::Shown(self.generic_by_implied(witness, member, unmarked)?))
    }

    /// From `allowed`, that a generic method does only what its bound's member says, or its own bounds do.
    fn allowed_when_given(&mut self, witness: &Type<'a>, method: FunctionRef<'a>) -> Expr<'a> {
        let x = self.exprs;
        if !statements::is_counted(self.plan.summaries(), method) {
            return x.unit();
        }
        if !has_own_bounds(method) {
            return x.the("allowed");
        }
        let field = format!("{}-allows", method.item().name());
        let member = x.field(self.members(witness), &field);
        let lemma = self.import(&statements::logic("does_as_given"), &[]);
        x.apply(lemma, &[member, x.the("allowed")])
    }

    /// From `ensured`, a generic method's clause at the members with which its bound is given. If those are
    /// the defaults, either the clause is empty there, or its trait has a law `METHOD_weakens`.
    fn ensured_when_given(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, method) = (self.exprs, self.callable(member.declared)?);
        let mut ensured = x.the("ensured");
        let OwnerRef::Trait(of, _) = member.declared.owner() else {
            return Ok(ensured);
        };
        if statements::has_picked_ghosts(of) || !method.summary().has_ensures {
            return Ok(ensured);
        }
        if self.is_empty_by_default(of, method.summary()) {
            return Ok(x.lifted(x.unit()));
        }

        let law = format!("{}_weakens", method.item().name());
        if let Some(summary) = self.plan.summary(of.id())
            && summary
                .ghosts
                .iter()
                .any(|it| it.name.as_str() == law.as_str())
        {
            if self.is_raised(method, "ensures") {
                ensured = x.field(ensured, "lower");
            }
            let weaker = x.call(
                "by_weakening_law",
                &[x.field(self.members(witness), &law), ensured],
            );
            ensured = self.at_level(method, "ensures", weaker);
        }
        Ok(ensured)
    }

    pub(crate) fn show_weakened(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        fixed: &[Expr<'a>],
        span: Span<'a>,
        to: GivenTo,
        is_exact: bool,
    ) -> Showing<'a> {
        let x = self.exprs;
        if let Some(method) = &self.method_of(witness, member)
            && self.is_in_cycle(method)
        {
            return self.unsupported("passing a generic member an impl that calls back");
        }

        let (need, mut first) = (Need::Method(witness.clone(), member), Vec::new());
        let is_of_family = self.position_of_need(&need).is_none()
            && self.root_of(witness).is_some();
        let mut strong = if is_of_family {
            let (goal, method) = self.method_of_family(witness, member, span)?;
            // It is shown only for its checks.
            first.push(goal);
            x.call("callable_of_family", &[method.law, method.picked])
        } else {
            self.callable_of(witness, member)?
        };
        if !fixed.is_empty() {
            let own = x.number(count(member.late_count()));
            strong = x.call(
                "with_fewer_lifetimes",
                &[strong, own, self.fixing(member, fixed)],
            );
        }
        Ok(Next::After(
            first,
            Then::Weaken(Weakened {
                witness: witness.clone(),
                member,
                fixed: fixed.to_vec(),
                span,
                strong,
                to,
                is_exact,
            }),
        ))
    }

    /// The logic's `Callable`, for one of the function's own bounds or an impl.
    pub(crate) fn callable_of(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let need = Need::Method(witness.clone(), member);
        if let Some(position) = self.position_of_need(&need)
            && !self.is_restated(witness, member)
        {
            return Ok(self.own_callable(position, &need));
        }
        if let Some(pointer) = &as_closure(witness) {
            return Ok(self.pointer_code(pointer, member, self.picked_for_pointer(pointer)));
        }
        let Some(method) = self.method_of(witness, member) else {
            return self.unsupported("a bound whose method is built in");
        };
        self.declared_callable(&method, member)
    }

    /// What a supplied method of `Clone` ensures, where clones are only known to be equal, or not at all.
    fn cloned_in_bulk(&self, method: &Weakened<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, item) = (self.exprs, method.member.declared.item());
        let lemmas = ItemPath::root("Rattle")
            .child(item.krate())
            .child("specs")
            .child("Lemmas")
            .child("Traits")
            .child("Hidden");
        let ensured = x.field(x.the("ensured"), "lower");
        if method.is_exact {
            let lemma = x.global(&lemmas, &format!("{}_equal", item.name()));
            return Ok(x.apply(lemma, &[self.law_of_equal_clones(&method.witness)?, ensured]));
        }
        let lemma = x.global(&lemmas, &format!("{}_weakened", item.name()));
        Ok(x.apply(lemma, &[ensured]))
    }

    pub(crate) fn weaken(&mut self, method: &Weakened<'a>) -> Showing<'a> {
        let x = self.exprs;
        let declared = method.member.declared;
        let (lang, empty) = match declared.owner() {
            OwnerRef::Trait(of, _) => (
                of.item().lang(),
                self.plan
                    .summary(declared.id())
                    .and_then(|it| self.ensured_by_defaults(of, it)),
            ),
            _ => (None, None),
        };
        let (required, ensured) = match lang {
            _ if declared.is_drop_test() => (x.the("required"), x.library("shows_nothing")),
            Some(LangItem::Drop) => (x.the("required"), x.lifted(x.unit())),
            Some(LangItem::Fn | LangItem::FnMut | LangItem::FnOnce | LangItem::DynFnOnce) => (
                x.lifted(self.always_allowed(&method.witness)?),
                x.lifted(x.unit()),
            ),
            Some(LangItem::Clone) if declared.is_supplied() => (
                x.the("required"),
                x.lifted(self.cloned_in_bulk(method)?),
            ),
            _ if method.is_exact => (
                x.the("required"),
                self.equal_clone(&method.witness, self.callable(declared)?)?,
            ),
            _ if let Some(proof) = empty => (x.the("required"), x.lifted(proof)),
            _ => (x.the("required"), x.the("ensured")),
        };
        let to = if declared.is_supplied() {
            GivenTo::Method
        } else {
            method.to
        };
        let (ends, allowed) = match to {
            GivenTo::Method => (
                x.the("ends"),
                x.function(&["operation", "can-be-banned", "allowed"], x.the("allowed")),
            ),
            GivenTo::Family => (
                x.call("from_never", &[x.the("ends")]),
                self.anything_allowed(),
            ),
        };
        let follows = x.value(&[
            ("requires", required),
            ("ensures", x.function(&["returned", "ensured"], ensured)),
            ("is_total", x.function(&["ends"], ends)),
            ("allowed", allowed),
        ]);

        let rule = x.call(
            "promising_less",
            &[
                method.strong,
                x.refl(),
                x.unit(),
                x.function(&["ghost"], x.the("ghost")),
                x.refl(),
                x.function(&["ghost", "this", "passed", "required"], follows),
            ],
        );
        let goal = Goal::Fixed(
            method.witness.clone(),
            method.member,
            method.fixed.clone(),
            method.span,
        );
        Ok(Next::After(vec![goal], Then::PromisingLess(rule)))
    }
}

fn has_own_bounds(method: FunctionRef<'_>) -> bool {
    let inherited = method.item().generics().inherited() as usize;
    for parameter in method.item().parameters().iter().skip(inherited) {
        if matches!(parameter, ParameterRef::Witness(bound) if !bound.of.get().is_marker()) {
            return true;
        }
    }
    false
}
