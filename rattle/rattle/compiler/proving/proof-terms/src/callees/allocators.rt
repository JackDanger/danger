// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions that `global_allocator!` writes. `alloc` proves each body, given two goals: the allocator's
//! method `always_returns`, and all its handles stand for `one_heap`.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::handles::{Callee, Rvalue, Statement};
use crate::terms::expr::Expr;
use crate::terms::instances::Type;
use crate::{Role, Unsupported};
use base::ItemId;
use goals::Library;
use statements::{early_lifetimes, order_of, stage_of, used_below};

const UNLIKE_THE_MACRO: &str =
    "a global allocator that `alloc`'s proof doesn't fit, as when `global_allocator!` didn't write it";

impl<'a> Builder<'a> {
    /// The lemma that proves the function, if it is one of them.
    pub(crate) fn allocator_lemma(&self) -> Option<&'static str> {
        match self.own.item().path().as_str() {
            "global::extern-allocate" => Some("allocates"),
            "global::extern-allocate_zeroed" => Some("allocates_zeroed"),
            "global::extern-reallocate" => Some("grows"),
            "global::extern-deallocate" => Some("deallocates"),
            _ => None,
        }
    }

    pub(crate) fn prove_allocator(&mut self, lemma: &str) -> Result<(), Unsupported> {
        let (x, function, summaries) = (self.exprs, self.planned, self.plan.summaries());
        let asked = summaries.asked_by(self.own.item().id());
        let (Some((id, ty)), Some((witness, method)), [held]) = (
            self.only_static(),
            self.only_method(),
            asked,
        ) else {
            return self.unsupported(UNLIKE_THE_MACRO);
        };
        let of_alloc = ItemId::root("alloc").child("alloc").child("Global");
        if self.plan.lent.contains(&id) || self.plan.items().find(of_alloc).is_none() {
            return self.unsupported(UNLIKE_THE_MACRO);
        }
        self.doubt = Some(UNLIKE_THE_MACRO);

        if !method.arguments.is_empty()
            || early_lifetimes(method.function.item()).contains(&true)
            || method.function.summary().is_unconfined
        {
            return self.unsupported("a global allocator that is generic or `unconfined`");
        }

        let needed = summaries.asked_by(method.function.item().id());
        let mut reached = used_below(summaries, needed);
        reached.extend_from_slice(needed);
        if reached.contains(held) {
            return self.unsupported(
                "a global allocator that calls `Global`, or needs a thread local that uses it",
            );
        }

        // No linked type is below `Held`, since its crate depends only on `core`.
        if reached.iter().any(|it| it.is_of_linked()) {
            return self.unsupported(
                "a global allocator that needs an `extern \"Rattle\"` type alive, or a thread local that uses one",
            );
        }

        let (mut stages, mut orders) = (Vec::new(), Vec::new());
        for local in needed {
            stages.push(self.import(&stage_of(local), &[]));
            orders.push(self.import(&order_of(held, local), &[]));
        }

        self.declare_subject(x.list(&[]));
        let (lends, arguments) = self.lending_static(id, &ty)?;

        let callee = [self.contract(method.function), self.generics_of(&method)];
        let returns = self.ask_always_returns(&method, &callee);
        let is_one = self.ask_one_heap(&witness);
        self.declare_goals();

        let own = [
            x.the("basics"),
            x.the("budget"),
            self.import(&function.cite(Library::Goals, "uses"), &[]),
            x.the("uses"),
            self.import(&function.cite(Library::Src, ""), &[]),
        ];
        let shown = [
            x.list(&stages),
            x.the("its_generics"),
            x.the("met"),
            x.nested(&orders, x.unit()),
            x.unit(),
            returns,
            x.refl(),
            is_one,
            self.of_allocators(lends, &arguments),
            x.refl(),
            x.refl(),
            x.refl(),
            x.function(&["address"], x.refl()),
        ];
        let proof = x.apply(x.apply(self.of_allocators(lemma, &own), &callee), &shown);
        let premises = [self.cite("written"), x.the("basics"), x.the("budget")];
        let entry = self.of_allocators("reading_entry", &premises);
        Ok(self.declare_with_entry(entry, self.of_allocators("any_ghosts", &[]), proof))
    }

    /// Reading the static takes an entry, which only has to have the function's uses.
    pub(crate) fn reading_subject(&mut self, own: Expr<'a>) -> Expr<'a> {
        let name = self.own_name("written");
        self.declare_as(name, Role::Abbreviation, self.exprs.library("Subject"), own);
        self.of_allocators("reading_subject", &[self.cite("written")])
    }

    fn only_static(&mut self) -> Option<(ItemId, Type<'a>)> {
        for point in self.function.body().points() {
            if let Statement::Assign(variable, Rvalue::BorrowStatic(id)) = self
                .function
                .statement(point)
            {
                return Some((id, self.variable_type(variable, &[])));
            }
        }
        None
    }

    fn only_method(&mut self) -> Option<(Type<'a>, Called<'a>)> {
        for point in self.function.body().points() {
            if let Statement::Call(_, callee, _) = self.function.statement(point)
                && let Callee::Method {
                    witness,
                    member,
                    ..
                } = self.function.callee(callee)
            {
                let witness = self.general_witness(witness, member);
                let method = self.method_of(&witness, member)?;
                return Some((witness, method));
            }
        }
        None
    }

    /// It has a default answer if the method keeps the default guarantees of `#[total]`, and its allowance has no abort.
    fn ask_always_returns(&mut self, method: &Called<'a>, callee: &[Expr<'a>]) -> Expr<'a> {
        let x = self.exprs;
        let claim = self.of_allocators("AlwaysReturns", callee);
        let answer = self.add_goal("always_returns", claim, None);

        let allowance = statements::allowance_of(method.function.summary());
        if self.is_total_by_default(method.function)
            && statements::Allowance::FallibleAllocations.includes(allowance)
        {
            let keeps_to = self.of_allocators("only_allocates", &[x.refl()]);
            let binders = [
                "declarations",
                "ghost",
                "this-call",
                "is_usual",
                "arguments",
            ];
            self.answer_by_default(x.function(&binders, x.pair(x.unit(), keeps_to)));
        }
        answer
    }

    fn ask_one_heap(&mut self, witness: &Type<'a>) -> Expr<'a> {
        let x = self.exprs;
        let claim = self.of_allocators("IsConstant", &[x.field(self.members(witness), "heap")]);
        let answer = self.add_goal("one_heap", claim, None);
        self.answer_by_default(x.constantly(x.constantly(x.refl())));
        answer
    }

    /// For the latest goal.
    fn answer_by_default(&mut self, mut answer: Expr<'a>) {
        if self.has_ghosts() {
            answer = self.exprs.function(&["ghosts"], answer);
        }
        if let Some(goal) = self.asked.goals.last_mut() {
            goal.by_default = Some(answer);
        }
    }

    fn of_allocators(&self, name: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        let module = statements::Library::Specs
            .path("alloc")
            .child("Lemmas")
            .child("Allocators");
        self.exprs
            .apply(self.exprs.global(&module, name), arguments)
    }
}
