// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The functions that `thread_local!` writes to reach a `ThreadLocal`. `library/access` proves their bodies, given
//! that the value may be dropped when the thread ends. That is the goal `drop_at_exit`.

use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::handles::{Callee, Rvalue, Statement};
use crate::terms::expr::{Expr, Node};
use crate::terms::instances::Type;
use crate::{Role, Unsupported};
use goals::{Library, access_module};
use types::{FullName, LangItem};

impl<'a> Builder<'a> {
    /// If the function is an accessor, the `destroy::<T>` that it names.
    pub(crate) fn destructor(&mut self) -> Option<Called<'a>> {
        for point in self.function.body().points() {
            if let Statement::Assign(_, Rvalue::ToPointer(callee)) = self.function.statement(point)
                && let Callee::Function(declared, given) = self.function.callee(callee)
                && self.plan.is_destroy(declared.id())
            {
                let destroy = self.called_function(declared, callee).ok()?;
                let mut called = self.at_any_lifetimes(destroy, &self.function.terms(given));
                for argument in &mut called.arguments {
                    *argument = self.at_static(argument);
                }
                return Some(called);
            }
        }
        None
    }

    /// Whether the function is the accessor that lends a thread local's value.
    pub(crate) fn is_lender(&self) -> bool {
        for point in self.function.body().points() {
            if let Statement::Call(_, callee, _) = self.function.statement(point)
                && let Callee::Function(declared, _) = self.function.callee(callee)
                && self.plan.is_lend(declared.id())
            {
                return true;
            }
        }
        false
    }

    /// The MIR and the name of an accessor's thread local.
    fn accessed(&mut self, suffix: &str) -> Result<(Expr<'a>, &'a FullName), Unsupported> {
        let (function, mut slots) = (self.planned, Vec::new());
        for it in function.thread_locals() {
            slots.push(self.import(&it.mir(), &[]));
        }

        if !self.plan.has_access {
            return self.unsupported(
                "a thread local's accessor, in a crate that doesn't depend on `access`",
            );
        }
        let (&[slot], [local], true) = (
            slots.as_slice(),
            self.plan.summaries().used_by(function.id()),
            self.name.ends_with(suffix),
        ) else {
            return self.unsupported(
                "an accessor that differs from the `LocalKey::access` of `thread_local!`",
            );
        };
        if function.is_recursive() {
            return self.unsupported("a thread local that its own destructor can reach");
        }
        if self.is_generic() {
            return self.unsupported(
                "a thread local whose type has a function pointer, a `dyn` or ghost parameters; a pointer or a `dyn` can go in a struct's field",
            );
        }
        Ok((slot, local))
    }

    pub(crate) fn prove_lender(&mut self) -> Result<(), Unsupported> {
        let (x, (slot, local)) = (self.exprs, self.accessed("-LocalKey-lend")?);
        let stage = self.import(&statements::stage_of(local), &[]);
        self.declare_goals();
        self.destroyed = Some(local);
        self.declare_subject(x.list(&[]));

        let (own, function) = (self.cite("accessor"), self.own);
        let proof = x.apply(
            x.global(&access_module("Lending"), "lends"),
            &[
                x.the("basics"),
                x.the("budget"),
                stage,
                x.field(own, "uses"),
                x.field(own, "mir"),
                x.the("uses"),
                self.contract(function),
                x.the("its_generics"),
                slot,
                x.the("met"),
                x.refl(),
                x.refl(),
                x.refl(),
                x.function(
                    &["claim", "post", "local"],
                    x.nested(&[x.refl(); 4], x.refl()),
                ),
            ],
        );
        self.declare_accessor(x.unit(), proof);
        Ok(())
    }

    pub(crate) fn prove_accessor(&mut self, destroy: &Called<'a>) -> Result<(), Unsupported> {
        let (x, (slot, local)) = (self.exprs, self.accessed("-LocalKey-access")?);
        let [held, witness] = destroy.arguments.as_slice() else {
            return self.unsupported("an accessor that `thread_local!` didn't write");
        };

        let stage = self.import(&statements::stage_of(local), &[]);
        let staged = self.import(&statements::Library::Values.cite(local, "staged"), &[]);
        let (level, asks) = self.exit_level(local);
        let answer = self.ask_drop_at_exit(held, witness, stage, level)?;
        self.declare_goals();

        self.destroyed = Some(local);
        self.declare_subject(x.list(&[]));
        self.begin_callee();
        let (generics, needs) = (self.generics_of(destroy), self.show_needs(destroy)?);

        // A bound that is for all lifetimes adds them to the call's, and each of those is `'static`.
        let needs = x.given("lasts", x.constantly(x.library("within_static")), needs);
        let needs = x.given("regions", x.library("no_regions"), needs);
        let ty = self.at_exit("MeetsBounds", &[self.own_givens(), generics]);
        let shown = self.declare_inner("shown", Role::Lemma, ty, needs);

        let (basics, own) = (x.the("basics"), self.cite("accessor"));
        let proof = x.apply(
            x.global(&access_module("Generated"), "accesses"),
            &[
                basics,
                x.the("budget"),
                generics,
                stage,
                level,
                x.field(own, "uses"),
                x.the("uses"),
                self.contract(self.own),
                x.the("its_generics"),
                x.field(own, "mir"),
                slot,
                x.field(shown, "height"),
                x.field(shown, "met"),
                self.at_exit("returns_at_exit", &[generics, stage, level, answer]),
                x.field(staged, "is"),
                x.the("met"),
                asks,
                x.refl(),
                x.refl(),
                x.refl(),
                x.function(
                    &["claim", "post", "value", "local", "code"],
                    x.nested(&[x.refl(); 9], x.refl()),
                ),
            ],
        );
        let entry = self.at_exit("exit_entry", &[own, basics, x.the("budget"), stage, level]);
        Ok(self.declare_with_entry(entry, x.unit(), proof))
    }

    /// The function's lemma, from a proof that may cite an entry, which `entry` makes from the premises. The
    /// entry and the answers are taken at `ghosts`, if the function has ghost parameters.
    pub(crate) fn declare_with_entry(
        &mut self,
        entry: Expr<'a>,
        ghosts: Expr<'a>,
        proof: Expr<'a>,
    ) {
        let x = self.exprs;
        let entry = x.apply(
            entry,
            &[
                x.value(&[]),
                x.pair(x.constantly(x.list(&[])), self.own_ghosts()),
                x.the("uses"),
                x.the("roams"),
            ],
        );
        let proof = x.add(Node::LetInstance(
            x.field(x.field(x.the("basics"), "runtime"), "builtins"),
            x.add(Node::Let(x.common("entry"), entry, proof)),
        ));
        self.declare_accessor(ghosts, proof);
    }

    fn declare_accessor(&mut self, ghosts: Expr<'a>, proof: Expr<'a>) {
        let x = self.exprs;
        let needs = self.at_generics(x.the("answers"));
        let proof = x.given("ghosts", ghosts, x.given("needs", needs, proof));

        let goal = self.import(&self.planned.cite(Library::Goals, ""), &[]);
        let answers = self.for_any_generics(self.needs_type());
        let claim = self.in_any_setting(x.pi(x.common("answers"), answers, goal));
        let name = self.own_name("lemma");
        self.declare_as(
            name,
            Role::Lemma,
            claim,
            x.function(
                &[
                    "answers",
                    "basics",
                    "budget",
                    "its_generics",
                    "uses",
                    "met",
                    "roams",
                ],
                proof,
            ),
        );
    }

    /// Everything else in the proof is about the subject that runs when the thread ends.
    pub(crate) fn exit_subject(&mut self, own: Expr<'a>, local: &FullName) -> Expr<'a> {
        self.declare_as(
            self.own_name("accessor"),
            Role::Abbreviation,
            self.exprs.library("Subject"),
            own,
        );
        let stage = self.import(&statements::stage_of(local), &[]);
        self.at_exit("exit_subject", &[self.cite("accessor"), stage])
    }

    /// The highest level of lock that its destructor takes, and a proof that its `total_if` asks for that.
    fn exit_level(&mut self, local: &FullName) -> (Expr<'a>, Expr<'a>) {
        let x = self.exprs;
        let binders = ["ghost", "this-call", "value", "total"];
        if !self.own.summary().locks_at_exit() {
            return (x.number(0), x.function(&binders, x.unit()));
        }

        let level = self.import(&statements::Library::Specs.cite(local, "exit_level"), &[]);
        let at = x.value(&[]);
        let claim = self.at_exit("AsksAtExit", &[self.contract(self.own), at, level]);
        let answer = self.add_goal("exit_level", claim, None);
        if let Some(goal) = self.asked.goals.last_mut() {
            let as_written = x.function(&binders, x.lowered(x.the("total")));
            goal.by_default = Some(x.function(&["declarations"], as_written));
        }
        (level, x.apply(answer, &[x.the("declarations")]))
    }

    fn at_exit(&self, name: &str, arguments: &[Expr<'a>]) -> Expr<'a> {
        self.exprs
            .apply(self.exprs.global(&access_module("Exit"), name), arguments)
    }

    /// It has a default answer if every `drop` that it reaches keeps the default guarantees.
    fn ask_drop_at_exit(
        &mut self,
        held: &Type<'a>,
        witness: &Type<'a>,
        stage: Expr<'a>,
        level: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let Some(method) = self.drop_of(witness) else {
            return self.unsupported("a thread local whose `drop` is built in");
        };
        let (x, value) = (self.exprs, [self.exprs.the("value")]);
        self.state.this_call.decoded = x.the("this-call");

        let (ends, panics) = (
            self.guarantee_at_exit(&method, "total_if"),
            self.guarantee_at_exit(&method, "panics_only_if"),
        );
        let returns = x.call(
            "Both",
            &[ends, x.call("Entails", &[panics, x.library("Empty")])],
        );
        let claim = x.pi(
            x.common("this-call"),
            x.library("ThisCall"),
            x.arrow(
                self.at_exit("IsAtExit", &[stage, level, x.the("this-call")]),
                x.pi(x.common("value"), self.value_type(held), returns),
            ),
        );

        let answer = self.add_goal("drop_at_exit", x.as_written(claim), None);
        let cause = x.convert(panics, x.the("cause"), true);
        if let Some(total) = self.always_ends(&method, &value)
            && let Some(never) = self.passes_panic(&method, &value, cause)
            && let Some(goal) = self.asked.goals.last_mut()
        {
            let both = x.pair(x.convert(ends, total, false), x.function(&["cause"], never));
            goal.by_default = Some(x.function(&["this-call", "is_at_exit", "value"], both));
        }
        Ok(x.convert(claim, answer, true))
    }

    fn guarantee_at_exit(&self, method: &Called<'a>, keyword: &str) -> Expr<'a> {
        let (x, clause) = (
            self.exprs,
            self.cite_at(method.function, keyword, &method.arguments),
        );
        if self.is_raised(method.function, keyword) {
            let written = format!("{keyword}-as-written");
            x.note_raised(
                clause,
                self.cite_at(method.function, &written, &method.arguments),
            );
        }
        x.apply(clause, &[x.the("this-call"), x.the("value")])
    }

    fn drop_of(&mut self, witness: &Type<'a>) -> Option<Called<'a>> {
        let (_, declared) = self.lang_method(LangItem::Drop, 0)?;
        self.method_of(witness, declared)
    }
}
