// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Function pointers. One's contract is in its type, and its value is a mark that the contract can read.

mod fitting;
mod making;

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::implied::Pairs;
use crate::callees::bounds::{Called, Need};
use crate::callees::recursion::Reached;
use crate::callees::relaxed::Span;
use crate::callees::showing::Goal;
use crate::certificate::tables::CalleeRow;
use crate::handles::{Callee, Operand, Rvalue, Statement, Variable};
use crate::ownership::values::{Typed, Value, listed_at};
use crate::terms::expr::{Braces, Expr, Node, count, plus};
use crate::terms::forms::Form;
use crate::terms::instances::{Outline, Type};
use crate::terms::refusals::Flaw;
use crate::walks::{Fold, Visit};
use statements::Region;
use types::Head;

/// That a function keeps a pointer's contract.
#[derive(Drop)]
pub(crate) struct Keeps<'a> {
    /// With its name. There is none if neither requires or promises anything.
    pub(crate) goal: Option<(String, Expr<'a>)>,
    /// The checker's `Keeps`. It takes the goal's answer, if there is one.
    pub(crate) follows: Expr<'a>,
}

impl<'a> Builder<'a> {
    // The lifetimes that a function type or a `dyn`'s bound binds

    /// Gives the depth to go back to after the type's parts.
    pub(crate) fn enter_type(&mut self, head: Head) -> u32 {
        let outer = self.function_depth;
        if head.binds_lifetimes() {
            self.function_depth = plus(outer, 1);
        }
        outer
    }

    pub(crate) fn bound_lifetime(&self, depth: u32, index: u32) -> Option<Expr<'a>> {
        if depth < self.function_depth {
            Some(self.exprs.add(Node::HigherRanked(depth, index)))
        } else {
            None
        }
    }

    pub(crate) fn is_higher_ranked(&self, lifetime: Expr<'a>) -> bool {
        matches!(self.exprs.node(lifetime), Node::HigherRanked(..))
    }

    /// A part of a function type that is `depth` others deep, with the lifetimes that it binds replaced.
    pub(crate) fn opened(&self, ty: &Type<'a>, depth: u32, chosen: &[Expr<'a>]) -> Type<'a> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter((ty, depth)));
        loop {
            visit = match visit {
                Visit::Enter((ty, depth)) => {
                    let (head, mut lifetimes, mut parts) = (
                        ty.named,
                        ty.lifetimes.clone(),
                        Vec::new(),
                    );
                    let inner = plus(depth, ty.head.binds_lifetimes() as u32);
                    for lifetime in &mut lifetimes {
                        if let Node::HigherRanked(its_depth, index) = self.exprs.node(*lifetime)
                            && its_depth == inner
                        {
                            *lifetime = self.lifetime_at(chosen, index as usize);
                        }
                    }

                    for part in &ty.parts {
                        parts.push((part, inner));
                    }
                    let outline = Outline {
                        head,
                        lifetimes,
                        levels: ty.levels.clone(),
                    };
                    fold.after(parts, outline)
                }
                Visit::Leave(outline, parts) => fold.value(self.formed(outline, parts)),
                Visit::Done(whole) => return whole,
            };
        }
    }

    /// How many lifetimes it binds, and its result.
    fn as_pointer<'t>(&self, pointer: &'t Type<'a>) -> Result<(usize, &'t Type<'a>), Unsupported> {
        match pointer.form() {
            Form::Function { binds, result } => Ok((*binds as usize, result)),
            _ => Err(self.flawed(Flaw::IllTyped)),
        }
    }

    /// The result, and then the parameters.
    fn signature_at(
        &self,
        pointer: &Type<'a>,
        chosen: &[Expr<'a>],
    ) -> Result<(Type<'a>, Vec<Type<'a>>), Unsupported> {
        let (result, mut parameters) = (
            self.opened(self.as_pointer(pointer)?.1, 0, chosen),
            Vec::new(),
        );
        for part in pointer.parts.iter().skip(1) {
            parameters.push(self.opened(part, 0, chosen));
        }
        Ok((result, parameters))
    }

    /// The result and then the parameters, which all have to live during a call. What it binds is `'static` here.
    pub(crate) fn signature_types(&self, pointer: &Type<'a>) -> Result<Vec<Type<'a>>, Unsupported> {
        let (forever, mut all) = (
            vec![self.exprs.list(&[]); self.as_pointer(pointer)?.0],
            Vec::new(),
        );
        for part in &pointer.parts {
            all.push(self.opened(part, 0, &forever));
        }
        Ok(all)
    }

    /// The bounds that a call shows, if it picks these for the lifetimes that the pointer binds.
    pub(crate) fn implied_by_pointer(
        &self,
        pointer: &Type<'a>,
        picked: &[Expr<'a>],
    ) -> Result<Pairs<'a>, Unsupported> {
        let (terms, value, variables) = self.in_own_scope(pointer)?;
        let side = |region: Region| match region {
            Region::Bound { depth: 0, index } => self.lifetime_at(picked, index as usize),
            _ => self.own_region(&terms, region, &variables),
        };

        let mut pairs = Vec::new();
        for (shorter, longer) in statements::related_in_pointer(&value) {
            pairs.push((side(shorter), side(longer)));
        }
        Ok(pairs)
    }

    // The contract

    /// That one requires nothing and promises nothing.
    pub(crate) fn has_default_contract(&self, pointer: &Type<'a>) -> bool {
        let Ok((mut terms, value, _)) = self.in_own_scope(pointer) else {
            return false;
        };
        terms.choice_for(&value).is_none()
    }

    pub(crate) fn share_a_contract(&self, one: &Type<'a>, other: &Type<'a>) -> bool {
        match (self.in_own_scope(one), self.in_own_scope(other)) {
            (Ok((_, first, _)), Ok((_, second, _))) => first.is_same_type(&second),
            _ => false,
        }
    }

    /// A total pointer can't go in a field or be returned, so one is made only if something could use it.
    fn calls_one_that_asks(&self) -> bool {
        for it in self.planned.uses() {
            if let goals::Use::Calls(callee, ..) = *it
                && let Some(summary) = self.plan.summary(callee)
                && summary.names_a_pointers_flag()
            {
                return true;
            }
        }
        false
    }

    /// Whether the body has a call through a pointer of this type that has to end.
    fn has_total_call(&mut self, pointer: &statements::Value<'a>) -> bool {
        for point in self.function.body().points() {
            if let Statement::Call(_, callee, _) = self.function.statement(point)
                && let Callee::Indirect(variable) = self.function.callee(callee)
                && self.is_pointer_like(variable, pointer)
            {
                return self.is_total();
            }
        }
        false
    }

    fn is_pointer_like(&mut self, variable: Variable<'a>, pointer: &statements::Value<'a>) -> bool {
        let ty = self.plain_type(self.function.declaration(variable).ty);
        matches!(&self.in_own_scope(&ty), Ok((_, own, _)) if own.is_same_type(pointer))
    }

    /// Whether each pointer of this type that the body makes is to a lower function that always ends,
    /// and has no bounds.
    pub(crate) fn makes_total_pointers(&mut self, pointer: &statements::Value<'a>) -> bool {
        let (body, mut makes_one) = (self.function.body(), false);
        for point in body.points() {
            if let Statement::Assign(variable, Rvalue::ToPointer(callee)) = self
                .function
                .statement(point)
                && self.is_pointer_like(variable, pointer)
            {
                let Callee::Function(declared, given) = self.function.callee(callee) else {
                    return false;
                };
                let Ok(function) = self.called_function(declared, callee) else {
                    return false;
                };
                let summary = function.summary();
                let called = self.at_any_lifetimes(function, &self.function.terms(given));
                if !summary.is_marked_total
                    || summary.has_guarantees
                    || !matches!(self.reach_of(function), Ok(Reached::Lower))
                    || !matches!(self.has_bounds(&called), Ok(false))
                {
                    return false;
                }
                makes_one = true;
            }
        }
        makes_one && (self.calls_one_that_asks() || self.has_total_call(pointer))
    }

    pub(crate) fn is_own_total_pointer(&self, pointer: &Type<'a>) -> bool {
        matches!(&self.in_own_scope(pointer), Ok((terms, value, _)) if terms.own_measure(value).is_some())
    }

    /// `pre`, `post` or `allows`, which takes the arguments as a tuple.
    fn pointer_clause(
        &self,
        pointer: &Type<'a>,
        name: &str,
        mark: Typed<'a>,
        arguments: &[Typed<'a>],
    ) -> Typed<'a> {
        let (x, Ok((mut terms, value, variables))) = (self.exprs, self.in_own_scope(pointer)) else {
            return Typed::fixed(self.unstated());
        };
        let members = self.import_stated(terms.pointer_members(&value), &variables);
        Typed::apply(
            x,
            x.field(members, name),
            &[mark, Typed::tuple(x, arguments)],
        )
    }

    // Calling one

    /// `regions` has the lifetimes that its type binds.
    pub(crate) fn call_pointer(
        &mut self,
        variable: Variable<'a>,
        ty: &Type<'a>,
        pointer: Variable<'a>,
        operands: &[Operand<'a>],
        mut regions: Vec<Expr<'a>>,
        name: &str,
    ) -> Result<(), Unsupported> {
        let (x, pointer_type) = (self.exprs, self.binding(pointer).ty);
        if self.needs_erasing(&[pointer_type.clone()]) {
            return self.unsupported(
                "a call through a pointer whose signature has a parameter's generic associated type",
            );
        }

        for (shorter, longer) in self.implied_by_pointer(&pointer_type, &regions)? {
            self.check_outlived(shorter, longer)?;
        }

        self.rule_out_debts();
        regions.extend_from_slice(&self.lifetimes_in(&pointer_type));
        self.check_code_lasts(&pointer_type, &regions)?;
        let number = self.pointer_row(&pointer_type)?;
        let ((code, marked), (passed, given)) = (
            self.argument(Operand::Copy(pointer))?,
            self.arguments(operands)?,
        );
        let values: Vec<Typed<'a>> = given.iter().map(|it| it.typed).collect();
        self.setting_step(
            "call",
            variable,
            ty,
            &[
                x.number(number),
                x.list(&regions),
                x.call("cons", &[code, passed]),
            ],
        );

        let (mark, arguments) = (marked.typed, values.as_slice());
        let required = if self.has_default_contract(&pointer_type) {
            x.unit()
        } else {
            self.ask(
                &format!("{name}-requires"),
                self.pointer_clause(&pointer_type, "pre", mark, arguments),
            )
        };
        let vacuous = x.function(&["never"], x.call("from_never", &[x.the("never")]));
        let effects = self.pointer_clause(&pointer_type, "allows", mark, arguments);
        self.note_this_poll();
        let allowed = if self.bans_more() {
            self.ask_within_limit(name, effects)
        } else if self.may_always_panic() {
            self.anything_allowed()
        } else {
            let passes_panic = self.ask_passes_panic(name, self.panics(effects));
            self.by_panics(passes_panic)
        };

        let (mut ends, mut has_triples) = (vacuous, vacuous);
        if self.is_total() {
            has_triples = self.ask_pointer_ends(&pointer_type, name)?;
            let is_total = x.apply(has_triples, &[x.the("total")]);
            ends = x.function(&["total", "within"], x.call("pointer_ends", &[is_total]));
        }

        self.show_with_debts(
            name,
            x.value(&[
                ("requires", x.lifted(required)),
                ("is_total", ends),
                ("allowed", allowed),
                ("smaller", has_triples),
            ]),
        );

        let (model, ensured, entry) = (
            self.assume("returned"),
            self.assume("ensured"),
            self.begin_entry(name),
        );
        let value = self.add_unknown(entry, "result", ty, model);
        let post = self.pointer_clause(&pointer_type, "post", mark, arguments);
        self.add_ensured(
            entry,
            &[],
            Typed {
                term: x.apply(post.term, &[value.typed.term]),
                path: x.apply(post.path, &[value.typed.path]),
            },
            x.lowered(ensured),
        );

        self.define(variable, ty, value);
        self.note_facts(entry, "range", variable, ty, value);
        Ok(())
    }

    fn ask_pointer_ends(
        &mut self,
        pointer: &Type<'a>,
        name: &str,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, (terms, value, variables)) = (self.exprs, self.in_own_scope(pointer)?);
        let is_total = self.import(&terms.pointer_is_total(&value), &variables);
        let sides = [
            self.own_clause("total_if", None),
            Typed::fixed(x.call("PointerEnds", &[is_total])),
        ];
        Ok(self.ask(
            &format!("{name}-ends"),
            Typed::apply(x, x.library("Entails"), &sides),
        ))
    }

    /// The lifetimes that the type binds come before its free ones.
    fn pointer_row(&mut self, pointer: &Type<'a>) -> Result<u32, Unsupported> {
        let (x, mut used) = (self.exprs, self.as_pointer(pointer)?.0);
        let bound = self.by_position("regions", used);
        let general = self.at_next_positions(pointer, &mut used);

        let ((result, parameters), mut schemes) = (
            self.signature_at(&general, &bound)?,
            vec![self.scheme(&general)],
        );
        for parameter in &parameters {
            schemes.push(self.scheme(parameter));
        }

        let (alive, can_call) = self.show_can_call(&general, used)?;
        let positions = self.each_position(&bound);
        let info = x.call(
            "pointer_call_info",
            &[x.list(&schemes), self.scheme(&result)],
        );
        let mut implied = Vec::new();
        for (shorter, longer) in self.implied_by_pointer(&general, &bound)? {
            implied.push(x.pair(self.position_of(shorter), self.position_of(longer)));
        }

        let named = x.function(&["regions"], self.type_name(&general));
        Ok(self.callee_number(CalleeRow {
            info: x.call("with_bounds", &[x.list(&implied), info]),
            meaning: x.call(
                "pointer_callee",
                &[
                    self.own_givens(),
                    x.refl(),
                    named,
                    x.list(&positions),
                    alive,
                    x.constantly(x.refl()),
                    can_call,
                ],
            ),
        }))
    }

    /// The list of positions that have to be alive, with `'static` in place of each other, and the checker's `CanCall`.
    fn show_can_call(
        &mut self,
        pointer: &Type<'a>,
        positions: usize,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, mut needed) = (self.exprs, Vec::new());
        let mut shown = x.library("no_constraints");
        for ty in self.signature_types(pointer)?.iter().rev() {
            needed.append(&mut self.lifetimes_to_last(ty)?);
            let lives = self.show_goal(Goal::Relaxed(Need::TypeLives(ty.clone()), Span::TheCall))?;
            shown = x.call("and_constraints", &[lives, shown]);
        }
        let measure = self.show_goal(Goal::Need(Need::CanCallPointer(pointer.clone())))?;
        shown = x.call("and_constraints", &[measure, shown]);

        let mut alive = Vec::new();
        for lifetime in self.by_position("regions", positions) {
            alive.push(if needed.contains(&lifetime) {
                lifetime
            } else {
                x.list(&[])
            });
        }
        Ok((
            x.list(&self.each_position(&alive)),
            x.function(&["regions", "in-call", "lasts"], shown),
        ))
    }

    // The goals of making one

    /// A partial pointer among its parameters doesn't count, nor a thread local that is known to be alive.
    fn has_bounds(&mut self, called: &Called<'a>) -> Result<bool, Unsupported> {
        for need in &self.needs_of(called)? {
            match need {
                Need::FindsAlive(local) if self.alive_at_entry(local).is_some() => continue,
                Need::TypeLives(ty) if self.has_no_life(ty)? => continue,
                Need::CanCallPointer(ty) if !self.is_own_total_pointer(ty) => {}
                _ => return Ok(true),
            }
            if self.position_of_need(need).is_some() {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Making a pointer always ends, and has no effects.
    pub(crate) fn show_pointer_goals(&mut self, required: Expr<'a>) {
        let (x, trivial) = (self.exprs, self.exprs.constantly(self.exprs.unit()));
        self.show_with_debts(
            "pointer",
            x.value(&[
                ("requires", required),
                ("is_total", x.constantly(trivial)),
                ("allowed", self.nothing_done()),
                ("smaller", trivial),
            ]),
        );
    }

    /// A function marks its pointers with 0, 1 and so on, in the order of its statements.
    fn earlier_pointers(&self) -> u32 {
        let mut found = 0u32;
        for point in self.walk.point.earlier().points() {
            if matches!(
                self.function.statement(point),
                crate::handles::Statement::Assign(_, crate::handles::Rvalue::ToPointer(_))
            ) {
                found = plus(found, 1);
            }
        }
        found
    }

    /// A clause of the function that is pointed to.
    fn pointed_clause(
        &self,
        called: &Called<'a>,
        keyword: &str,
        arguments: &[Typed<'a>],
    ) -> Expr<'a> {
        let x = self.exprs;
        let clause = x.apply(
            self.cite_at(called.function, keyword, &called.arguments),
            &[x.unit(), x.the("inner-call")],
        );
        Typed::apply(x, clause, arguments).term
    }

    fn keeps_as_pointer(
        &mut self,
        called: &Called<'a>,
        pointer: &Type<'a>,
        mark: Expr<'a>,
    ) -> Result<Keeps<'a>, Unsupported> {
        let (x, forever) = (
            self.exprs,
            vec![self.exprs.list(&[]); self.as_pointer(pointer)?.0],
        );
        let ((result, parameters), mut binders, mut arguments, mut decoded) = (
            self.signature_at(pointer, &forever)?,
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        for parameter in &parameters {
            let binder = x.common(&format!("argument-{}", arguments.len()));
            decoded.push(self.decode(
                parameter,
                listed_at(x, x.the("arguments"), count(arguments.len())),
            ));
            arguments.push(Typed::fixed(x.bound(binder)));
            binders.push((binder, self.value_type(parameter)));
        }

        let vacuous = x.function(&["never"], x.call("from_never", &[x.the("never")]));
        let at_any_call = [
            "keeps",
            "own-code",
            "regions",
            "ends",
            "outer-limit",
            "lock-limit",
            "alive",
            "arguments",
            "pre",
        ];
        if self.has_default_contract(pointer) && !called.function.clauses().has_requires {
            let trivial = x.constantly(x.unit());
            let follows = x.value(&[
                ("requires", x.unit()),
                ("ensures", x.constantly(x.constantly(x.lifted(x.unit())))),
                ("is_total", vacuous),
                ("allowed", self.anything_allowed()),
            ]);
            return Ok(Keeps {
                goal: None,
                follows: x.function(&at_any_call[1..], follows),
            });
        }

        let tag = Typed::fixed(x.call("pair", &[mark, x.the("own-code")]));
        let post = self.pointer_clause(pointer, "post", tag, &arguments).term;
        let keeps = x.arrow(
            x.apply(
                self.pointed_clause(called, "ensures", &arguments),
                &[x.the("returned")],
            ),
            x.apply(post, &[x.the("returned")]),
        );
        let allows = self.cite_at(called.function, "allows", &called.arguments);
        let effects = Typed::apply(x, x.apply(allows, &[x.the("inner-call")]), &arguments);
        let limit = self.pointer_clause(pointer, "allows", tag, &arguments);
        let parts = [
            (
                x.fresh("requires"),
                self.pointed_clause(called, "requires", &arguments),
            ),
            (
                x.fresh("ensures"),
                x.pi(x.common("returned"), self.value_type(&result), keeps),
            ),
            (
                x.fresh("allowed"),
                x.call("DoesNoMore", &[effects.term, limit.term]),
            ),
        ];

        let mut claim = x.arrow(
            self.pointer_clause(pointer, "pre", tag, &arguments).term,
            x.record(Braces::Telescope, &parts),
        );
        while let Some((binder, domain)) = binders.pop() {
            claim = x.pi(binder, domain, claim);
        }
        claim = x.pi(x.common("inner-call"), x.library("ThisCall"), claim);
        let goal = (
            format!("pointer_to-{}", called.function.seen.item().name()),
            x.pi(x.common("own-code"), x.library("Model"), claim),
        );

        let (limit, ends) = if self.is_own_total_pointer(pointer) {
            (x.the("outer-limit"), x.constantly(x.unit()))
        } else {
            (x.the("lock-limit"), vacuous)
        };
        let call = x.call("pointer_call", &[x.ends(), limit, x.the("alive")]);
        let kept = x.apply(
            x.apply(
                x.apply(x.the("keeps"), &[x.the("own-code"), call]),
                &decoded,
            ),
            &[x.lowered(x.the("pre"))],
        );
        let follows = x.value(&[
            ("requires", x.field(kept, "requires")),
            (
                "ensures",
                x.function(
                    &["model", "ensured"],
                    x.lifted(x.apply(
                        x.field(kept, "ensures"),
                        &[self.decode(&result, x.the("model")), x.the("ensured")],
                    )),
                ),
            ),
            ("is_total", ends),
            ("allowed", x.field(kept, "allowed")),
        ]);

        Ok(Keeps {
            goal: Some(goal),
            follows: x.function(&at_any_call, follows),
        })
    }
}
