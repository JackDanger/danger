// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Making a function pointer. A call through one keeps alive only the types in its signature, so the code can
//! need no others.

use super::Keeps;
use super::fitting::Fit;
use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::alive::UNKNOWN;
use crate::callees::bounds::{Called, Need};
use crate::callees::recursion::Reached;
use crate::callees::relaxed::{CallLifetimes, Span};
use crate::callees::showing::Goal;
use crate::certificate::tables::CalleeRow;
use crate::handles::{Arguments, Callee, CalleeId, Ty, Variable};
use crate::items::{Callable, Member};
use crate::ownership::values::{Typed, Value};
use crate::terms::expr::{Expr, count};
use crate::terms::instances::Type;
use types::{FunctionRef, TraitRef};

const OF_A_BOUND: &str =
    "a pointer to a bound's method that is generic, or whose bound has lifetimes; point to a closure that calls it";

#[derive(Drop)]
struct Pointee<'a> {
    /// The function whose clauses apply.
    called: Called<'a>,
    /// Its `FunctionRef`.
    code: Expr<'a>,
    /// If it is a method of one of the function's own bounds.
    need: Option<Need<'a>>,
    /// Where it is, if it is a default body in a known impl's table.
    in_table: Option<[Expr<'a>; 4]>,
}

impl<'a> Builder<'a> {
    pub(crate) fn make_pointer(
        &mut self,
        id: CalleeId<'a>,
        ty: &Type<'a>,
        variable: Variable<'a>,
    ) -> Result<Value<'a>, Unsupported> {
        let x = self.exprs;
        self.begin_pointer(ty)?;

        // The code is found twice: with a position for each lifetime, and then at those that fit.
        let general = self.pointee(id, &[])?;
        let mut fit = self.fit_pointer(&general.called, ty)?;
        let pointee = self.pointee(id, &fit.lifetimes(x))?;

        let mark = x.call("number", &[x.number(self.earlier_pointers())]);
        let (row, regions) = self.pointing_row(&pointee, &mut fit, ty, mark)?;
        let number = self.callee_number(row);
        self.setting_step(
            "call",
            variable,
            ty,
            &[x.number(number), x.list(&regions), x.list(&[])],
        );

        let fixed = self.at_static(ty);
        let keeps = self.keeps_as_pointer(&pointee.called, &fixed, mark)?;

        // The answer is at this call's `ends`, and the pointer's calls have their own.
        let required = match &keeps.goal {
            Some((name, claim)) => x.call(
                "with_answer",
                &[self.answer(name, *claim), keeps.follows],
            ),
            None => keeps.follows,
        };
        self.show_pointer_goals(required);

        let (model, is_marked) = (self.assume("pointer"), self.assume("is_marked"));
        let (entry, own) = (self.begin_entry("pointer"), x.call("right_of", &[model]));
        let code = self.add_part(entry, "code", x.library("Model"), own);
        Ok(Value {
            model,
            typed: Typed {
                term: x.call("pair", &[mark, code]),
                path: x.on(x.lowered(is_marked)),
            },
        })
    }

    /// The checker's proof that a static may point to this function, which still takes its `Keeps`.
    pub(crate) fn point_statically(
        &mut self,
        code: (Callable<'a>, &[Type<'a>]),
        ty: &Type<'a>,
        mark: Expr<'a>,
    ) -> Result<(Expr<'a>, Keeps<'a>), Unsupported> {
        let x = self.exprs;
        self.begin_pointer(ty)?;
        let general = self.static_pointee(code, &[])?;
        let mut fit = self.fit_pointer(&general.called, ty)?;
        let pointee = self.static_pointee(code, &fit.lifetimes(x))?;

        let code = self.describe_code(&pointee, &mut fit, ty)?;
        let fits = self.show_fit(&fit)?;
        self.calling.described = CallLifetimes::new(&[]);

        let fitted = [
            self.type_name(ty),
            mark,
            x.function(&["picked"], x.list(&fit.lifetimes(x))),
            x.refl(),
            x.function(&["picked"], fits),
        ];
        let rule = x.call("static_code", &[self.own_givens(), x.refl(), x.refl()]);
        Ok((
            x.apply(x.apply(rule, &code), &fitted),
            self.keeps_as_pointer(&pointee.called, ty, mark)?,
        ))
    }

    /// Whether a function at these generic arguments has a pointer's signature, but for lifetimes.
    pub(crate) fn has_signature(
        &mut self,
        (function, arguments): (Callable<'a>, &[Type<'a>]),
        pointer: &Type<'a>,
    ) -> Result<bool, Unsupported> {
        self.begin_callee();
        let code = self.static_pointee((function, arguments), &[])?;
        let mut own = vec![self.stated_result(&code.called)?];
        for ty in function.seen.signature().parameters() {
            let written = self.type_of_callee(ty, &code.called);
            own.push(self.normalized(&written));
        }

        let bound = vec![self.exprs.list(&[]); self.as_pointer(pointer)?.0];
        for (ty, part) in own.iter().zip(pointer.parts.iter()) {
            let wanted = self.opened(part, 0, &bound);
            if !self.is_same_type(&self.at_static(ty), &self.at_static(&wanted)) {
                return Ok(false);
            }
        }
        Ok(own.len() == pointer.parts.len())
    }

    fn begin_pointer(&mut self, ty: &Type<'a>) -> Result<(), Unsupported> {
        if self
            .position_of_need(&Need::CanCallPointer(ty.clone()))
            .is_some()
        {
            return self.unsupported(
                "making a pointer of the same type as one in a parameter or a bound; add `where fn(..): Unconditional`",
            );
        }
        self.begin_callee();
        Ok(())
    }

    fn static_pointee(
        &mut self,
        (function, arguments): (Callable<'a>, &[Type<'a>]),
        regions: &[Expr<'a>],
    ) -> Result<Pointee<'a>, Unsupported> {
        self.calling.described = CallLifetimes::new(regions);
        let mut called = self.at_any_lifetimes(function, &[]);
        called.arguments = arguments.to_vec();
        let found = Pointee {
            called,
            code: self.function_ref(function.id(), &[]),
            need: None,
            in_table: None,
        };
        self.check_pointee(found)
    }

    fn pointee(
        &mut self,
        callee: CalleeId<'a>,
        regions: &[Expr<'a>],
    ) -> Result<Pointee<'a>, Unsupported> {
        self.calling.described = CallLifetimes::new(regions);
        let found = self.find_pointee(callee)?;
        self.check_pointee(found)
    }

    fn check_pointee(&mut self, found: Pointee<'a>) -> Result<Pointee<'a>, Unsupported> {
        let summary = found.called.function.summary();
        if !summary.is_plain
            || summary.is_locking
            || summary.has_starred
            || !summary.ghosts.is_empty()
            || self.calls_with_io(found.called.function)
        {
            return self.unsupported(
                "a pointer to a function with ghosts, starred clauses, or clauses about IO or locks; if it has only an `ensures*`, point to a closure that calls it",
            );
        }
        if summary.is_unconfined && !self.written_function().summary().is_unconfined {
            return self.unsupported("a pointer to an `unconfined` function, in one that isn't");
        }
        if !self.calling.described.is_plain() || self.needs_erasing(&found.called.arguments) {
            return self.unsupported(
                "a pointer to a function that needs a bound with lifetimes or generic associated types",
            );
        }
        Ok(found)
    }

    fn find_pointee(&mut self, callee: CalleeId<'a>) -> Result<Pointee<'a>, Unsupported> {
        match self.function.callee(callee) {
            Callee::Function(declared, arguments) => self.find_function_pointee(
                declared, arguments,
            ),
            Callee::Method {
                witness,
                of,
                member,
                arguments,
            } => self.find_method_pointee(witness, (of, member), arguments),
            _ => self.unsupported("a pointer to a `dyn`'s method"),
        }
    }

    fn find_function_pointee(
        &mut self,
        declared: FunctionRef<'a>,
        arguments: Arguments<'a>,
    ) -> Result<Pointee<'a>, Unsupported> {
        let function = self.callable_at(declared, arguments.levels())?;
        let (given, terms) = (self.function.terms(arguments), self.scope_of(function)?);
        for (index, argument) in given.iter().enumerate() {
            if !terms.unused_bounds.contains(&count(index)) {
                self.fix_bound_lifetimes(&[*argument]);
            }
        }
        Ok(Pointee {
            called: self.at_any_lifetimes(function, &given),
            code: self.function_ref(declared.id(), &given),
            need: None,
            in_table: None,
        })
    }

    fn find_method_pointee(
        &mut self,
        in_table: Ty<'a>,
        (of, member): (TraitRef<'a>, Member<'a>),
        arguments: Arguments<'a>,
    ) -> Result<Pointee<'a>, Unsupported> {
        let given = self.function.terms(arguments);
        self.fix_bound_lifetimes(&[in_table]);
        self.fix_bound_lifetimes(&given);
        let witness = self.general_witness(in_table, member);
        let Some(called) = self.general_method(&witness, member, &given) else {
            return self.unsupported("a pointer to a method that is built in");
        };
        if !self.is_assumed(&witness) {
            return Ok(Pointee {
                code: self.impl_method_ref(in_table, (of, member), &called, &given),
                need: None,
                in_table: self.entry_in_table(&called, (of, member), &given),
                called,
            });
        }
        if !given.is_empty() {
            return self.unsupported(OF_A_BOUND);
        }
        Ok(Pointee {
            called,
            code: self.bound_method_ref(in_table, (of, member), &given),
            need: Some(Need::Method(witness, member)),
            in_table: None,
        })
    }

    /// The table's row for making the pointer, and the regions that the step gives that row.
    fn pointing_row(
        &mut self,
        pointee: &Pointee<'a>,
        fit: &mut Fit<'a>,
        ty: &Type<'a>,
        mark: Expr<'a>,
    ) -> Result<(CalleeRow<'a>, Vec<Expr<'a>>), Unsupported> {
        let (x, code) = (self.exprs, self.describe_code(pointee, fit, ty)?);
        let (pointer, fits) = (self.at_next_positions(ty, &mut 0), self.show_fit(fit)?);
        let bounds = x.list(&self.calling.described.bounds);

        let info = x.call("pointing_info", &[pointee.code, self.scheme(&pointer)]);
        let fitted = [
            x.function(&["regions"], self.type_name(&pointer)),
            mark,
            x.function(&["regions", "picked"], x.list(&fit.lifetimes(x))),
            bounds,
            self.fixed_lifetimes(),
            x.constantly(x.refl()),
            x.function(&["regions", "outlive", "picked"], fits),
        ];
        let rule = x.call("pointed_callee", &[self.own_givens(), x.refl(), x.refl()]);
        let mut regions = fit.regions.clone();
        let row = CalleeRow {
            info: self.with_own_lifetimes(x.call("with_bounds", &[bounds, info]), &mut regions),
            meaning: x.apply(x.apply(rule, &code), &fitted),
        };
        Ok((row, regions))
    }

    /// What the checker's rules take of the code. The fit gets the bounds that it needs, and after this a position
    /// is among the fit's regions.
    fn describe_code(
        &mut self,
        pointee: &Pointee<'a>,
        fit: &mut Fit<'a>,
        ty: &Type<'a>,
    ) -> Result<[Expr<'a>; 8], Unsupported> {
        let (x, during) = (self.exprs, self.call_lifetime(fit.position_of_call()));
        let is_total = self.is_own_total_pointer(ty);
        self.calling.described.are_alive = false;
        self.calling.described.pointer_tokens = Some((during, fit.tokens.clone()));
        let (mut named, mut is_callable) = match &pointee.need {
            Some(need) => self.method_pointee(need, during)?,
            None if is_total => self.total_pointee(&pointee.called, during)?,
            None => self.function_pointee(&pointee.called, during)?,
        };
        let how = if is_total {
            x.call("total_call", &[self.own_givens()])
        } else {
            x.library("any_call")
        };
        if let Some(entry) = &pointee.in_table {
            let shown = [how, during, named, x.refl(), is_callable];
            is_callable = x.apply(x.call("pointee_in_table", entry), &shown);
            named = x.apply(x.call("named_in_table", entry), &[named]);
        }
        let late = x.call("scheme", &[x.number(0), self.positions(&pointee.called)]);
        let picked = x.pair(x.call("picked", &[x.the("regions"), late]), x.unit());
        let (bounds, fixed) = (
            self.calling.described.bounds.clone(),
            self.fixed_lifetimes(),
        );
        fit.add_needed(x, &bounds, &self.keys_in(fixed));

        let code = [
            how,
            x.function(&["regions"], named),
            x.function(&["regions"], picked),
            self.position_of(during),
            x.list(&bounds),
            fixed,
            x.list(&fit.tokens),
            x.function(&["regions", "outlive", "tokens"], is_callable),
        ];
        self.calling.described = CallLifetimes::new(&fit.regions);
        Ok(code)
    }

    /// The checker's `Named` and `IsCallableDuring`.
    fn function_pointee(
        &mut self,
        called: &Called<'a>,
        during: Expr<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let x = self.exprs;
        let offer = match self.reach_of(called.function)? {
            Reached::Lower => x.call("first_offer", &[self.is_offered(called.function)]),
            Reached::Partial => x.call("second_offer", &[self.is_offered(called.function)]),
            Reached::Cycle(_) => {
                return self.unsupported("a pointer to a function in the same cycle");
            }
        };

        self.check_unconditional(called)?;
        let needs = self.needs_and_spans(called, Span::Throughout(during))?;
        let (mut shown, mut ranked) = (x.library("no_constraints"), self.ranked_needs(called)?);
        for (need, span, taken) in needs.iter().rev() {
            let rank = ranked.pop();
            if let Need::FindsAlive(_) = need {
                continue;
            }
            let this = self.show_goal(match (*taken, rank) {
                (_, Some(Some(it))) => Goal::Ranked(it, *span),
                (0, _) => Goal::Relaxed(need.clone(), *span),
                (lifetimes, _) => Goal::ForAll(need.clone(), lifetimes, *span),
            })?;
            shown = x.call("and_constraints", &[this, shown]);
        }

        let (contract, generics) = (
            self.contract(called.function),
            self.limited_generics(called),
        );
        Ok((
            x.call("named_function", &[contract, generics]),
            x.call(
                "function_pointee",
                &[
                    self.own_givens(),
                    during,
                    contract,
                    generics,
                    offer,
                    self.may_roam(called.function),
                    shown,
                ],
            ),
        ))
    }

    /// The same, for a pointer whose calls end.
    fn total_pointee(
        &mut self,
        called: &Called<'a>,
        during: Expr<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        if self.has_bounds(called)? {
            return self.unsupported("a total pointer to a function with bounds");
        }
        let (x, function) = (
            self.exprs,
            [self.contract(called.function), self.generics_of(called)],
        );
        let rule = x.apply(
            x.call("total_pointee", &[self.own_givens(), during]),
            &function,
        );

        let mut found = x.unit();
        for need in self.needs_of(called)?.iter().rev() {
            let shown = match need {
                Need::FindsAlive(local) => self.alive_at_entry(local),
                _ => Some(x.refl()),
            };
            let Some(shown) = shown else {
                return self.unsupported(UNKNOWN);
            };
            found = x.pair(shown, found);
        }
        Ok((
            x.call("named_function", &function),
            x.apply(
                rule,
                &[
                    self.is_offered(called.function),
                    self.may_roam(called.function),
                    found,
                ],
            ),
        ))
    }

    /// `Named` and `IsCallableDuring`, for one of the function's own bounds.
    fn method_pointee(
        &mut self,
        need: &Need<'a>,
        during: Expr<'a>,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, Some(position)) = (self.exprs, self.position_of_need(need)) else {
            return self.unsupported(OF_A_BOUND);
        };
        let shown = self.show_goal(Goal::Relaxed(need.clone(), Span::Throughout(during)))?;
        Ok((
            x.call("bounds_method", &[self.own_givens(), position]),
            x.call(
                "method_pointee",
                &[self.own_givens(), during, position, shown],
            ),
        ))
    }
}
