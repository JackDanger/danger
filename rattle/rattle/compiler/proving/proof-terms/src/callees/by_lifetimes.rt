// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Associated types that take lifetimes.
//!
//! A constraint on one is for all lifetimes, which get positions after those of the call. That MIR's type
//! ignores them doesn't compute, so each equation between such MIR types is given as a path.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::implied::{Pairs, kept_pairs};
use crate::callees::bounds::provisos::provisos_of;
use crate::callees::bounds::{Called, Need};
use crate::callees::relaxed::Span;
use crate::callees::showing::{Goal, Next, Showing, Then};
use crate::items::{Callable, Member};
use crate::terms::expr::{Expr, Exprs, Node, count, plus};
use crate::terms::forms::{binding_in, is_among};
use crate::terms::instances::{Instance, Type};
use crate::walks::Preorder;
use statements::{Arguments, Constraint, Region, Terms, Value};
use types::Head;

/// A call's own lifetimes are counted in a `u32`, so their positions are all below this.
const FIRST_ARGUMENT: u64 = u32::MAX as u64 + 1;

const PARTLY_FIXED: &str =
    "passing a `for<'a, 'b>` bound with an associated type for one that fixes just one of them; bind both in the callee";

/// A need that is being shown for all of some lifetimes.
#[derive(Clone, Copy)]
pub(crate) struct ForAll {
    pub(crate) taken: u32,
    /// How many lifetimes had been taken before.
    outer: u32,
    /// How many bounds between lifetimes the call had before.
    bounds: usize,
    /// The same for those that were supposed.
    supposed: usize,
    /// How many other such needs had pairs to suppose.
    relating: usize,
}

impl ForAll {
    /// The variable that shows what it supposes.
    fn related(self) -> String {
        format!("related-{}", self.relating)
    }
}

/// Whether a pair of positions has one that no call does, so that the checker can't test it.
fn relates_an_argument<'a>(x: &'a Exprs, bound: Expr<'a>) -> bool {
    let Node::Pair(shorter, longer) = x.node(bound) else {
        return false;
    };
    is_an_argument(x, shorter) || is_an_argument(x, longer)
}

pub(crate) fn is_an_argument<'a>(x: &'a Exprs, position: Expr<'a>) -> bool {
    matches!(x.node(position), Node::Number(it) if it > FIRST_ARGUMENT)
}

impl<'a> Builder<'a> {
    // Witnesses

    /// Follows a variable's or an assumed witness's path from a callee's argument.
    pub(crate) fn along_path(
        &self,
        terms: &mut Terms<'a>,
        (first, rest): (u32, &[u32]),
        given: &[Expr<'a>],
        called: &Called<'a>,
    ) -> Type<'a> {
        let (own, mut ty) = (
            terms.scope.own(),
            self.argument_at(&called.arguments, first),
        );

        let Ok(mut witness) = self.stated(own.value(first as usize)) else {
            return ty;
        };

        // As in a body's types, a `for<..>` bound's lifetimes go on the part that is taken from its witness.
        let mut is_ranked = !witness.given().is_empty() && self.is_assumed(&ty);
        let mut taken = given.to_vec();
        if is_ranked {
            ty = self.taken_at(&ty, &[]);
            taken = self.taken_by_own(&ty, &witness, given);
        }
        for index in rest {
            let had_lifetimes = !witness.given().is_empty();
            witness = self
                .tried(terms.scope.part(&witness, *index))
                .unwrap_or(witness);

            if terms.scope.is_family(&witness) {
                ty = Instance::applied(&ty, *index, given, &[]);
                is_ranked = false;
                continue;
            }
            ty = self.part_of_witness(&ty, *index);
            if is_ranked {
                ty = self.taken_at(&ty, &taken);
            }
            is_ranked = !had_lifetimes && !witness.given().is_empty();
        }

        if is_ranked {
            self.taken_at(&ty, &taken)
        } else {
            ty
        }
    }

    /// The lifetimes at which one of the function's own bounds meets a callee's, if that is at the `given`
    /// ones. Its `for<..>` may bind more of them, or have another order.
    fn taken_by_own(
        &self,
        passed: &Type<'a>,
        bound: &Value<'a>,
        given: &[Expr<'a>],
    ) -> Vec<Expr<'a>> {
        let Ok((mut terms, own, _)) = self.in_own_scope(passed) else {
            return given.to_vec();
        };
        if own.given().is_empty() || bound.given().len() != given.len() {
            return given.to_vec();
        }

        let (fitted, mut taken) = (
            terms.scope.fit(&own.general(), &bound.arguments()),
            Vec::new(),
        );
        for region in &fitted.given() {
            if !matches!(*region, Region::Argument(_) | Region::Static) {
                self.refuse(PARTLY_FIXED);
            }
            taken.push(match *region {
                Region::Argument(index) if let Some(lifetime) = given.get(index as usize) =>
                    *lifetime,
                _ => self.exprs.list(&[]),
            });
        }
        taken
    }

    /// Puts these lifetimes on a parameter or a part.
    fn taken_at(&self, ty: &Type<'a>, lifetimes: &[Expr<'a>]) -> Type<'a> {
        if !matches!(ty.head, Head::Parameter(_) | Head::Part(_)) {
            return ty.clone();
        }
        let mut draft = ty.draft();
        draft.lifetimes = lifetimes.to_vec();
        self.instance(draft)
    }

    /// What a call passes for one of its callee's bounds, at the lifetimes in that bound's `Self`.
    pub(crate) fn witness_at(
        &mut self,
        terms: &mut Terms<'a>,
        bound: &statements::Value<'a>,
        called: &Called<'a>,
    ) -> Type<'a> {
        let witness = self.at_arguments(terms, bound, called);
        let Some(subject) = self.tried(terms.scope.part(bound, 0)) else {
            return witness;
        };

        let self_type = self.at_arguments(terms, &subject, called);
        self.fitted(&witness, &[self_type])
    }

    pub(crate) fn lifetimes_given(&self, witness: &Type<'a>) -> Vec<Expr<'a>> {
        if !self.is_assumed(witness) {
            return Vec::new();
        }

        let Ok((mut terms, value, variables)) = self.in_own_scope(witness) else {
            return Vec::new();
        };
        let mut given = Vec::new();
        for region in &value.given() {
            given.push(match *region {
                Region::Local(level) if let Some(lifetime) = variables.get(level) => *lifetime,
                _ => self.exprs.list(&[]),
            });
        }
        given
    }

    pub(crate) fn part_in_mir(&self, witness: &Type<'a>, index: u32) -> Result<u32, Unsupported> {
        let (mut terms, value, _) = self.in_own_scope(witness)?;
        Ok(terms.scope.part_in_mir(&value, index))
    }

    /// The value that one of a `dyn`'s bounds gives a family, if that is the bound's own.
    pub(crate) fn fixed_by_dyn(&self, family: &Type<'a>, bound: &Type<'a>) -> Option<Type<'a>> {
        let (Head::Apply(index), Head::Bound { binds, .. }) = (family.head, bound.head) else {
            return None;
        };
        let (binding, value) = binding_in(&bound.parts, index)?;
        if !is_among(&family.parts, bound) {
            return None;
        }

        let mut chosen = vec![self.exprs.list(&[]); binds as usize];
        for (written, given) in binding.lifetimes.iter().zip(family.lifetimes.iter()) {
            if let Node::HigherRanked(_, position) = self.exprs.node(*written)
                && let Some(lifetime) = chosen.get_mut(position as usize)
            {
                *lifetime = *given;
            }
        }
        Some(self.opened(value, 0, &chosen))
    }

    // Constraints

    /// For each of a callee's needs, how many lifetimes it is for all of.
    pub(crate) fn lifetimes_taken(&self, callee: Callable<'a>) -> Result<Vec<u32>, Unsupported> {
        let ((terms, all), mut taken) = (self.constrained_scope_of(callee)?, Vec::new());
        for constraint in all.iter() {
            taken.push(terms.lifetimes_taken(constraint));
        }
        Ok(taken)
    }

    fn argument_position(&self, index: u32) -> u64 {
        FIRST_ARGUMENT + self.calling.described.arguments as u64 + index as u64
    }

    pub(crate) fn argument_lifetime(&self, index: u32) -> Expr<'a> {
        let x = self.exprs;
        x.apply(
            x.the("regions"),
            &[x.add(Node::Number(self.argument_position(index)))],
        )
    }

    /// If the function's own constraint at this position is for all lifetimes, those that a need has for them.
    pub(crate) fn own_instance(
        &self,
        position: Expr<'a>,
        need: &Need<'a>,
    ) -> Option<Vec<Expr<'a>>> {
        let Node::Number(index) = self.exprs.node(position) else {
            return None;
        };
        let taken = match &self.calling.own_taken {
            Some(all) => *all.get(index as usize)?,
            None => *self.lifetimes_taken(self.own).ok()?.get(index as usize)?,
        };
        if taken == 0 {
            return None;
        }

        match need {
            Need::Part(witness, _)
            | Need::Constant(witness, _)
            | Need::Method(witness, _)
            | Need::TypeLives(witness)
            | Need::GenericMethod(witness, _) => Some(self.lifetimes_given(witness)),
            Need::IsCopy(ty) | Need::IsMarked(_, ty) | Need::IsUnpin(ty) | Need::IsFnPtr(ty) =>
                Some(self.lifetimes_in(ty)),
            _ => None,
        }
    }

    /// What a hidden lifetime's slot belongs to. A bound on such a type has one at all of the type's lifetimes, so
    /// this leaves those out.
    pub(crate) fn hidden_owner(
        &mut self,
        terms: &mut Terms<'a>,
        path: &[u32],
        called: &Called<'a>,
    ) -> Result<Type<'a>, Unsupported>
        requires { 0 < length path.now }
    {
        let own = terms.scope.own();
        let value = self.stated(terms.scope.follow(path, &own))?;
        let owner = self.at_arguments(terms, &value, called);
        Ok(match count(value.given().len()) {
            0 => owner,
            taken => self.without_lifetimes(&owner, &self.next_arguments(taken)),
        })
    }

    /// The logic's rule for a part of one of the function's own witnesses.
    pub(crate) fn own_part_rule(&self, position: Expr<'a>, need: &Need<'a>) -> &'static str {
        match self.own_instance(position, need) {
            Some(_) => "own_part_at_static",
            None => "own_part",
        }
    }

    /// The logic's `Callable`, for a method of one of the function's own bounds.
    pub(crate) fn own_callable(&self, position: Expr<'a>, need: &Need<'a>) -> Expr<'a> {
        let x = self.exprs;
        match &self.own_instance(position, need) {
            Some(lifetimes) => x.call(
                "callable_at_lifetimes",
                &[self.own_givens(), position, x.list(lifetimes)],
            ),
            None => x.call("callable_of_own", &[self.own_givens(), position]),
        }
    }

    /// One of the function's own constraints. If it is for all lifetimes, this is at those that the need has.
    pub(crate) fn show_own_at(
        &mut self,
        position: Expr<'a>,
        constraint: &Constraint<'a>,
        need: &Need<'a>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, whole) = (self.exprs, self.show_own(position, constraint, span)?);
        let Some(lifetimes) = &self.own_instance(position, need) else {
            return Ok(whole);
        };

        let mut each = Vec::new();
        self.rule_out_debts();
        for lifetime in lifetimes {
            each.push(match (span, &self.own_lasting(*lifetime)) {
                (Span::Throughout(_), _) => self.show_lasts(*lifetime, span)?,
                (_, Some((own, _))) => x.call("own_constraint", &[*own, x.refl()]),
                _ => self.lasts_the_call(*lifetime),
            });
        }
        let (lasts, allowed) = (self.each_shown(&each), self.show_provisos(need)?);
        Ok(x.call(
            "own_at_lifetimes",
            &[position, x.list(lifetimes), whole, lasts, allowed, x.refl()],
        ))
    }

    pub(crate) fn show_for_all(
        &mut self,
        need: &Need<'a>,
        taken: u32,
        span: Span<'a>,
    ) -> Showing<'a> {
        let mut arguments = Vec::new();
        for index in 0..taken {
            arguments.push(self.argument_lifetime(index));
        }

        // A fact declares no span, and holds throughout any.
        let has_span =
            matches!(need, Need::Method(..) | Need::GenericMethod(..) | Need::TypeLives(_));
        if (has_span || span == Span::TheCall)
            && let Some((position, constraint)) = self.own_constraint(need)
            && self
                .own_instance(position, need)
                .is_some_and(|it| it == arguments)
            && self.own_provisos(need)? == provisos_of(need).unwrap_or(self.exprs.list(&[]))
        {
            return Ok(Next::Shown(self.show_own(position, &constraint, span)?));
        }

        let inside = self.cut_short(span, taken);
        let provisos = provisos_of(need);
        let all = self.begin_for_all(taken, provisos);
        let erasing = self.erasing_for_all(need, &arguments);
        if span != Span::TheCall {
            let goal = match erasing {
                Some(rule) => Goal::RelaxedBy(rule, need.clone(), inside),
                None => Goal::Relaxed(need.clone(), inside),
            };
            return Ok(Next::After(vec![goal], Then::RelaxedForAll(all, provisos)));
        }
        let goal = match erasing {
            Some(rule) => Goal::By(rule, need.clone()),
            None => Goal::Need(need.clone()),
        };
        Ok(Next::After(vec![goal], Then::ForAll(all, provisos)))
    }

    pub(crate) fn begin_for_all(&mut self, taken: u32, provisos: Option<Expr<'a>>) -> ForAll {
        let bounds = self.calling.described.bounds.len();
        let supposed = self.calling.described.supposed.len();
        if let Some(pairs) = provisos {
            self.suppose(pairs);
        }

        let outer = self.calling.described.arguments;
        self.calling.described.arguments = plus(outer, taken);
        ForAll {
            taken,
            outer,
            bounds,
            supposed,
            relating: self.calling.described.related.len(),
        }
    }

    /// The need is a method's, which is only called where these hold.
    pub(crate) fn suppose_related(&mut self, all: ForAll, pairs: Pairs<'a>) {
        if !pairs.is_empty() {
            let shown = self.exprs.the(&all.related());
            self.calling.described.related.push((shown, pairs));
        }
    }

    /// Takes back the lifetimes, whether or not the need could be shown.
    pub(crate) fn end_for_all(&mut self, all: ForAll) -> Result<(), Unsupported> {
        let (x, described) = (self.exprs, &mut self.calling.described);
        described.arguments = all.outer;
        described.supposed.truncate(all.supposed);
        described.related.truncate(all.relating);
        if described
            .bounds
            .iter()
            .skip(all.bounds)
            .any(|it| relates_an_argument(x, *it))
        {
            return self.unsupported(
                "a bound for all lifetimes, whose impl relates one of those to another",
            );
        }
        Ok(())
    }

    pub(crate) fn shown_for_all(
        &mut self,
        all: ForAll,
        provisos: Option<Expr<'a>>,
        shown: &[Expr<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        self.end_for_all(all)?;
        let x = self.exprs;
        let mut same = x.constantly(x.refl());
        let mut rule = self.rule_for_all("at_any_lifetimes", all);
        if let Some(pairs) = provisos {
            rule = x.apply(
                self.rule_for_all("at_allowed_lifetimes", all),
                &self.one_allowed(pairs)?,
            );
            same = x.constantly(same);
        }

        for proof in shown {
            let mut there = self.with_more_lifetimes(all.taken, *proof);
            if provisos.is_some() {
                there = x.function(&[&self.name_of_supposed()], there);
            }
            let each = x.function(&["more", "during", "is-shorter", "lasts"], there);
            rule = x.apply(rule, &[each]);
        }
        Ok(x.apply(rule, &[same]))
    }

    /// The same for a method, whose proof may use what was supposed.
    pub(crate) fn method_shown_for_all(
        &mut self,
        all: ForAll,
        member: Member<'a>,
        shown: &[Expr<'a>],
    ) -> Result<Expr<'a>, Unsupported> {
        let Some((_, pairs)) = self.calling.described.related.get(all.relating).cloned() else {
            return self.shown_for_all(all, None, shown);
        };
        self.end_for_all(all)?;

        let (x, mut listed) = (self.exprs, Vec::new());
        for (shorter, longer) in &pairs {
            listed.push(x.pair(*shorter, *longer));
        }
        let (mut rest, mut given) = (x.the("implied"), Vec::new());
        for _ in 0..kept_pairs(member) {
            rest = x.field(rest, "1");
        }
        for _ in &pairs {
            given.push(x.field(rest, "0"));
            rest = x.field(rest, "1");
        }
        let gives = x.nested(&given, x.unit());
        let (any, are_related) = self.related_somewhere(&pairs, all.taken)?;
        let mut rule = x.apply(
            self.rule_for_all("at_related_lifetimes", all),
            &[
                x.function(
                    &["more"],
                    self.with_more_lifetimes(all.taken, x.list(&listed)),
                ),
                x.constantly(any),
                are_related,
                x.refl(),
                x.constantly(x.unit()),
                x.constantly(x.refl()),
                x.function(&["more", "of-call", "implied"], gives),
            ],
        );

        let related = all.related();
        for proof in shown {
            let there = self.with_more_lifetimes(all.taken, *proof);
            let binders = ["more", "during", "is-shorter", "lasts", related.as_str()];
            rule = x.apply(rule, &[x.function(&binders, there)]);
        }
        let same = x.function(&["_", "_", "_", "_", "_"], x.refl());
        Ok(x.apply(rule, &[same]))
    }

    /// A lifetime at which the pairs hold if each that is taken next is that one, and the proof.
    fn related_somewhere(
        &mut self,
        pairs: &[(Expr<'a>, Expr<'a>)],
        taken: u32,
    ) -> Result<(Expr<'a>, Expr<'a>), Unsupported> {
        let (x, picked) = (self.exprs, self.next_arguments(taken));
        let mut any = x.list(&[]);
        for (_, longer) in pairs {
            if !picked.contains(longer) {
                any = x.call("meet_of", &[*longer, any]);
            }
        }

        let mut proofs = Vec::new();
        for (_, longer) in pairs {
            proofs.push(if picked.contains(longer) {
                x.call("within_itself", &[any])
            } else {
                self.show_outlived(any, *longer)?
            });
        }
        Ok((any, x.nested(&proofs, x.unit())))
    }

    fn rule_for_all(&self, name: &'static str, all: ForAll) -> Expr<'a> {
        let x = self.exprs;
        let (alive, lasts) = if self.calling.described.are_alive {
            (x.the("regions"), x.the("lasts"))
        } else {
            (
                x.constantly(x.list(&[])),
                x.constantly(x.library("within_static")),
            )
        };

        let (first, taken) = (self.first_argument(), x.number(all.taken));
        x.call(name, &[alive, first, taken, lasts])
    }

    /// In this term, `more` gives the lifetimes that are taken next.
    pub(crate) fn with_more_lifetimes(&self, taken: u32, term: Expr<'a>) -> Expr<'a> {
        let (x, first) = (self.exprs, self.first_argument());
        let regions = x.call(
            "with_more_lifetimes",
            &[x.the("regions"), first, x.number(taken), x.the("more")],
        );
        x.add(Node::Let(x.common("regions"), regions, term))
    }

    fn first_argument(&self) -> Expr<'a> {
        self.exprs.add(Node::Number(self.argument_position(0)))
    }

    /// The `CalleeMeaning` of a method of one of the function's own bounds.
    pub(crate) fn callee_at(
        &mut self,
        (position, constraint): (Expr<'a>, &Constraint<'a>),
        need: &Need<'a>,
        lifetimes: &[Expr<'a>],
        called: &Called<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let shown = x.function(
            &["regions", "during", "lasts", "outlive"],
            self.show_own_at(position, constraint, need, Span::TheCall)?,
        );
        self.place_hidden_bounds(called)?;
        Ok(x.call(
            "callee_at_lifetimes",
            &[
                self.own_givens(),
                position,
                x.function(&["regions"], self.at_bound_lifetimes(x.list(lifetimes))),
                self.picked(called),
                self.positions(called),
                self.fixed_lifetimes(),
                x.list(&self.calling.described.bounds),
                self.at_bound_lifetimes(shown),
            ],
        ))
    }

    // MIR's types

    pub(crate) fn needs_erasing(&self, types: &[Type<'a>]) -> bool {
        let (mut terms, mut variables) = (self.terms(), self.first_variables());
        let Ok(all) = self.evaluate_all(&mut terms, &[], &[], types, &mut variables) else {
            return false;
        };
        all.values.iter().any(|it| it.needs_erasing())
    }

    /// Whether its MIR type can't be computed to be the one at `'static`. That of an opened `dyn`'s future can.
    pub(crate) fn varies_in_mir(&self, ty: &Type<'a>) -> bool {
        let (forever, mut walk) = (self.exprs.list(&[]), Preorder::of(ty));
        while let Some(it) = walk.next() {
            if self.is_assumed(it) && matches!(self.comes_from_a_dyn(it), Ok(true)) {
                continue;
            }
            if matches!(it.head, Head::Apply(_) | Head::Part(_))
                && it.lifetimes.iter().any(|given| *given != forever)
            {
                return self.needs_erasing(&[ty.clone()]);
            }
            walk.enter(&it.parts);
        }
        false
    }

    /// A type's law `erases`.
    pub(crate) fn erases(&self, ty: &Type<'a>) -> Expr<'a> {
        let (x, Ok((mut terms, value, variables))) = (self.exprs, self.in_own_scope(ty)) else {
            return self.unstated();
        };
        if value.needs_erasing()
            && let Some(path) = &self.tried(terms.erasure(&value))
        {
            return x.function(&["regions"], self.import(path, &variables));
        }
        x.constantly(x.refl())
    }

    /// Makes a `CalleeMeaning` fit the checker's table, if its callee is given such a type.
    pub(crate) fn erased(&self, meaning: Expr<'a>, called: &Called<'a>) -> Expr<'a> {
        match &self.paths_of_callee(called) {
            Some(paths) => self
                .exprs
                .apply(self.exprs.call("erased_callee", &[meaning]), paths),
            None => meaning,
        }
    }

    fn paths_of_callee(&self, called: &Called<'a>) -> Option<Vec<Expr<'a>>> {
        let (mut terms, mut variables) = (self.terms(), self.first_variables());
        let at = self
            .evaluate_all(
                &mut terms,
                &called.lifetimes,
                called.function.levels,
                &called.arguments,
                &mut variables,
            )
            .ok()?;
        let function = called.function.declared;
        let signature = self.tried(terms.signature(function, &at))?;
        if !signature
            .iter()
            .chain(at.values.iter())
            .any(|it| it.needs_erasing())
        {
            return None;
        }

        // A bound's own method has the trait's arguments as the bound writes them.
        let mut outside = self.outside_a_call(called.function, &at);
        let (_, mut passed) = self.tried(terms.code_of(function, &at))?;
        if let Some((witness, _)) = &called.bound {
            let inherited = called.function.seen.item().generics().inherited() as usize;
            if self.root_of(witness).is_none() {
                let own = statements::take_from(&mut outside.values, inherited);
                outside.values = self.tried(terms.bound_at_static(outside.values.last()?))?;
                outside.values.extend_from_slice(&own);
            }
            passed.values = statements::take_from(&mut passed.values, inherited);
        }

        let (declared, result) = self.tried(terms.erasure_of_signature(function, &outside))?;
        let (parameters, _) = self.tried(terms.erasure_of_signature(function, &at))?;
        let mut paths = Vec::new();
        for path in &[
            declared,
            parameters,
            result,
            self.tried(terms.erasure_of_all(&passed))?,
        ] {
            let path = self.at_bound_lifetimes(self.import(path, &variables));
            paths.push(self.exprs.function(&["regions"], path));
        }
        Some(paths)
    }

    /// An equation about the function's own signature. `rule` is used only if that has such a type.
    pub(crate) fn by_own_erasure(&self, rule: Expr<'a>) -> Expr<'a> {
        let (mut terms, variables) = (self.terms(), self.first_variables());
        let own = self.outside_a_call(self.own, &terms.scope.own());

        let function = self.own.declared;
        if let Some(signature) = &self.tried(terms.signature(function, &own))
            && signature.iter().any(|it| it.needs_erasing())
            && let Some(paths) = &self.tried(terms.erasure_of_signature(function, &own))
        {
            return self.exprs.apply(
                rule,
                &[
                    self.import(&paths.0, &variables),
                    self.import(&paths.1, &variables),
                ],
            );
        }
        self.exprs.refl()
    }

    /// With `'static` for each lifetime that a call picks.
    fn outside_a_call(&self, callee: Callable<'a>, at: &Arguments<'a>) -> Arguments<'a> {
        let mut outside = at.clone();
        for index in statements::late_lifetimes(callee.seen.item()) {
            if let Some(region) = outside.regions.get_mut(index) {
                *region = Region::Static;
            }
        }
        outside
    }
}
