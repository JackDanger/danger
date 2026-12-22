// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The lifetimes at which a function's signature is a subtype of a pointer's.
//!
//! Each is the longest that the pointer's parameters and the function's own bounds allow. That is a meet of
//! lifetimes that go by keys: those that the pointer binds, its free ones, its variables' tokens, and then any of
//! its maker's own.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::tokens::KeptAlive;
use crate::callees::bounds::{Called, Need};
use crate::callees::by_lifetimes::is_an_argument;
use crate::callees::calls::lifetime_bounds;
use crate::callees::meets::Part;
use crate::callees::relaxed::CallLifetimes;
use crate::certificate::laws::variance_term;
use crate::terms::expr::{Expr, Exprs, Node, count, sum};
use crate::terms::instances::Type;
use types::Variance;

const MUST_LAST: &str =
    "a pointer to a function that needs a lifetime to last, which a call of the pointer doesn't keep alive";

const MUST_HOLD: &str =
    "a pointer to a function that needs `T` or its bounds to last; add a bound like `T: 'static`";

const MUST_OUTLIVE: &str =
    "a pointer to a function that needs a bound between lifetimes which the pointer doesn't have";

/// One place in the signature.
#[derive(Clone, Copy)]
struct Varied<'a> {
    from: Expr<'a>,
    to: Expr<'a>,
    variance: Variance,
}

/// A value's type, and how its lifetimes change as it goes into or out of the code.
#[derive(Drop)]
struct Passed<'a> {
    ty: Type<'a>,
    lifetimes: Vec<Varied<'a>>,
}

#[derive(Drop)]
pub(super) struct Fit<'a> {
    /// The pointer's free lifetimes.
    pub(super) regions: Vec<Expr<'a>>,
    /// The token of each type variable in its signature.
    pub(super) tokens: Vec<Expr<'a>>,
    /// The free lifetimes and the tokens that every call keeps alive, each after its key.
    alive: Vec<(u32, KeptAlive<'a>)>,
    /// Its maker's own lifetimes that the code gets, such as a type parameter's.
    of_maker: Vec<Expr<'a>>,
    /// The code's lifetimes by position, and then a call's. Each is the meet of its keys, which are in order.
    own: Vec<(Expr<'a>, Vec<u32>)>,
    /// Those of them that a call picks.
    late: Vec<Expr<'a>>,
    /// Those that the pointer binds.
    bound: Vec<Expr<'a>>,

    parameters: Vec<Passed<'a>>,
    result: Passed<'a>,
    /// In each pair, the second outlives the first.
    outlives: Vec<(Expr<'a>, Expr<'a>)>,
    /// The same, where the second is a witness's hidden lifetime.
    hidden: Vec<(Expr<'a>, Vec<Part<'a>>)>,
    /// The pairs that the code's constraints need.
    needed: Vec<(Expr<'a>, Expr<'a>)>,
    /// Those that each call of the pointer shows. Only `outlives` and `hidden` can use them.
    implied: Vec<(Expr<'a>, Expr<'a>)>,
}

fn numbers<'a>(x: &'a Exprs, indices: &[u32]) -> Expr<'a> {
    let mut all = Vec::new();
    for index in indices {
        all.push(x.number(*index));
    }
    x.list(&all)
}

fn at_position<'a>(x: &'a Exprs, all: &[Expr<'a>], position: Expr<'a>) -> Expr<'a> {
    for (index, lifetime) in all.iter().enumerate() {
        if position == x.number(count(index)) {
            return *lifetime;
        }
    }
    x.list(&[])
}

/// That a test of each index computes to `true`.
fn each_passes<'a>(x: &'a Exprs, indices: &[u32]) -> Expr<'a> {
    x.nested(&vec![x.refl(); indices.len()], x.unit())
}

impl<'a> Fit<'a> {
    /// The code's by position, and then the one that a call keeps alive.
    pub(super) fn lifetimes(&self, x: &'a Exprs) -> Vec<Expr<'a>> {
        let mut all = Vec::new();
        for (lifetime, _) in &self.own {
            all.push(self.term(x, *lifetime));
        }
        all
    }

    pub(super) fn position_of_call(&self) -> usize {
        self.own.len().saturating_sub(1)
    }

    fn keys_of_call(&self) -> Vec<u32> {
        let mut keys: Vec<u32> = (0..count(self.bound.len())).collect();
        for (key, _) in &self.alive {
            keys.push(*key);
        }
        keys
    }

    fn free_key(&self, index: usize) -> u32 {
        count(sum(self.bound.len(), index))
    }

    /// The lifetime of each key after those that the pointer binds.
    fn free(&self, x: &'a Exprs) -> Vec<Expr<'a>> {
        let mut all = Vec::new();
        for (index, region) in self.regions.iter().enumerate() {
            all.push(if *region == x.list(&[]) {
                *region
            } else {
                x.apply(x.the("regions"), &[x.number(count(index))])
            });
        }
        all.extend_from_slice(&self.tokens);
        all.extend_from_slice(&self.of_maker);
        all
    }

    /// A key's lifetime, if the checker can test a bound on it.
    fn testable(&self, x: &'a Exprs, key: u32) -> Option<Expr<'a>> {
        let index = key.checked_sub(count(self.bound.len()))?;
        let lifetime = *self.free(x).get(index as usize)?;
        if self.tokens.contains(&lifetime) {
            None
        } else {
            Some(lifetime)
        }
    }

    fn add_of_maker(&mut self, lifetime: Expr<'a>) {
        if !self.of_maker.contains(&lifetime) {
            self.of_maker.push(lifetime);
        }
    }

    /// These are pairs of the code's positions. `fixed` has the maker's lifetime at each of the last ones.
    pub(super) fn add_needed(&mut self, x: &'a Exprs, bounds: &[Expr<'a>], fixed: &[Expr<'a>]) {
        let mut all = vec![x.list(&[])];
        for (lifetime, _) in &self.own {
            all.push(*lifetime);
        }
        for pair in fixed {
            if let Node::Pair(_, lifetime) = x.node(*pair) {
                self.add_of_maker(lifetime);
                all.push(lifetime);
            }
        }

        for bound in bounds {
            if let Node::Pair(shorter, longer) = x.node(*bound) {
                self.needed.push((at_position(x, &all, shorter), at_position(x, &all, longer)));
            }
        }
    }

    /// The logic's function from a key to its lifetime.
    fn by_key(&self, x: &'a Exprs) -> Expr<'a> {
        let free = self.free(x);
        x.call(
            "with_free",
            &[
                x.number(count(self.bound.len())),
                x.the("picked"),
                x.list(&free),
            ],
        )
    }

    fn term(&self, x: &'a Exprs, lifetime: Expr<'a>) -> Expr<'a> {
        let keys = self.keys(x, lifetime);
        if keys.is_empty() {
            x.list(&[])
        } else {
            x.call("region_under", &[self.by_key(x), numbers(x, &keys)])
        }
    }

    /// `'static` has none.
    fn keys(&self, x: &'a Exprs, lifetime: Expr<'a>) -> Vec<u32> {
        if let Some(found) = self.own.iter().find(|it| it.0 == lifetime) {
            found.1.clone()
        } else if let Some(index) = self.bound.iter().position(|it| *it == lifetime) {
            vec![count(index)]
        } else if lifetime != x.list(&[])
            && let Some(index) = self.regions.iter().position(|it| *it == lifetime)
        {
            vec![self.free_key(index)]
        } else if let Some(index) = self.of_maker.iter().position(|it| *it == lifetime) {
            vec![self.free_key(sum(sum(self.regions.len(), self.tokens.len()), index))]
        } else {
            Vec::new()
        }
    }

    /// That a meet ends with the meet of some of its keys.
    fn within_some(&self, x: &'a Exprs, all: &[u32], some: &[u32]) -> Expr<'a> {
        x.call(
            "within_region",
            &[
                self.by_key(x),
                numbers(x, all),
                numbers(x, some),
                each_passes(x, some),
            ],
        )
    }

    /// That a lifetime ends with a meet, from a proof for each of its keys.
    fn within_each(&self, x: &'a Exprs, keys: &[u32], each: &[Expr<'a>]) -> Expr<'a> {
        x.call(
            "within_each_key",
            &[self.by_key(x), numbers(x, keys), x.nested(each, x.unit())],
        )
    }

    fn keys_of_meet(&self, x: &'a Exprs, lifetimes: &[Expr<'a>]) -> Vec<u32> {
        let mut all = Vec::new();
        for lifetime in lifetimes {
            all.append(&mut self.keys(x, *lifetime));
        }
        all.sort();
        all.dedup();
        all
    }

    fn places(&self) -> Vec<Varied<'a>> {
        let mut all = self.result.lifetimes.clone();
        for parameter in &self.parameters {
            all.extend_from_slice(&parameter.lifetimes);
        }
        all
    }

    /// Its limits, less each that comes from a declared bound which a call shows anyway.
    fn least_limits(
        &self,
        first: Expr<'a>,
        own: &[Expr<'a>],
        declared: &[(Expr<'a>, Expr<'a>)],
    ) -> Vec<Expr<'a>> {
        let by_types = self.limits(first, own, &[]);
        let mut least = by_types.clone();
        for longer in self.limits(first, own, declared) {
            if !by_types
                .iter()
                .any(|it| self.implied.contains(&(*it, longer)))
            {
                least.push(longer);
            }
        }
        least
    }

    /// That the meet of some keys ends with another key, from the variable `implied`.
    fn by_call(&self, x: &'a Exprs, all: &[u32], key: u32) -> Option<Expr<'a>> {
        let mut rest = x.the("implied");
        for &(shorter, longer) in &self.implied {
            let some = self.keys(x, shorter);
            if self.keys(x, longer).contains(&key) && some.iter().all(|it| all.contains(it)) {
                let both = [self.within_some(x, all, &some), x.field(rest, "0")];
                return Some(x.call("within_in_turn", &both));
            }
            rest = x.field(rest, "1");
        }
        None
    }

    /// The pointer's lifetimes that one of the code's has to end with. If it has to equal one, that is all.
    fn limits(
        &self,
        first: Expr<'a>,
        own: &[Expr<'a>],
        declared: &[(Expr<'a>, Expr<'a>)],
    ) -> Vec<Expr<'a>> {
        let mut bounds = declared.to_vec();
        for &Varied { from, to, variance } in &self.places() {
            if variance == Variance::Invariant && (from == first || to == first) {
                return vec![if from == first { to } else { from }];
            }
            if variance != Variance::Contravariant {
                bounds.push((to, from));
            }
            if variance != Variance::Covariant {
                bounds.push((from, to));
            }
        }

        let (mut seen, mut pending, mut found) = (vec![first], vec![first], Vec::new());
        while let Some(next) = pending.pop() {
            for &(shorter, longer) in &bounds {
                if shorter != next || seen.contains(&longer) {
                    continue;
                }
                seen.push(longer);
                if own.contains(&longer) {
                    pending.push(longer);
                } else {
                    found.push(longer);
                }
            }
        }
        found
    }
}

impl<'a> Builder<'a> {
    // Choosing

    /// The code has a position for each lifetime.
    pub(super) fn fit_pointer(
        &mut self,
        code: &Called<'a>,
        pointer: &Type<'a>,
    ) -> Result<Fit<'a>, Unsupported> {
        let (x, own) = (
            self.exprs,
            self.by_position("regions", self.position_count(code)),
        );
        let mut fit = self.side_by_side(code, pointer)?;
        for (shorter, longer) in lifetime_bounds(code.function) {
            fit.outlives.push((
                self.declared_lifetime(code, shorter),
                self.declared_lifetime(code, longer),
            ));
        }

        let mut bounds = fit.outlives.clone();
        for (shorter, parts) in &fit.hidden {
            for part in parts {
                bounds.push((*shorter, part.term));
            }
        }
        for need in &self.needs_of(code)? {
            if let Need::OutlivedBy(shorter, longer) = need {
                for part in &self.parts_in(*longer) {
                    bounds.push((*shorter, part.term));
                }
            }
        }

        self.find_alive(&mut fit, pointer)?;
        for &(shorter, longer) in &bounds {
            for lifetime in [shorter, longer] {
                if self.as_own_lifetime(lifetime).is_some() {
                    fit.add_of_maker(lifetime);
                }
            }
        }
        for lifetime in &own {
            let keys = fit.keys_of_meet(x, &fit.least_limits(*lifetime, &own, &bounds));
            fit.own.push((*lifetime, keys));
        }

        let call = (self.at_position("regions", own.len()), fit.keys_of_call());
        fit.own.push(call);
        Ok(fit)
    }

    fn find_alive(&mut self, fit: &mut Fit<'a>, pointer: &Type<'a>) -> Result<(), Unsupported> {
        let all = self.kept_alive_by_call(pointer, &fit.regions)?;
        for (index, lifetime) in self
            .by_position("regions", fit.regions.len())
            .iter()
            .enumerate()
        {
            if let Some(found) = all.iter().find(|it| it.life == *lifetime) {
                fit.alive.push((fit.free_key(index), *found));
            }
        }
        for found in &all {
            if found.is_token && !fit.tokens.contains(&found.life) {
                let key = fit.free_key(sum(fit.regions.len(), fit.tokens.len()));
                fit.tokens.push(found.life);
                fit.alive.push((key, *found));
            }
        }
        Ok(())
    }

    /// Here a position is among the pointer's own `regions`.
    fn kept_alive_by_call(
        &mut self,
        pointer: &Type<'a>,
        regions: &[Expr<'a>],
    ) -> Result<Vec<KeptAlive<'a>>, Unsupported> {
        let of_code = std::mem::replace(&mut self.calling.described, CallLifetimes::new(regions));
        let (x, general) = (self.exprs, self.at_next_positions(pointer, &mut 0));

        let (name, mut all) = (self.type_name(&general), Vec::new());
        for (index, ty) in self.signature_types(&general)?.iter().enumerate() {
            let lives = x.call("signature_lasts", &[name, x.number(count(index))]);
            for mut found in self.kept_alive_by(ty)? {
                found.proof = x.call("within_in_turn", &[lives, found.proof]);
                all.push(found);
            }
        }
        self.calling.described = of_code;
        Ok(all)
    }

    /// Without those that stand for a bound's `for<'a>`.
    fn position_count(&self, code: &Called<'a>) -> usize {
        let (mut all, mut last) = (code.lifetimes.clone(), 0u64);
        for argument in &code.arguments {
            all.append(&mut self.lifetimes_in(argument));
        }
        for lifetime in &all {
            let position = self.position_of(*lifetime);
            if let Node::Number(number) = self.exprs.node(position)
                && !is_an_argument(self.exprs, position)
            {
                last = last.max(number);
            }
        }
        usize::try_from(last).unwrap_or(0)
    }

    /// `'static` is 0.
    fn declared_lifetime(&self, code: &Called<'a>, position: u32) -> Expr<'a> {
        match position.checked_sub(1) {
            Some(index) => self.lifetime_at(&code.lifetimes, index as usize),
            None => self.exprs.list(&[]),
        }
    }

    fn side_by_side(
        &mut self,
        code: &Called<'a>,
        pointer: &Type<'a>,
    ) -> Result<Fit<'a>, Unsupported> {
        let bound = self.by_position("picked", self.as_pointer(pointer)?.0);
        let ((wanted, given), signature) = (
            self.signature_at(pointer, &bound)?,
            code.function.seen.signature(),
        );

        let mut parameters = Vec::new();
        for ty in signature.parameters() {
            let written = self.type_of_callee(ty, code);
            let (taken, argument) = (
                self.normalized(&written),
                self.argument_at(&given, count(parameters.len())),
            );
            parameters.push(self.passed(&argument, &taken)?);
        }
        let (returned, hidden) = (self.stated_result(code)?, self.lent_through(code)?);
        let implied = self.implied_by_pointer(pointer, &bound)?;
        Ok(Fit {
            regions: self.lifetimes_in(pointer),
            tokens: Vec::new(),
            alive: Vec::new(),
            of_maker: Vec::new(),
            own: Vec::new(),
            late: self.late_lifetimes(code),
            bound,
            parameters,
            result: self.passed(&returned, &wanted)?,
            outlives: Vec::new(),
            hidden,
            needed: Vec::new(),
            implied,
        })
    }

    fn lent_through(
        &mut self,
        code: &Called<'a>,
    ) -> Result<Vec<(Expr<'a>, Vec<Part<'a>>)>, Unsupported> {
        let mut bounds = Vec::new();
        for (shorter, longer) in self.assumed_by_callee(code)? {
            bounds.push((shorter, self.parts_in(longer)));
        }
        Ok(bounds)
    }

    fn passed(&self, source: &Type<'a>, target: &Type<'a>) -> Result<Passed<'a>, Unsupported> {
        let ty = self.numbered(source, &mut 0);
        if self.type_name(&ty) != self.type_name(&self.numbered(target, &mut 0)) {
            return self.unsupported(
                "a pointer whose signature differs from its function's by more than lifetimes",
            );
        }

        let (mut variances, mut lifetimes) = (Vec::new(), Vec::new());
        self.variances_in(source, Variance::Covariant, &mut variances);
        for (&(from, variance), &to) in variances.iter().zip(self.lifetimes_in(target).iter()) {
            lifetimes.push(Varied { from, to, variance });
        }
        Ok(Passed { ty, lifetimes })
    }

    // Proving

    /// The checker's `Fits`.
    pub(super) fn show_fit(&mut self, fit: &Fit<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, mut each) = (self.exprs, Vec::new());
        for &(shorter, longer) in &fit.needed {
            each.push(self.show_within(fit, shorter, longer)?);
        }

        let (of_call, mut tokens) = (fit.keys_of_call(), Vec::new());
        for (key, found) in &fit.alive {
            if found.is_token {
                tokens.push(fit.within_some(x, &of_call, &[*key]));
            }
        }
        let given = x.pair(x.nested(&each, x.unit()), x.nested(&tokens, x.unit()));
        let first = [x.refl(), x.constantly(x.refl()), given];
        Ok(x.nested(&first, self.show_serves(fit)?))
    }

    fn show_serves(&mut self, fit: &Fit<'a>) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        let (mut takes, mut outlives) = (x.library("sub_nothing"), Vec::new());
        for parameter in fit.parameters.iter().rev() {
            takes = x.call("sub_args", &[self.show_passed(fit, parameter)?, takes]);
        }
        let gives = self.show_passed(fit, &fit.result)?;
        for &(shorter, longer) in &fit.outlives {
            outlives.push(self.show_in_call(fit, shorter, longer)?);
        }
        for (shorter, parts) in &fit.hidden {
            let (mut chosen, mut proofs) = (parts.clone(), Vec::new());
            for part in &mut chosen {
                proofs.push(self.show_in_call(fit, *shorter, part.term)?);
                part.term = fit.term(x, part.term);
            }
            outlives.push(self.by_parts(&chosen, proofs, "within_both", &[]).1);
        }

        let (call, mut late) = (
            self.at_position("regions", fit.position_of_call()),
            Vec::new(),
        );
        for lifetime in &fit.late {
            late.push(self.show_within(fit, call, *lifetime)?);
        }
        let (mut free, mut are_alive) = (Vec::new(), Vec::new());
        for (_, found) in &fit.alive {
            free.push(found.life);
            are_alive.push(found.proof);
        }
        Ok(x.call(
            "serving",
            &[
                fit.by_key(x),
                numbers(x, &fit.keys_of_call()),
                x.list(&free),
                x.refl(),
                x.nested(&are_alive, x.unit()),
                x.nested(&late, x.unit()),
                takes,
                gives,
                x.function(&["implied"], x.nested(&outlives, x.unit())),
            ],
        ))
    }

    fn show_passed(&mut self, fit: &Fit<'a>, passed: &Passed<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, mut sources, mut targets, mut proofs) = (
            self.exprs,
            Vec::new(),
            Vec::new(),
            Vec::new(),
        );
        for &Varied { from, to, variance } in &passed.lifetimes {
            let (source, target) = (fit.term(x, from), fit.term(x, to));
            proofs.push(match variance {
                Variance::Covariant => self.show_within(fit, to, from)?,
                Variance::Contravariant => self.show_within(fit, from, to)?,
                Variance::Invariant if source == target => x.refl(),
                Variance::Invariant => return self.unsupported(MUST_OUTLIVE),
            });
            sources.push(source);
            targets.push(target);
        }
        if sources == targets {
            return Ok(x.library("sub_same"));
        }

        let (mut variances, mut listed) = (Vec::new(), Vec::new());
        self.variances_in(&passed.ty, Variance::Covariant, &mut variances);
        for (_, variance) in &variances {
            listed.push(variance_term(x, *variance));
        }
        Ok(x.call(
            "by_variances",
            &[
                x.function(&["regions"], self.type_name(&passed.ty)),
                x.list(&listed),
                self.subtyping(&passed.ty, &variances)?,
                x.list(&sources),
                x.list(&targets),
                x.nested(&proofs, x.unit()),
            ],
        ))
    }

    fn show_within(
        &mut self,
        fit: &Fit<'a>,
        shorter: Expr<'a>,
        longer: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut each) = (self.exprs, Vec::new());
        let (all, wanted) = (fit.keys(x, shorter), fit.keys(x, longer));
        for &key in &wanted {
            each.push(self.show_ends_with(fit, &all, key)?);
        }
        Ok(fit.within_each(x, &wanted, &each))
    }

    /// The same, given what a call shows.
    fn show_in_call(
        &mut self,
        fit: &Fit<'a>,
        shorter: Expr<'a>,
        longer: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut each) = (self.exprs, Vec::new());
        let (all, wanted) = (fit.keys(x, shorter), fit.keys(x, longer));
        for &key in &wanted {
            each.push(match fit.by_call(x, &all, key) {
                Some(shown) => shown,
                None => self.show_ends_with(fit, &all, key)?,
            });
        }
        Ok(fit.within_each(x, &wanted, &each))
    }

    /// That the meet of some keys ends with another key.
    fn show_ends_with(
        &mut self,
        fit: &Fit<'a>,
        all: &[u32],
        key: u32,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        if all.contains(&key) {
            return Ok(fit.within_some(x, all, &[key]));
        }
        let Some(longer) = fit.testable(x, key) else {
            return self.unsupported(MUST_OUTLIVE);
        };

        for &one in all {
            let Some(shorter) = fit.testable(x, one) else {
                continue;
            };
            if let Some(tested) = self.known_bound(shorter, longer)? {
                return Ok(x.call("within_in_turn", &[fit.within_some(x, all, &[one]), tested]));
            }
        }
        self.unsupported(if fit.of_maker.contains(&longer) {
            MUST_HOLD
        } else if all == fit.keys_of_call().as_slice() {
            MUST_LAST
        } else {
            MUST_OUTLIVE
        })
    }
}
