// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A method meets a bound if what the bound says of each `T: 'a` gives what the method assumes.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::Called;
use crate::callees::meets::UNKNOWN_BOUND;
use crate::callees::objects::{Listed, Picked};
use crate::callees::pointer_methods::as_closure;
use crate::items::Member;
use crate::terms::expr::{Expr, Node, count, plus};
use crate::terms::instances::Type;
use statements::{Region, Terms, Value, is_of_owner};
use types::{HeadRef, Lifetime};

/// In each, the second outlives the first.
pub(crate) type Pairs<'a> = Vec<(Expr<'a>, Expr<'a>)>;

/// How many of a method's pairs are the same in every bound and impl. They come first.
pub(crate) fn kept_pairs(member: Member<'_>) -> usize {
    let mut pairs = member.declared.related_lifetimes();
    pairs.retain(|it| !is_of_owner(member.declared, it.0, it.1));
    pairs.len()
}

impl<'a> Builder<'a> {
    /// One of the lifetimes that each call of the method picks.
    pub(crate) fn lifetime_of_call(&self, index: u32) -> Expr<'a> {
        let x = self.exprs;
        x.call(
            "picked_by_call",
            &[
                x.field(x.the("of-call"), "0"),
                x.pair(x.number(index), x.unit()),
            ],
        )
    }

    pub(crate) fn assuming(
        &self,
        member: Member<'a>,
        pairs: &[(Expr<'a>, Expr<'a>)],
    ) -> Member<'a> {
        let (x, mut all) = (self.exprs, Vec::new());
        for (shorter, longer) in pairs {
            all.push(x.pair(*shorter, *longer));
        }
        Member {
            index: member.index,
            declared: member.declared,
            assumes: Some(x.list(&all)),
            provisos: member.provisos,
        }
    }

    /// A method as one of a callee's bounds has it. `terms` is the callee's scope.
    pub(crate) fn as_bounded(
        &mut self,
        terms: &mut Terms<'a>,
        bound: &Value<'a>,
        member: Member<'a>,
        called: &Called<'a>,
    ) -> Result<Member<'a>, Unsupported> {
        let stated = self.stated(terms.bounds_of_method(bound, member.declared))?;
        let pairs = self.translate_pairs(terms, &stated, member, called)?;
        let mut bounded = self.assuming(member, &pairs);
        bounded.provisos = self.provisos_asked(terms, bound, called)?;
        Ok(bounded)
    }

    /// It stands for a generic method's lifetime, until its arguments are picked.
    fn lifetime_to_pick(&self, index: usize) -> Expr<'a> {
        self.exprs.the(&format!("to-pick-{index}"))
    }

    fn of_each_call(&self, region: Region, member: Member<'a>) -> Option<Expr<'a>> {
        match region {
            Region::OfCall(index) => Some(self.lifetime_of_call(index)),
            Region::Argument(index)
                if member
                    .declared
                    .is_picked_with_bounds(Lifetime::Declared(index)) => Some(self.lifetime_to_pick(
                index as usize,
            )),
            Region::Bound { index, .. } => Some(self.lifetime_of_call(plus(
                count(member.late_count()),
                index,
            ))),
            _ => None,
        }
    }

    fn translate_pairs(
        &mut self,
        terms: &mut Terms<'a>,
        stated: &[(Region, Region)],
        member: Member<'a>,
        called: &Called<'a>,
    ) -> Result<Pairs<'a>, Unsupported> {
        let mut pairs = Vec::new();
        for (shorter, longer) in stated {
            let first = self.translate_side(terms, *shorter, member, called)?;
            pairs.push((first, self.translate_side(terms, *longer, member, called)?));
        }
        Ok(pairs)
    }

    fn translate_side(
        &mut self,
        terms: &mut Terms<'a>,
        region: Region,
        member: Member<'a>,
        called: &Called<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        match self.of_each_call(region, member) {
            Some(picked) => Ok(picked),
            None => self.life_at(terms, region, called),
        }
    }

    /// The same for pairs in the function's own scope.
    fn own_pairs(
        &self,
        terms: &Terms<'a>,
        stated: &[(Region, Region)],
        member: Member<'a>,
        variables: &[Expr<'a>],
    ) -> Pairs<'a> {
        let side = |region: Region| match self.of_each_call(region, member) {
            Some(picked) => picked,
            None => self.own_region(terms, region, variables),
        };
        let mut pairs = Vec::new();
        for (shorter, longer) in stated {
            pairs.push((side(*shorter), side(*longer)));
        }
        pairs
    }

    /// What a call through a `dyn` shows of the lifetimes that its bound binds.
    pub(crate) fn related_in_dyn(&self, listed: &Listed<'a>) -> Result<Pairs<'a>, Unsupported> {
        if listed.binds == 0 || !listed.of.is_for_calls() {
            return Ok(Vec::new());
        }
        let (terms, bound, variables) = self.in_own_scope(&listed.bound)?;
        let stated = statements::related_in_dyn(&bound);
        Ok(self.own_pairs(&terms, &stated, listed.member(), &variables))
    }

    /// A witness's method as a `dyn` has it. The hidden type also outlives whatever it lends for.
    pub(crate) fn as_listed(
        &mut self,
        listed: &Listed<'a>,
        witness: &Type<'a>,
    ) -> Result<Member<'a>, Unsupported> {
        let (member, mut of_call) = (listed.member(), Vec::new());
        for index in 0..plus(count(member.late_count()), listed.binds) {
            of_call.push(self.lifetime_of_call(index));
        }

        let mut pairs = self.related_in_dyn(listed)?;
        for lent in self.lent_lifetimes(listed, &Picked::of(listed, &of_call)) {
            pairs.push((lent, self.hidden_life(witness, member)?));
        }
        if pairs.is_empty() {
            return Ok(member);
        }
        Ok(self.assuming(member, &pairs))
    }

    pub(crate) fn assumed_by_bound(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<Pairs<'a>, Unsupported> {
        let mut pairs = Vec::new();
        let Some(list) = member.assumes else {
            let all = member.declared.item().generics().lifetimes().len();
            let inherited = count(all.saturating_sub(member.late_count()));
            for lifetime in member.declared.outlived_by_self() {
                if let Lifetime::Declared(index) = lifetime
                    && member.declared.is_picked_with_bounds(lifetime)
                {
                    let life = self.hidden_life(witness, member)?;
                    pairs.push((self.lifetime_to_pick(index as usize), life));
                } else if let Lifetime::Declared(index) = lifetime
                    && let Some(own) = index.checked_sub(inherited)
                {
                    let life = self.hidden_life(witness, member)?;
                    pairs.push((self.lifetime_of_call(own), life));
                }
            }
            return Ok(pairs);
        };

        for pair in &self.keys_in(list) {
            if let Node::Pair(shorter, longer) = self.exprs.node(*pair) {
                pairs.push((shorter, longer));
            }
        }
        Ok(pairs)
    }

    pub(crate) fn assumed_by_code(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<Pairs<'a>, Unsupported> {
        if self.is_assumed(witness) {
            let (mut terms, value, variables) = self.in_own_scope(witness)?;
            let stated = self.stated(terms.bounds_of_method(&value, member.declared))?;
            return Ok(self.own_pairs(&terms, &stated, member, &variables));
        }
        if let Some(pointer) = &as_closure(witness) {
            return self.assumed_by_pointer(pointer, member);
        }
        if let HeadRef::Impl(owner) = witness.named
            && member.given_by(owner).is_some_and(|it| it.called_with().is_some()
                || !it.outliving_in_call().is_empty())
            && let Some(method) = &self.method_of(witness, member)
        {
            return self.assumed_by_method(method, member);
        }
        Ok(Vec::new())
    }

    fn assumed_by_method(
        &mut self,
        method: &Called<'a>,
        member: Member<'a>,
    ) -> Result<Pairs<'a>, Unsupported> {
        let mut terms = self.scope_of(method.function)?;
        let own = terms.scope.own();
        let mut stated = Vec::new();
        for (shorter, longer) in self.stated(terms.type_bounds(method.function.declared, &own))? {
            stated.push((
                self.region_in_trait(method.function, member, shorter)?,
                longer,
            ));
        }
        self.translate_pairs(&mut terms, &stated, member, method)
    }

    /// What a `dyn` picks for its hidden type. For one of the function's own bounds, it ends with all that the method assumes.
    pub(crate) fn hidden_life(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let mut life = self.meet_of(&self.hidden_parts(witness)?);
        if self.is_assumed(witness) {
            for (_, longer) in self.assumed_by_code(witness, member)? {
                if longer != self.exprs.list(&[])
                    && !self.parts_in(life).iter().any(|it| it.term == longer)
                {
                    life = self.exprs.call("meet_of", &[longer, life]);
                }
            }
        }
        Ok(life)
    }

    /// A method's callable, with the pairs that a `dyn` gives it.
    pub(crate) fn as_a_dyn_has_it(
        &mut self,
        code: Expr<'a>,
        witness: &Type<'a>,
        member: Member<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (given, own) = (
            self.assumed_by_bound(witness, member)?,
            self.assumed_by_code(witness, member)?,
        );
        let (x, listed) = (self.exprs, self.assuming(member, &given).assumes);
        Ok(
            match listed.filter(|_| member.assumes.is_some()
                || listed != self.assuming(member, &own).assumes)
            {
                Some(pairs) => x.call(
                    "with_implied",
                    &[
                        code,
                        self.kept_count(member),
                        x.function(&["of-call"], pairs),
                    ],
                ),
                None => code,
            },
        )
    }

    fn kept_count(&self, member: Member<'a>) -> Expr<'a> {
        self.exprs.number(count(kept_pairs(member)))
    }

    /// If the two differ, the rule that takes the method with its own pairs to the bound's.
    pub(crate) fn by_implied(
        &mut self,
        member: Member<'a>,
        given: &[(Expr<'a>, Expr<'a>)],
        own: &[(Expr<'a>, Expr<'a>)],
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (x, listed) = (self.exprs, self.assuming(member, own).assumes);
        let Some(pairs) = listed.filter(|_| listed != self.assuming(member, given).assumes) else {
            return Ok(None);
        };

        Ok(Some(x.call(
            "by_implied",
            &[
                self.kept_count(member),
                x.function(&["of-call"], pairs),
                x.refl(),
                x.unit(),
                x.refl(),
                self.each_implied(given, own)?,
            ],
        )))
    }

    /// The logic's `Assumed` for an impl's generic method, or `none` if it assumes just what is written.
    pub(crate) fn assumed_by_generic(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        (declared, method): (&Called<'a>, &Called<'a>),
    ) -> Result<Expr<'a>, Unsupported> {
        let (mut given, own) = (
            self.assumed_by_bound(witness, member)?,
            self.assumed_by_method(method, member)?,
        );
        for index in member.declared.picked_lifetimes() {
            self.pick_in(
                &mut given,
                index,
                self.lifetime_at(&declared.lifetimes, index),
            );
        }

        let mut terms = self.scope_of(declared.function)?;
        let stated = self.stated(terms.own_type_bounds(member.declared, &terms.scope.own()))?;
        given.append(&mut self.translate_pairs(&mut terms, &stated, member, declared)?);

        let (x, listed) = (self.exprs, self.assuming(member, &given).assumes);
        let Some(pairs) = listed.filter(|_| listed != self.assuming(member, &own).assumes) else {
            return Ok(x.library("none"));
        };
        let (kept, gives) = (self.kept_count(member), self.each_implied(&given, &own)?);
        let assumed = x.call(
            "as_implied",
            &[
                kept,
                x.function(&["of-call"], pairs),
                x.constantly(x.refl()),
                gives,
            ],
        );
        Ok(x.call("some", &[assumed]))
    }

    /// Takes a generic method of one of the function's own bounds to the pairs that a callee's bound has.
    pub(crate) fn generic_by_implied(
        &mut self,
        witness: &Type<'a>,
        member: Member<'a>,
        shown: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut own) = (self.exprs, self.assumed_by_code(witness, member)?);
        if member.assumes.is_none() || member.assumes == self.assuming(member, &own).assumes {
            return Ok(shown);
        }

        let given = self.assumed_by_bound(witness, member)?;
        let (kept, gives) = (self.kept_count(member), self.each_implied(&given, &own)?);
        let (same, splits) = (self.identity(), x.constantly(x.refl()));
        let serves = x.call("with_its_pairs", &[kept, same, splits, gives, same]);

        let lifetimes = x.field(x.the("of-caller"), "lifetimes");
        for (position, &index) in member.declared.picked_lifetimes().iter().enumerate() {
            let picked = x.apply(lifetimes, &[x.number(count(position))]);
            self.pick_in(&mut own, index, picked);
        }
        let pairs = self.assuming(member, &own).assumes.unwrap_or(x.list(&[]));
        Ok(x.call(
            "generic_by_implied",
            &[
                kept,
                x.number(count(given.len())),
                x.function(&["of-caller", "its-ghosts", "of-call"], pairs),
                x.refl(),
                x.unit(),
                x.constantly(x.constantly(serves)),
                shown,
            ],
        ))
    }

    fn pick_in(&self, pairs: &mut Pairs<'a>, index: usize, picked: Expr<'a>) {
        for pair in pairs {
            if pair.0 == self.lifetime_to_pick(index) {
                pair.0 = picked;
            }
        }
    }

    /// Any pairs after the given ones are passed on.
    fn each_implied(
        &mut self,
        given: &[(Expr<'a>, Expr<'a>)],
        own: &[(Expr<'a>, Expr<'a>)],
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut proofs) = (self.exprs, Vec::new());
        for (shorter, longer) in own {
            let (parts, mut each) = (self.parts_in(*longer), Vec::new());
            for part in &parts {
                each.push(self.implied_bound(given, *shorter, part.term)?);
            }
            proofs.push(self.by_parts(&parts, each, "within_both", &[]).1);
        }
        let mut later = x.the("implied");
        for _ in given {
            later = x.field(later, "1");
        }
        Ok(x.function(&["of-call", "implied"], x.nested(&proofs, later)))
    }

    /// `all` shows each of the pairs.
    fn bound_among(
        &mut self,
        pairs: &[(Expr<'a>, Expr<'a>)],
        all: Expr<'a>,
        shorter: Expr<'a>,
        longer: Expr<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let (x, mut rest) = (self.exprs, all);
        for (first, life) in pairs {
            if *first == shorter
                && let Some(proof) = self.known_bound(*life, longer)?
            {
                return Ok(Some(x.call("within_in_turn", &[x.field(rest, "0"), proof])));
            }
            rest = x.field(rest, "1");
        }
        Ok(None)
    }

    fn implied_bound(
        &mut self,
        given: &[(Expr<'a>, Expr<'a>)],
        shorter: Expr<'a>,
        longer: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let x = self.exprs;
        if let Some(proof) = self.bound_among(given, x.the("implied"), shorter, longer)? {
            return Ok(proof);
        }
        for (all, pairs) in &self.calling.described.related.clone() {
            if let Some(proof) = self.bound_among(pairs, *all, shorter, longer)? {
                return Ok(proof);
            }
        }

        if x.split(shorter, "picked_by_call").is_none() {
            return self.show_outlived(shorter, longer);
        }
        match self.known_bound(x.list(&[]), longer)? {
            Some(proof) => Ok(x.call("within_forever", &[proof])),
            None => self.unsupported(UNKNOWN_BOUND),
        }
    }
}
