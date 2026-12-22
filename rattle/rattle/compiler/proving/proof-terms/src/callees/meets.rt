// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A type's lifetime is a meet of others, so each fact about it is shown or used part by part.

mod joint;

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, Need};
use crate::callees::by_lifetimes::is_an_argument;
use crate::callees::relaxed::{OwnLifetime, Span};
use crate::flow::openings::Site;
use crate::terms::expr::{Expr, Node, count};
use crate::terms::instances::Type;
use crate::terms::naming::BY_KEY;
use joint::Above;
use statements::{Region, Scope, Sort, Terms, Value};

pub(crate) const UNKNOWN_BOUND: &str =
    "a call that needs a bound between lifetimes which the function's trait doesn't have; write the bound in the trait";

/// One of the lifetimes in such a meet.
#[derive(Clone, Copy)]
pub(crate) struct Part<'a> {
    pub(crate) term: Expr<'a>,
    /// In the function's own scope, where a slot is a hidden lifetime unless the witness is its own impl's.
    pub(crate) region: Region,
    /// How many meets begin here.
    opens: usize,
}

/// A meet, with a proof that it ends with each of its parts. A part by itself needs none.
#[derive(Drop)]
struct Within<'a> {
    term: Expr<'a>,
    each: Vec<Option<Expr<'a>>>,
}

impl<'a> Builder<'a> {
    pub(crate) fn hidden_parts(&self, witness: &Type<'a>) -> Result<Vec<Part<'a>>, Unsupported> {
        let (mut terms, value, variables) = self.in_own_scope(witness)?;
        Ok(self.parts_of_hidden(&mut terms, &value, &variables))
    }

    fn parts_of_hidden(
        &self,
        terms: &mut Terms<'a>,
        witness: &Value<'a>,
        variables: &[Expr<'a>],
    ) -> Vec<Part<'a>> {
        let forever = self.exprs.list(&[]);
        let Some(stated) = self.tried(terms.hidden_parts(witness)) else {
            return vec![Part {
                term: forever,
                region: Region::Static,
                opens: 0,
            }];
        };

        let mut parts = Vec::new();
        for it in &stated {
            let term = match it.region {
                Region::Static => forever,
                region => self.import_stated(terms.lifetime(region), variables),
            };
            parts.push(Part {
                term,
                region: it.region,
                opens: it.opens,
            });
        }
        parts
    }

    pub(crate) fn are_static(&self, parts: &[Part<'a>]) -> bool {
        let x = self.exprs;
        parts.iter().all(|it| it.term == x.list(&[]))
    }

    /// Gives the meet, and a proof about it from one about each part. The rule takes two lifetimes,
    /// these other arguments and the two proofs.
    pub(crate) fn by_parts(
        &self,
        parts: &[Part<'a>],
        mut proofs: Vec<Expr<'a>>,
        rule: &'static str,
        others: &[Expr<'a>],
    ) -> (Expr<'a>, Expr<'a>) {
        let (x, mut later) = (self.exprs, Vec::new());
        for part in parts.iter().rev() {
            let (mut term, mut proof) = (part.term, proofs.pop().unwrap_or(x.unit()));
            for _ in 0..part.opens {
                if let Some((next, of_next)) = later.pop() {
                    proof = x.apply(
                        x.apply(x.call(rule, &[term, next]), others),
                        &[proof, of_next],
                    );
                    term = x.call("meet_of", &[term, next]);
                }
            }
            later.push((term, proof));
        }
        later.pop().unwrap_or((x.list(&[]), x.unit()))
    }

    /// For each part, that the meet ends no later. The only part of one has no such proof.
    pub(crate) fn within_each(&self, parts: &[Part<'a>]) -> Vec<Option<Expr<'a>>> {
        let mut later = Vec::new();
        for part in parts.iter().rev() {
            let mut meet = Within {
                term: part.term,
                each: vec![None],
            };
            for _ in 0..part.opens {
                if let Some(next) = &later.pop() {
                    meet = self.within_either(&meet, next);
                }
            }
            later.push(meet);
        }

        match &later.pop() {
            Some(whole) => whole.each.clone(),
            None => Vec::new(),
        }
    }

    fn within_either(&self, first: &Within<'a>, second: &Within<'a>) -> Within<'a> {
        let (x, both, mut each) = (self.exprs, [first.term, second.term], Vec::new());
        for rest in &first.each {
            each.push(Some(self.in_turn(x.call("append_left", &both), *rest)));
        }
        for rest in &second.each {
            each.push(Some(self.in_turn(x.call("append_right", &both), *rest)));
        }
        Within {
            term: x.call("meet_of", &both),
            each,
        }
    }

    fn in_turn(&self, first: Expr<'a>, rest: Option<Expr<'a>>) -> Expr<'a> {
        match rest {
            Some(second) => self.exprs.call("within_in_turn", &[first, second]),
            None => first,
        }
    }

    /// How long the function's own bounds hold.
    pub(crate) fn bounds_lifetime(&self) -> Expr<'a> {
        self.exprs
            .call("bounds_lifetime", &[self.exprs.the("entry")])
    }

    pub(crate) fn own_region(
        &self,
        terms: &Terms<'a>,
        region: Region,
        variables: &[Expr<'a>],
    ) -> Expr<'a> {
        match region {
            Region::Static => self.exprs.list(&[]),
            _ => self.import_stated(terms.lifetime(region), variables),
        }
    }

    pub(crate) fn meet_of(&self, parts: &[Part<'a>]) -> Expr<'a> {
        self.by_parts(parts, Vec::new(), "within_both", &[]).0
    }

    /// The reverse of `meet_of`.
    pub(crate) fn parts_in(&self, meet: Expr<'a>) -> Vec<Part<'a>> {
        let (mut parts, mut opens, mut pending) = (Vec::new(), 0usize, vec![meet]);
        while let Some(term) = pending.pop() {
            if let Some((first, second)) = self.exprs.split(term, "meet_of") {
                opens = opens.saturating_add(1);
                pending.push(second);
                pending.push(first);
                continue;
            }

            let region = match self.as_own_lifetime(term) {
                Some(OwnLifetime::InSlot(slot)) => Region::Slot(slot),
                _ => Region::Local(0),
            };
            parts.push(Part {
                term,
                region,
                opens,
            });
            opens = 0;
        }
        parts
    }

    pub(crate) fn lifetime_with_key(&self, key: u32) -> Expr<'a> {
        let (x, number) = (self.exprs, self.exprs.number(key));
        for site in &self.openings.around() {
            if self.is_local_key(number) && self.keys_of_dyn(site).contains(&key) {
                return x.call(
                    "fixed_by",
                    &[
                        x.the(&statements::opened_variable(site.hidden.parameter)),
                        number,
                    ],
                );
            }
        }
        x.call(
            "region_at",
            &[x.the("entry"), x.number(key.saturating_sub(1))],
        )
    }

    /// Each hidden type's parameter with its `dyn`'s key, if that has at most one, and it lasts the call. `'static` has 0.
    fn opened_keys(&self) -> Vec<(u32, u32)> {
        let mut keys = Vec::new();
        for site in &self.openings.around() {
            match self.keys_of_dyn(site).as_slice() {
                [] => keys.push((site.hidden.parameter, 0)),
                [only] if *only < self.first_local_key() => {
                    keys.push((site.hidden.parameter, *only))
                }
                _ => {}
            }
        }
        keys
    }

    pub(crate) fn opened_lives(&self) -> Vec<(u32, Region)> {
        let mut lives = Vec::new();
        for (parameter, key) in self.opened_keys() {
            lives.push((
                parameter,
                match key.checked_sub(1) {
                    Some(index) => Region::Listed(BY_KEY, index),
                    None => Region::Static,
                },
            ));
        }
        lives
    }

    /// Those of an opened `dyn`'s own lifetime.
    pub(crate) fn keys_of_dyn(&self, site: &Site<'a>) -> Vec<u32> {
        let mut keys = Vec::new();
        for key in &self.keys_in(site.region) {
            if let Node::Number(it) = self.exprs.node(*key) {
                keys.push(count(it as usize));
            }
        }
        keys
    }

    pub(crate) fn as_own_lifetime(&self, term: Expr<'a>) -> Option<OwnLifetime> {
        for site in &self.openings.around() {
            for &key in &self.keys_of_dyn(site) {
                if key > 0 && term == self.lifetime_with_key(key) {
                    return Some(OwnLifetime::WithKey(key));
                }
            }
        }
        if term == self.bounds_lifetime() {
            return Some(OwnLifetime::OfBounds);
        }
        if term == self.exprs.list(&[]) || self.position_of(term) != self.exprs.number(0) {
            return None;
        }

        let (terms, variables) = (self.terms(), self.first_variables());
        for slot in terms.scope.slots() {
            if matches!(slot.sort, Sort::Lifetime | Sort::HiddenLifetime)
                && self.own_region(&terms, Region::Slot(slot.index), &variables) == term
            {
                return Some(OwnLifetime::InSlot(slot.index));
            }
        }
        None
    }

    /// See `Terms::narrowed_life`.
    pub(crate) fn narrowed_life(
        &self,
        callee: &Terms<'a>,
        slot: usize,
        called: &Called<'a>,
    ) -> Option<Expr<'a>> {
        // A closure's generics are picked as if it used every type, though its contract forgets some lives.
        let whole = self.scope_if_forgetful(callee);
        let scope = whole.as_ref().unwrap_or(&callee.scope);
        if !self.own_scope.may_narrow(scope, slot) {
            return None;
        }
        let (mut terms, mut variables) = (self.terms(), self.first_variables());
        let (lifetimes, levels) = (&called.lifetimes, called.function.levels);
        let at = self
            .evaluate_all(
                &mut terms,
                lifetimes,
                levels,
                &called.arguments,
                &mut variables,
            )
            .ok()?;

        let mut all = Vec::new();
        for region in self.tried(terms.narrowed_life(scope, slot, &at))? {
            all.push(match self.calling.described.of_bound(region) {
                Some(position) => position,
                None => self.own_region(&terms, region, &variables),
            });
        }

        let mut life = all.pop()?;
        while let Some(earlier) = all.pop() {
            life = self.exprs.call("meet_of", &[earlier, life]);
        }
        Some(life)
    }

    fn scope_if_forgetful(&self, callee: &Terms<'a>) -> Option<Scope<'a>> {
        for slot in callee.scope.slots() {
            if callee.scope.is_forgotten(slot.index) {
                return self.tried(Scope::new(callee.item));
            }
        }
        None
    }

    /// One of a callee's lifetimes, or of its type variables'. `terms` is its scope.
    pub(crate) fn life_at(
        &mut self,
        terms: &mut Terms<'a>,
        region: Region,
        called: &Called<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let slot = match region {
            Region::Slot(index) => terms.scope.slots().get(index).cloned(),
            _ => None,
        };
        match &slot {
            Some(it) if it.sort == Sort::HiddenLifetime => {
                if let Some(life) = self.narrowed_life(terms, it.index, called) {
                    return Ok(life);
                }
                let ty = self.hidden_owner(terms, &it.path, called)?;
                Ok(self.meet_of(&self.hidden_parts(&ty)?))
            }
            _ => Ok(self.translate_region(terms, region, called, &[])),
        }
    }

    /// The meet of several, as a contract writes it.
    pub(crate) fn span_at(
        &mut self,
        terms: &mut Terms<'a>,
        regions: &[Region],
        called: Option<&Called<'a>>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, mut span) = (self.exprs, None);
        for region in regions.iter().rev() {
            let life = match called {
                Some(it) => self.life_at(terms, *region, it)?,
                None => self.own_region(terms, *region, &self.first_variables()),
            };
            span = Some(match span {
                Some(later) => x.call("meet_of", &[life, later]),
                None => life,
            });
        }
        Ok(span.unwrap_or(x.list(&[])))
    }

    /// The keys of one that isn't a meet. There are none if the checker doesn't know it.
    fn region_of_part(&self, term: Expr<'a>) -> Option<Expr<'a>> {
        let x = self.exprs;
        let key = match self.as_own_lifetime(term).or(self.own_at_position(term)) {
            Some(OwnLifetime::InSlot(slot)) => self.key_of(&self.terms(), Region::Slot(slot)),
            Some(OwnLifetime::WithKey(key)) => key,
            Some(OwnLifetime::OfBounds) if self.has_bounds_key => self.bounds_key(),
            None if self.is_picked_later(term) || is_an_argument(x, self.position_of(term)) => {
                return None;
            }
            None if term == x.list(&[]) || self.position_of(term) != x.number(0) => {
                return Some(self.region_in_call(term));
            }
            _ => return None,
        };
        Some(x.list(&[x.number(key)]))
    }

    /// One that isn't a meet, as one of the call's lifetimes.
    pub(crate) fn placed(&mut self, term: Expr<'a>) -> Expr<'a> {
        match self.as_own_lifetime(term) {
            Some(own) => self.position_in_own(own),
            None => term,
        }
    }

    /// That a meet ends no later than a lifetime which isn't one, if it has that or the checker will find so.
    pub(crate) fn known_bound(
        &mut self,
        shorter: Expr<'a>,
        longer: Expr<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let x = self.exprs;
        if longer == x.list(&[]) {
            return Ok(Some(x.library("within_static")));
        }

        let mut above = self.lifetimes_around(shorter);
        let known = above.len();
        if let Some(proof) = self.bound_from(&above, longer)? {
            return Ok(Some(proof));
        }
        self.add_by_joints(&mut above)?;
        self.bound_from(above.get(known..).unwrap_or(&[]), longer)
    }

    fn bound_from(
        &mut self,
        above: &[Above<'a>],
        longer: Expr<'a>,
    ) -> Result<Option<Expr<'a>>, Unsupported> {
        let x = self.exprs;
        for (term, proof) in above {
            if *term == longer {
                return Ok(Some(proof.unwrap_or(x.call("within_itself", &[longer]))));
            }
        }
        for (term, proof) in above {
            if self.ends_no_later(*term, longer)? {
                let (first, second) = (self.placed(*term), self.placed(longer));
                let tested = self.witness_bound(first, second);
                return Ok(Some(match proof {
                    Some(within) => x.call("within_in_turn", &[*within, tested]),
                    None => tested,
                }));
            }
        }
        Ok(None)
    }

    /// A meet's parts, and those of what they are supposed to end within. Each has a proof that the meet ends no later.
    fn lifetimes_around(&self, meet: Expr<'a>) -> Vec<(Expr<'a>, Option<Expr<'a>>)> {
        let mut all = self.parts_around(meet, None);
        for it in self.calling.described.supposed.iter().rev() {
            if let Some(&(_, first)) = all.iter().find(|part| part.0 == it.shorter) {
                let proof = match first {
                    Some(within) => self.in_turn(within, Some(it.proof)),
                    None => it.proof,
                };
                all.append(&mut self.parts_around(it.longer, Some(proof)));
            }
        }
        all
    }

    /// Each part of a meet. `first` shows that some lifetime ends no later than the meet, unless it is the meet.
    fn parts_around(
        &self,
        meet: Expr<'a>,
        first: Option<Expr<'a>>,
    ) -> Vec<(Expr<'a>, Option<Expr<'a>>)> {
        let (parts, mut all) = (self.parts_in(meet), Vec::new());
        let each = self.within_each(&parts);
        for (part, rest) in parts.iter().zip(each.iter()) {
            all.push((
                part.term,
                match first {
                    Some(within) => Some(self.in_turn(within, *rest)),
                    None => *rest,
                },
            ));
        }
        all
    }

    fn ends_no_later(&self, shorter: Expr<'a>, longer: Expr<'a>) -> Result<bool, Unsupported> {
        let (Some(first), Some(second)) = (
            self.region_of_part(shorter),
            self.region_of_part(longer),
        ) else {
            return Ok(false);
        };
        for key in &self.keys_in(second) {
            if !self.ends_with(first, *key)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Either may be a meet. The checker alone decides a bound between two of the call's lifetimes.
    pub(crate) fn show_outlived(
        &mut self,
        shorter: Expr<'a>,
        longer: Expr<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let (parts, mut proofs) = (self.parts_in(longer), Vec::new());
        for part in &parts {
            proofs.push(match self.known_bound(shorter, part.term)? {
                Some(proof) => proof,
                None if self.is_of_the_call(shorter) && self.is_of_the_call(part.term) => {
                    self.doubt = self.doubt.or(Some(UNKNOWN_BOUND));
                    self.witness_bound(shorter, part.term)
                }
                // Nothing is known of a pointer's code's lifetimes until they are fitted.
                None
                    if self.calling.described.pointer_tokens.is_some()
                        && self.exprs.split(shorter, "meet_of").is_none() => {
                    let both = (self.placed(shorter), self.placed(part.term));
                    self.witness_bound(both.0, both.1)
                }
                None => return self.unsupported(UNKNOWN_BOUND),
            });
        }
        Ok(self.by_parts(&parts, proofs, "within_both", &[]).1)
    }

    fn is_of_the_call(&self, lifetime: Expr<'a>) -> bool {
        self.exprs.split(lifetime, "meet_of").is_none() && self.as_own_lifetime(lifetime).is_none()
    }

    // What a call needs

    /// That a witness's hidden lifetime lasts.
    pub(crate) fn hidden_need(&self, witness: &Type<'a>) -> Result<Need<'a>, Unsupported> {
        Ok(match self.hidden_parts(witness)?.as_slice() {
            [only] => lasting(*only),
            _ => Need::MeetLasts(witness.clone()),
        })
    }

    pub(crate) fn show_meet_lasts(
        &mut self,
        witness: &Type<'a>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        self.show_parts_last(self.hidden_parts(witness)?, span)
    }

    pub(crate) fn show_parts_last(
        &mut self,
        parts: Vec<Part<'a>>,
        span: Span<'a>,
    ) -> Result<Expr<'a>, Unsupported> {
        let mut proofs = Vec::new();
        for part in &parts {
            proofs.push(match (span, &self.own_constraint(&lasting(*part))) {
                (Span::TheCall, Some((position, constraint))) => self.show_own(
                    *position, constraint, span,
                )?,
                _ => self.show_lasts(part.term, span)?,
            });
        }
        Ok(
            self.by_parts(&parts, proofs, "both_last", &[self.exprs.refl()])
                .1,
        )
    }

    /// Adds a pair of positions for each part of each hidden lifetime that the callee's signature bounds.
    /// Gives the table's `merges`.
    pub(crate) fn add_hidden_bounds(
        &mut self,
        called: &Called<'a>,
        bounds: &mut Vec<Expr<'a>>,
    ) -> Result<Vec<Expr<'a>>, Unsupported> {
        let (x, mut merges) = (self.exprs, Vec::new());
        for (shorter, longer) in self.assumed_by_callee(called)? {
            let (parts, first) = (
                self.parts_in(longer),
                bounds.len().saturating_sub(merges.len()),
            );
            for part in &parts {
                if !self.ends_no_later(shorter, part.term)? {
                    return self.unsupported(UNKNOWN_BOUND);
                }
                let both = (self.placed(shorter), self.placed(part.term));
                bounds.push(x.pair(self.position_of(both.0), self.position_of(both.1)));
            }
            for (offset, part) in parts.iter().enumerate().rev() {
                for _ in 0..part.opens {
                    merges.push(x.number(count(first.saturating_add(offset))));
                }
            }
        }
        Ok(merges)
    }

    /// Gives each of the function's own lifetimes in those bounds its position, before a meaning lists them.
    pub(crate) fn place_hidden_bounds(&mut self, called: &Called<'a>) -> Result<(), Unsupported> {
        self.add_hidden_bounds(called, &mut Vec::new())?;
        Ok(())
    }

    /// What each `T: 'a` asks of this call.
    pub(crate) fn assumed_by_callee(
        &mut self,
        called: &Called<'a>,
    ) -> Result<Vec<(Expr<'a>, Expr<'a>)>, Unsupported> {
        let (declared, mut pairs) = (called.function.declared, Vec::new());
        let Some((witness, _)) = &called.bound else {
            let mut terms = self.scope_of(called.function)?;
            let own = terms.scope.own();
            for (shorter, longer) in self.stated(terms.type_bounds(declared, &own))? {
                let first = self.translate_region(&terms, shorter, called, &[]);
                pairs.push((first, self.life_at(&mut terms, longer, called)?));
            }
            return Ok(pairs);
        };

        let (mut terms, value, variables) = self.in_own_scope(witness)?;
        for (shorter, longer) in self.stated(terms.bounds_of_method(&value, declared))? {
            let first = match shorter {
                Region::Slot(_) => self.own_region(&terms, shorter, &variables),
                Region::Argument(index)
                    if declared.picked_lifetimes().contains(&(index as usize)) => self.lifetime_at(
                    &called.lifetimes,
                    index as usize,
                ),
                _ => self.translate_region(&terms, shorter, called, &variables),
            };
            let second = match longer {
                Region::Bound { .. } => self.translate_region(&terms, longer, called, &variables),
                _ => self.own_region(&terms, longer, &variables),
            };
            pairs.push((first, second));
        }

        let mut of_method = self.scope_of(called.function)?;
        for (shorter, longer) in self.stated(of_method.own_type_bounds(
            declared,
            &of_method.scope.own(),
        ))? {
            let first = self.translate_region(&of_method, shorter, called, &[]);
            pairs.push((first, self.life_at(&mut of_method, longer, called)?));
        }
        Ok(pairs)
    }
}

fn lasting<'a>(part: Part<'a>) -> Need<'a> {
    match part.region {
        Region::Slot(slot) => Need::HiddenLasts(slot),
        _ => Need::Lasts(part.term),
    }
}
