// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Bounds that reach one trait by two routes, as `T: Hash + Eq` reaches `PartialEq`.
//!
//! Each route keeps its own witness, but only the first has a slot for its members. So a caller has to
//! show that both witnesses' methods meet those.

use super::{Arguments, Form, Scope, Shape, Value};
use crate::{Error, Feature};
use base::ItemId;
use types::{BoundRef, TraitRef};

#[derive(Drop)]
pub(super) struct Route<'a> {
    sharing: Sharing,
    /// It may be the witness itself, or an impl.
    first: Value<'a>,
    path: Vec<u32>,
    first_path: Vec<u32>,
    ghost has_path: { 0 < length path },
}

impl<'a> Clone for Route<'a> {
    ghost is_clone = { λ _ _. ⊤ };

    fn clone(&self) -> Self {
        Route {
            sharing: self.sharing,
            first: self.first.clone(),
            path: self.path.clone(),
            first_path: self.first_path.clone(),
        }
    }
}

/// Two bounds share their members only if they have the same `reason` and `apart`.
#[derive(Clone, Copy)]
pub(super) struct Sharing {
    /// The nearest trait that shares its members, among the bound's own and those that led to it. Those
    /// members have this bound's in their type.
    reason: Option<ItemId>,
    /// The number of the nearest witness that keeps a part on the way apart.
    apart: Option<usize>,
    may_use_impls: bool,
}

impl Sharing {
    pub(super) fn outermost(may_use_impls: bool) -> Self {
        Sharing {
            reason: None,
            apart: None,
            may_use_impls,
        }
    }

    pub(super) fn at(mut self, of: TraitRef<'_>) -> Self {
        if of.shares_members() {
            self.reason = Some(of.id());
        }
        self
    }

    pub(super) fn in_part(mut self, of: TraitRef<'_>, witness: &Value<'_>, index: u32) -> Self {
        if of.keeps_apart(index as usize) {
            self.apart = Some(witness.number());
            self.may_use_impls = false;
        }
        self
    }

    pub(super) fn in_family(mut self) -> Self {
        self.reason = None;
        self.may_use_impls = false;
        self
    }
}

impl<'a> Scope<'a> {
    /// Call it once the witness has all its parts. `known` is its impl, which is first if no bound is.
    pub(super) fn add_route(
        &mut self,
        witness: &Value<'a>,
        path: &[u32],
        sharing: Sharing,
        earlier: &[Value<'a>],
        known: Option<&Value<'a>>,
    )
        requires { 0 < length path.now }
    {
        if sharing.reason.is_none() {
            return;
        }

        let (mut first, mut first_path) = (witness.clone(), path.to_vec());
        for other in earlier {
            if let Some(route) = self.routes.get(&other.number())
                && route.sharing.reason == sharing.reason
                && route.sharing.apart == sharing.apart
                && self.is_same_bound(witness, other)
            {
                first = route.first.clone();
                first_path = route.first_path.clone();
                break;
            }
        }

        if let Some(found) = known
            && first.is(witness)
            && self.has_known_parts(witness)
        {
            first = found.clone();
        }

        let route = Route {
            sharing,
            first,
            path: path.to_vec(),
            first_path,
        };
        self.routes.insert(witness.number(), route);
    }

    /// An impl's members have its parts' in their type, so none of those can be assumed.
    fn has_known_parts(&self, witness: &Value<'a>) -> bool {
        let Form::Assumed(whole) = witness.form() else {
            return false;
        };
        for (index, part) in self.parts_of(witness).iter().enumerate().skip(1) {
            let is_known = match self.first_route(part).form() {
                Form::Assumed(of) => of.get().is_marker(),
                Form::Impl(_) | Form::BuiltIn(..) => true,
                _ => false,
            };
            if !is_known && !whole.leaves_out(index) {
                return false;
            }
        }
        true
    }

    /// The impl for a part of the trait `of`, if it is known. `outer` is that of the whole.
    pub(super) fn known_part(
        &mut self,
        sharing: Sharing,
        outer: Option<&Value<'a>>,
        of: TraitRef<'a>,
        index: u32,
        bound: BoundRef<'a>,
        at: &Arguments<'a>,
    ) -> Result<Option<Value<'a>>, Error> {
        if !sharing.may_use_impls {
            return Ok(None);
        }
        if let Some(whole) = outer
            && whole.as_impl().is_some()
        {
            return Ok(Some(self.part(whole, index)?));
        }

        let wanted = self.evaluate_bound(bound, at)?;
        let Shape::Built(head) = wanted.value(0)?.shape() else {
            return Ok(None);
        };
        for it in of.impls_for_condition(index as usize, head) {
            let own = self.evaluate_bound(it.bound, &Arguments::none())?;
            if are_same_arguments(&own, &wanted) {
                return Ok(Some(self.add_node(Form::Impl(it), Arguments::none(), &[])));
            }
        }
        Ok(None)
    }

    /// Like `add_route`, for a bound on a family that takes types, which shares only with that family's others.
    pub(super) fn add_applied_route(&mut self, witness: &Value<'a>, root: &Value<'a>, path: &[u32])
        requires { 0 < length path.now }
    {
        let (mut sharing, mut earlier) = (Sharing::outermost(false), Vec::new());
        for it in &self.applied {
            if let Form::Assumed(of) = it.value.form()
                && it.root.is(root)
            {
                if path.starts_with(it.path.as_slice()) {
                    sharing = sharing.at(*of);
                    if let Some(index) = path.get(it.path.len())
                        && !it.value.is(root)
                    {
                        sharing = sharing.in_part(*of, &it.value, *index);
                    }
                }
                earlier.push(it.value.clone());
            }
        }
        self.add_route(witness, path, sharing, &earlier, None);
    }

    /// The witness whose members stand for this one's.
    pub fn first_route(&self, witness: &Value<'a>) -> Value<'a> {
        let general = witness.general();
        match self.routes.get(&general.number()) {
            Some(route) if !route.first.is(&general) => route.first.clone(),
            _ => witness.clone(),
        }
    }

    fn is_same_bound(&self, one: &Value<'a>, other: &Value<'a>) -> bool {
        if !are_alike(one, other) {
            return false;
        }
        let (these, those) = (self.parts_of(one), self.parts_of(other));
        for (this, that) in these.iter().zip(those.iter()) {
            if !self.is_same_part(this, that) {
                return false;
            }
        }
        true
    }

    fn is_same_part(&self, one: &Value<'a>, other: &Value<'a>) -> bool {
        let Form::Assumed(of) = one.form() else {
            return are_alike(one, other);
        };
        let (this, that) = (self.first_route(one), self.first_route(other));
        of.get().is_marker() || self.is_left_out(one) || this.general().is(&that.general())
    }

    /// Refuses arguments for another item that give two of its routes different impls. antt would too.
    pub(crate) fn check_routes(
        &mut self,
        other: &Scope<'a>,
        path: &[u32],
        at: &Arguments<'a>,
    ) -> Result<(), Error>
        requires { 0 < length path.now }
    {
        for route in other.routes.values() {
            if route.first.as_impl().is_some() && route.first_path.as_slice().starts_with(path) {
                let given = self.follow(&route.path, at)?;
                if self.are_known_to_differ(route.first.clone(), given) {
                    return Err(Error::Unsupported(Feature::RoutesDiffer));
                }
            }
            if route.first_path.as_slice() == path && route.path != route.first_path {
                let (first, later) = (self.follow(path, at)?, self.follow(&route.path, at)?);
                if self.are_known_to_differ(first, later) {
                    return Err(Error::Unsupported(Feature::RoutesDiffer));
                }
            }
        }
        Ok(())
    }

    fn are_known_to_differ(&self, first: Value<'a>, later: Value<'a>) -> bool {
        let mut pending = vec![(first, later)];
        while let Some((one, other)) = pending.pop() {
            let (Some(this), Some(that)) = (self.origin_of(&one), self.origin_of(&other)) else {
                continue;
            };
            if this.differs_from(that) {
                return true;
            }
            if let (Origin::Impl(_), Origin::Impl(_)) = (this, that) {
                let (these, those) = (one.arguments(), other.arguments());
                for (this, that) in these.values.iter().zip(those.values.iter()) {
                    pending.push((this.clone(), that.clone()));
                }
            }
        }
        false
    }

    fn origin_of(&self, witness: &Value<'a>) -> Option<Origin> {
        match witness.form() {
            Form::Impl(it) if it.bound.of.shares_members() => Some(Origin::Impl(
                it.implementation.item().id(),
            )),
            Form::Assumed(of) if of.shares_members() && self.applied(witness).is_none() => {
                let route = self.routes.get(&witness.general().number())?;
                Some(match route.first.as_impl() {
                    Some(it) => Origin::Impl(it.id()),
                    None => Origin::Bound(route.first.number()),
                })
            }
            Form::Assumed(of) if of.shares_members() => Some(Origin::Family),
            _ => None,
        }
    }
}

fn are_same_arguments<'a>(one: &Arguments<'a>, other: &Arguments<'a>) -> bool {
    for (this, that) in one.values.iter().zip(other.values.iter()) {
        if !this.is_same_type(that) {
            return false;
        }
    }
    other.regions.is_empty() && one.levels == other.levels
}

/// Like `is_same_type`, but the assumed witnesses inside them have to be the same ones.
pub(super) fn are_alike<'a>(one: &Value<'a>, other: &Value<'a>) -> bool {
    if !one.is_same_type(other) {
        return false;
    }
    let (mut these, mut those) = (one.within(), other.within());
    while let (Some(this), Some(that)) = (these.next(), those.next()) {
        if matches!(this.form(), Form::Assumed(_))
            && !this.is(one)
            && !this.general().is(&that.general())
        {
            return false;
        }
    }
    true
}

/// Where a witness's members come from.
#[derive(Clone, Copy, PartialEq)]
#[total]
enum Origin {
    Impl(ItemId),
    /// With the number of its first route's witness.
    Bound(usize),
    /// A bound that a trait declares for a family that takes types.
    Family,
}

impl Origin {
    fn differs_from(self, other: Origin) -> bool {
        match (self, other) {
            (Origin::Family, Origin::Impl(_)) | (Origin::Impl(_), Origin::Family) => false,
            _ => self != other,
        }
    }
}
