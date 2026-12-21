// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `dyn`'s methods. `coercions.rt` makes one, and `ownership/objects.rt` reborrows one.
//!
//! A `dyn` has its traits' contracts, at ghost members of its own. A box lends one by a call into core.

pub(crate) mod boxes;
mod calls;
mod unstated;

use crate::Unsupported;
use crate::builder::Builder;
use crate::items::{Callable, Member};
use crate::terms::expr::{Expr, Node, count, plus};
use crate::terms::forms::{Form, is_among};
use crate::terms::instances::{Outline, Type};
use crate::walks::{Fold, Visit};
use types::{Access, Head, HeadRef, LangItem, Lifetime, TraitRef};

/// One of a `dyn`'s methods.
#[derive(Clone, Drop)]
pub(crate) struct Listed<'a> {
    pub(crate) bound: Type<'a>,
    pub(crate) of: TraitRef<'a>,
    pub(crate) is_unconditional: bool,
    /// How many lifetimes the bound is for all of.
    pub(crate) binds: u32,
    /// The part of the table that has it, or 0 for the table itself.
    pub(crate) part: u32,
    pub(crate) index: u32,
    pub(crate) method: Callable<'a>,
}

impl<'a> Listed<'a> {
    pub(crate) fn member(&self) -> Member<'a> {
        Member::new(self.index, self.method.declared)
    }
}

/// The lifetimes that a call picks. The method's own come before its bound's.
#[derive(Drop)]
pub(crate) struct Picked<'a> {
    all: Vec<Expr<'a>>,
    own: Vec<Expr<'a>>,
    of_bound: Vec<Expr<'a>>,
}

impl<'a> Picked<'a> {
    /// For a bound's own types, which mention none of a method's lifetimes.
    pub(crate) fn by_bound(lifetimes: &[Expr<'a>]) -> Self {
        Picked {
            all: lifetimes.to_vec(),
            own: Vec::new(),
            of_bound: lifetimes.to_vec(),
        }
    }

    /// From all of them, with the bound's last.
    pub(crate) fn of(listed: &Listed<'a>, all: &[Expr<'a>]) -> Self {
        let mut own = all.to_vec();
        let first = all.len().saturating_sub(listed.binds as usize);
        let of_bound = statements::take_from(&mut own, first);
        Picked {
            all: all.to_vec(),
            own,
            of_bound,
        }
    }
}

/// The associated types that one of a `dyn`'s bounds leaves open.
pub(crate) fn open_types_of(bound: &Type<'_>) -> Vec<u32> {
    let mut given = Vec::new();
    for part in &bound.parts {
        if let Head::Binding(index) = part.head {
            given.push(index);
        }
    }
    match bound.named {
        HeadRef::Bound { of, .. } => of.open_types(&given),
        _ => Vec::new(),
    }
}

/// A method's types, at some lifetimes.
#[derive(Drop)]
pub(crate) struct Method<'a> {
    pub(crate) access: Access,
    pub(crate) receiver: Type<'a>,
    pub(crate) others: Vec<Type<'a>>,
    pub(crate) result: Type<'a>,
}

impl<'a> Builder<'a> {
    // Types

    /// The function's header has been stated, but its body may have other types.
    pub(crate) fn check_objects(&mut self) -> Result<(), Unsupported> {
        let table = self.function.table();
        for ty in table.all() {
            if table.head(ty) == Head::Dyn {
                let object = self.plain_type(ty);
                self.object_term(&object)?;
            }
        }
        Ok(())
    }

    /// In the order of its name, which starts with `Drop`.
    pub(crate) fn listed_methods(&self, object: &Type<'a>) -> Result<Vec<Listed<'a>>, Unsupported> {
        let (items, mut drops, mut others) = (self.plan.items(), Vec::new(), Vec::new());
        for bound in &object.parts {
            if let HeadRef::Bound { of, binds, .. } = bound.named {
                if items.lang(LangItem::Drop) == Some(of.id()) {
                    drops.push((bound.clone(), of, binds));
                } else if !of.get().is_marker() {
                    let binds = if of.get().has_family() { 0 } else { binds };
                    others.push((bound.clone(), of, binds));
                }
            }
        }

        let (mut part, mut all) = (
            if drops.is_empty() && others.len() == 1 {
                0u32
            } else {
                1
            },
            Vec::new(),
        );
        drops.append(&mut others);
        for (bound, of, binds) in drops {
            let open = open_types_of(&bound);
            for (index, method) in of.methods().iter().enumerate() {
                if !method.is_listed(&open) || !method.is_stated_by_a_dyn() {
                    continue;
                }
                all.push(Listed {
                    bound: bound.clone(),
                    of,
                    is_unconditional: self.lists_unconditional(object),
                    binds,
                    part,
                    index: count(index),
                    method: self.callable_at(*method, &bound.decided_levels())?,
                });
            }
            part = plus(part, 1);
        }
        Ok(all)
    }

    /// An opened `dyn` has to meet its trait's bound as written, and it has only the carried clauses.
    pub(crate) fn check_plain_methods(&self, object: &Type<'a>) -> Result<(), Unsupported> {
        for listed in &self.listed_methods(object)? {
            let summary = listed.method.summary();
            if summary.has_starred || !summary.ghosts.is_empty() {
                return self.unsupported(
                    "opening a `dyn` whose methods have ghosts or starred clauses",
                );
            }
        }
        Ok(())
    }

    pub(crate) fn lists_unconditional(&self, object: &Type<'a>) -> bool {
        for bound in &object.parts {
            if let Head::Bound { trait_id, .. } = bound.head
                && self.plan.items().lang(LangItem::Unconditional) == Some(trait_id)
            {
                return true;
            }
        }
        false
    }

    /// Whether a reference to a `dyn` is unique.
    pub(crate) fn object_access(&self, pointer: &Type<'a>) -> Result<bool, Unsupported> {
        Ok(self.lent_object(pointer)?.0)
    }

    /// The same, with the `dyn`.
    pub(crate) fn lent_object<'t>(
        &self,
        pointer: &'t Type<'a>,
    ) -> Result<(bool, &'t Type<'a>), Unsupported> {
        if let Form::Object { is_mut, object } = pointer.form() {
            return Ok((*is_mut, &object.target));
        }
        if let Form::PinnedObject(object) = pointer.form() {
            return Ok((true, &object.target));
        }
        self.unsupported("a `dyn` behind anything but a reference")
    }

    pub(crate) fn outer_lifetime(&self, pointer: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        match pointer.lifetimes.first() {
            Some(it) => Ok(*it),
            None => self.unsupported("a `dyn` behind anything but a reference"),
        }
    }

    /// The checker's `Object`.
    pub(crate) fn object_term(&self, object: &Type<'a>) -> Result<Expr<'a>, Unsupported> {
        let (x, (mut terms, value, variables)) = (self.exprs, self.in_own_scope(object)?);
        match (
            self.tried(terms.dyn_methods(&value)),
            self.tried(terms.hiding(&value)),
        ) {
            (Some((listed, methods)), Some(hiding)) if object.head == Head::Dyn => {
                let plain = x.call(
                    "an_object",
                    &[
                        self.import(&listed, &variables),
                        self.outer_lifetime(object)?,
                        self.import(&methods, &variables),
                    ],
                );
                Ok(x.call("object_hiding", &[self.import(&hiding, &variables), plain]))
            }
            (Some(_), Some(_)) => self.unsupported("a `dyn` that is a type parameter"),
            _ => self.unsupported(
                "a `dyn` of a trait that mentions that `dyn`, or has an associated type or a ghost member that the `dyn` can't give",
            ),
        }
    }

    /// They are `name 0`, `name 1` and so on, or else `'static`.
    pub(crate) fn lifetimes_picked(&self, listed: &Listed<'a>, name: Option<&str>) -> Picked<'a> {
        let (mut all, mut own, mut of_bound) = (Vec::new(), Vec::new(), Vec::new());
        for _ in listed.bound.lifetimes.len()..listed.member().lifetime_count() {
            let lifetime = self.named_or_static(name, all.len());
            all.push(lifetime);
            own.push(lifetime);
        }
        for _ in 0..listed.binds {
            let lifetime = self.named_or_static(name, all.len());
            all.push(lifetime);
            of_bound.push(lifetime);
        }
        Picked { all, own, of_bound }
    }

    fn named_or_static(&self, name: Option<&str>, position: usize) -> Expr<'a> {
        match name {
            Some(name) => self.at_position(name, position),
            None => self.exprs.list(&[]),
        }
    }

    pub(crate) fn trait_lifetimes(
        &self,
        listed: &Listed<'a>,
        picked: &Picked<'a>,
    ) -> Vec<Expr<'a>> {
        let mut all = listed.bound.lifetimes.clone();
        for lifetime in &mut all {
            if let Node::HigherRanked(_, index) = self.exprs.node(*lifetime) {
                *lifetime = self.lifetime_at(&picked.of_bound, index as usize);
            }
        }
        all
    }

    /// As the method declares them, so its trait's are first.
    fn method_lifetimes(&self, listed: &Listed<'a>, picked: &Picked<'a>) -> Vec<Expr<'a>> {
        let mut all = self.trait_lifetimes(listed, picked);
        all.extend_from_slice(&picked.own);
        all
    }

    /// Those that the method assumes `Self` to outlive. Each may be its own or its trait's.
    pub(crate) fn lent_lifetimes(&self, listed: &Listed<'a>, picked: &Picked<'a>) -> Vec<Expr<'a>> {
        let (all, mut lent) = (self.method_lifetimes(listed, picked), Vec::new());
        for lifetime in listed.method.declared.outlived_by_self() {
            lent.push(match lifetime {
                Lifetime::Declared(index) => self.lifetime_at(&all, index as usize),
                _ => self.exprs.list(&[]),
            });
        }
        lent
    }

    /// The trait's arguments, with this `Self`, and then each `Binding`.
    pub(crate) fn bound_arguments(
        &self,
        listed: &Listed<'a>,
        own: &Type<'a>,
        picked: &Picked<'a>,
    ) -> (Vec<Type<'a>>, Vec<Type<'a>>) {
        let (mut arguments, mut bindings) = (vec![own.clone()], Vec::new());
        for part in &listed.bound.parts {
            if matches!(part.head, Head::Binding(_)) && !part.lifetimes.is_empty() {
                continue;
            }
            let opened = self.opened(part, 0, &picked.of_bound);
            match opened.head {
                Head::Binding(_) => bindings.push(opened),
                _ => arguments.push(opened),
            }
        }
        (arguments, bindings)
    }

    /// Its result, and then its parameters.
    pub(crate) fn method_types(
        &mut self,
        listed: &Listed<'a>,
        own: &Type<'a>,
        picked: &Picked<'a>,
    ) -> Result<Vec<Type<'a>>, Unsupported> {
        let (item, summary) = (listed.method.seen.item(), listed.method.summary());
        let is_generic = item.generics().parameters().len()
            != listed.of.item().generics().parameters().len();
        if is_generic || !summary.ghosts.is_empty() {
            return self.unsupported("a `dyn` with a method that is generic or has ghosts");
        }

        // The bound stands for the witness.
        let ((mut arguments, bindings), mut types) = (
            self.bound_arguments(listed, own, picked),
            Vec::new(),
        );
        arguments.push(listed.bound.clone());
        let declared = self.method_lifetimes(listed, picked);
        for ty in listed.method.seen.ty().children() {
            let written = self.item_type(ty, &declared, listed.method.levels, &arguments);
            types.push(self.with_bindings(&written, &listed.bound, &bindings));
        }
        Ok(types)
    }

    pub(crate) fn object_method(
        &mut self,
        listed: &Listed<'a>,
        own: &Type<'a>,
        picked: &Picked<'a>,
    ) -> Result<Method<'a>, Unsupported> {
        let types = self.method_types(listed, own, picked)?;
        if let [result, receiver, others @ ..] = types.as_slice()
            && let Head::Reference(access) = receiver.head
        {
            return Ok(Method {
                access,
                receiver: receiver.clone(),
                others: others.to_vec(),
                result: result.clone(),
            });
        }
        self.unsupported("a `dyn` with a method whose receiver is missing or passed by value")
    }

    /// Puts in the associated types that a bound fixes.
    fn with_bindings(&self, ty: &Type<'a>, bound: &Type<'a>, bindings: &[Type<'a>]) -> Type<'a> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(ty));
        loop {
            visit = match visit {
                Visit::Enter(ty) => match self.fixed_by(ty, bound, bindings) {
                    Some(value) => fold.value(value),
                    None => fold.after(
                        ty.parts.iter().collect(),
                        Outline {
                            head: ty.named,
                            lifetimes: ty.lifetimes.clone(),
                            levels: ty.levels.clone(),
                        },
                    ),
                },
                Visit::Leave(outline, parts) => fold.value(self.formed(outline, parts)),
                Visit::Done(whole) => return whole,
            };
        }
    }

    fn fixed_by(&self, ty: &Type<'a>, bound: &Type<'a>, bindings: &[Type<'a>]) -> Option<Type<'a>> {
        if let (Head::Part(_), [family]) = (ty.head, ty.parts.as_slice())
            && let Some(value) = self.fixed_by_dyn(family, bound)
        {
            return Some(value);
        }

        let route = route_from(bound, ty)?;
        for binding in bindings {
            if let Some(value) = fixed_at(binding, &route) {
                return Some(value);
            }
        }
        None
    }

    /// A method's clause at the `dyn`. It goes on with the call and the arguments.
    pub(crate) fn object_clause(
        &self,
        listed: &Listed<'a>,
        keyword: &str,
    ) -> Result<Expr<'a>, Unsupported> {
        let (x, (mut terms, value, variables)) = (self.exprs, self.in_own_scope(&listed.bound)?);
        let general = listed
            .method
            .summary()
            .library()
            .cite(listed.method.seen.item().path(), keyword);
        let general = goals::at_levels(general, listed.method.levels);
        let Some(clause) = self.tried(terms.dyn_clause(&value, listed.is_unconditional, general))
        else {
            return self.unsupported("a `dyn` whose ghost members nothing gives");
        };

        if keyword == "allows" {
            return Ok(self.import(&clause, &variables));
        }

        let applied = x.apply(self.import(&clause, &variables), &[x.unit()]);
        self.note_clause(applied, listed.method, keyword);
        if self.is_raised(listed.method, keyword) {
            let written = self.cite_function(listed.method, &format!("{keyword}-as-written"));
            x.note_raised(applied, written);
        }
        Ok(applied)
    }

    /// Whether neither the function's header nor its author gives the bound's members.
    pub(crate) fn has_default_members(&self, bound: &Type<'a>, is_unconditional: bool) -> bool {
        let Ok((terms, value, _)) = self.in_own_scope(bound) else {
            return false;
        };
        terms.chosen_members(&value, is_unconditional).is_none()
    }

    /// Whether its `requires` and `ensures` always hold, as at the defaults of `Drop`, `Future` and the `Fn` traits.
    pub(crate) fn says_nothing(&self, listed: &Listed<'a>) -> bool {
        match listed.of.item().lang() {
            Some(
                LangItem::Drop
                | LangItem::Fn
                | LangItem::FnMut
                | LangItem::FnOnce
                | LangItem::DynFnOnce
                | LangItem::Future,
            ) => self.has_default_members(&listed.bound, listed.is_unconditional),
            _ if self.is_empty_by_default(listed.of, listed.method.summary()) => {
                self.has_default_members(&listed.bound, listed.is_unconditional)
            }
            _ => !listed.method.summary().has_requires && !listed.method.summary().has_ensures,
        }
    }
}

/// If a type is a part of a bound's witness, the index of each part on the way to it.
fn route_from<'a>(bound: &Type<'a>, part: &Type<'a>) -> Option<Vec<u32>> {
    let (mut route, mut ty) = (Vec::new(), part.clone());
    while let Head::Part(index) = ty.head {
        route.push(index);
        if is_among(&ty.parts, bound) {
            route.reverse();
            return Some(route);
        }
        ty = ty.parts.first()?.clone();
    }
    None
}

fn fixed_at<'a>(mut binding: &Type<'a>, route: &[u32]) -> Option<Type<'a>> {
    for &wanted in route {
        match binding.form() {
            Form::Binding(index, inner) if *index == wanted => binding = inner,
            _ => return None,
        }
    }
    Some(binding.clone())
}
