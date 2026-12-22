// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A callee's types and lifetimes, at the arguments of a call.

use crate::Unsupported;
use crate::builder::Builder;
use crate::callees::bounds::{Called, first_applied};
use crate::callees::relaxed::outside;
use crate::callees::witnesses::path_to;
use crate::terms::expr::Expr;
use crate::terms::instances::{Instance, Outline, Type, levels_at};
use crate::terms::recalled::Topic;
use crate::terms::refusals::Flaw;
use crate::walks::{Fold, Visit};
use statements::{Binding, Form, Region, Shape, Terms, Value};
use std::collections::BTreeMap;
use types::{Head, HeadRef, Scalar};

#[derive(Drop)]
enum Translating<'a> {
    /// A family's index, and the parts that lead on from the root.
    Applied(u32, Vec<u32>),
    /// With the depth of function types outside it, and the value's number.
    Built(Outline<'a>, u32, usize),
}

impl Translating<'_> {
    fn built(&self) -> Option<(usize, u32)> {
        match self {
            Translating::Built(_, outer, number) => Some((*number, *outer)),
            Translating::Applied(..) => None,
        }
    }
}

impl<'a> Builder<'a> {
    /// With each part of a known impl looked up.
    pub(crate) fn normalized(&mut self, ty: &Type<'a>) -> Type<'a> {
        let question = self.question(Topic::Normalized, ty);
        if let Some(known) = self.recalled.type_for(&question) {
            return known;
        }
        let found = self.find_normalized(ty);
        self.keep_answer(&question, vec![found.clone()]);
        found
    }

    fn find_normalized(&mut self, ty: &Type<'a>) -> Type<'a> {
        let (own, Ok((mut terms, value, variables))) = (self.itself(), self.in_own_scope(ty)) else {
            return ty.clone();
        };
        self.translate(&mut terms, &value, &own, &variables)
    }

    pub(crate) fn part_of_witness(&self, witness: &Type<'a>, index: u32) -> Type<'a> {
        Instance::part_of(witness, index)
    }

    /// `terms` is the scope of the function that is called.
    pub(crate) fn translate(
        &mut self,
        terms: &mut Terms<'a>,
        value: &Value<'a>,
        called: &Called<'a>,
        variables: &[Expr<'a>],
    ) -> Type<'a> {
        let (mut fold, mut visit) = (Fold::new(), Visit::Enter(value.clone()));
        let mut earlier: BTreeMap<(usize, u32), Type<'a>> = BTreeMap::new();
        loop {
            visit = match visit {
                Visit::Enter(it)
                    if let Some(known) = earlier.get(&(it.number(), self.function_depth)) =>
                    fold.value(known.clone()),
                Visit::Enter(it) => self.begin_type(&mut fold, terms, &it, called, variables),
                Visit::Leave(waiting, parts) => {
                    let built = waiting.built();
                    let ty = self.end_type(waiting, parts);
                    if let Some(key) = built {
                        earlier.insert(key, ty.clone());
                    }
                    fold.value(ty)
                }
                Visit::Done(ty) => return ty,
            };
        }
    }

    fn begin_type(
        &mut self,
        fold: &mut Fold<Value<'a>, Translating<'a>, Type<'a>>,
        terms: &mut Terms<'a>,
        value: &Value<'a>,
        called: &Called<'a>,
        variables: &[Expr<'a>],
    ) -> Visit<Value<'a>, Translating<'a>, Type<'a>> {
        if let Some(applied) = &terms.scope.applied(&first_applied(value))
            && let Some((family, outer, own)) = &self.tried(
                terms.scope.arguments_of_root(&applied.root),
            )
        {
            let mut parts = vec![outer.clone()];
            match value.form() {
                Form::Variable(_) => parts.append(&mut value.arguments().values),
                _ => parts.extend_from_slice(own),
            }
            let path = applied
                .path
                .iter()
                .skip(applied.from_root)
                .copied()
                .collect();
            return fold.after(parts, Translating::Applied(family.index(), path));
        }

        if let Some((outer, index)) = terms.family_without_bounds(value) {
            let mut parts = vec![outer];
            parts.extend_from_slice(value.others());
            return fold.after(parts, Translating::Applied(index, vec![types::FAMILY_TYPE]));
        }

        let Some(head) = built_head(value) else {
            let (general, mut given) = (value.general(), Vec::new());
            for region in &value.given() {
                given.push(self.translate_region(terms, *region, called, variables));
            }

            let Ok(Some((first, rest))) = self.stated(path_to(terms, &general)) else {
                self.refuse(
                    "an associated type that takes types, at a lifetime that another associated type takes",
                );
                return fold.value(Instance::scalar(Scalar::Unit));
            };
            return fold.value(self.along_path(terms, (first, &rest), &given, called));
        };

        let (at, mut lifetimes) = (value.arguments(), Vec::new());
        let outer = self.enter_type(head.get());
        for region in &at.regions {
            lifetimes.push(self.translate_region(terms, *region, called, variables));
        }
        let mut written = Vec::new();
        for level in &at.levels {
            written.push(level.in_header().filter(|_| level.is_fitted()));
        }
        let outline = Outline {
            head,
            lifetimes,
            levels: levels_at(&written, called.function.levels),
        };
        fold.after(
            at.values,
            Translating::Built(outline, outer, value.number()),
        )
    }

    fn end_type(&mut self, waiting: Translating<'a>, parts: Vec<Type<'a>>) -> Type<'a> {
        match waiting {
            Translating::Applied(family, path) => {
                let root = Outline {
                    head: HeadRef::Plain(Head::Apply(family)),
                    lifetimes: Vec::new(),
                    levels: Vec::new(),
                };
                let mut ty = self.formed(root, parts);
                for index in &path {
                    ty = self.part_of_witness(&ty, *index);
                }
                ty
            }
            Translating::Built(outline, outer, _) => {
                self.function_depth = outer;
                self.formed(outline, parts)
            }
        }
    }

    pub(crate) fn translate_region(
        &self,
        terms: &Terms<'a>,
        region: Region,
        called: &Called<'a>,
        variables: &[Expr<'a>],
    ) -> Expr<'a> {
        // A callee's slots aren't the caller's.
        let is_callees = matches!(
            (region, terms.binding),
            (Region::Slot(_), Binding::Curried(..))
        );
        match region {
            Region::Local(level) => self.lifetime_at(variables, level),
            Region::Argument(index) => self.argument_lifetime(index),
            Region::Bound { depth, index } if let Some(bound) = self.bound_lifetime(depth, index) =>
                bound,
            _
                if !is_callees
                    && let Some(free) = outside(region, self.function_depth)
                    && let Some(lifetime) = self.calling.described.of_bound(free) => lifetime,
            Region::OfCall(index) => self.lifetime_at(&self.late_lifetimes(called), index as usize),
            Region::Slot(slot) => match self.lifetime_in_slot(terms, slot) {
                Ok(index) => self.lifetime_at(&called.lifetimes, index as usize),
                Err(_) => self.unstated(),
            },
            _ => self.exprs.list(&[]),
        }
    }

    /// The index of the lifetime parameter that has this slot.
    pub(crate) fn lifetime_in_slot(
        &self,
        terms: &Terms<'a>,
        slot: usize,
    ) -> Result<u32, Unsupported> {
        let found = terms.scope.slots().get(slot);
        self.found(found.and_then(|it| it.path.first().copied()), Flaw::NoSlot)
    }

    pub(crate) fn at_arguments(
        &mut self,
        terms: &mut Terms<'a>,
        value: &Value<'a>,
        called: &Called<'a>,
    ) -> Type<'a> {
        let ty = self.translate(terms, value, called, &[]);
        self.normalized(&ty)
    }
}

/// There is none for a variable or an assumed witness.
fn built_head<'a>(value: &Value<'a>) -> Option<HeadRef<'a>> {
    match (value.form(), value.shape()) {
        (Form::Impl(it), _) => Some(HeadRef::Impl(it.implementation)),
        (Form::BuiltIn(of, _), _) => Some(HeadRef::BuiltIn(*of)),
        (Form::Other(head), _) => Some(head.clone()),
        (_, Shape::Built(head)) => Some(HeadRef::Plain(head)),
        _ => None,
    }
}
