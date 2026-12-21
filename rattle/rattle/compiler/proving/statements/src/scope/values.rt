// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Types, constants and witnesses, each of which holds its arguments.

use super::{Level, Region, Slot};
use crate::{Error, Flaw};
use base::{ItemId, SmallVec};
use std::sync::Arc;
use types::{Access, DataRef, Head, HeadRef, ImplRef, Lifetime, TraitImplRef, TraitRef};
use walk::Preorder;

/// A type, a constant or a witness, with no projections left in it.
#[derive(Clone)]
pub struct Value<'a>(Arc<Node<'a>>);

/// No contract reads a value. A type that recurs through an `Arc` also needs a model on the way round.
impl<'a> std::marker::Model for Value<'a> {
    ghost Value = { Unit };
    ghost make_Value = { λ _. tt };
    ghost any = { tt };
}

#[derive(Drop)]
pub(super) struct Node<'a> {
    /// How many values its scope made before it.
    pub(super) number: usize,
    pub(super) form: Form<'a>,
    /// Its arguments after those that its form has.
    pub(super) others: Vec<Value<'a>>,
    pub(super) regions: Vec<Region>,
    /// An assumed or a built-in witness has its trait's.
    pub(super) levels: Vec<Level>,
    /// The lifetimes that it is at, if it comes from a generic associated type.
    pub(super) given: Vec<Region>,
    /// What it is a copy of, at other lifetimes.
    pub(super) general: Option<Value<'a>>,
    /// Whether each level in it is decided. `Value::new` works it out.
    pub(super) is_fitted: bool,
}

/// A value's head, with the arguments that such a head always has.
#[derive(Clone, Drop)]
pub enum Form<'a> {
    /// A type or a constant.
    Variable(Slot),
    /// A bound's witness. Its arguments are the trait's.
    Assumed(TraitRef<'a>),
    Impl(TraitImplRef<'a>),
    /// With its `Self`.
    BuiltIn(TraitRef<'a>, Value<'a>),
    Reference(Access, Value<'a>),
    /// With its element and its length.
    Array(Value<'a>, Value<'a>),
    /// With its first field.
    Tuple(Value<'a>),
    Function {
        binds: u32,
        is_unsafe: bool,
        output: Value<'a>,
    },
    Binding(u32, Value<'a>),
    /// Any other head.
    Other(HeadRef<'a>),
}

/// A [`Form`] without its arguments.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Shape {
    /// With the index of its slot.
    Variable(usize),
    Assumed(ItemId),
    Built(Head),
}

impl<'a> Value<'a> {
    pub(super) fn new(mut node: Node<'a>) -> Self {
        node.is_fitted = node.levels.iter().all(|it| it.is_fitted())
            && node.children().as_slice().iter().all(|it| it.is_fitted());
        Value(Arc::new(node))
    }

    pub fn number(&self) -> usize {
        self.0.number
    }

    /// Two that were made apart differ, even if they are the same type.
    pub fn is(&self, other: &Value<'_>) -> bool {
        self.number() == other.number()
    }

    /// Unlike `is`, this tells the values of two scopes apart.
    pub(crate) fn is_this(&self, other: &Value<'a>) -> bool {
        Arc::ptr_eq(&self.0, &other.0)
    }

    /// Whether two types are the same but for their lifetimes. A witness's levels follow from its type's.
    pub fn is_same_type(&self, other: &Value<'a>) -> bool {
        if !self.is_same_shape(other) {
            return false;
        }
        let mut walk = Preorder::new((self, other));
        while let Some((one, another)) = walk.next() {
            if one.is_this(another) {
                continue;
            }
            if !matches!(one.form(), Form::Impl(_) | Form::BuiltIn(..))
                && one.levels() != another.levels()
            {
                return false;
            }
            walk.enter_pairs(one.children().as_slice(), another.children().as_slice());
        }
        true
    }

    /// The same, whatever their levels.
    pub fn is_same_shape(&self, other: &Value<'a>) -> bool {
        let mut walk = Preorder::new((self, other));
        while let Some((a, b)) = walk.next() {
            if a.is_this(b) {
                continue;
            }
            let (left, right) = (a.children(), b.children());
            if !a.has_same_head(b) || left.len() != right.len() {
                return false;
            }
            walk.enter_pairs(left.as_slice(), right.as_slice());
        }
        true
    }

    pub fn has_same_head(&self, other: &Value<'_>) -> bool {
        match (self.shape(), other.shape()) {
            (Shape::Built(a), Shape::Built(b)) => a.without_binder() == b.without_binder(),
            (a, b) => a == b,
        }
    }

    pub fn is_among(&self, all: &[Value<'_>]) -> bool {
        for other in all {
            if self.is(other) {
                return true;
            }
        }
        false
    }

    pub fn form(&self) -> &Form<'a> {
        &self.0.form
    }

    pub fn shape(&self) -> Shape {
        Shape::Built(match self.form() {
            Form::Variable(slot) => return Shape::Variable(slot.index),
            Form::Assumed(of) => return Shape::Assumed(of.id()),
            Form::Impl(it) => Head::Impl(it.implementation.id()),
            Form::BuiltIn(of, _) => Head::BuiltIn(of.id()),
            Form::Reference(access, _) => Head::Reference(*access),
            Form::Array(..) => Head::Array,
            Form::Tuple(_) => Head::Tuple,
            Form::Function {
                binds,
                is_unsafe,
                ..
            } => Head::Function {
                binds: *binds,
                is_unsafe: *is_unsafe,
            },
            Form::Binding(index, _) => Head::Binding(*index),
            Form::Other(head) => head.get(),
        })
    }

    pub fn arguments(&self) -> Arguments<'a> {
        let mut values = Vec::new();
        for child in self.children().as_slice() {
            values.push((*child).clone());
        }
        Arguments {
            values,
            regions: self.0.regions.clone(),
            levels: self.0.levels.clone(),
        }
    }

    /// The values among its arguments, for a walk.
    pub fn children(&self) -> SmallVec<&Value<'a>> {
        self.0.children()
    }

    /// The same, each with the number of binders that enclose it, if `outer` enclose this value.
    pub(super) fn children_inside(&self, outer: u32) -> SmallVec<(&Value<'a>, u32)> {
        let (inner, mut children) = (self.binders_inside(outer), SmallVec::new());
        for child in self.children().as_slice() {
            children.push((*child, inner));
        }
        children
    }

    /// It and all that it holds, each before its children.
    pub fn within(&self) -> ValuesWithin<'_, 'a> {
        ValuesWithin(Preorder::new(self))
    }

    /// How many binders enclose its arguments, if `outer` enclose it.
    pub fn binders_inside(&self, outer: u32) -> u32 {
        let binds = matches!(self.shape(), Shape::Built(head) if head.binds_lifetimes());
        outer.saturating_add(binds as u32)
    }

    /// Its arguments after those that its form has.
    pub fn others(&self) -> &[Value<'a>] {
        self.0.others.as_slice()
    }

    pub fn regions(&self) -> &[Region] {
        self.0.regions.as_slice()
    }

    pub fn levels(&self) -> &[Level] {
        self.0.levels.as_slice()
    }

    /// Whether each level in it is decided.
    pub(crate) fn is_fitted(&self) -> bool {
        self.0.is_fitted
    }

    /// The lifetimes that a variable or an assumed witness is at.
    pub fn given(&self) -> Vec<Region> {
        self.0.given.clone()
    }

    /// The one that has the slots.
    pub fn general(&self) -> Value<'a> {
        match &self.0.general {
            Some(general) => general.clone(),
            None => self.clone(),
        }
    }

    /// Whether antt needs a path to see that its MIR form ignores its lifetimes.
    pub fn needs_erasing(&self) -> bool {
        let mut walk = Preorder::new(self);
        while let Some(value) = walk.next() {
            match value.shape() {
                Shape::Variable(_) if value.is_at_lifetimes() => return true,
                Shape::Variable(_) | Shape::Assumed(_) => {}
                Shape::Built(_) => walk.enter(value.children().as_slice()),
            }
        }
        false
    }

    /// Whether a variable is given a lifetime, or a type that has one.
    fn is_at_lifetimes(&self) -> bool {
        if self.others().is_empty() {
            self.0.given.iter().any(|it| *it != Region::Static)
        } else {
            self.has_lifetime()
        }
    }

    pub(crate) fn has_lifetime(&self) -> bool {
        let mut walk = self.within();
        while let Some(value) = walk.next() {
            if value
                .regions()
                .iter()
                .any(|it| !matches!(*it, Region::Static | Region::Bound { .. }))
            {
                return true;
            }
        }
        false
    }

    /// Its struct or enum, if it is one.
    pub fn as_data(&self) -> Option<DataRef<'a>> {
        match self.form() {
            Form::Other(HeadRef::Named(it)) => Some(*it),
            _ => None,
        }
    }

    pub fn as_impl(&self) -> Option<ImplRef<'a>> {
        match self.form() {
            Form::Impl(it) => Some(it.implementation),
            _ => None,
        }
    }

    /// It leaves out the impls that meet a named type's bounds. Each is under its bound's own `for<'a>`.
    pub(crate) fn children_but_impls(&self) -> SmallVec<&Value<'a>> {
        let is_named = matches!(self.shape(), Shape::Built(Head::Named(_)));
        let mut kept = SmallVec::new();
        for child in self.children().as_slice() {
            if !is_named || child.as_impl().is_none() {
                kept.push(*child);
            }
        }
        kept
    }

    /// Its trait and how many lifetimes it binds, if it is one of a `dyn`'s bounds.
    pub fn as_bound(&self) -> Option<(TraitRef<'a>, u32)> {
        match self.form() {
            Form::Other(HeadRef::Bound { of, binds, .. }) => Some((*of, *binds)),
            _ => None,
        }
    }

    /// Its trait, if the language gives it.
    pub(crate) fn as_built_in(&self) -> Option<TraitRef<'a>> {
        match self.form() {
            Form::BuiltIn(of, _) => Some(*of),
            _ => None,
        }
    }
}

/// A loop, so that a deep value doesn't run out of stack.
impl Drop for Value<'_> {
    fn drop(&mut self) {
        fn detach<'v>(value: &mut Value<'v>, waiting: &mut Vec<Value<'v>>) {
            if let Some(node) = Arc::get_mut(&mut value.0) {
                // What stays behind holds no value. Its slot has a sort that needs no path.
                std::mem::replace(
                    node,
                    Node {
                        number: 0,
                        form: Form::Variable(Slot {
                            index: 0,
                            name: String::new(),
                            sort: super::Sort::OuterGhosts,
                            path: Vec::new(),
                        }),
                        others: Vec::new(),
                        regions: Vec::new(),
                        levels: Vec::new(),
                        given: Vec::new(),
                        general: None,
                        is_fitted: true,
                    },
                )
                .release(waiting);
            }
        }

        let mut waiting = Vec::new();
        detach(self, &mut waiting);
        while let Some(mut next) = waiting.pop() {
            detach(&mut next, &mut waiting);
        }
    }
}

impl<'a> Node<'a> {
    fn children(&self) -> SmallVec<&Value<'a>> {
        let mut children = SmallVec::new();
        match &self.form {
            Form::BuiltIn(_, first)
            | Form::Reference(_, first)
            | Form::Tuple(first)
            | Form::Function { output: first, .. }
            | Form::Binding(_, first) => children.push(first),
            Form::Array(element, length) => {
                children.push(element);
                children.push(length);
            }
            Form::Variable(_) | Form::Assumed(_) | Form::Impl(_) | Form::Other(_) => {}
        }

        for other in &self.others {
            children.push(other);
        }
        children
    }

    /// Moves the values that it holds to `waiting`, and drops the rest.
    fn release(self, waiting: &mut Vec<Value<'a>>) {
        let Node {
            number: _,
            form,
            mut others,
            regions: _,
            levels: _,
            given: _,
            general,
            is_fitted: _,
        } = self;

        waiting.append(&mut others);
        others.destroy_empty();
        if let Some(general) = general {
            waiting.push(general);
        }
        match form {
            Form::BuiltIn(_, first)
            | Form::Reference(_, first)
            | Form::Tuple(first)
            | Form::Function { output: first, .. }
            | Form::Binding(_, first) => waiting.push(first),
            Form::Array(element, length) => {
                waiting.push(element);
                waiting.push(length);
            }
            Form::Variable(_) | Form::Assumed(_) | Form::Impl(_) | Form::Other(_) => {}
        }
    }
}

#[derive(Drop)]
pub struct ValuesWithin<'v, 'a>(Preorder<&'v Value<'a>>);

impl<'v, 'a> ValuesWithin<'v, 'a> {
    pub fn next(&mut self) -> Option<&'v Value<'a>> {
        let value = self.0.next()?;
        self.0.enter(value.children().as_slice());
        Some(value)
    }
}

/// What an item's parameters stand for.
#[derive(Clone, Drop)]
pub struct Arguments<'a> {
    pub values: Vec<Value<'a>>,
    pub regions: Vec<Region>,
    /// For its further levels.
    pub levels: Vec<Level>,
}

impl<'a> Arguments<'a> {
    pub fn none() -> Self {
        Arguments {
            values: Vec::new(),
            regions: Vec::new(),
            levels: Vec::new(),
        }
    }

    pub fn value(&self, index: usize) -> Result<Value<'a>, Error> {
        self.values
            .get(index)
            .cloned()
            .ok_or(Error::IllFormed(Flaw::MissingArgument))
    }

    /// Whether it has the very same values.
    pub(crate) fn has_values_of(&self, other: &Arguments<'a>) -> bool {
        self.values.len() == other.values.len()
            && self
                .values
                .iter()
                .zip(other.values.iter())
                .all(|(left, right)| left.is(right))
    }

    pub fn region(&self, lifetime: Lifetime) -> Result<Region, Error> {
        Ok(match lifetime {
            Lifetime::Declared(index) => *self
                .regions
                .get(index as usize)
                .ok_or(Error::IllFormed(Flaw::UndeclaredLifetime))?,
            Lifetime::HigherRanked { depth, index } => Region::Bound { depth, index },
            Lifetime::Static | Lifetime::Inferred | Lifetime::InferredTogether(_) => Region::Static,
        })
    }
}
