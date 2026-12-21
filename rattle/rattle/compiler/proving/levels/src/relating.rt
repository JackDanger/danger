// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Gives a body's types their unknowns, and relates the levels of types and witnesses that meet.
//!
//! A type that has no statement is related to nothing, since no proof can mention it.

use crate::Error;
use crate::own_items::is_of_closure;
use crate::reading::{Body, Layer};
use crate::solution::{Tree, Unsolved};
use crate::solver::{Origin, Solver};
use base::{Name, Span, checked};
use limits::Limit;
use statements::{
    Arguments, Form, Level, Region, Shape, Terms, Value, bindings, is_callable, level_count,
    listed_drop_levels, own_levels,
};
use types::{
    BoundRef, FAMILY_TYPE, Head, HeadRef, Item, ItemRef, LangItem, OwnerRef, ParameterRef, PartRef,
    TraitRef, Ty,
};
use walk::{OwnedPostorder, Preorder, Step};

/// An item at some levels, whose bounds are checked once they are known.
#[derive(Drop)]
pub(crate) struct Used<'a> {
    pub(crate) item: ItemRef<'a>,
    pub(crate) levels: Vec<Level>,
    pub(crate) origin: Span,
}

/// What a function's bodies share.
#[derive(Drop)]
pub(crate) struct Shared<'a> {
    pub(crate) function: ItemRef<'a>,
    pub(crate) own: &'a [Item],
    pub(crate) solver: Solver,
    pub(crate) used: Vec<Used<'a>>,
}

#[derive(Drop)]
#[partial]
pub(crate) struct Relating<'s, 'a> {
    pub(crate) shared: &'s mut Shared<'a>,
    pub(crate) body: &'s Body<'a>,
    pub(crate) terms: Terms<'a>,
    pub(crate) own: Arguments<'a>,
    pub(crate) solution: Unsolved,
    pub(crate) origin: Span,
    /// Whether each of the table's types has a level in it.
    has_levels: Vec<bool>,
    /// The value of each that has none, once it is known.
    plain: Vec<Option<Value<'a>>>,
}

type Fresh<'a> = (Option<Value<'a>>, Tree);

impl<'s, 'a> Relating<'s, 'a> {
    pub(crate) fn new(
        shared: &'s mut Shared<'a>,
        body: &'s Body<'a>,
        terms: Terms<'a>,
        origin: Span,
    ) -> Self {
        let (mut has_levels, mut plain) = (Vec::new(), Vec::new());
        for index in 0..body.table().len() {
            let layer = Layer::of(terms.scope.items(), body.table(), Ty::from_index(index));
            let found = match layer {
                Some(it) => level_count(&it.head) > 0 || any_is_marked(&has_levels, it.children),
                None => false,
            };
            has_levels.push(found);
            plain.push(None);
        }
        Relating {
            shared,
            body,
            own: terms.scope.own(),
            terms,
            solution: Unsolved::bare(),
            origin,
            has_levels,
            plain,
        }
    }

    pub(crate) fn has_levels(&self, ty: Ty) -> bool {
        is_marked(&self.has_levels, ty)
    }

    // Types

    /// A type or a witness of the body, with an unknown for each level that isn't written.
    pub(crate) fn fresh(&mut self, ty: Ty) -> Fresh<'a> {
        let (items, table, mut walk) = (
            self.terms.scope.items(),
            self.body.table(),
            OwnedPostorder::new(ty),
        );
        loop {
            match walk.step() {
                Step::Enter(part) => match (self.known(part), Layer::of(items, table, part)) {
                    (Some(value), _) => walk.finish((Some(value), Tree::BARE)),
                    (None, Some(layer)) => walk.open(part, layer.children),
                    (None, None) => walk.finish((None, Tree::BARE)),
                },
                Step::Leave(part) => {
                    let parts = walk.take_results();
                    let whole = self.join(part, parts);
                    walk.finish(whole);
                }
                Step::Done => return walk.into_result(),
            }
        }
    }

    fn known(&self, ty: Ty) -> Option<Value<'a>> {
        self.plain.get(ty.index() as usize)?.clone()
    }

    fn join(&mut self, ty: Ty, parts: Vec<Fresh<'a>>) -> Fresh<'a> {
        let Some(layer) = Layer::of(self.terms.scope.items(), self.body.table(), ty) else {
            return (None, Tree::BARE);
        };
        let (mut values, mut regions, mut trees) = (Vec::new(), Vec::new(), Vec::new());
        for (value, tree) in parts {
            values.extend(value);
            trees.push(tree);
        }
        for lifetime in layer.lifetimes {
            regions.push(self.own.region(*lifetime).unwrap_or(Region::Static));
        }
        let levels = self.fresh_levels(&layer);

        let tree = self.solution.add(levels.clone(), trees);
        if values.len() < layer.children.len() {
            return (None, tree);
        }
        let all = Arguments {
            values,
            regions,
            levels,
        };
        let value = self.reduce(&layer.head, all);
        if let Some(value) = &value {
            if !is_looked_up(layer.head.get()) {
                self.require_bounds_of(value);
            }
            if !self.has_levels(ty)
                && let Some(slot) = self.plain.get_mut(ty.index() as usize)
            {
                *slot = Some(value.clone());
            }
        }
        (value, tree)
    }

    fn reduce(&mut self, head: &HeadRef<'a>, all: Arguments<'a>) -> Option<Value<'a>> {
        if let Head::Parameter(index) = head.get() {
            let own = self.own.value(index as usize).ok()?;
            return Some(self.terms.scope.at_lifetimes(&own, &all.regions));
        }
        self.terms.scope.reduce(head.clone(), all).ok()
    }

    fn fresh_levels(&mut self, layer: &Layer<'_, 'a>) -> Vec<Level> {
        if is_of_closure(self.shared.own, layer.head.get()) {
            return self.own.levels.clone();
        }
        let levels = self.written_or_unknown(layer.levels, level_count(&layer.head));
        match layer.head {
            HeadRef::Named(it) if !levels.is_empty() => {
                self.note_use(it.item(), &levels);
                self.solution.instances.push((it.id(), levels.clone()));
            }
            HeadRef::Impl(it) => self.note_use(it.item(), &levels),
            HeadRef::Bound { of, .. } => self.note_use(of.item(), &levels),
            _ => {}
        }
        levels
    }

    pub(crate) fn written_or_unknown(
        &mut self,
        written: &[Option<types::Level>],
        count: usize,
    ) -> Vec<Level> {
        let mut levels = Vec::new();
        for index in 0..count {
            levels.push(match written.get(index) {
                Some(Some(level)) => self.own.level(*level),
                _ => self.shared.solver.unknown(),
            });
        }
        levels
    }

    /// A function uses itself and its block at its own levels, unless something says otherwise.
    pub(crate) fn note_use(&mut self, item: ItemRef<'a>, levels: &[Level]) {
        if levels.is_empty() {
            return;
        }
        let function = self.shared.function;
        let shared = if item.id() == function.id() {
            levels.len()
        } else if block_of(item).is_some() && block_of(item) == block_of(function) {
            function.generics().inherited_levels() as usize
        } else {
            0
        };
        for (level, own) in levels.iter().zip(own_levels(function).iter()).take(shared) {
            self.shared.solver.prefer(level, own);
        }

        self.shared.used.push(Used {
            item,
            levels: levels.to_vec(),
            origin: self.origin,
        });
    }

    pub(crate) fn equate_levels(&mut self, these: &[Level], those: &[Level]) {
        self.equate_for_bound(these, those, None);
    }

    fn equate_for_bound(&mut self, these: &[Level], those: &[Level], bound: Option<(Name, Name)>) {
        for (one, other) in these.iter().zip(those.iter()) {
            let origin = Origin {
                span: self.origin,
                bound: bound.clone(),
            };
            self.shared.solver.equate(one, other, origin);
        }
    }

    /// They are the same type, apart from lifetimes and levels.
    pub(crate) fn equate(&mut self, one: &Value<'a>, other: &Value<'a>) {
        let mut walk = Preorder::new((one, other));
        while let Some((one, other)) = walk.next() {
            let (left, right) = (one.children(), other.children());
            if !one.is(other) && one.has_same_head(other) && left.len() == right.len() {
                self.equate_levels(one.levels(), other.levels());
                walk.enter_pairs(left.as_slice(), right.as_slice());
            }
        }
    }

    pub(crate) fn equate_all(&mut self, these: &[Value<'a>], those: &[Value<'a>]) {
        for (one, other) in these.iter().zip(those.iter()) {
            self.equate(one, other);
        }
    }

    // Witnesses

    /// What its head asks of its arguments.
    pub(crate) fn require_bounds_of(&mut self, value: &Value<'a>) {
        match value.form() {
            Form::Other(HeadRef::Named(it)) => self.meet_bounds(it.item(), &value.arguments(), 0),
            Form::Impl(it) => self.meet_bounds(it.implementation.item(), &value.arguments(), 0),
            Form::BuiltIn(of, _) => self.follow_rule(*of, value),
            _ => {}
        }
    }

    /// Those of the item's parameters, from the one with this index.
    pub(crate) fn meet_bounds(&mut self, item: ItemRef<'a>, at: &Arguments<'a>, first: usize) {
        if !item
            .generics()
            .parameters()
            .iter()
            .any(|it| matches!(it, types::Parameter::Witness(_)))
        {
            return;
        }
        for (index, parameter) in item.parameters().iter().enumerate().skip(first) {
            if let ParameterRef::Witness(bound) = parameter
                && let Some(witness) = at.values.get(index)
            {
                self.meet(Some(item), *bound, at, witness);
            }
        }
    }

    /// An error names `owner` as the item that has the bound.
    pub(crate) fn meet(
        &mut self,
        owner: Option<ItemRef<'a>>,
        bound: BoundRef<'a>,
        at: &Arguments<'a>,
        witness: &Value<'a>,
    ) {
        let evaluated = self.terms.scope.evaluate_bound(bound, at);
        if let Some(wanted) = self.noting_limit(evaluated) {
            self.show_to(owner, witness, &wanted);
        }
        for (route, fixed) in bindings(bound.ty) {
            let (mut path, mut written) = (route, Some(fixed));
            if fixed.is_generic_binding() {
                path.push(FAMILY_TYPE);
                written = fixed.children().next();
            }
            if let Some(written) = written
                && let Some(wanted) = self.evaluated(written, at)
                && let Some(found) = self.part_along(witness, &path)
            {
                self.equate(&found, &wanted);
            }
        }
    }

    pub(crate) fn evaluated(
        &mut self,
        ty: types::TypeRef<'a>,
        at: &Arguments<'a>,
    ) -> Option<Value<'a>> {
        let outcome = self.terms.scope.evaluate(ty, at);
        self.noting_limit(outcome)
    }

    pub(crate) fn part_of(&mut self, witness: &Value<'a>, index: u32) -> Option<Value<'a>> {
        let outcome = self.terms.scope.part(witness, index);
        self.noting_limit(outcome)
    }

    pub(crate) fn shown_by(
        &mut self,
        witness: &Value<'a>,
    ) -> Option<(TraitRef<'a>, Arguments<'a>)> {
        let outcome = self.terms.scope.bound_of(witness);
        self.noting_limit(outcome)
    }

    /// Any other error is left to the statement that meets it.
    fn noting_limit<T>(&mut self, outcome: Result<T, statements::Error>) -> Option<T> {
        match outcome {
            Ok(value) => Some(value),
            Err(statements::Error::Reached(limit)) => {
                self.shared
                    .solver
                    .errors
                    .push((self.origin, Error::Reached(limit)));
                None
            }
            Err(_) => None,
        }
    }

    fn part_along(&mut self, witness: &Value<'a>, path: &[u32]) -> Option<Value<'a>> {
        let mut value = witness.clone();
        for index in path {
            value = self.part_of(&value, *index)?;
        }
        Some(value)
    }

    /// `wanted` has the arguments of its trait, or the first of them.
    pub(crate) fn show(&mut self, witness: &Value<'a>, wanted: &Arguments<'a>) {
        self.show_to(None, witness, wanted);
    }

    fn show_to(&mut self, owner: Option<ItemRef<'a>>, witness: &Value<'a>, wanted: &Arguments<'a>) {
        if let Some((of, shown)) = self.shown_by(witness) {
            if !shown.levels.is_empty() {
                let names = owner.map(|it| (
                    Name::new(it.path().as_str()),
                    Name::new(of.item().name()),
                ));
                self.equate_for_bound(&shown.levels, &wanted.levels, names);
            }
            self.equate_all(&shown.values, &wanted.values);
        }
    }

    /// A table's witness for one of its `dyn`'s bounds.
    pub(crate) fn meet_object(
        &mut self,
        witness: &Value<'a>,
        hidden: &Value<'a>,
        bound: &Value<'a>,
    ) {
        let mut wanted = Arguments::none();
        wanted.values.push(hidden.clone());
        wanted.levels = bound.levels().to_vec();
        for part in bound.others() {
            match part.form() {
                Form::Binding(index, value) => {
                    if let Some(found) = self.part_of(witness, *index) {
                        self.equate(&found, value);
                    }
                }
                _ => wanted.values.push(part.clone()),
            }
        }
        self.show(witness, &wanted);
    }

    /// A function pointer is callable at its own level, and a `dyn` has `DynDrop` at its `Drop`'s. Any other rule asks for witnesses about the
    /// subject or its parts, and those of the same trait are at the same levels.
    fn follow_rule(&mut self, of: TraitRef<'a>, witness: &Value<'a>) {
        let Form::BuiltIn(_, subject) = witness.form() else {
            return;
        };
        if of.item().lang() == Some(LangItem::DynDrop) {
            return self.equate_levels(witness.levels(), &listed_drop_levels(subject));
        }
        let parts = subject.arguments().values;
        if is_callable(of) && matches!(subject.form(), Form::Function { .. }) {
            self.equate_levels(witness.levels(), subject.levels());
            if let (Some(tuple), Some(parameters)) = (witness.others().first(), parts.get(1..)) {
                self.equate_all(&tuple.arguments().values, parameters);
            }
            return;
        }

        let mut next = 0;
        for inner in witness.others() {
            let Some((other, shown)) = self.shown_by(inner) else {
                continue;
            };
            if other.id() == of.id() {
                self.equate_levels(witness.levels(), &shown.levels);
            }
            let Some(about) = shown.values.first() else {
                continue;
            };
            if about.is_same_shape(subject) {
                self.equate(about, subject);
                continue;
            }
            while let Some(part) = parts.get(next) {
                next += 1;
                if about.is_same_shape(part) {
                    self.equate(about, part);
                    break;
                }
            }
        }
    }

    /// Notes each impl in it, and in the witnesses that those have as parts.
    pub(crate) fn note_impls(&mut self, value: &Value<'a>) {
        let most = self.terms.scope.items().get().limits().max_implied_bounds;
        let (mut seen, mut pending) = (Vec::new(), vec![value.clone()]);
        while let Some(next) = pending.pop() {
            let mut walk = next.within();
            while let Some(part) = walk.next() {
                if matches!(part.shape(), Shape::Built(Head::Impl(_)))
                    && !is_among(&self.shared.solver, part, &seen)
                {
                    if seen.len() >= most {
                        let error = Error::Reached(Limit::ImpliedBounds);
                        return self.shared.solver.errors.push((self.origin, error));
                    }
                    seen.push(part.clone());
                    self.note_impl(part, &mut pending);
                }
            }
        }
    }

    fn note_impl(&mut self, witness: &Value<'a>, parts: &mut Vec<Value<'a>>) {
        let Form::Impl(it) = witness.form() else {
            return;
        };
        if !witness.levels().is_empty() || !it.bound.of.item().generics().levels().is_empty() {
            let instance = (it.implementation.id(), witness.levels().to_vec());
            self.solution.instances.push(instance);
        }
        for (index, part) in it.bound.of.parts().iter().enumerate() {
            if matches!(part, PartRef::Witness(_) | PartRef::Family(_))
                && let Some(found) = self.part_of(witness, checked::to_u32(index))
            {
                parts.push(found);
            }
        }
    }
}

/// Whether its value comes from a header.
fn is_looked_up(head: Head) -> bool {
    matches!(head, Head::Parameter(_) | Head::Part(_) | Head::Apply(_))
}

fn is_marked(marks: &[bool], ty: Ty) -> bool {
    matches!(marks.get(ty.index() as usize), Some(&true))
}

fn any_is_marked(marks: &[bool], types: &[Ty]) -> bool {
    types.iter().any(|it| is_marked(marks, *it))
}

/// The impl that it is, or that it is a method of.
fn block_of(item: ItemRef<'_>) -> Option<base::ItemId> {
    match item.kind() {
        types::KindRef::Impl(it) => Some(it.id()),
        types::KindRef::Function(it) if let OwnerRef::Impl(owner) = it.owner() => Some(owner.id()),
        _ => None,
    }
}

/// With the same levels throughout.
/// Copies of one witness have unknowns of their own, which the equations make equal.
fn is_among<'a>(solver: &Solver, value: &Value<'a>, seen: &[Value<'a>]) -> bool {
    for other in seen {
        if value.is_same_shape(other) {
            let (mut these, mut those, mut is_same) = (value.within(), other.within(), true);
            while let (Some(one), Some(another)) = (these.next(), those.next()) {
                is_same = is_same && solver.are_same(one.levels(), another.levels());
            }
            if is_same {
                return true;
            }
        }
    }
    false
}
