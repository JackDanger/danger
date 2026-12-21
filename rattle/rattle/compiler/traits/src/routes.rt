// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Explaining types that look equal, but differ by a witness.
//!
//! An associated type is taken from a witness, and two witnesses of one bound needn't be the same.
//! A header ties its bounds' types together, but not under a `for<'a>`, and a method can't fix a
//! type that its impl's or its trait's bounds have left open.

ghost { from Rattle.traits.specs.Solving use Continues, HasRoute, IsReady };
ghost { from Rattle.types.specs.Closure.Closed use IsClosed, Knows, KnowsHead, KnowsNode };
ghost { from Rattle.types.specs.Known use AddsNothing };
ghost { from Rattle.types.specs.Ranges use HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has, HasAny };
ghost { from RattleLemmas.Quantifiers use All };

use crate::assumed::arguments_fit;
use crate::bounds::{are_alike, arguments_of, as_part, fixed_values, taken_from};
use crate::matching::Fit;
use crate::named::named_impl_in;
use crate::proved::Solver;
use base::SmallVec;
use types::proved::Inference;
use types::{Goal, Head, Items, Parameter, Ty, UnknownKind};
use walk::{Postorder, Preorder, Seen, Step};

/// How to write a type with the first witness of each bound.
#[derive(Clone, Copy)]
enum Route {
    Found(Ty),
    /// It is a projection that this bound decides, and the bound has to be rewritten first.
    ByBound(Ty),
    ByChildren,
}

impl<'a> Solver<'a> {
    /// Whether two types that differ could be equal if each bound had only one witness.
    pub fn differ_only_by_witness(&self, inference: &mut Inference, a: Ty, b: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table a b }
        ensures { Continues self.now inference.old inference.new }
    {
        let limits = self.items().limits();
        if inference.is_too_large(a, limits)
            || inference.is_too_large(b, limits)
            || inference.may_unify(a, b)
        {
            return false;
        }
        let first = self.with_first_witnesses(inference, a);
        let second = self.with_first_witnesses(inference, b);
        inference.may_unify(first, second)
    }

    /// Whether two types differ only in the impls that they hold, none of which has a name.
    pub fn differ_only_by_held_impl(&self, inference: &mut Inference, a: Ty, b: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table a b }
        ensures { Continues self.now inference.old inference.new }
    {
        let (items, limits) = (self.items(), self.items().limits());
        if inference.is_too_large(a, limits)
            || inference.is_too_large(b, limits)
            || inference.may_unify(a, b)
            || named_impl_in(items, inference, a).is_some()
            || named_impl_in(items, inference, b).is_some()
        {
            return false;
        }
        let open = self.without_witnesses(inference, a);
        inference.may_unify(open, b)
    }

    /// Whether a type has a projection whose value is known by another route.
    pub fn hides_a_value(&self, inference: &mut Inference, ty: Ty) -> bool
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        ensures { Continues self.now inference.old inference.new }
    {
        if self.assumed().is_empty() {
            return false;
        }

        let (mut walk, mut seen) = (Preorder::new(ty), Seen::new());
        while let Some(part) = walk.next() {
            if !seen.is_new(inference.resolve(part)) {
                continue;
            }
            if !matches!(inference.head(part), Head::Part(_)) {
                walk.enter(inference.children(part));
                continue;
            }
            if inference.is_too_large(part, self.items().limits()) {
                return false;
            }
            let known = self.with_first_witnesses(inference, part);
            if !matches!(inference.head(known), Head::Part(_)) {
                return true;
            }
        }
        false
    }

    /// The same type with any witness in it left open, and one route for each projection.
    pub(crate) fn without_witnesses(&self, inference: &mut Inference, ty: Ty) -> Ty
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { Has inference.new.table result }
    {
        // Each part says whether it is a witness to replace.
        let mut walk = Postorder::new((ty, (inference.head(ty), false)));
        loop {
            match walk.step() {
                Step::Enter((_, (_, true))) => walk.finish(inference.fresh(UnknownKind::Any)),
                Step::Enter((part, (_, false))) => {
                    if matches!(inference.head(part), Head::Part(_))
                        || inference.children(part).is_empty()
                    {
                        walk.finish(self.with_first_witnesses(inference, part));
                    } else {
                        let (head, children) = inference.node(part);
                        let marked = self.with_kinds(inference, head, children);
                        walk.open((part, (head, false)), marked.as_slice());
                    }
                }
                Step::Leave((_, (head, _))) => {
                    let copy = inference.make(head, &[], walk.results());
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// Each child, and whether it is a witness that a named type takes.
    fn with_kinds(
        &self,
        inference: &Inference,
        head: Head,
        children: &[Ty],
    ) -> SmallVec<(Ty, (Head, bool))>
        requires ready { IsReady self.now inference.now }
        requires head { KnowsHead self.now.items.now head }
        requires has { HasAll inference.now.table children.now }
        ensures has { All (λ it. Has inference.now.table it.0 × (it.1.0 ≡ head)) result }
        ensures count { length result ≡ length children.now }
    {
        let mut marked = SmallVec::new();
        for &child in children {
            marked.push((
                child,
                (head, takes_witness(self.items(), head, marked.len())),
            ));
        }
        marked
    }

    fn with_first_witnesses(&self, inference: &mut Inference, ty: Ty) -> Ty
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { Has inference.new.table result }
    {
        // A part is left with the head to rebuild, which for a projection is its bound's.
        let mut walk = Postorder::new((ty, inference.head(ty)));
        loop {
            match walk.step() {
                Step::Enter((part, _)) => match self.first_step(inference, part) {
                    Route::Found(first) => walk.finish(first),
                    Route::ByBound(own) => {
                        let (head, arguments) = without_bindings(self.items(), inference, own);
                        walk.open_with((part, head), arguments, head);
                    }
                    Route::ByChildren => {
                        let (head, children) = inference.node(part);
                        walk.open_with((part, head), children, head);
                    }
                },
                Step::Leave((part, head)) => {
                    let copy = inference.make(head, &[], walk.results());
                    walk.finish(match as_part(inference, part) {
                        Some((index, witness)) => self.part_afresh(
                            inference, part, witness, index, copy,
                        ),
                        None => copy,
                    });
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// If this is an assumption's witness, that of the first assumption of the same bound.
    fn first_route(&self, inference: &Inference, witness: Ty) -> Option<Ty>
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table witness }
        ensures { HasAny inference.now.table result }
    {
        for other in self.assumed() {
            if self.is_assumed_for(inference, witness, other.bound()) {
                return Some(other.witness());
            }
        }
        None
    }

    fn first_step(&self, inference: &mut Inference, ty: Ty) -> Route
        requires ready { IsReady self.now inference.old }
        requires has { Has inference.old.table ty }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasRoute inference.new.table result }
    {
        if let Some(first) = self.first_route(inference, ty) {
            return Route::Found(first);
        }
        match as_part(inference, ty) {
            Some((index, witness)) => self.part_as_assumed(inference, ty, witness, index),
            _ if inference.children(ty).is_empty() => Route::Found(ty),
            _ => Route::ByChildren,
        }
    }

    /// The part as any assumption of its witness's bound fixes it.
    fn part_as_assumed(&self, inference: &mut Inference, ty: Ty, witness: Ty, index: u32) -> Route
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table ty witness }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { HasRoute inference.new.table result }
    {
        // It is the outer bound that gives a generic associated type its value.
        let (owner, part) = match (inference.head(witness), inference.children(witness).first()) {
            (Head::Apply(family), Some(&outer)) => (outer, family),
            _ => (witness, index),
        };
        let mut inner = Vec::new();
        let Some(own) = self.assumed_by(inference, owner, &mut inner) else {
            return Route::Found(ty);
        };
        if !self.solve_fully(inference, inner) {
            return Route::Found(ty);
        }
        match self.fixed_by_any(inference, own.bound(), part) {
            Some(value) => Route::Found(value),
            None => Route::ByBound(own.bound()),
        }
    }

    /// The part as the solver finds it in a new witness of this bound, if it can.
    fn part_afresh(
        &self,
        inference: &mut Inference,
        part: Ty,
        witness: Ty,
        index: u32,
        bound: Ty,
    ) -> Ty
        requires witness { Has inference.old.table witness }
        requires ready { IsReady self.now inference.old }
        requires has { HasBoth inference.old.table part bound }
        ensures keeps { Continues self.now inference.old inference.new }
        ensures has { Has inference.new.table result }
    {
        let first = inference.fresh(UnknownKind::Any);
        let ty = inference.fresh(UnknownKind::Any);
        let mut goals = Vec::new();
        goals.push(Goal::Holds {
            bound,
            witness: first,
        });
        goals.push(Goal::Part {
            witness: with_owner(inference, witness, first),
            index,
            ty,
        });
        if self.solve_fully(inference, goals) {
            ty
        } else {
            part
        }
    }

    fn fixed_by_any(&self, inference: &Inference, bound: Ty, index: u32) -> Option<Ty>
        requires ready { IsReady self.now inference.now }
        requires has { Has inference.now.table bound }
        ensures { HasAny inference.now.table result }
    {
        for other in self.assumed() {
            let values = fixed_values(inference, other.bound(), index);
            if let Some(&value) = values.as_slice().first()
                && are_alike(inference.head(other.bound()), inference.head(bound))
                && arguments_fit(inference, other.bound(), bound) == Fit::Yes
            {
                return Some(value);
            }
        }
        None
    }
}

/// The same `Apply` of another outer witness. For anything else, that witness.
fn with_owner(inference: &mut Inference, witness: Ty, owner: Ty) -> Ty
    requires { HasBoth inference.old.table witness owner }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { Has inference.new.table result }
{
    let (head, mut children) = (inference.head(witness), SmallVec::from_slice(&[owner]));
    match (head, inference.children(witness).get(1..)) {
        (Head::Apply(_), Some(own)) => children.extend_from_slice(own),
        _ => return owner,
    }
    let lifetimes = SmallVec::from_slice(inference.lifetimes(witness));
    inference.make(head, lifetimes.as_slice(), children.as_slice())
}

/// Whether a witness is a `dyn`'s stand-in, or a part of one.
pub fn is_from_dyn(inference: &Inference, witness: Ty) -> bool
    requires { Has inference.now.table witness }
{
    matches!(root_of(inference, witness), Head::Bound { .. })
}

/// The head of the witness that this one is a part of, at any depth.
pub(crate) fn root_of(inference: &Inference, witness: Ty) -> Head
    requires { Has inference.now.table witness }
{
    let mut start = witness;
    while let Some((_, owner)) = taken_from(inference, start) {
        start = owner;
    }
    inference.head(start)
}

/// Whether a type has a witness in it, as a projection does.
pub(crate) fn names_a_witness(inference: &Inference, ty: Ty) -> bool
    requires { Has inference.now.table ty }
{
    inference.any_part(ty, |part| {
        matches!(
            inference.head(part),
            Head::Part(_) | Head::Impl(_) | Head::BuiltIn(_)
        )
    })
}

fn takes_witness(items: &Items, head: Head, index: usize) -> bool
    requires closed { IsClosed items.now }
    requires known { KnowsHead items.now head }
{
    let Head::Named(id) = head else {
        return false;
    };
    matches!(
        items.known(id).generics().parameters().get(index),
        Some(Parameter::Witness(_))
    )
}

/// A term's head and arguments. Only a bound has other children.
fn without_bindings<'b>(items: &Items, inference: &'b Inference, ty: Ty) -> (Head, &'b [Ty])
    requires { Has inference.now.table ty }
    ensures has { HasAll inference.now.table result.1.now }
    ensures known { Knows items.now inference.now.table → KnowsNode items.now result.0 (length result.1.now) }
{
    let (head, children) = inference.node(ty);
    match head {
        Head::Bound { .. } => {
            let arguments = arguments_of(inference, ty);
            (items.counted(inference, head, arguments.len()), arguments)
        }
        _ => (head, children),
    }
}
