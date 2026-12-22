// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copying a type, with other types for its parameters or other lifetimes in it.

ghost { from Rattle.types.specs.Arity use Cover };
ghost { from Rattle.types.specs.Closure.Closed use HasItsParameters };
ghost { from Rattle.types.specs.Known use AddsFrom, AddsNothing, IsCopiedWith };
ghost { from Rattle.types.specs.Ranges use AddsGoals, HasAll };
ghost { from Rattle.types.specs.Table use Has, HasAny };

use super::generalized::generalized;
use super::{Goal, Inference};
use crate::opaque::{count_inferred, fill_inferred};
use crate::{Copies, Head, Item, Lifetime, Parameter, Table, Ty, UnknownKind};
use base::{SmallVec, checked};
use walk::{Postorder, Preorder, Seen, Step};

impl Inference {
    /// Copies a type from an item's table, with `arguments` for its parameters and its free
    /// lifetimes erased. Each associated type becomes an unknown and a goal.
    #[inline]
    pub fn instantiate(
        &mut self,
        from: &Table,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        match self.instantiate_leaf(from, ty, arguments) {
            Some(instance) => instance,
            None => self.instantiate_children(from, ty, arguments, goals),
        }
    }

    /// The same, with the instances of its children.
    pub fn instantiate_node(
        &mut self,
        from: &Table,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> (Ty, SmallVec<Ty>)
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result.0 × HasAll self.new.table result.1 }
        ensures parts { IsCopiedWith from.now ty (length result.1) }
    {
        let (given, mut children) = (self.out_of_reach(arguments), SmallVec::new());
        for &child in from.children_at(ty) {
            children.push(self.instantiate_child(from, child, given.as_slice(), goals));
        }
        (
            self.instantiate_head(from, ty, children.as_slice(), goals),
            children,
        )
    }

    /// The same types, where no binder can capture their lifetimes.
    fn out_of_reach(&mut self, types: &[Ty]) -> SmallVec<Ty>
        requires { HasAll self.old.table types.now }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures has { HasAll self.new.table result × (length result ≡ length types.now) }
    {
        if self.any_has_bound_lifetime(types) {
            self.behind_unknowns(types)
        } else {
            SmallVec::from_slice(types)
        }
    }

    /// Like `instantiate`, for a caller that can't show that it has all of the item's arguments.
    #[inline]
    pub fn instantiate_counting(
        &mut self,
        item: &Item,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires item { HasItsParameters item.now }
        requires has { Has item.now.table ty }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table item.now.table }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        if item.generics().parameters().len() <= arguments.len() {
            self.instantiate(item.table(), ty, arguments, goals)
        } else {
            self.instantiate_within(item.table(), ty, arguments, goals)
        }
    }

    /// With only the first arguments. It is a flaw if the type needs another.
    #[inline(never)]
    pub fn instantiate_within(
        &mut self,
        from: &Table,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        let needed = from.parameters_needed();
        if needed <= arguments.len() {
            return self.instantiate(from, ty, arguments, goals);
        }
        if names_parameter_from(from, ty, arguments.len()) {
            return self.flawed();
        }

        let (mut padded, unused) = (SmallVec::from_slice(arguments), self.leaf(Head::Never));
        while padded.len() < needed {
            padded.push(unused);
        }
        self.instantiate(from, ty, padded.as_slice(), goals)
    }

    #[inline(always)]
    fn instantiate_leaf(&mut self, from: &Table, ty: Ty, arguments: &[Ty]) -> Option<Ty>
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures has { HasAny self.new.table result }
    {
        match from.head_at(ty) {
            Head::Parameter(index) => Some(arguments[index as usize]),
            Head::Scalar(scalar) => Some(self.leaf(Head::Scalar(scalar))),
            _ => None,
        }
    }

    #[inline(never)]
    fn instantiate_children(
        &mut self,
        from: &Table,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        if let Some(instance) = self.instantiate_flat(from, ty, arguments, goals) {
            return instance;
        }
        if may_capture(from.head_at(ty)) && self.any_has_bound_lifetime(arguments) {
            return self.instantiate_deep(from, ty, arguments, goals);
        }

        // No argument has to be hidden here, so only a child that is deep itself needs a walk.
        let mut children = SmallVec::new();
        for &child in from.children_at(ty) {
            children.push(self.instantiate_child(from, child, arguments, goals));
        }
        self.instantiate_head(from, ty, children.as_slice(), goals)
    }

    #[inline]
    fn instantiate_child(
        &mut self,
        from: &Table,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        if let Some(leaf) = self.instantiate_leaf(from, ty, arguments) {
            return leaf;
        }
        match self.instantiate_flat(from, ty, arguments, goals) {
            Some(flat) => flat,
            None => self.instantiate_deep(from, ty, arguments, goals),
        }
    }

    #[inline(never)]
    fn instantiate_deep(
        &mut self,
        from: &Table,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        // These replace the arguments in each part that a binder could capture them in.
        let mut hidden = SmallVec::new();
        let mut may_need_hiding = true;
        let (mut walk, mut copies) = (Postorder::new((ty, false)), Copies::new());
        loop {
            match walk.step() {
                Step::Enter((part, uses_hidden)) => {
                    let head = from.head_at(part);
                    let given = if uses_hidden {
                        hidden.as_slice()
                    } else {
                        arguments
                    };
                    if let Some(leaf) = self.instantiate_leaf(from, part, given) {
                        walk.finish(leaf);
                        continue;
                    }
                    if let Some(flat) = self.instantiate_flat(from, part, given, goals) {
                        walk.finish(flat);
                        continue;
                    }

                    // The arguments are hidden anew for each binder.
                    if !uses_hidden
                        && let Some(copy) = copies.find(part)
                    {
                        walk.finish(copy);
                        continue;
                    }

                    let is_exposed = !uses_hidden && may_capture(head);
                    if is_exposed && may_need_hiding {
                        may_need_hiding = self.any_has_bound_lifetime(arguments);
                    }
                    let hides = is_exposed && may_need_hiding;
                    if hides {
                        hidden = self.behind_unknowns(arguments);
                    }
                    let children = from.children_at(part);
                    walk.open_with((part, uses_hidden), children, uses_hidden || hides);
                }
                Step::Leave((part, uses_hidden)) => {
                    let instance = self.instantiate_head(from, part, walk.results(), goals);
                    if !uses_hidden {
                        copies.note(part, instance);
                    }
                    walk.finish(instance);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// Most types have only leaves as children, and need no walk.
    #[inline(always)]
    fn instantiate_flat(
        &mut self,
        from: &Table,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Option<Ty>
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { HasAny self.new.table result }
    {
        if may_capture(from.head_at(ty)) {
            return None;
        }
        if let &[only] = from.children_at(ty) {
            let leaf = self.instantiate_leaf(from, only, arguments)?;
            return Some(self.instantiate_head(from, ty, &[leaf], goals));
        }
        if !are_leaves(from, from.children_at(ty)) {
            return None;
        }

        let mut leaves = SmallVec::new();
        for &child in from.children_at(ty) {
            leaves.push(self.instantiate_leaf(from, child, arguments)?);
        }
        Some(self.instantiate_head(from, ty, leaves.as_slice(), goals))
    }

    /// `children` are the instances of its children.
    #[inline(always)]
    fn instantiate_head(
        &mut self,
        from: &Table,
        ty: Ty,
        children: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires children { HasAll self.old.table children.now }
        requires enough { IsCopiedWith from.now ty (length children.now) }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        match (from.head_for(ty, children), from.lifetimes_at(ty)) {
            (Head::Part(index), _) => {
                let witness = self.argument(children, 0);
                self.part(witness, index, goals)
            }
            (head, []) => self.push(head, &[], children),
            (head, &[lifetime]) => self.push(head, &[erase(lifetime)], children),
            (head, lifetimes) => self.push(head, erased(lifetimes).as_slice(), children),
        }
    }

    /// An unknown for a witness's part, with its goal.
    pub fn part(&mut self, witness: Ty, index: u32, goals: &mut Vec<Goal>) -> Ty
        requires { Has self.old.table witness }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        let is_higher_ranked = match self.table.head_at(witness) {
            Head::Apply(_) => self.any_has_bound_lifetime(&[witness]),
            _ => self.is_under_binder(witness),
        };
        let ty = if is_higher_ranked {
            let mark = [Lifetime::HigherRanked { depth: 0, index: 0 }];
            self.has_bound_lifetimes = true;
            self.unknowns.push(&mut self.table, UnknownKind::Any, &mark)
        } else {
            self.fresh(UnknownKind::Any)
        };
        goals.push(Goal::Part { witness, index, ty });
        ty
    }

    /// Whether this unknown stands for something like the `T::Item<'a>` of a `for<'a>`. That is the
    /// only kind that a binder reaches behind, and it is marked by having a bound lifetime itself.
    pub fn is_under_binder(&self, unknown: Ty) -> bool
        requires { Has self.now.table unknown }
    {
        matches!(self.table.head_at(unknown), Head::Unknown(_))
            && !self.table.lifetimes_at(unknown).is_empty()
    }

    /// Whether any type was made with a lifetime of a `for<..>`.
    #[inline]
    pub fn has_bound_lifetimes(&self) -> bool {
        self.has_bound_lifetimes
    }

    /// This doesn't look behind unknowns.
    pub fn any_has_bound_lifetime(&self, types: &[Ty]) -> bool
        requires { HasAll self.now.table types.now }
    {
        if !self.has_bound_lifetimes {
            return false;
        }

        let (mut walk, mut seen) = (Preorder::over(types), Seen::new());
        while let Some(ty) = walk.next() {
            if any_is_bound(self.table.lifetimes_at(ty)) {
                return true;
            }
            if seen.is_new(ty) {
                walk.enter(self.table.children_at(ty));
            }
        }
        false
    }

    /// An argument may have come out from under a binder. No binder reaches behind an unknown, so
    /// this keeps another from capturing its lifetimes.
    fn behind_unknowns(&mut self, types: &[Ty]) -> SmallVec<Ty>
        requires { HasAll self.old.table types.now }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures has { HasAll self.new.table result }
        ensures count { length result ≡ length types.now }
    {
        let mut hidden = SmallVec::new();
        for &ty in types {
            let unknown = self.fresh(UnknownKind::Any);
            self.unify(unknown, ty);
            hidden.push(unknown);
        }
        hidden
    }

    /// Like `instantiate`, for a function's type. That binds the function's lifetimes from
    /// `first_own` on, but for those that its trait bounds name, or only its result.
    pub fn generalize(
        &mut self,
        function: &Item,
        first_own: u32,
        ty: Ty,
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has function.now.table ty }
        requires count { Cover function.now.table arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table function.now.table }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        let table = function.table();
        let is_unsafe = matches!(
            table.head_at(ty),
            Head::Function {
                is_unsafe: true,
                ..
            }
        );

        let (lifetimes, binds) = generalized(function, first_own, table.children_at(ty));

        let mut children = Vec::new();
        for &child in table.children_at(ty) {
            children.push(self.instantiate_at(table, child, &lifetimes, arguments, goals));
        }
        self.make(Head::Function { binds, is_unsafe }, &[], &children)
    }

    /// Like `instantiate`, with these for the item's lifetimes.
    pub fn instantiate_at(
        &mut self,
        from: &Table,
        ty: Ty,
        lifetimes: &[Lifetime],
        arguments: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires count { Cover from.now arguments.now }
        requires arguments { HasAll self.old.table arguments.now }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        // A part is entered with the number of binders around it, and left with its own added.
        let mut walk = Postorder::new((ty, 0));
        loop {
            match walk.step() {
                Step::Enter((part, depth)) => {
                    let head = from.head_at(part);
                    if matches!(head, Head::Parameter(_) | Head::Part(_))
                        && !from.mentions_family_at(part)
                    {
                        let argument = self.instantiate(from, part, arguments, goals);
                        walk.finish(self.shift(argument, depth));
                    } else {
                        let inside = binders_inside(head, depth);
                        walk.open_with((part, inside), from.children_at(part), inside);
                    }
                }
                Step::Leave((part, inside)) => {
                    let children = walk.results();
                    let instance = self.instantiate_head_at(
                        from, part, inside, lifetimes, children, goals,
                    );
                    walk.finish(instance);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    fn instantiate_head_at(
        &mut self,
        from: &Table,
        ty: Ty,
        inside: u32,
        given: &[Lifetime],
        children: &[Ty],
        goals: &mut Vec<Goal>,
    ) -> Ty
        requires has { Has from.now ty }
        requires children { HasAll self.old.table children.now }
        requires enough { IsCopiedWith from.now ty (length children.now) }
        ensures known { AddsFrom self.old.table self.new.table from.now }
        ensures goals { AddsGoals self.new.table goals.old goals.new }
        ensures has { Has self.new.table result }
    {
        let head = from.head_for(ty, children);
        if let Head::Part(index) = head
            && let Some(&witness) = children.first()
        {
            return self.part(witness, index, goals);
        }

        let mut lifetimes = SmallVec::new();
        for &lifetime in from.lifetimes_at(ty) {
            lifetimes.push(match lifetime {
                Lifetime::Declared(index) => self
                    .lifetime_among(given, index as usize)
                    .under(inside),
                other => other,
            });
        }
        self.make(head, lifetimes.as_slice(), children)
    }

    /// It is a flaw if an item is given too few.
    fn lifetime_among(&self, given: &[Lifetime], index: usize) -> Lifetime {
        if index < given.len() {
            return given[index];
        }
        self.note_flaw();
        Lifetime::Inferred
    }

    /// The same type, under `more` binders.
    fn shift(&mut self, ty: Ty, more: u32) -> Ty
        requires { Has self.old.table ty }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures has { Has self.new.table result }
    {
        if more == 0 {
            return ty;
        }
        self.replace_outer_lifetimes(ty, |lifetime, _| lifetime.under(more))
    }

    /// Replaces each lifetime that is bound outside a type. `replace` also takes the number of the
    /// type's own binders around the lifetime.
    fn replace_outer_lifetimes<F: Drop + Fn(Lifetime, u32) -> Lifetime>(
        &mut self,
        ty: Ty,
        replace: F,
    ) -> Ty
        requires has { Has self.old.table ty }
        requires callable { ((arguments : _) → F-Fn.pre replace arguments) }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures has { Has self.new.table result }
    {
        let mut walk = Postorder::new((ty, (self.head(ty), 0)));
        loop {
            match walk.step() {
                Step::Enter((part, (_, depth))) => {
                    if !self.any_has_bound_lifetime(&[part]) || self.unknown_kind(part).is_some() {
                        walk.finish(part);
                    } else {
                        let (head, children) = self.node(part);
                        let inside = (head, binders_inside(head, depth));
                        walk.open_with((part, inside), children, inside);
                    }
                }
                Step::Leave((part, (head, inside))) => {
                    let lifetimes = replace_outer(self.lifetimes(part), inside, &replace);
                    let copy = self.remake(part, head, lifetimes.as_slice(), walk.results());
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    pub fn is_generic_binding(&self, ty: Ty) -> bool
        requires { Has self.now.table ty }
    {
        self.table.is_generic_binding_at(self.resolve(ty))
    }

    /// The value of a binding such as that of `for<'a> Lend<Item<'a> = &'a u8>`, at these lifetimes.
    pub fn binding_at(&mut self, binding: Ty, lifetimes: &[Lifetime]) -> Ty
        requires { Has self.old.table binding }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures has { Has self.new.table result }
    {
        let written = SmallVec::from_slice(self.lifetimes(binding));
        if !lifetimes.is_empty() && lifetimes.len() < written.len() {
            self.note_flaw();
        }

        self.replace_outer_lifetimes(self.child(binding, 0), |lifetime, binders| {
            rebound(lifetime, binders, written.as_slice(), lifetimes)
        })
    }

    /// A copy of a type in which each elided lifetime is bound, counting on from `count`.
    pub fn bind_elided(&mut self, ty: Ty, count: &mut u32) -> Ty
        requires { Has self.old.table ty }
        ensures known { AddsNothing self.old.table self.new.table }
        ensures has { Has self.new.table result }
    {
        let bound = |index| Lifetime::HigherRanked { depth: 0, index };
        let (tied, first_tied) = (self.tied_lifetimes(ty), *count);
        *count = count.saturating_add(base::checked::to_u32(tied.len()));

        // A part's lifetimes are numbered before its children's, so it waits with its first number.
        let mut walk = Postorder::new((ty, (self.head(ty), 0)));
        loop {
            match walk.step() {
                Step::Enter((part, _)) => {
                    let ((head, children), lifetimes) = (self.node(part), self.lifetimes(part));
                    if head.binds_lifetimes() || (children.is_empty() && lifetimes.is_empty()) {
                        walk.finish(part);
                    } else {
                        walk.open_with((part, (head, *count)), children, (head, 0));
                        *count = count_inferred(lifetimes, *count);
                    }
                }
                Step::Leave((part, (head, first))) => {
                    let own = bind_tied(self.lifetimes(part), &tied, first_tied);
                    let lifetimes = fill_inferred(own.as_slice(), first, &bound);
                    let copy = self.remake(part, head, lifetimes.as_slice(), walk.results());
                    walk.finish(copy);
                }
                Step::Done => return walk.result(),
            }
        }
    }

    /// Those that an alias left out, once each.
    fn tied_lifetimes(&self, ty: Ty) -> Vec<Lifetime>
        requires { Has self.now.table ty }
    {
        let (mut found, mut walk) = (Vec::new(), walk::Preorder::new(ty));
        while let Some(part) = walk.next() {
            if !self.head(part).binds_lifetimes() {
                add_tied(self.lifetimes(part), &mut found);
                walk.enter(self.children(part));
            }
        }
        found
    }
}

/// Whether a binder here could capture an argument's lifetimes.
fn may_capture(head: Head) -> bool {
    matches!(head, Head::Function { .. } | Head::Dyn)
}

#[inline]
#[total]
pub(crate) fn any_is_bound(lifetimes: &[Lifetime]) -> bool {
    for lifetime in lifetimes {
        if matches!(lifetime, Lifetime::HigherRanked { .. }) {
            return true;
        }
    }
    false
}

#[inline]
fn are_leaves(table: &Table, types: &[Ty]) -> bool
    requires { HasAll table.now types.now }
{
    for &ty in types {
        if !matches!(table.head_at(ty), Head::Parameter(_) | Head::Scalar(_)) {
            return false;
        }
    }
    true
}

/// The solver may drop a term's lifetimes, which erases them.
fn lifetime_at(lifetimes: &[Lifetime], index: usize) -> Lifetime {
    lifetimes.get(index).copied().unwrap_or(Lifetime::Inferred)
}

/// Each binder is on the walk's stack, so this is at most its length.
fn binders_inside(head: Head, outside: u32) -> u32 {
    checked::to_u32(outside as usize + head.binds_lifetimes() as usize)
}

fn is_bound_outside(lifetime: Lifetime, binders: u32) -> bool {
    matches!(lifetime, Lifetime::HigherRanked { depth, .. } if depth >= binders)
}

fn replace_outer<F: Drop + Fn(Lifetime, u32) -> Lifetime>(
    lifetimes: &[Lifetime],
    binders: u32,
    replace: &F,
) -> SmallVec<Lifetime>
    requires { ((arguments : _) → F-Fn.pre replace.now arguments) }
{
    let mut replaced = SmallVec::new();
    for &lifetime in lifetimes {
        replaced.push(if is_bound_outside(lifetime, binders) {
            replace(lifetime, binders)
        } else {
            lifetime
        });
    }
    replaced
}

/// Finds the new lifetime by the position of this one in `old`.
fn rebound(lifetime: Lifetime, binders: u32, old: &[Lifetime], new: &[Lifetime]) -> Lifetime {
    for index in 0..old.len() {
        if old[index].under(binders) == lifetime {
            return lifetime_at(new, index).under(binders);
        }
    }
    Lifetime::Inferred
}

/// Leaves every free lifetime to be inferred.
#[inline]
fn erased(lifetimes: &[Lifetime]) -> SmallVec<Lifetime> {
    let mut erased = SmallVec::new();
    for &lifetime in lifetimes {
        erased.push(erase(lifetime));
    }
    erased
}

fn erase(lifetime: Lifetime) -> Lifetime {
    match lifetime {
        Lifetime::HigherRanked { .. } => lifetime,
        _ => Lifetime::Inferred,
    }
}

fn names_parameter_from(table: &Table, ty: Ty, first: usize) -> bool
    requires { Has table.now ty }
{
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if matches!(table.head_at(part), Head::Parameter(index) if index as usize >= first) {
            return true;
        }
        walk.enter(table.children_at(part));
    }
    false
}

fn add_tied(lifetimes: &[Lifetime], found: &mut Vec<Lifetime>) {
    for &lifetime in lifetimes {
        if matches!(lifetime, Lifetime::InferredTogether(_)) && !found.contains(&lifetime) {
            found.push(lifetime);
        }
    }
}

/// Binds each of `tied`, counting from `first`.
fn bind_tied(lifetimes: &[Lifetime], tied: &[Lifetime], first: u32) -> base::SmallVec<Lifetime> {
    let mut bound = base::SmallVec::new();
    for &lifetime in lifetimes {
        bound.push(match tied.iter().position(|it| *it == lifetime) {
            Some(index) => Lifetime::HigherRanked {
                depth: 0,
                index: first.saturating_add(base::checked::to_u32(index)),
            },
            None => lifetime,
        });
    }
    bound
}
