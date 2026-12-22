// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Array patterns, and above all those that move out of one.
//!
//! No element can be moved by itself. So `core::patterns` moves each one to a hidden variable, and what
//! is left of those is dropped when the array would have been.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasPattern, HasTy, HasTys, HasValues, IsReady, Keeps
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };

use crate::draft::Depth;
use crate::op::{Callee, Op, Rvalue, Value};
use crate::place::{Origin, Place, Step};
use crate::walk::slice_patterns::Margins;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Need, Walk, unnamed};
use base::Span;
use typeck::{ARRAY_REST, Pattern, Run, element_index};
use types::{Access, Head, Ty};

/// An array that is being taken apart.
#[derive(Clone, Copy)]
struct Opened {
    span: Span,
    array: Place,
    length: u64,
    /// The index of the first element that hasn't been taken.
    next: u64,
    /// A `core::patterns::Left`, which has those.
    left: Place,
}

impl<'a> Walk<'a> {
    pub(crate) fn is_array_pattern(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        self.cx.types.head(self.tree.pattern_ty(pattern)) == Head::Array
    }

    pub(crate) fn bind_array(
        &mut self,
        todo: &mut Tasks<'a>,
        pattern: Pattern,
        elements: Run,
        array: Place,
    )
        requires array { Has self.old array }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasRun self.old.tree.now Column.subpatterns elements
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = self.tree.pattern_span(pattern);
        if self.need_of(pattern) == Need::Move || self.uses_up_elements(pattern, elements, array) {
            return self.bind_opened(todo, span, elements, array);
        }
        let all = self.tree.subpatterns(elements);
        if names_rest(all) || self.bindings(pattern).len() > 1 && self.binds_mutably(pattern) {
            return self.bind_slice(todo, pattern, elements, Some(first_gap(all)), array);
        }
        self.bind_fields(todo, span, array, 0, elements);
    }

    /// Whether each element is a linear struct that the pattern takes apart, as it would in a tuple.
    fn uses_up_elements(&mut self, pattern: Pattern, elements: Run, array: Place) -> bool
        requires array { Has self.old array }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasRun self.old.tree.now Column.subpatterns elements
        }
        ensures { Keeps self.old self.new }
    {
        let all = self.tree.subpatterns(elements);
        let length = self.cx.matched_length(self.ty_of(array));
        if all.is_empty()
            || all.len() as u64 != length
            || !self.owns(array)
            || self.must_be_left(array)
            || self.has_borrowing_binding(pattern)
        {
            return false;
        }
        for &(_, part) in all {
            if !self.is_linear_struct(part) || !self.takes_apart(part) {
                return false;
            }
        }
        true
    }

    /// Whether a value that it is in, or a name for all of it, keeps it where it is.
    fn must_be_left(&self, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now }
    {
        let mut current = place;
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            if matches!(step, Step::Payload { .. }) && !self.open.unpacked.contains(&parent)
                || self.cx.has_hidden_fields(self.ty_of(parent))
                || self.open.named.contains(&current)
            {
                return true;
            }
            current = parent;
        }
        self.open.named.contains(&current)
    }

    fn bind_opened(&mut self, todo: &mut Tasks<'a>, span: Span, elements: Run, array: Place)
        requires array { Has self.old array }
        requires known { IsReady self.old × HasRun self.old.tree.now Column.subpatterns elements }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        self.take_apart(span, elements, array);
        then!(
            self,
            todo,
            [Task::BindElements(
                self.tree.subpatterns(elements),
                None,
                true
            )]
        );
    }

    /// A place that has what an array's `rest @ ..` is for, and only lends it.
    pub(crate) fn shared_subarray(&mut self, array: Place, margins: Margins, rest: Pattern) -> Place
        requires array { Has self.old array }
        requires known { IsReady self.old × HasPattern self.old rest }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let span = self.tree.pattern_span(rest);
        let middle = self.shared_middle(span, array, margins);
        self.slice_as_array(span, middle, self.tree.pattern_ty(rest))
    }

    /// A test that can't fail leaves a goal. Nothing could prove that of an element that has moved, and
    /// the dialect wants none for any element.
    pub(crate) fn abort_unless_provable(&mut self, span: Span, place: Place, target: Option<Depth>)
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        if target.is_some() {
            return;
        }
        let has_moved = self.is_in_taken_element(place);
        self.abort_if(
            span,
            has_moved || self.checks_at_run_time() && self.is_in_matched_element(place),
        );
    }

    /// Whether it is in an element that has a variable of its own.
    pub(crate) fn is_in_taken_element(&self, place: Place) -> bool
        requires place { Has self.now place }
    {
        let root = self.open.draft.places().root(place);
        self.open.draft.is_slice_part(root)
    }

    /// For a case that can't arise, so that it leaves no goal.
    pub(crate) fn abort_if(&mut self, span: Span, aborts: bool)
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        if aborts {
            let never = self.cx.types.leaf(Head::Never);
            let nothing = self.temporary(span, never);
            self.call_for_pattern(span, nothing, "mismatch", &[], &[]);
        }
    }

    /// The same, where nothing else ends the path.
    pub(crate) fn abort(&mut self, span: Span)
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        self.abort_if(span, true);
        self.push(span, Op::Unreachable);
    }

    fn is_in_matched_element(&self, place: Place) -> bool
        requires place { Has self.now place }
    {
        let mut current = place;
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            if matches!(step, Step::Element(_)) || self.open.draft.is_slice_part(current) {
                return true;
            }
            current = parent;
        }
        false
    }

    fn take_apart(&mut self, span: Span, elements: Run, array: Place)
        requires array { Has self.old array }
        requires known { IsReady self.old × HasRun self.old.tree.now Column.subpatterns elements }
        ensures { Keeps self.old self.new }
    {
        let types = self.cx.children(self.ty_of(array));
        let room = self.call_on_array(span, "room", types.as_slice(), &[]);
        let mut it = self.open_array(span, array, room);
        for &(index, part) in self.tree.subpatterns(elements) {
            it = self.take_through(it, index, part);
        }

        it = self.skip_to(it, it.length);
        self.close_array(it, room);
    }

    fn open_array(&mut self, span: Span, array: Place, room: Place) -> Opened
        requires places { Has self.old array × Has self.old room }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result.array × Has self.new result.left }
    {
        let ty = self.ty_of(array);
        let types = self.cx.children(ty);
        let lent = self.borrowed(span, Access::Unique, room);
        let value = self.consume(span, array);
        let left = self.call_on_array(span, "open", types.as_slice(), &[lent, value]);
        Opened {
            span,
            array,
            length: self.cx.matched_length(ty),
            next: 0,
            left,
        }
    }

    fn close_array(&mut self, it: Opened, room: Place)
        requires places { Has self.old it.array × Has self.old it.left × Has self.old room }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(it.array);
        let (element, types) = (self.cx.types.child(ty, 0), self.cx.children(ty));
        self.call_on_array(it.span, "finish", &[element], &[Value::Move(it.left)]);
        self.call_on_array(it.span, "close", types.as_slice(), &[Value::Move(room)]);
    }

    /// Takes the elements up to the end of a subpattern's.
    fn take_through(&mut self, it: Opened, number: u32, part: Pattern) -> Opened
        requires it { Has self.old it.array × Has self.old it.left }
        requires known { IsReady self.old × HasPattern self.old part }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result.array × Has self.new result.left }
    {
        let (before, count) = if number == ARRAY_REST {
            (it, Some(self.cx.matched_length(self.tree.pattern_ty(part))))
        } else {
            (self.skip_to(it, element_index(number, it.length)), None)
        };
        let (taken, after) = self.take_from(before, count);
        self.open.draft.set_slice_part(part, taken);
        after
    }

    fn skip_to(&mut self, it: Opened, end: u64) -> Opened
        requires it { Has self.old it.array × Has self.old it.left }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result.array × Has self.new result.left }
    {
        if end <= it.next {
            return it;
        }
        self.take_from(it, Some(end - it.next)).1
    }

    /// Moves the next element to a hidden variable, or an array of `count` of them.
    fn take_from(&mut self, it: Opened, count: Option<u64>) -> (Place, Opened)
        requires it { Has self.old it.array × Has self.old it.left }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has {
            Has self.new result.0 × Has self.new result.1.array × Has self.new result.1.left
        }
    {
        let next = it.next.saturating_add(count.unwrap_or(1));
        let pair = self.call_to_take(it, next, count);
        let pair_ty = self.ty_of(pair);
        let (ty, left_ty) = (
            self.cx.types.child(pair_ty, 0),
            self.cx.types.child(pair_ty, 1),
        );

        let (part, field) = (
            self.declare_part(it.span, it.array, ty),
            self.field(pair, 0, 0, ty),
        );
        let value = self.consume(it.span, field);
        self.assign(it.span, part, Rvalue::Value(value));
        let left = self.take_field(it.span, pair, 1, left_ty);
        (part, Opened { next, left, ..it })
    }

    fn call_to_take(&mut self, it: Opened, next: u64, count: Option<u64>) -> Place
        requires it { Has self.old it.array × Has self.old it.left }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let element = self.cx.types.child(self.ty_of(it.array), 0);
        let before = self
            .cx
            .types
            .leaf(Head::Number(it.length.saturating_sub(it.next)));
        let after = self
            .cx
            .types
            .leaf(Head::Number(it.length.saturating_sub(next)));
        let left = [Value::Move(it.left)];

        let Some(several) = count else {
            return self.call_on_array(it.span, "take", &[element, before, after], &left);
        };
        let taken = self.cx.types.leaf(Head::Number(several));
        self.call_on_array(
            it.span,
            "take_several",
            &[element, before, after, taken],
            &left,
        )
    }

    /// Calls a function of `core::patterns`, whose signature gives its result's type.
    fn call_on_array(&mut self, span: Span, function: &str, types: &[Ty], values: &[Value]) -> Place
        requires values { HasValues self.old values.now }
        requires known { IsReady self.old × HasTys self.old types.now }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        if let Some(callee) = self.core_function(span, &["patterns"], function, types)
            && let Callee::Item(id, _) = callee
            && let Some(item) = self.cx.types.find(id)
            && let Some(declared) = item.ty()
        {
            let signature = self.cx.instantiate_counting(item, declared, types);
            let result = self.kept(span, self.cx.types.child(signature, 0));
            self.push_call(span, result, callee, values);
            return result;
        }
        self.temporary(span, self.cx.types.unit())
    }

    /// A hidden variable for what moves out of `whole`, which is released wherever that is.
    pub(crate) fn declare_part(&mut self, span: Span, whole: Place, ty: Ty) -> Place
        requires whole { Has self.old whole }
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let root = self.open.draft.places().root(whole);
        let mut local = unnamed(span);
        if let Origin::Variable(owner) = self.open.draft.places().origin(root) {
            local.is_mutable = owner.is_mutable;
        }

        let scope = self.open.draft.releaser_of(root);
        let part = self.open.draft.declare(scope, local, ty);
        self.open.draft.note_emptied(whole, part, scope, false);
        part
    }
}

fn names_rest(elements: &[(u32, Pattern)]) -> bool {
    elements.iter().any(|it| it.0 == ARRAY_REST)
}

/// How many of these are on each side of `rest @ ..`.
pub(crate) fn margins_of_rest(elements: &[(u32, Pattern)]) -> Margins {
    let front = first_gap(elements) as u64;
    Margins {
        front,
        back: (elements.len() as u64).saturating_sub(front.saturating_add(1)),
    }
}

/// An array's `..` is where it is named, or else at the first index that has no pattern.
fn first_gap(elements: &[(u32, Pattern)]) -> u32 {
    let mut gap: u32 = 0;
    for &(index, _) in elements {
        if index == ARRAY_REST {
            break;
        }
        if index == gap {
            gap = gap.saturating_add(1);
        }
    }
    gap
}
