// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Slice patterns. The length is tested first, and then the elements are used in place, with no check.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    CanExit, Has, HasPattern, HasSubpattern, IsReady, Keeps
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Quantifiers use All };

use crate::draft::Depth;
use crate::op::{Name, Op, Rvalue, Value};
use crate::place::{Place, Step, Use};
use crate::walk::Walk;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use base::Span;
use body::BinaryOp;
use typeck::{ARRAY_REST, Pattern, PatternKind, Run};
use types::Access;

/// How many elements lie between one and an end of its slice.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum Offset {
    Front(u64),
    Back(u64),
}

/// How many elements are left out at each end.
#[derive(Clone, Copy)]
pub(crate) struct Margins {
    pub(crate) front: u64,
    pub(crate) back: u64,
}

/// What a subpattern is for.
#[derive(Clone, Copy)]
pub(crate) enum Position {
    Element(Offset),
    Rest(Margins),
}

impl Position {
    /// In a slice, from its number, how many subpatterns follow it, and how many precede any `..`.
    pub(crate) fn of(number: u32, later: usize, rest: Option<u32>) -> Position {
        match rest {
            Some(front) if number == front => Position::Rest(Margins {
                front: front as u64,
                back: later as u64,
            }),
            Some(front) if number > front => Position::Element(Offset::Back(later as u64)),
            _ => Position::Element(Offset::Front(number as u64)),
        }
    }
}

impl<'a> Walk<'a> {
    /// The length of the shortest slice that so many subpatterns match.
    pub(crate) fn least_length(&self, parts: usize, rest: Option<u32>) -> u64 {
        match rest {
            Some(_) => self.cx.difference(parts, 1) as u64,
            None => parts as u64,
        }
    }

    pub(crate) fn test_slice(
        &mut self,
        todo: &mut Tasks<'a>,
        pattern: Pattern,
        parts: Run,
        rest: Option<u32>,
        slice: Place,
        target: Option<Depth>,
    )
        requires slice { Has self.old slice }
        requires target { CanExit self.old target }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasRun self.old.tree.now Column.subpatterns parts
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if target.is_none() && self.bindings(pattern).is_empty() {
            return;
        }
        let all = self.tree.subpatterns(parts);
        todo.push(self, Task::TestElements(slice, all, rest, target));

        let span = self.tree.pattern_span(pattern);
        let op = if rest.is_some() {
            BinaryOp::Ge
        } else {
            BinaryOp::Eq
        };
        let holds = self.compare_length(span, slice, op, self.least_length(all.len(), rest));
        self.go_on_if_fits(todo, span, holds, target);
    }

    fn go_on_if_fits(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        holds: Place,
        target: Option<Depth>,
    )
        requires holds { Has self.old holds }
        requires target { CanExit self.old target }
        requires known { IsReady self.old }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        self.open
            .draft
            .open(span, Name::None, Op::Branch(Value::Move(holds)));
        self.open.draft.otherwise(span);
        self.abort_if(span, target.is_none() && self.checks_at_run_time());
        then!(self, todo, after self.fail(todo, span, target), [Task::Close(span)]);
    }

    pub(crate) fn test_elements(
        &mut self,
        todo: &mut Tasks<'a>,
        slice: Place,
        left: &'a [(u32, Pattern)],
        rest: Option<u32>,
        target: Option<Depth>,
    )
        requires slice { Has self.old slice }
        requires target { CanExit self.old target }
        requires known { IsReady self.old × All (HasSubpattern self.old) left.now }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Some((&(number, part), later)) = left.split_first() else {
            return;
        };
        todo.push(self, Task::TestElements(slice, later, rest, target));
        self.test_at(
            todo,
            slice,
            Position::of(number, later.len(), rest),
            part,
            target,
        );
    }

    fn test_at(
        &mut self,
        todo: &mut Tasks<'a>,
        slice: Place,
        position: Position,
        part: Pattern,
        target: Option<Depth>,
    )
        requires slice { Has self.old slice }
        requires target { CanExit self.old target }
        requires known { IsReady self.old × HasPattern self.old part }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if let Position::Element(offset) = position
            && self.has_test(part)
        {
            let element = self.element_at(slice, offset, part);
            self.test_only(todo, part, element, target);
        }
    }

    /// Gives a temporary with the outcome.
    pub(crate) fn compare_length(
        &mut self,
        span: Span,
        slice: Place,
        op: BinaryOp,
        count: u64,
    ) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let holds = self.temporary(span, self.cx.types.boolean());
        self.apply_to_length(span, holds, slice, op, count);
        holds
    }

    fn apply_to_length(
        &mut self,
        span: Span,
        destination: Place,
        slice: Place,
        op: BinaryOp,
        count: u64,
    )
        requires places { Has self.old destination × Has self.old slice }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let contents = self.contents(slice);
        // A closure captures the slice, and not its length alone.
        self.open.draft.mark(contents, Use::Switched);
        let length = self.length_of(span, contents);
        let constant = Value::Constant(self.cx.types.index(), count);
        self.assign(span, destination, Rvalue::Binary(op, length, constant));
    }

    /// Of an array, or of a slice whose length has been tested.
    pub(crate) fn element_at(&mut self, whole: Place, offset: Offset, part: Pattern) -> Place
        requires whole { Has self.old whole }
        requires known { IsReady self.old × HasPattern self.old part }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let Some(length) = self.cx.array_length(self.ty_of(whole)) else {
            return self.slice_element(whole, offset, part);
        };
        let index = match offset {
            Offset::Front(before) => before,
            Offset::Back(after) => length.saturating_sub(after.saturating_add(1)),
        };
        self.element(
            self.tree.pattern_span(part),
            whole,
            index,
            self.tree.pattern_ty(part),
        )
    }

    fn slice_element(&mut self, slice: Place, offset: Offset, part: Pattern) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old × HasPattern self.old part }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let index = self.index_at(self.tree.pattern_span(part), slice, offset);
        self.pending(index);
        let contents = self.contents(slice);
        let element = self.new_step(contents, Step::Element(index), self.tree.pattern_ty(part));
        self.open.draft.mark(element, Use::InBounds);
        element
    }

    fn index_at(&mut self, span: Span, slice: Place, offset: Offset) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let word = self.cx.types.index();
        let index = self.temporary(span, word);
        match offset {
            Offset::Front(before) => {
                self.assign(span, index, Rvalue::Value(Value::Constant(word, before)))
            }
            Offset::Back(after) => {
                self.apply_to_length(span, index, slice, BinaryOp::Sub, after.saturating_add(1))
            }
        }
        index
    }

    /// The whole may be an array too. Copies come first, since a loan of one element is a loan of all.
    pub(crate) fn bind_slice(
        &mut self,
        todo: &mut Tasks<'a>,
        pattern: Pattern,
        parts: Run,
        rest: Option<u32>,
        whole: Place,
    )
        requires whole { Has self.old whole }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasRun self.old.tree.now Column.subpatterns parts
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let all = self.tree.subpatterns(parts);
        let loans = if self.binds_mutably(pattern) {
            Task::BindApart(self.tree.pattern_span(pattern), parts, rest, whole)
        } else {
            Task::BindInPlace(whole, all, rest, true)
        };
        then!(
            self,
            todo,
            [Task::BindInPlace(whole, all, rest, false), loans]
        );
    }

    /// An array's subpatterns are numbered by their elements, so an empty rest takes up no number.
    pub(crate) fn position_in(
        &self,
        whole: Place,
        number: u32,
        later: usize,
        rest: Option<u32>,
    ) -> Position
        requires whole { Has self.now whole }
        requires known { IsReady self.now }
    {
        match rest {
            Some(front) if number == ARRAY_REST => Position::of(front, later, rest),
            Some(front) if number == front && self.cx.array_length(self.ty_of(whole)).is_some() =>
                Position::Element(Offset::Back(later as u64)),
            _ => Position::of(number, later, rest),
        }
    }

    /// Binds the subpatterns that borrow, or else the others.
    pub(crate) fn bind_in_place(
        &mut self,
        todo: &mut Tasks<'a>,
        whole: Place,
        left: &'a [(u32, Pattern)],
        rest: Option<u32>,
        borrows: bool,
    )
        requires whole { Has self.old whole }
        requires known { IsReady self.old × All (HasSubpattern self.old) left.now }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Some((&(number, part), later)) = left.split_first() else {
            return;
        };
        todo.push(self, Task::BindInPlace(whole, later, rest, borrows));
        self.bind_at(
            todo,
            whole,
            self.position_in(whole, number, later.len(), rest),
            part,
            borrows,
        );
    }

    fn bind_at(
        &mut self,
        todo: &mut Tasks<'a>,
        whole: Place,
        position: Position,
        part: Pattern,
        borrows: bool,
    )
        requires whole { Has self.old whole }
        requires known { IsReady self.old × HasPattern self.old part }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if self.has_borrowing_binding(part) != borrows {
            return;
        }
        match (self.tree.pattern_kind(part), position) {
            (PatternKind::Wild | PatternKind::Equal(_) | PatternKind::Between(..), _) => {}
            (_, Position::Element(offset)) => {
                // With no variables, all that is left is a type that it may write, so any element will do.
                let used = if self.bindings(part).is_empty() {
                    Offset::Front(0)
                } else {
                    offset
                };
                let element = self.element_at(whole, used, part);
                self.bind(todo, part, element);
            }
            (_, Position::Rest(margins)) => {
                let middle = self.shared_middle(self.tree.pattern_span(part), whole, margins);
                self.bind_rest(todo, part, middle);
            }
        }
    }

    /// Binds the subpatterns that have been given a place of their own. The one numbered `rest` has a slice.
    pub(crate) fn bind_elements(
        &mut self,
        todo: &mut Tasks<'a>,
        left: &'a [(u32, Pattern)],
        rest: Option<u32>,
        has_moved: bool,
    )
        requires known { IsReady self.old × All (HasSubpattern self.old) left.now }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Some((&(number, part), later)) = left.split_first() else {
            return;
        };
        todo.push(self, Task::BindElements(later, rest, has_moved));
        let Some(place) = self.open.draft.slice_part(part) else {
            return;
        };
        if Some(number) == rest {
            self.bind_rest(todo, part, place);
        } else if has_moved {
            self.bind_moved(todo, part, place);
        } else {
            self.bind(todo, part, place);
        }
    }

    fn bind_moved(&mut self, todo: &mut Tasks<'a>, part: Pattern, element: Place)
        requires element { Has self.old element }
        requires known { IsReady self.old × HasPattern self.old part }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let is_used_up = self.is_linear_struct(part) && self.uses_up(&[part], element);
        if !is_used_up && self.bindings(part).is_empty() {
            return self.bind(todo, part, element);
        }
        // A proof doesn't know that this is the element that was tested.
        then!(self, todo, after self.test_only(todo, part, element, None), [
            Task::BindOrConsume(part, element, is_used_up)
        ]);
    }

    fn bind_rest(&mut self, todo: &mut Tasks<'a>, part: Pattern, middle: Place)
        requires middle { Has self.old middle }
        requires known { IsReady self.old × HasPattern self.old part }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = self.tree.pattern_span(part);
        if self.is_array_pattern(part) {
            let array = self.slice_as_array(span, middle, self.tree.pattern_ty(part));
            self.bind(todo, part, array);
        } else if let PatternKind::Binding(variable, Some(access), _) = self.tree.pattern_kind(part)
        {
            let (target, rvalue) = (
                self.variable(variable),
                self.lend_slice(span, access, middle),
            );
            self.assign(span, target, rvalue);
        }
    }

    pub(crate) fn binds_mutably(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        let bindings = self.all_bindings(pattern);
        bindings
            .as_slice()
            .iter()
            .any(|it| !matches!(it.1, None | Some(Access::Shared)))
    }

    pub(crate) fn lend_rest_to_guard(&mut self, slice: Place, margins: Margins, rest: Pattern)
        requires slice { Has self.old slice }
        requires known { IsReady self.old × HasPattern self.old rest }
        ensures { Keeps self.old self.new }
    {
        if let PatternKind::Binding(variable, ..) = self.tree.pattern_kind(rest) {
            let span = self.tree.pattern_span(rest);
            let middle = self.shared_middle(span, slice, margins);
            self.lend_to_guard(
                span,
                variable,
                self.ty_of(middle),
                Rvalue::Value(Value::Copy(middle)),
            );
        }
    }
}
