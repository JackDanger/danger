// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The parts of a slice that no place can name: a pattern's rest, and elements that are lent at once.
//!
//! These come from `core::slice::patterns`, which checks nothing. An array is split as a slice.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasCallee, HasPattern, HasRvalue, HasTy, HasTys, HasValues, IsReady, Keeps
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Options use IfSome };

use crate::Error;
use crate::op::{Callee, Rvalue, Value};
use crate::place::{Place, Step, Use};
use crate::walk::Walk;
use crate::walk::slice_patterns::{Margins, Offset, Position};
use crate::walk::task::Task;
use crate::walk::tasks::Tasks;
use base::{ItemId, Span};
use typeck::{ARRAY_REST, Pattern, PatternKind, Run};
use types::{Access, Head, LangItem, Lifetime, Ty};

/// What remains of a `&mut [T]` that is being split.
#[derive(Clone, Copy)]
struct Remainder {
    slice: Place,
    taken: Margins,
    /// How many subpatterns have yet to borrow from it.
    loans: usize,
}

impl Remainder {
    /// Where a position in the whole slice is in this one.
    fn locate(self, position: Position) -> Position {
        let Margins { front, back } = self.taken;
        match position {
            Position::Element(Offset::Front(before)) => Position::Element(Offset::Front(
                before.saturating_sub(front),
            )),
            Position::Element(Offset::Back(after)) => Position::Element(Offset::Back(
                after.saturating_sub(back),
            )),
            Position::Rest(it) => Position::Rest(Margins {
                front: it.front.saturating_sub(front),
                back: it.back.saturating_sub(back),
            }),
        }
    }

    /// Once the element at this offset in it is split off, and only `slice` is left.
    fn past(self, offset: Offset, slice: Place) -> Remainder
        ensures { result.slice ≡ slice }
    {
        let mut taken = self.taken;
        match offset {
            Offset::Front(before) => {
                taken.front = taken.front.saturating_add(before).saturating_add(1)
            }
            Offset::Back(after) => taken.back = taken.back.saturating_add(after).saturating_add(1),
        }
        Remainder {
            slice,
            taken,
            loans: self.loans.saturating_sub(1),
        }
    }
}

impl<'a> Walk<'a> {
    /// Splits off a place for each subpattern that borrows, from the ends inward, and binds those.
    pub(crate) fn bind_apart(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        parts: Run,
        rest: Option<u32>,
        whole: Place,
    )
        requires whole { Has self.old whole }
        requires known { IsReady self.old × HasRun self.old.tree.now Column.subpatterns parts }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let slice = self.lent_slice(span, Access::Unique, whole);
        self.split(parts, rest, whole, slice);
        let number = if self.cx.types.head(self.ty_of(whole)) == Head::Array {
            Some(ARRAY_REST)
        } else {
            rest
        };
        todo.push(
            self,
            Task::BindElements(self.tree.subpatterns(parts), number, false),
        );
    }

    fn split(&mut self, parts: Run, rest: Option<u32>, whole: Place, slice: Place)
        requires places { Has self.old whole × Has self.old slice }
        requires known { IsReady self.old × HasRun self.old.tree.now Column.subpatterns parts }
        ensures { Keeps self.old self.new }
    {
        let all = self.tree.subpatterns(parts);
        let mut left = Remainder {
            slice,
            taken: Margins { front: 0, back: 0 },
            loans: self.count_loans(parts),
        };

        let middle = rest.unwrap_or(u32::MAX);
        for &(number, part) in all {
            if number < middle {
                left = self.take_part(left, Position::Element(Offset::Front(number as u64)), part);
            }
        }
        for back in (0..all.len()).rev() {
            let (index, part) = all[back];
            if index >= middle {
                left = self.take_part(
                    left,
                    self.position_in(whole, index, all.len() - 1 - back, rest),
                    part,
                );
            }
        }
    }

    fn count_loans(&self, parts: Run) -> usize
        requires known { IsReady self.now × HasRun self.now.tree.now Column.subpatterns parts }
    {
        let mut count: usize = 0;
        for &(_, part) in self.tree.subpatterns(parts) {
            if self.has_borrowing_binding(part) {
                count = count.saturating_add(1);
            }
        }
        count
    }

    /// The last loan needs no split.
    fn take_part(&mut self, left: Remainder, position: Position, part: Pattern) -> Remainder
        requires left { Has self.old left.slice }
        requires known { IsReady self.old × HasPattern self.old part }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result.slice }
    {
        if !self.has_borrowing_binding(part) {
            return left;
        }
        let place = match left.locate(position) {
            Position::Element(offset) if left.loans > 1 => {
                return left.past(offset, self.split_off(left.slice, offset, part));
            }
            Position::Element(offset) => self.last_element(left.slice, offset, part),
            Position::Rest(margins) => self.middle(
                self.tree.pattern_span(part),
                left.slice,
                margins,
            ),
        };
        self.open.draft.set_slice_part(part, place);
        left
    }

    /// A proof can't lend just the parts of an element, so all of it is borrowed first.
    fn last_element(&mut self, slice: Place, offset: Offset, part: Pattern) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old × HasPattern self.old part }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let element = self.element_at(slice, offset, part);
        if let PatternKind::Binding(_, _, None) = self.tree.pattern_kind(part) {
            return element;
        }
        let (span, ty) = (self.tree.pattern_span(part), self.tree.pattern_ty(part));
        let reference_ty = self.cx.types.reference(Access::Unique, ty);
        let reference = self.kept(span, reference_ty);
        self.assign(span, reference, Rvalue::Borrow(Access::Unique, element));
        self.step(reference, Step::Deref, ty)
    }

    /// Gives the slice that is left.
    fn split_off(&mut self, slice: Place, offset: Offset, part: Pattern) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old × HasPattern self.old part }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let (function, skipped) = match offset {
            Offset::Front(front) => ("split_first_mut", Margins { front, back: 0 }),
            Offset::Back(back) => ("split_last_mut", Margins { front: 0, back }),
        };
        let middle = self.middle(self.tree.pattern_span(part), slice, skipped);
        self.split_end(function, part, middle)
    }

    fn split_end(&mut self, function: &str, part: Pattern, slice: Place) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old × HasPattern self.old part }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let (span, ty, slice_ty) = (
            self.tree.pattern_span(part),
            self.tree.pattern_ty(part),
            self.ty_of(slice),
        );
        let reference_ty = self.cx.types.reference(Access::Unique, ty);
        let pair_ty = self.cx.tuple(&[reference_ty, slice_ty]);
        let argument = self.consume(span, slice);
        let pair = self.call_on_slice(span, function, slice_ty, &[argument], pair_ty);

        let reference = self.take_field(span, pair, 0, reference_ty);
        let element = self.step(reference, Step::Deref, ty);
        self.open.draft.set_slice_part(part, element);
        self.take_field(span, pair, 1, slice_ty)
    }

    pub(crate) fn shared_middle(&mut self, span: Span, whole: Place, margins: Margins) -> Place
        requires whole { Has self.old whole }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let slice = self.lent_slice(span, Access::Shared, whole);
        self.middle(span, slice, margins)
    }

    /// It uses the slice up.
    fn middle(&mut self, span: Span, slice: Place, margins: Margins) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        if margins.front == 0 && margins.back == 0 {
            return slice;
        }
        let function = if self.is_shared_slice(slice) {
            "middle"
        } else {
            "middle_mut"
        };
        let (ty, word) = (self.ty_of(slice), self.cx.types.index());
        let values = [
            self.consume(span, slice),
            Value::Constant(word, margins.front),
            Value::Constant(word, margins.back),
        ];
        self.call_on_slice(span, function, ty, &values, ty)
    }

    /// It uses the slice up.
    pub(crate) fn slice_as_array(&mut self, span: Span, slice: Place, ty: Ty) -> Place
        requires slice { Has self.old slice }
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let (function, access) = if self.is_shared_slice(slice) {
            ("as_array", Access::Shared)
        } else {
            ("as_mut_array", Access::Unique)
        };
        let reference_ty = self.cx.types.reference(access, ty);
        let reference = self.kept(span, reference_ty);
        let value = self.consume(span, slice);
        let types = self.cx.children(ty);
        self.call_for_pattern(span, reference, function, types.as_slice(), &[value]);
        self.step(reference, Step::Deref, ty)
    }

    fn call_on_slice(
        &mut self,
        span: Span,
        function: &str,
        slice_ty: Ty,
        values: &[Value],
        result_ty: Ty,
    ) -> Place
        requires values { HasValues self.old values.now }
        requires known { IsReady self.old × HasTy self.old slice_ty × HasTy self.old result_ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let result = self.kept(span, result_ty);
        if let Some(callee) = self.slice_function(span, &["slice", "patterns"], function, slice_ty)
        {
            self.push_call(span, result, callee, values);
        }
        result
    }

    /// A function of `core`, at a slice's element type.
    pub(crate) fn slice_function(
        &mut self,
        span: Span,
        modules: &[&str],
        function: &str,
        slice: Ty,
    ) -> Option<Callee>
        requires known { IsReady self.old × HasTy self.old slice }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasCallee self.new) }
    {
        let element = self.cx.types.child(slice, 0);
        self.core_function(span, modules, function, &[element])
    }

    /// Calls a function of `core::patterns`.
    pub(crate) fn call_for_pattern(
        &mut self,
        span: Span,
        destination: Place,
        function: &str,
        types: &[Ty],
        values: &[Value],
    )
        requires destination { Has self.old destination }
        requires values { HasValues self.old values.now }
        requires known { IsReady self.old × HasTys self.old types.now }
        ensures { Keeps self.old self.new }
    {
        if let Some(callee) = self.core_function(span, &["patterns"], function, types) {
            self.push_call(span, destination, callee, values);
        }
    }

    pub(crate) fn core_function(
        &mut self,
        span: Span,
        modules: &[&str],
        function: &str,
        types: &[Ty],
    ) -> Option<Callee>
        requires known { IsReady self.old × HasTys self.old types.now }
        ensures keeps { Keeps self.old self.new }
        ensures has { IfSome result (HasCallee self.new) }
    {
        let Some(core) = self.cx.crate_of(LangItem::RefSlice) else {
            self.cx
                .report(span, Error::MissingLangItem(LangItem::RefSlice));
            return None;
        };
        let id = module_at(ItemId::root(core), modules).child(function);
        if self.cx.types.find(id).is_none() {
            self.cx.report(span, Error::MissingFromCore);
            return None;
        }

        Some(Callee::Item(id, self.type_list(types)))
    }

    /// With the elements of another slice or of an array.
    fn slice_type(&mut self, span: Span, access: Access, whole: Ty) -> Ty
        requires known { IsReady self.old × HasTy self.old whole }
        ensures keeps { Keeps self.old self.new }
        ensures typed { HasTy self.new result }
    {
        let kind = if access == Access::Shared {
            LangItem::RefSlice
        } else {
            LangItem::MutSlice
        };
        let element = self.cx.types.child(whole, 0);
        self.cx
            .lang_type(span, kind, &[Lifetime::Inferred], element)
    }

    /// A temporary that borrows a slice or an array.
    fn lent_slice(&mut self, span: Span, access: Access, whole: Place) -> Place
        requires whole { Has self.old whole }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let ty = self.ty_of(whole);
        let slice_ty = self.slice_type(span, access, ty);
        let lent = self.kept(span, slice_ty);
        if self.cx.types.head(ty) == Head::Array {
            let reference = self.borrowed(span, access, whole);
            self.lend_array(span, lent, self.cx.types.child(ty, 1), reference);
        } else {
            let rvalue = self.lend_slice(span, access, whole);
            self.assign(span, lent, rvalue);
        }
        lent
    }

    pub(crate) fn lend_slice(&mut self, span: Span, access: Access, slice: Place) -> Rvalue
        requires slice { Has self.old slice }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasRvalue self.new result }
    {
        if access == Access::Shared && self.is_shared_slice(slice) {
            Rvalue::Value(Value::Copy(slice))
        } else {
            Rvalue::Reborrow(access, self.lent_contents(span, access, slice))
        }
    }

    pub(crate) fn is_shared_slice(&self, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now }
    {
        self.cx.lang_of(self.ty_of(place)) == Some(LangItem::RefSlice)
            && !self.open.draft.places().is(place, Use::StandIn)
    }

    pub(crate) fn take_field(&mut self, span: Span, pair: Place, index: u32, ty: Ty) -> Place
        requires pair { Has self.old pair }
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let (field, taken) = (self.field(pair, 0, index, ty), self.kept(span, ty));
        let value = self.consume(span, field);
        self.assign(span, taken, Rvalue::Value(value));
        taken
    }

    /// A temporary that lasts through a guard. It stays empty if another alternative matches.
    pub(crate) fn kept(&mut self, span: Span, ty: Ty) -> Place
        requires known { IsReady self.old × HasTy self.old ty }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let (scope, place) = (self.open.draft.innermost_scope(), self.temporary(span, ty));
        if self.open.is_async || !self.cx.is_copy(ty) {
            self.open.draft.mark(place, Use::Unassigned);
            self.release_later(scope, place);
        }
        place
    }
}

fn module_at(root: ItemId, path: &[&str]) -> ItemId {
    let mut module = root;
    for &name in path {
        module = module.child(name);
    }
    module
}
