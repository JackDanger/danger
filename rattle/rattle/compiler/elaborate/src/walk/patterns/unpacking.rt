// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Whether a pattern uses up the value that it matches, and taking such a value apart.

ghost { from Rattle.elaborate.specs.Internal.Walking use Has, HasPattern, HasTy, IsReady, Keeps };
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::exhaustive::{field_pattern, fields_need_no_test};
use crate::op::{Name, Op, Rvalue, Value};
use crate::place::{Origin, Place, Use};
use crate::subtrees::Patterns;
use crate::walk::places::Need;
use crate::walk::{Walk, unnamed};
use base::Span;
use typeck::{Pattern, PatternKind, Run};
use types::{Head, Ty};

impl<'a> Walk<'a> {
    /// Whether matching a linear value against these leaves nothing linear behind, and so uses it
    /// up.
    pub(crate) fn uses_up(&mut self, patterns: &[Pattern], place: Place) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × All (HasPattern self.old) patterns.now }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(place);
        if !matches!(self.cx.types.head(ty), Head::Named(_))
            || self.cx.has_hidden_fields(ty)
            || !self.owns(place)
            || self.must_stay_whole(place)
            || !self.cx.is_linear(ty)
        {
            return false;
        }

        let (mut named, mut moves_the_rest) = (Vec::new(), false);
        for &pattern in patterns {
            if !self.can_use_up(pattern, place) {
                return false;
            }
            match self.tree.pattern_kind(pattern) {
                PatternKind::Construct(variant, _) => named.push(variant),
                PatternKind::Binding(_, None, None) => moves_the_rest = true,
                _ => {}
            }
        }
        for variant in 0..self.cx.variant_count(ty) {
            if !moves_the_rest
                && !named.contains(&variant)
                && self.leaves_linear_field(place, variant, None)
            {
                return false;
            }
        }
        !named.is_empty()
    }

    /// Whether these take all of a temporary enum that has to be dropped. It then needs no drop, once each
    /// has taken it apart. A future's check counts on such drops, so they stay there.
    /// An arm after those for every variant has nothing to unpack, and is still to be checked.
    /// A temporary is a variable with no name, unless it stands for a box's value, which may be used again.
    pub(crate) fn leave_nothing(&mut self, patterns: &[Pattern], place: Place) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × All (HasPattern self.old) patterns.now }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(place);
        if !matches!(self.open.draft.places().origin(place), Origin::Variable(it) if it.name.len() == 0)
            || self.cx.variant_count(ty) < 2
            || (self.cx.variant_count(ty) as usize) < patterns.len()
            || !self.cx.is_dropped_whole(ty)
            || self.cx.owns_more_than_fields(ty)
            || self.cx.has_hidden_fields(ty)
            || self.must_stay_whole(place)
            || self.cx.is_trivial(ty)
            || self.cx.is_linear(ty)
            || self.open.is_async
            || self.open.draft.is_content(place)
        {
            return false;
        }
        for &pattern in patterns {
            let kind = self.tree.pattern_kind(pattern);
            if !matches!(kind, PatternKind::Construct(..) | PatternKind::Wild)
                || self.has_borrowing_binding(pattern)
            {
                return false;
            }
        }
        for variant in 0..self.cx.variant_count(ty) {
            let fields = self.fields_that_take(patterns, variant);
            for (field, pattern) in self.matched_fields(place, variant, fields) {
                let is_taken = matches!(pattern, Some(it) if self.is_plain_binding(it));
                if !is_taken && !self.cx.is_trivial(field) {
                    return false;
                }
            }
        }
        true
    }

    /// Whether it borrows no field, lists every one, and moves each linear one.
    pub(crate) fn can_use_up(&mut self, pattern: Pattern, place: Place) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        if self.has_borrowing_binding(pattern) {
            return false;
        }
        let PatternKind::Construct(variant, fields) = self.tree.pattern_kind(pattern) else {
            return true;
        };
        self.names_every_field(place, variant, fields)
            && !self.leaves_linear_field(place, variant, Some(fields))
    }

    /// Whether a `let` takes apart a value that owns more than its fields, even if it moves none.
    pub(crate) fn defuses(&mut self, pattern: Pattern, place: Place) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        let PatternKind::Construct(variant, fields) = self.tree.pattern_kind(pattern) else {
            return false;
        };
        let ty = self.ty_of(place);
        !self.must_stay_whole(place)
            && self.cx.owns_more_than_fields(ty)
            && !self.cx.is_copy(ty)
            && self.owns(place)
            && !self.has_borrowing_binding(pattern)
            && self.names_every_field(place, variant, fields)
            && !self.would_drop_early(pattern, ty, variant)
    }

    /// Whether a destructor has still to see this value.
    pub(crate) fn must_stay_whole(&self, place: Place) -> bool
        requires place { Has self.now place }
        requires known { IsReady self.now }
    {
        matches!(self.cx.definition(self.ty_of(place)), Some(it) if it.has_destructor())
    }

    /// An `impl Owns` alone must not make a pattern that moves nothing drop the fields.
    fn would_drop_early(&mut self, pattern: Pattern, ty: Ty, variant: u32) -> bool
        requires known { IsReady self.old × HasPattern self.old pattern × HasTy self.old ty }
        ensures { Keeps self.old self.new }
    {
        let has_drop = matches!(self.cx.definition(ty), Some(it) if it.has_written_drop());
        if has_drop || self.need_of(pattern) == Need::Move {
            return false;
        }
        for &field in self.cx.fields(ty, variant).as_slice() {
            if !self.cx.is_trivial(field) {
                return true;
            }
        }
        false
    }

    /// A linear enum is used up only inside a value that is taken apart, where nothing else could reach it.
    pub(super) fn is_field_used_up(&mut self, pattern: Pattern, field: Place) -> bool
        requires field { Has self.old field }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        if self.is_linear_struct(pattern) {
            return self.uses_up(&[pattern], field);
        }
        let ty = self.ty_of(field);
        if self.open.unpacked.is_empty() || self.cx.variant_count(ty) < 2 || !self.owns(field) {
            return false;
        }
        self.cx.is_linear(ty) && self.consumes_if_any(Some(pattern), true)
    }

    /// Whether there is a pattern, and it moves or takes apart each linear part of its value.
    fn consumes_if_any(&mut self, pattern: Option<Pattern>, may_take_apart: bool) -> bool
        requires known { IsReady self.old × IfSome pattern (HasPattern self.old) }
        ensures { Keeps self.old self.new }
    {
        let Some(whole) = pattern else {
            return false;
        };
        if self.need_of(whole) == Need::Move {
            return true;
        }
        may_take_apart && !self.has_borrowing_binding(whole) && self.takes_apart(whole)
    }

    pub(crate) fn takes_apart(&mut self, pattern: Pattern) -> bool
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        let mut walk = Patterns::new(self.tree, pattern);
        while let Some((part, kind)) = walk.next() {
            if !self.leaves_nothing_whole(part) {
                return false;
            }
            if let PatternKind::Construct(_, fields) = kind {
                walk.enter(fields);
            }
        }
        true
    }

    /// Whether this part isn't linear, or names each of its fields.
    fn leaves_nothing_whole(&mut self, part: Pattern) -> bool
        requires known { IsReady self.old × HasPattern self.old part }
        ensures { Keeps self.old self.new }
    {
        let ty = self.tree.pattern_ty(part);
        if !self.cx.is_linear(ty) {
            return true;
        }
        let PatternKind::Construct(variant, fields) = self.tree.pattern_kind(part) else {
            return false;
        };
        if self.cx.types.head(ty) == Head::Array {
            let length = self.tree.subpatterns(fields).len() as u64;
            return self.cx.matched_length(ty) == length && self.are_linear_structs(fields);
        }
        if self.cx.has_hidden_fields(ty) || self.cx.has_written_drop(ty) {
            return false;
        }
        self.cx.fields(ty, variant).len() == self.tree.subpatterns(fields).len()
    }

    /// Only such elements make a pattern move out of an array.
    fn are_linear_structs(&mut self, elements: Run) -> bool
        requires { IsReady self.old × HasRun self.old.tree.now Column.subpatterns elements }
        ensures { Keeps self.old self.new }
    {
        for &(_, part) in self.tree.subpatterns(elements) {
            if !self.is_linear_struct(part) {
                return false;
            }
        }
        true
    }

    pub(crate) fn is_linear_struct(&mut self, pattern: Pattern) -> bool
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        let ty = self.tree.pattern_ty(pattern);
        matches!(self.tree.pattern_kind(pattern), PatternKind::Construct(..))
            && self.cx.definition(ty).is_some()
            && self.cx.variant_count(ty) == 1
            && self.cx.is_linear(ty)
    }

    pub(super) fn unpack(&mut self, pattern: Pattern, place: Place, variant: u32, fields: Run)
        requires place { Has self.old place }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasRun self.old.tree.now Column.subpatterns fields
        }
        ensures { Keeps self.old self.new }
    {
        let span = self.tree.pattern_span(pattern);
        let is_written = self.cx.has_written_drop(self.ty_of(place));
        if self.must_stay_whole(place) {
            self.cx.report(span, Error::PatternSkipsDrop);
        } else if is_written && !self.names_every_field(place, variant, fields) {
            self.cx.report(span, Error::PartlyDestructured);
        }
        self.check_owned(span, place);
        self.push(span, Op::Unpack(place, variant));
        self.open.unpacked.push(place);
    }

    /// Uses a struct up by moving it to a hidden variable. Its fields are still dropped when they would
    /// have been.
    pub(super) fn move_aside(&mut self, pattern: Pattern, place: Place) -> Place
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let span = self.tree.pattern_span(pattern);
        let hidden = self.declare_aside(pattern, place);
        let value = self.consume(span, place);
        self.assign(span, hidden, Rvalue::Value(value));
        self.open.draft.mark(hidden, Use::Split);
        hidden
    }

    /// With nothing to drop, it can end at once.
    fn declare_aside(&mut self, pattern: Pattern, place: Place) -> Place
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let (span, ty) = (self.tree.pattern_span(pattern), self.ty_of(place));
        if self.has_part_to_drop(pattern) {
            return self.declare_part(span, place, ty);
        }
        let scope = self.open.draft.innermost_scope();
        let hidden = self.open.draft.declare(scope, unnamed(span), ty);
        self.release_later(scope, hidden);
        hidden
    }

    fn has_part_to_drop(&mut self, pattern: Pattern) -> bool
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        let mut walk = Patterns::new(self.tree, pattern);
        while let Some((part, kind)) = walk.next() {
            let ty = self.tree.pattern_ty(part);
            match kind {
                PatternKind::Construct(_, fields) if part == pattern || self.cx.is_linear(ty) => {
                    walk.enter(fields)
                }
                _ if !self.cx.is_trivial(ty) => return true,
                _ => {}
            }
        }
        false
    }

    /// Lets `match *boxed { Leaf => .., Node(left, right) => .. }` drop its `Leaf` early.
    pub(crate) fn note_if_emptied(&mut self, patterns: &[Pattern], place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old × All (HasPattern self.old) patterns.now }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(place);
        if !self.open.draft.places().is(place, Use::Unboxed)
            || self.cx.owns_more_than_fields(ty)
            || self.cx.has_hidden_fields(ty)
        {
            return;
        }
        for variant in 0..self.cx.variant_count(ty) {
            let fields = self.fields_that_take(patterns, variant);
            for (field, pattern) in self.matched_fields(place, variant, fields) {
                let is_taken = matches!(pattern, Some(it) if self.is_plain_binding(it));
                if !is_taken && !self.cx.is_trivial(field) {
                    return;
                }
            }
        }
        self.open.draft.mark(place, Use::Emptied);
    }

    /// Of the first pattern that may match a variant, if it takes every value of that variant.
    fn fields_that_take(&self, patterns: &[Pattern], wanted: u32) -> Option<Run>
        requires known { IsReady self.now × All (HasPattern self.now) patterns.now }
        ensures typed { IfSome result (HasRun self.now.tree.now Column.subpatterns) }
    {
        for &pattern in patterns {
            let PatternKind::Construct(variant, fields) = self.tree.pattern_kind(pattern) else {
                return None;
            };
            if variant == wanted {
                return if fields_need_no_test(&self.cx, self.tree, fields) {
                    Some(fields)
                } else {
                    None
                };
            }
        }
        None
    }

    fn is_plain_binding(&self, pattern: Pattern) -> bool
        requires known { HasPattern self.now pattern }
    {
        matches!(
            self.tree.pattern_kind(pattern),
            PatternKind::Binding(_, None, None)
        )
    }

    /// The type of each of a variant's fields, with any pattern for it.
    fn matched_fields(
        &mut self,
        place: Place,
        variant: u32,
        written: Option<Run>,
    ) -> Vec<(Ty, Option<Pattern>)>
        requires place { Has self.old place }
        requires known {
            IsReady self.old × IfSome written (HasRun self.old.tree.now Column.subpatterns)
        }
        ensures keeps { Keeps self.old self.new }
        ensures typed {
            All (λ it. HasTy self.new it.0 × IfSome it.1 (HasPattern self.old)) result
        }
    {
        let whole = self.ty_of(place);
        let mut matched = Vec::new();
        for &ty in self.cx.fields(whole, variant).as_slice() {
            let pattern = match written {
                Some(named) => field_pattern(self.tree, named, matched.len()),
                None => None,
            };
            matched.push((ty, pattern));
        }
        matched
    }

    fn names_every_field(&mut self, place: Place, variant: u32, fields: Run) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × HasRun self.old.tree.now Column.subpatterns fields }
        ensures { Keeps self.old self.new }
    {
        let ty = self.ty_of(place);
        !self.cx.has_hidden_fields(ty)
            && self.cx.fields(ty, variant).len() == self.tree.subpatterns(fields).len()
    }

    fn leaves_linear_field(&mut self, place: Place, variant: u32, fields: Option<Run>) -> bool
        requires place { Has self.old place }
        requires known {
            IsReady self.old × IfSome fields (HasRun self.old.tree.now Column.subpatterns)
        }
        ensures { Keeps self.old self.new }
    {
        // A struct's fields are used up one by one, with no need to use it up first.
        let is_whole = self.cx.is_dropped_whole(self.ty_of(place));
        for (ty, pattern) in self.matched_fields(place, variant, fields) {
            if self.cx.is_linear(ty) && !self.consumes_if_any(pattern, is_whole) {
                return true;
            }
        }
        false
    }

    /// After a `drop`'s body, when only its fields are left to drop. Each variant of an enum returns on
    /// its own, so that no field needs a flag and a goal knows which ones were dropped.
    pub(crate) fn unpack_dropped(&mut self, span: Span, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let count = self.cx.variant_count(self.ty_of(place));
        if count == 1 {
            return self.push(span, Op::Unpack(place, 0));
        }
        self.open.draft.open(span, Name::None, Op::Switch(place));
        for variant in 0..count {
            self.open.draft.arm(span, &[variant as u64]);
            self.push(span, Op::Unpack(place, variant));
            self.push(span, Op::Release(place));
            self.push(span, Op::Return(Value::Constant(self.cx.types.unit(), 0)));
        }
        self.open.draft.close(span);
    }

    pub(crate) fn has_linear_field(&mut self, ty: Ty) -> bool
        requires known { IsReady self.old × HasTy self.old ty }
        ensures { Keeps self.old self.new }
    {
        for variant in 0..self.cx.variant_count(ty) {
            for &field in self.cx.fields(ty, variant).as_slice() {
                if self.cx.is_linear(field) {
                    return true;
                }
            }
        }
        false
    }

    pub(crate) fn unpack_any_but(&mut self, span: Span, place: Place, excluded: &[u64])
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let count = self.cx.variant_count(self.ty_of(place));
        let is_known = (count as usize).checked_sub(excluded.len()) == Some(1);
        if !is_known {
            self.open.draft.open(span, Name::None, Op::Switch(place));
        }
        for variant in 0..count {
            if !excluded.contains(&(variant as u64)) {
                if !is_known {
                    self.open.draft.arm(span, &[variant as u64]);
                }
                self.push(span, Op::Unpack(place, variant));
            }
        }
        if !is_known {
            self.open.draft.close(span);
        }
    }
}
