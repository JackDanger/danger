// Modified by Anthropic, 2026-12-14

//! Indexing, and the pointers that evaluating an index must not change.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, OwesPlace, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    Has, HasAll, HasAny, HasExpr, HasTy, IsReady, Keeps
};
ghost { from RattleLemmas.Options use IfSome };

use crate::op::Op;
use crate::place::{Origin, Place, Step, Use};
use crate::subtrees::Exprs;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Need, Walk};
use base::Span;
use typeck::{Expr, ExprKind};
use types::{Access, Head, Ty};

const BOXED_SLICE: &str = "alloc::boxed::slice::BoxSlice";

impl<'a> Walk<'a> {
    /// Whether finding a place opens each box on its way, of which there is one or more, and runs no
    /// other code.
    pub(super) fn only_opens_boxes(&mut self, place: Expr, need: Need) -> bool
        requires known { IsReady self.old × HasExpr self.old place }
        ensures { Keeps self.old self.new }
    {
        let (mut current, mut has_box) = (place, false);
        loop {
            current = match self.tree.kind(current) {
                ExprKind::Variable(_) => return has_box,
                ExprKind::Field(base, _) | ExprKind::Deref(base) => base,
                _ => {
                    let Some(boxed) = self.box_around(current) else {
                        return false;
                    };
                    if self.is_open(boxed, need) {
                        return false;
                    }
                    has_box = true;
                    boxed
                }
            };
        }
    }

    /// Whether a use of a box can share an earlier borrow of it. An index might end that.
    fn is_open(&mut self, boxed: Expr, need: Need) -> bool
        requires known { IsReady self.old × HasExpr self.old boxed }
        ensures { Keeps self.old self.new }
    {
        if self.open.draft.has_opened()
            && !self.may_change_unseen(boxed)
            && let Some(place) = self.box_place(boxed)
        {
            let is_written = need != Need::Read;
            return self.open.draft.opened_content(place, is_written).is_some();
        }
        false
    }

    /// The `b` of `*b`, if that is a box.
    fn box_around(&mut self, place: Expr) -> Option<Expr>
        requires known { IsReady self.old × HasExpr self.old place }
        ensures keeps { Keeps self.old self.new }
        ensures typed { IfSome result (HasExpr self.old) }
    {
        match self.tree.kind(place) {
            ExprKind::OverloadedDeref(owner) if self.has_deref_mut(owner).is_none() => Some(owner),
            ExprKind::Elements(owner) if self.is_boxed_slice(self.tree.ty(owner)) => Some(owner),
            _ => None,
        }
    }

    fn is_boxed_slice(&self, ty: Ty) -> bool
        requires known { IsReady self.now × HasTy self.now ty }
    {
        let Head::Named(id) = self.cx.types.head(ty) else {
            return false;
        };
        matches!(self.cx.types.find(id), Some(item) if item.path().as_str() == BOXED_SLICE)
    }

    /// Opens the boxes of `base` after the index, which may use them or change which they are.
    pub(super) fn index_first(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        base: Expr,
        need: Need,
        index: Expr,
        ty: Ty,
    )
        requires known {
            IsReady self.old × HasExpr self.old base × HasExpr self.old index × HasTy self.old ty
        }
        requires todo { OwesPlace self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let position = self.temporary(span, self.tree.ty(index));
        if self.checks_at_run_time() {
            todo.push(self, Task::CheckIndex(span));
        }
        then!(
            self,
            todo,
            [
                Task::Expr(Some(position), index),
                Task::Place(base, need.min(Need::Write)),
                Task::Element(position, ty),
            ]
        );
    }

    pub(crate) fn indexed(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        base: Expr,
        found: Place,
        index: Expr,
        ty: Ty,
    )
        requires found { Has self.old found }
        requires known {
            IsReady self.old × HasExpr self.old base × HasExpr self.old index × HasTy self.old ty
        }
        requires todo { OwesPlace self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let whole = self.array_or_contents(found);
        let position = self.temporary(span, self.tree.ty(index));

        let is_quiet = self.is_quiet(index);
        if !is_quiet {
            self.check_bounds(span, whole);
        }

        let slices = self.pointers_to_keep(whole);
        let mut holders = self.freeze(span, &slices);
        if !is_quiet {
            self.hold_boxes(span, base, whole, &mut holders);
        }

        todo.give_place(self, found);
        if self.checks_at_run_time() {
            return then!(self, todo, after self.index_into(todo, span, position, index, holders), [
                Task::CheckRowsAgain(span, whole, index),
                Task::Element(position, ty),
                Task::CheckIndex(span),
            ]);
        }
        then!(self, todo, after self.index_into(todo, span, position, index, holders), [
            Task::Element(position, ty)
        ]);
    }

    /// What holds the elements of an array or a slice.
    pub(crate) fn array_or_contents(&mut self, place: Place) -> Place
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        if self.cx.types.head(self.ty_of(place)) == Head::Array {
            place
        } else {
            self.contents(place)
        }
    }

    /// Evaluates an index, and then thaws what was frozen for it.
    fn index_into(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        position: Place,
        index: Expr,
        holders: Vec<Place>,
    )
        requires places { Has self.old position × HasAll self.old holders }
        requires known { IsReady self.old × HasExpr self.old index }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if holders.is_empty() {
            return self.expr(todo, Some(position), index);
        }
        then!(self, todo, after self.expr(todo, Some(position), index), [Task::Thaw(span, holders)]);
    }

    /// In `x[i][j]`, `j` can't change which slice `i` was an index of.
    fn pointers_to_keep(&self, whole: Place) -> Vec<Place>
        requires whole { Has self.now whole }
        requires known { IsReady self.now }
        ensures has { HasAll self.now result }
    {
        let mut slices = Vec::new();
        if let Some(earlier) = self.last_slice_element(whole) {
            self.add_pointers_to(earlier, &mut slices);
        }
        slices
    }

    /// An index is checked when its place is used. This uses one that otherwise might not be.
    /// It borrows as little of the element as it can, but follows no raw pointer.
    pub(crate) fn check_bounds(&mut self, span: Span, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        let (mut part, mut current) = (place, place);
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            if matches!(step, Step::Element(_))
                && !self.open.draft.places().is(current, Use::InBounds)
            {
                let reference = self.borrowed(span, Access::Shared, part);
                return self.used(reference);
            }
            if step == Step::Deref && self.cx.access(self.ty_of(parent)).is_none() {
                part = parent;
            }
            current = parent;
        }
    }

    /// Whether an expression surely gives a value, and does nothing else that can be seen.
    pub(crate) fn is_quiet(&self, expr: Expr) -> bool
        requires known { IsReady self.now × HasExpr self.now expr }
    {
        let mut walk = Exprs::new(self.tree, expr);
        while let Some(part) = walk.next() {
            match self.tree.kind(part) {
                ExprKind::Constant(_) | ExprKind::Variable(_) => {}
                ExprKind::Const(id, _) if self.cx.types.literal(id).is_some() => {}
                ExprKind::Unary(..) | ExprKind::Binary(..) | ExprKind::Index(..)
                    if self.checks_at_run_time() => {
                    return false;
                }
                ExprKind::Field(inner, _)
                | ExprKind::Deref(inner)
                | ExprKind::Borrow(_, inner)
                | ExprKind::Unary(_, inner)
                | ExprKind::Cast(inner) => walk.push(inner),
                ExprKind::Index(left, right) | ExprKind::Binary(_, left, right) => {
                    walk.enter_both(left, right)
                }
                _ => return false,
            }
        }
        true
    }

    /// The boxes on the way to `whole` are open already, so its index mustn't change which they are.
    fn hold_boxes(&mut self, span: Span, expr: Expr, whole: Place, holders: &mut Vec<Place>)
        requires places { Has self.old whole × HasAll self.old holders.old }
        requires known { IsReady self.old × HasExpr self.old expr }
        ensures keeps { Keeps self.old self.new }
        ensures holders { HasAll self.new holders.new }
    {
        let (mut current, mut inside) = (expr, whole);
        loop {
            current = match self.tree.kind(current) {
                ExprKind::Field(base, _) | ExprKind::Index(base, _) | ExprKind::Deref(base) => base,
                _ => {
                    let Some(owner) = self.box_around(current) else {
                        return;
                    };
                    let Some(boxed) = self.open.draft.lender_of(inside) else {
                        return;
                    };
                    self.hold_box(span, boxed, holders);
                    inside = boxed;
                    owner
                }
            };
        }
    }

    fn hold_box(&mut self, span: Span, boxed: Place, holders: &mut Vec<Place>)
        requires places { Has self.old boxed × HasAll self.old holders.old }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures holders { HasAll self.new holders.new }
    {
        let mut pointers = Vec::new();
        self.add_pointers_to(boxed, &mut pointers);
        holders.append(&mut self.freeze(span, &pointers));
        // If those are in another box, that one has to stay open.
        holders.push(self.open.draft.places().root(boxed));
    }

    /// Adds each pointer on the way to a place.
    pub(crate) fn add_pointers_to(&self, place: Place, pointers: &mut Vec<Place>)
        requires place { Has self.now place }
        requires pointers { HasAll self.now pointers.old }
        requires known { IsReady self.now }
        ensures { HasAll self.now pointers.new }
    {
        let mut current = place;
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            if step == Step::Deref && !pointers.contains(&parent) {
                pointers.push(parent);
            }
            current = parent;
        }
    }

    /// Nothing may change these places until `thaw`.
    pub(crate) fn freeze(&mut self, span: Span, places: &[Place]) -> Vec<Place>
        requires places { HasAll self.old places.now }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { HasAll self.new result }
    {
        let mut holders = Vec::new();
        for &place in places {
            let pointee = self.ty_of(place);
            let ty = self.cx.types.reference(Access::Shared, pointee);
            let holder = self.temporary(span, ty);
            self.push(span, Op::Freeze(holder, place));
            holders.push(holder);
        }
        holders
    }

    pub(crate) fn thaw(&mut self, span: Span, holders: &[Place])
        requires holders { HasAll self.old holders.now }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        for &holder in holders {
            self.push(span, Op::Mention(holder));
        }
    }

    /// The innermost element of a slice that a place is, or is reached from.
    pub(crate) fn last_slice_element(&self, place: Place) -> Option<Place>
        requires place { Has self.now place }
        requires known { IsReady self.now }
        ensures { HasAny self.now result }
    {
        let mut current = place;
        while let Origin::Inside(parent, step) = self.open.draft.places().origin(current) {
            if matches!(step, Step::Element(_))
                && self.cx.types.head(self.ty_of(parent)) != Head::Array
            {
                return Some(current);
            }
            current = parent;
        }
        None
    }
}
