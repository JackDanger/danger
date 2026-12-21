// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Keeping a future from being copied, or from having room twice in the frame that awaits it.

ghost { from Prim.Native.Nat use ◌≤◌ };
ghost { from Rattle.elaborate.specs.Internal.Balance use IsPlain };
ghost { from Rattle.elaborate.specs.Internal.Drafting use Has, HasOp };
ghost { from Rattle.elaborate.specs.Internal.Emitting use CanEmit, Continues };
ghost { from Rattle.elaborate.specs.Internal.Ends use op_terms };
ghost { from Rattle.elaborate.specs.Internal.Output use WroteVariable };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::Context;
use crate::emit::Emitter;
use crate::op::{Name, Op, Rvalue, Value};
use crate::place::{Place, Use};
use base::Span;
use body::{Home, Variable};
use types::{Head, ItemKind, Ty, Variance};
use walk::Preorder;

impl Emitter {
    /// A new future is made after its `await`'s scope opens, so that it can be built where it is stored.
    #[inline(never)]
    pub(super) fn op_in_coroutine(&mut self, cx: &mut Context<'_>, op: Op, name: Name)
        requires op { HasOp self.old.draft op × IsPlain op }
        requires known { CanEmit self.old cx.old.types × (op_terms op ≤ cx.old.types.terms) }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        let (position, span) = (self.position, self.span);
        if self.makes_future(position) || self.awaited_where_it_is(cx, position).is_some() {
            return;
        }
        if let Some(earlier) = position.checked_sub(2)
            && self.makes_future(earlier)
            && let Some((making, its_span, its_name)) = self.draft.op(earlier)
            && matches!(making, Op::Assign(..) | Op::Call(..))
        {
            self.op_at(cx, making, its_span, its_name);
        }
        self.op_at(cx, op, span, name);
    }

    #[inline(never)]
    fn op_at(&mut self, cx: &mut Context<'_>, op: Op, span: Span, name: Name)
        requires op { HasOp self.old.draft op × IsPlain op }
        requires known { CanEmit self.old cx.old.types × (op_terms op ≤ cx.old.types.terms) }
        ensures continues { Continues self.old self.new }
        ensures typed { Extends cx.old.types cx.new.types }
    {
        self.move_to(self.position, span);
        self.op(cx, op, name);
    }

    /// Whether this statement is followed by the scope of an `await`, and the move of its value there.
    fn makes_future(&self, position: usize) -> bool {
        let Some((Op::Assign(made, _) | Op::Call(made, ..), _, _)) = self.draft.op(position) else {
            return false;
        };
        self.moved_to_await(position.saturating_add(2)) == Some(made)
            && self.in_local(made).is_some()
    }

    /// Whether its `await` has just emptied it. A variable that was polled in place doesn't end there.
    pub(super) fn is_finished(&self, place: Place) -> bool
        requires { Has self.now.draft place }
    {
        self.draft.places().is(place, Use::Awaited)
            && matches!(self.draft.op(self.position.saturating_sub(1)), Some((Op::Close(_), _, _)))
    }

    fn moved_to_await(&self, position: usize) -> Option<Place>
        ensures { IfSome result (Has self.now.draft) }
    {
        match self.draft.op(position)?.0 {
            Op::Assign(to, Rvalue::Value(Value::Move(from)))
                if self.draft.places().is(to, Use::Awaited) => Some(from),
            _ => None,
        }
    }

    /// If this statement would move a resident to be awaited, that is polled instead. An `await` clears
    /// no drop flag, changes no lifetime, and mustn't hide a move of what is pinned.
    pub(super) fn awaited_where_it_is(&self, cx: &Context<'_>, position: usize) -> Option<Variable>
        requires { CanEmit self.now cx.now.types }
        ensures { IfSome result (WroteVariable self.now.builder) }
    {
        let (future, places) = (self.moved_to_await(position)?, self.draft.places());
        if places.step(future).is_some() && !self.slots.is_capture(future) {
            return None;
        }
        let variable = self.builder.root_of(self.places[future.index()]?);
        let declaration = self.builder.declaration(variable);
        let is_pinned = declaration.is_pinned || places.is(future, Use::Pinned);
        let may_have_flag = places.has_children(future) || self.plan.flagged.contains(&future);
        if declaration.home == Home::InFrame
            && !is_pinned
            && !may_have_flag
            && is_invariant(cx, places.ty(future))
        {
            Some(variable)
        } else {
            None
        }
    }
}

/// Whether it surely has no other subtype or supertype.
pub(super) fn is_invariant(cx: &Context<'_>, ty: Ty) -> bool
    requires { HasTy cx.now.types ty }
{
    if cx.types.is_too_large(ty) {
        return false;
    }
    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        match settles_variance(cx, cx.types.head(part)) {
            Some(true) => {}
            Some(false) => return false,
            None => walk.enter(cx.types.children(part)),
        }
    }
    true
}

/// Whether a type with this head is invariant, unless that depends on its children.
fn settles_variance(cx: &Context<'_>, head: Head) -> Option<bool> {
    match head {
        Head::Part(_) | Head::AsyncBlock(_) => Some(true),
        Head::Reference(_) | Head::Function { .. } | Head::Closure(_) | Head::Dyn => Some(false),
        Head::Named(id) => {
            let item = cx.types.find(id)?;
            let ItemKind::Type(definition) = item.kind() else {
                return Some(false);
            };
            if definition
                .variances()
                .iter()
                .all(|&it| it == Variance::Invariant)
            {
                Some(true)
            } else if item.generics().lifetime_count() > 0 {
                Some(false)
            } else {
                None
            }
        }
        _ => None,
    }
}
