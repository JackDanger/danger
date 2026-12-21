// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Refuses a method of a trait's impl that calls itself before any branch.
//!
//! It was usually meant to call its type's own method of that name, which doesn't exist.

ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, Fits };

use crate::Error;
use crate::context::Context;
use crate::draft::Draft;
use crate::op::{Callee, Op};
use base::Span;
use types::{Head, ItemKind, Owner};

pub(crate) fn refuse(cx: &mut Context<'_>, draft: &Draft)
    requires { Fits cx.old.types draft.now }
    ensures { Extends cx.old.types cx.new.types }
{
    // An `async` method's call of itself only makes a future.
    if cx.types.owner().is_some()
        && !cx.is_async()
        && let Some(span) = first_self_call(cx, draft)
    {
        cx.report(span, Error::MethodCallsItself);
    }
}

fn first_self_call(cx: &Context<'_>, draft: &Draft) -> Option<Span>
    requires { Fits cx.now.types draft.now }
{
    let mut position: usize = 0;
    loop {
        let (op, span, _) = draft.op(position)?;
        position = position.checked_add(1)?;

        let (id, terms) = match op {
            Op::Call(_, Callee::Item(id, list), _) => (id, draft.types(list)),
            Op::Call(_, Callee::Written(id, instance), _) => (id, cx.types.children(instance)),
            Op::Branch(_) | Op::Switch(_) | Op::Exit(..) | Op::Return(_) | Op::Unreachable => {
                return None;
            }
            _ => continue,
        };

        // The last parameter that a trait's method inherits is the trait's witness.
        if let Some(method) = cx.types.find(id)
            && method.name() == cx.header().name()
            && let ItemKind::Function(signature) = method.kind()
            && matches!(signature.owner(), Owner::Trait(..))
            && let Some(last) = method.generics().inherited().checked_sub(1)
            && let Some(&witness) = terms.get(last as usize)
            && let Head::Impl(chosen) = cx.types.head(witness)
            && chosen.child(method.name()) == cx.header().id()
        {
            return Some(span);
        }
    }
}
