// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A closure's own answer to a method that the library supplies.

ghost { from Rattle.elaborate.specs.Internal.Drafting use IsWhole };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, Fits, HasItem, HasTy };
ghost { from RattleLemmas.Options use IfSome };

use crate::context::Context;
use crate::draft::Draft;
use crate::op::{Op, Value};
use crate::walk::unnamed;
use base::Span;
use types::{Item, Ty};

/// The same as the method's default.
pub(crate) fn saying_no(cx: &mut Context<'_>, span: Span, declared: &Item, own: Ty) -> Option<Draft>
    requires known { HasItem cx.old.types declared.now × HasTy cx.old.types own }
    ensures typed {
        Extends cx.old.types cx.new.types × IfSome result (λ it. Fits cx.new.types it × IsWhole it)
    }
{
    let arguments = cx.method_arguments(declared.id(), own, None)?;
    let signature = cx.instantiate_counting(declared, declared.ty()?, arguments.as_slice());
    let mut draft = cx.memory.draft();
    let (answer, parameters) = cx.split_signature(signature);
    for &ty in parameters.as_slice() {
        let parameter = draft.add_parameter(unnamed(span), ty);
        draft.push(span, Op::Release(parameter));
    }
    draft.push(span, Op::Return(Value::Constant(answer, 0)));
    Some(draft)
}

/// `drops_nothing` of a room, which holds nothing that is dropped.
pub(crate) fn saying_yes(cx: &mut Context<'_>, span: Span, answer: Ty) -> Draft
    requires known { HasTy cx.old.types answer }
    ensures typed { Extends cx.old.types cx.new.types × Fits cx.new.types result × IsWhole result }
{
    let mut draft = cx.memory.draft();
    draft.push(span, Op::Return(Value::Constant(answer, 1)));
    draft
}
