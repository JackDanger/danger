// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `Drop`'s second method, which says whether dropping does nothing.

ghost { from Rattle.elaborate.specs.Internal.Drafting use HasValue, IsWhole, Keeps };
ghost { from Rattle.elaborate.specs.Internal.Ends use value_terms };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, Fits, HasTy };
ghost { from RattleLemmas.Quantifiers use All };

use super::Method;
use crate::context::Context;
use crate::draft::Draft;
use crate::op::{Callee, Op, Rvalue, Value};
use base::Span;
use body::BinaryOp;
use types::{LangItem, Ty};

/// Asks once for each type of field.
pub(crate) fn plain_method(cx: &mut Context<'_>, span: Span, ty: Ty, output: Ty) -> Draft
    requires known { HasTy cx.old.types ty × HasTy cx.old.types output }
    ensures typed { Extends cx.old.types cx.new.types × Fits cx.new.types result × IsWhole result }
{
    let mut draft = cx.memory.draft();
    let this = draft.add_temporary(span, output);
    let mut method = Method { draft, span, this };

    let asked = types_of_fields(cx, ty);
    let (mut answer, mut is_first) = (Value::Constant(output, 1), true);
    for &field in &asked {
        let its = method.ask(cx, field, output);
        answer = if is_first {
            its
        } else {
            method.computed(output, Rvalue::Binary(BinaryOp::BitAnd, answer, its))
        };
        is_first = false;
    }
    method.draft.push(span, Op::Return(answer));
    method.finish()
}

fn types_of_fields(cx: &mut Context<'_>, ty: Ty) -> Vec<Ty>
    requires known { HasTy cx.old.types ty }
    ensures typed { Extends cx.old.types cx.new.types × All (HasTy cx.new.types) result }
{
    let mut types = Vec::new();
    for variant in 0..cx.variant_count(ty) {
        for &(_, field) in cx.drop_order(ty, variant).as_slice() {
            if !types.contains(&field) {
                types.push(field);
            }
        }
    }
    types
}

impl Method {
    /// A type with no impl to ask says no.
    fn ask(&mut self, cx: &mut Context<'_>, field: Ty, output: Ty) -> Value
        requires known {
            (self.old.draft.terms ≤ cx.old.types.terms)
            × HasTy cx.old.types field
            × HasTy cx.old.types output
        }
        ensures keeps { Keeps self.old.draft self.new.draft }
        ensures same { self.new.this ≡ self.old.this }
        ensures has { HasValue self.new.draft result }
        ensures typed {
            Extends cx.old.types cx.new.types
            × (self.new.draft.terms ≤ cx.new.types.terms)
            × (value_terms result ≤ cx.new.types.terms)
        }
    {
        if let Some(trait_id) = cx.types.lang(LangItem::Drop)
            && let Some(declared) = cx.types.find(trait_id.child("drops_nothing"))
            && let id = declared.id()
            && let Some(arguments) = cx.method_arguments(id, field, None)
        {
            let destination = self.draft.add_temporary(self.span, output);
            let callee = Callee::Item(id, cx.list_types(&mut self.draft, arguments.as_slice()));
            let list = self.draft.add_values(&[]);
            self.draft
                .push(self.span, Op::Call(destination, callee, list));
            return Value::Move(destination);
        }
        Value::Constant(output, 0)
    }
}
