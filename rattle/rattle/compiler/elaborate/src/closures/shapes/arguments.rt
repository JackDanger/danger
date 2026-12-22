// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! An `async` closure's future holds the arguments, and so has the lifetimes that each call picks.

ghost { from Rattle.elaborate.specs.Internal.Typing use Extends };

use crate::closures::captures::Captures;
use crate::context::Context;
use crate::writer::Writer;
use base::SmallVec;
use std::sync::Arc;
use types::{Head, Lifetime, Ty};
use walk::Preorder;

/// `parts` has the result and then the parameters. Each call picks the lifetimes from `first` on.
pub(super) fn tie_to_future(cx: &mut Context<'_>, closure: Ty, first: u32, parts: &mut Vec<Ty>)
    ensures typed { Extends cx.old.types cx.new.types }
{
    let Some(block) = block_made_by(cx, closure) else {
        return;
    };
    let (Some(held), Some((&future, parameters))) = (
        cx.memory.called.get(block.closure),
        parts.split_first(),
    ) else {
        return;
    };

    let writer = &mut cx.memory.writer;
    let fields = argument_fields(writer, &block, held.closure);
    let in_fields = lifetimes_in(writer, fields.as_slice());
    let in_parameters = lifetimes_in(writer, parameters);
    if in_fields.len() != in_parameters.len() {
        return;
    }

    let of_future = writer.shape_root(future);
    let mut lifetimes = of_future.lifetimes.as_slice().to_vec();
    for (&field, &picked) in in_fields.as_slice().iter().zip(in_parameters.as_slice()) {
        if let (Lifetime::Declared(position), Lifetime::Declared(index)) = (field, picked)
            && index >= first
            && let Some(tied) = lifetimes.get_mut(position as usize)
        {
            *tied = picked;
        }
    }
    parts[0] = writer.make_shape(of_future.head, &lifetimes, of_future.parts.as_slice());
}

fn block_made_by(cx: &Context<'_>, closure: Ty) -> Option<Arc<Captures>> {
    if !cx.types.has(closure) {
        return None;
    }
    let Head::Closure(index) = cx.types.head(closure) else {
        return None;
    };
    let result = *cx.types.children(cx.types.child(closure, 0)).first()?;
    let Head::AsyncBlock(made) = cx.types.head(result) else {
        return None;
    };
    let (maker, block) = (cx.types.captures(index)?, cx.types.captures(made)?);
    (block.made_at == Some(maker.body)).then(|| block.clone())
}

/// Only the arguments have no name, and they come in order.
fn argument_fields(writer: &mut Writer, block: &Captures, captures: Ty) -> SmallVec<Ty> {
    let (parts, mut found) = (writer.shape_root(captures).parts, SmallVec::new());
    let inherited = parts.len().saturating_sub(block.fields.len());
    let own = &parts.as_slice()[inherited..];
    for (&field, variable) in own.iter().zip(block.variables.as_slice()) {
        if variable.len() == 0 {
            found.push(field);
        }
    }
    found
}

fn lifetimes_in(writer: &mut Writer, shapes: &[Ty]) -> SmallVec<Lifetime> {
    let (mut walk, mut found) = (Preorder::over(shapes), SmallVec::new());
    while let Some(shape) = walk.next() {
        let root = writer.shape_root(shape);
        found.extend_from_slice(root.lifetimes.as_slice());
        walk.enter(root.parts.as_slice());
    }
    found
}
