// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The impls that make a closure of a pointer to a `dyn for<'a> Fn(&'a T)`, which the library can't write.
//!
//! Each has its function's generics, though not what they outlive. Then comes a lifetime for each one in the
//! pointer's type, and last those that the `dyn` binds.

ghost { from Rattle.elaborate.specs.Internal.Asking use Kind, Leads };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy };

use crate::closures::shapes::{Shape, numbered, unbound};
use crate::closures::{inferred, own_arguments};
use crate::context::Context;
use crate::context::questions::{Next, Waiting};
use crate::writer::{Root, Writer, Writing};
use base::{ItemId, Span};
use stack::Step;
use types::{FullName, Head, Items, LangItem, Ty};

#[derive(Clone, Copy)]
pub(crate) struct DynCall {
    pub(crate) span: Span,
    pub(crate) trait_id: ItemId,
    /// The first built-in witness that it stands for.
    pub(crate) witness: Ty,
    pub(crate) shape: Shape,
}

/// Proofs take it for a closure's impl, so it is numbered after those.
pub(crate) fn path(cx: &Context<'_>, index: usize) -> FullName {
    let number = cx.types.closure_count() as u128 + index as u128 + 1;
    cx.header().path().child(&format!("closure-{number}"))
}

/// Its trait, if a built-in witness stands for such an impl.
pub(crate) fn as_dyn_call(cx: &Context<'_>, witness: Ty) -> Option<ItemId>
    requires known { HasTy cx.now.types witness }
{
    let (trait_id, subject) = cx.types.as_built_in(witness)?;
    let is_pointer = cx.object_behind(subject).is_some();
    (is_pointer && is_call(cx.types.items(), trait_id)).then_some(trait_id)
}

/// Asks for the shape of the witness's pointer.
pub(super) fn number_pointer(
    cx: &mut Context<'_>,
    writing: Writing,
    trait_id: ItemId,
    witness: Ty,
) -> Next
    requires known { HasTy cx.old.types witness }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let inherited = cx.header().generics().lifetime_count();
    cx.memory.writer.need_shapes();
    let waiting = Waiting::DynCall {
        writing,
        trait_id,
        witness,
        interrupted: cx.memory.writer.number_from(inherited),
    };
    Step::Call(numbered(writing.span, cx.types.child(witness, 0)), waiting)
}

/// Writes the impl for a pointer of this shape, whose lifetimes end at `count`.
pub(crate) fn write_impl(
    cx: &mut Context<'_>,
    writing: Writing,
    trait_id: ItemId,
    witness: Ty,
    pointer: Ty,
    count: u32,
) -> Next
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let Some(shape) = shape_of(cx, trait_id, pointer, count) else {
        cx.wrong_shape();
        return cx.write_plain(writing, cx.types.unit());
    };
    let call = DynCall {
        span: writing.span,
        trait_id,
        witness,
        shape,
    };
    let index = find_or_add(&mut cx.memory.dyn_calls, call);
    let root = Root {
        head: Head::Impl(path(cx, index).id()),
        lifetimes: inferred(shape.lifetime_count as usize),
        parts: own_arguments(cx),
    };
    cx.write_root(writing, root)
}

/// A type may hold the witness, so equal pointers have to share one impl.
fn find_or_add(all: &mut Vec<DynCall>, call: DynCall) -> usize {
    let is_same = |it: &DynCall| it.trait_id == call.trait_id
        && it.shape.closure == call.shape.closure;
    if let Some(index) = all.iter().position(is_same) {
        return index;
    }
    all.push(call);
    all.len() - 1
}

fn shape_of(cx: &mut Context<'_>, called: ItemId, pointer: Ty, first: u32) -> Option<Shape>
    ensures typed { Extends cx.old.types cx.new.types }
{
    let wanted = listed_as(cx.types.items(), called)?;
    let (arguments, output) = call_in(&mut cx.memory.writer, pointer, wanted)?;
    let mut end = first;
    let call = (
        unbound(cx, arguments, first, &mut end),
        unbound(cx, output, first, &mut end),
    );
    Some(Shape {
        closure: pointer,
        call: Some(call),
        lifetime_count: end,
    })
}

/// A `dyn` lists `core`'s shim in place of `FnOnce`.
fn listed_as(items: &Items, called: ItemId) -> Option<ItemId> {
    if items.lang(LangItem::FnOnce) == Some(called) {
        return items.lang(LangItem::DynFnOnce);
    }
    Some(called)
}

/// The arguments and the result in a pointer's shape. A `dyn` may list several calls, so this has to take the one
/// that the solver's `ranked_call` did: the first of the wanted trait.
fn call_in(writer: &mut Writer, pointer: Ty, wanted: ItemId) -> Option<(Ty, Ty)> {
    let object = first_part(writer, pointer)?;
    for &listed in writer.shape_root(object).parts.as_slice() {
        let bound = writer.shape_root(listed);
        if matches!(bound.head, Head::Bound { trait_id, .. } if trait_id == wanted)
            && let &[arguments, binding] = bound.parts.as_slice()
        {
            return Some((arguments, first_part(writer, binding)?));
        }
    }
    None
}

fn first_part(writer: &mut Writer, shape: Ty) -> Option<Ty> {
    writer.shape_root(shape).parts.as_slice().first().copied()
}

fn is_call(items: &Items, trait_id: ItemId) -> bool {
    use LangItem::{DynFnOnce, Fn, FnMut, FnOnce};
    let lang = items.find(trait_id).and_then(|it| it.lang());
    matches!(lang, Some(Fn | FnMut | FnOnce | DynFnOnce))
}
