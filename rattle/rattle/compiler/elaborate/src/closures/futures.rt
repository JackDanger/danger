// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that an `async` block becomes.
//!
//! Its captures make a struct, as a closure's do, and its body is that of an `async fn` that takes the
//! struct. That function's future and impls are like those that a written one has.

ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasCaptures };

use super::{inherited_arguments, start_own_table};
use crate::closures::captures::Captures;
use crate::closures::shapes::shape_as_called;
use crate::context::Context;
use crate::writer::Writer;
use base::{ItemId, SmallVec};
use types::{
    Definition, DropUse, FullName, Head, Impl, Implementation, Inline, Item, ItemKind, LangItem,
    Lifetime, Origin, Owner, ProofView, Signature, Table, Ty, Variance, Visibility,
};
use walk::{Postorder, Step};

/// The index of `Output` among the parts of `Future`.
const OUTPUT: u32 = 1;

/// Shapes with the lifetime parameters that all of a block's items have.
#[derive(Clone, Copy)]
struct Shapes {
    captures: Ty,
    future: Ty,
    output: Ty,
    lifetime_count: u32,
}

pub(crate) fn function_path(it: &Captures) -> FullName {
    it.path.child(body::ASYNC_BLOCK_FUNCTION)
}

pub(crate) fn future_path(it: &Captures) -> FullName {
    function_path(it).child("future")
}

/// Of `Future` or `Drop`.
pub(crate) fn impl_path(it: &Captures, lang: LangItem) -> FullName {
    future_path(it).child(if lang == LangItem::Drop {
        "impl-Drop"
    } else {
        "impl-Future"
    })
}

/// Adds the future and its impls. It gives the function, whose body goes on with its table, and the shape
/// of its output.
pub(crate) fn add_items(
    cx: &mut Context<'_>,
    it: &Captures,
    items: &mut Vec<Item>,
) -> Option<(Item, Ty)>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let shapes = shapes_of(cx, it)?;
    items.push(future_item(cx, it, shapes)?);
    add_impl(cx, it, shapes, LangItem::Future, items)?;
    add_impl(cx, it, shapes, LangItem::Drop, items)?;
    Some((function_item(cx, it, shapes)?, shapes.output))
}

fn shapes_of(cx: &mut Context<'_>, it: &Captures) -> Option<Shapes>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (shape, inherited) = (shape_as_called(cx, it), inherited_arguments(cx, it).len());
    let mut lifetimes = Vec::new();
    for index in 0..shape.lifetime_count {
        lifetimes.push(Lifetime::Declared(index));
    }

    let (head, writer) = (Head::Named(future_path(it).id()), &mut cx.memory.writer);
    let captures = writer.shape_root(shape.closure);
    Some(Shapes {
        captures: shape.closure,
        future: writer.make_shape(
            head,
            &lifetimes,
            captures.parts.as_slice().get(..inherited)?,
        ),
        output: shape.call?.1,
        lifetime_count: shape.lifetime_count,
    })
}

fn function_item(cx: &mut Context<'_>, it: &Captures, shapes: Shapes) -> Option<Item>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    start_own_table(cx, it, 0);
    let (parent, writer) = (cx.header(), &mut cx.memory.writer);
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let function = writer.make_shape(head, &[], &[shapes.future, shapes.captures]);

    let generics = writer.generics(parent, shapes.lifetime_count as usize, Vec::new());
    let ty = writer.copy_shape(function);
    let signature = Signature::new(
        Owner::Module,
        None,
        ty,
        Implementation::Written,
        true,
        Inline::Unmarked,
    );
    Item::try_new(
        function_path(it),
        Visibility::Within(cx.item),
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Function(signature),
    )
}

fn future_item(cx: &mut Context<'_>, it: &Captures, shapes: Shapes) -> Option<Item>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    start_own_table(cx, it, 0);
    let parent = cx.header();
    let generics = cx
        .memory
        .writer
        .generics(parent, shapes.lifetime_count as usize, Vec::new());
    let count = generics
        .lifetimes()
        .len()
        .saturating_add(generics.parameters().len());
    let definition = Definition::new(
        Origin::Coroutine(function_path(it).id()),
        ProofView::Custom,
        false,
        true,
        None,
        vec![Variance::Invariant; count],
        vec![DropUse::Uses; count],
        Vec::new(),
    );
    Item::try_new(
        future_path(it),
        Visibility::Within(cx.item),
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Type(definition),
    )
}

fn add_impl(
    cx: &mut Context<'_>,
    it: &Captures,
    shapes: Shapes,
    lang: LangItem,
    items: &mut Vec<Item>,
) -> Option<()>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let trait_id = cx.required(it.body, lang)?;
    let ItemKind::Trait(declared) = cx.types.find(trait_id)?.kind() else {
        return None;
    };
    let (path, mut members, mut methods) = (impl_path(it, lang), Vec::new(), Vec::new());
    for &id in declared.methods() {
        if cx.types.items().is_supplied(id) {
            continue;
        }
        let method = method_item(cx, it, shapes, &path, id)?;
        members.push(method.id());
        methods.push(method);
    }
    items.push(impl_item(cx, it, shapes, path, trait_id, members)?);
    items.append(&mut methods);
    Some(())
}

fn impl_item(
    cx: &mut Context<'_>,
    it: &Captures,
    shapes: Shapes,
    path: FullName,
    trait_id: ItemId,
    members: Vec<ItemId>,
) -> Option<Item>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    start_own_table(cx, it, 0);
    let (parent, is_drop) = (cx.header(), cx.is_drop(trait_id));
    let writer = &mut cx.memory.writer;
    let generics = writer.generics(parent, shapes.lifetime_count as usize, Vec::new());

    let future = writer.copy_shape(shapes.future);
    let mut parts = vec![future];
    if !is_drop {
        let output = writer.copy_shape(shapes.output);
        parts.push(writer.make(Head::Binding(OUTPUT), &[output]));
    }
    let bound = writer.make(
        Head::Bound {
            trait_id,
            binds: 0,
            has_self: true,
        },
        &parts,
    );

    let origin = Origin::Coroutine(function_path(it).id());
    Item::try_new(
        path,
        Visibility::Within(cx.item),
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Impl(Impl::new(future, Some(bound), members, origin)),
    )
}

/// `declared` is the trait's. Its code is lowered with the function.
fn method_item(
    cx: &mut Context<'_>,
    it: &Captures,
    shapes: Shapes,
    owner: &FullName,
    declared: ItemId,
) -> Option<Item>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let item = cx.types.find(declared)?;
    let ItemKind::Function(of_trait) = item.kind() else {
        return None;
    };
    start_own_table(cx, it, 0);
    let (parent, writer) = (cx.header(), &mut cx.memory.writer);
    let (own, output, first) = (shapes.future, shapes.output, shapes.lifetime_count);
    let function = at_self(writer, own, output, first, item.table(), of_trait.ty())?;

    let count = shapes
        .lifetime_count
        .saturating_add(item.generics().lifetime_count());
    let generics = writer.member_generics(parent, count as usize);
    let ty = writer.copy_shape(function);
    let signature = Signature::new(
        Owner::Impl(owner.id()),
        of_trait.receiver(),
        ty,
        Implementation::Derived,
        false,
        Inline::Unmarked,
    );
    Item::try_new(
        owner.child(item.name()),
        Visibility::Within(cx.item),
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Function(signature),
    )
}

/// The shape of a type in a trait's method, at this `Self` and `Output`. Its own lifetimes start at `first`.
pub(super) fn at_self(
    writer: &mut Writer,
    own: Ty,
    output: Ty,
    first: u32,
    table: &Table,
    ty: Ty,
) -> Option<Ty> {
    let mut walk = Postorder::new(ty);
    loop {
        match walk.step() {
            Step::Enter(part) | Step::Leave(part) if !table.has(part) => return None,
            Step::Enter(part) => match table.head_at(part) {
                Head::Parameter(_) => walk.finish(own),
                Head::Part(_) => walk.finish(output),
                _ => walk.open(part, table.children_at(part)),
            },
            Step::Leave(part) => {
                let lifetimes = shifted(table.lifetimes_at(part), first);
                let made = writer.make_shape(
                    table.head_at(part),
                    lifetimes.as_slice(),
                    walk.results(),
                );
                walk.finish(made);
            }
            Step::Done => return Some(walk.result()),
        }
    }
}

fn shifted(lifetimes: &[Lifetime], by: u32) -> SmallVec<Lifetime> {
    let mut all = SmallVec::new();
    for &lifetime in lifetimes {
        all.push(match lifetime {
            Lifetime::Declared(index) => Lifetime::Declared(index.saturating_add(by)),
            other => other,
        });
    }
    all
}
