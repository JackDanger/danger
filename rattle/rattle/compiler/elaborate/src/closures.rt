// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The items that a closure becomes: a struct, and an impl of each trait that it is used at.
//!
//! The struct has its function's generics, those of any hidden type that it mentions, a lifetime for
//! each free one of its signature, and a type parameter for each capture. An impl has a lifetime
//! parameter for each position in that type.

ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasCaptures, HasMethod, HasTys };
ghost { from Rattle.types.specs.Known use AreEnough };

pub(crate) mod captures;
pub(crate) mod futures;
pub(crate) mod names;
pub(crate) mod pointed;
pub(crate) mod shapes;

use crate::closures::captures::Captures;
use crate::closures::shapes::{Shape, shape, shape_as_called, struct_lifetimes};
use crate::context::Context;
use crate::context::lang::TraitMethod;
use crate::writer::openings::start_table;
use base::checked::to_u32;
use base::{ItemId, Name, SmallVec};
use typeck::Opening;
use types::{
    Definition, DropUse, Field, Form, FullName, Head, Impl, Implementation, Inline, Item, ItemKind,
    Lifetime, Origin, Owner, Part, ProofView, Scalar, Signature, Table, Ty, Variance, Variant,
    Visibility,
};
use walk::Preorder;

pub(crate) fn struct_item(cx: &mut Context<'_>, it: &Captures, body: ItemId) -> Option<Item>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (parent, lifetime_count) = (cx.header(), struct_lifetimes(cx, it) as usize);
    let visibility = Visibility::Within(cx.item);

    let mut names = Vec::new();
    let mut fields = Vec::new();
    let mut parameter_uses = vec![DropUse::Ignores; inherited_arguments(cx, it).len()];
    for (name, _) in &it.fields {
        let position = to_u32(fields.len());
        let parameter = Ty::from_index(to_u32(parameter_uses.len()));
        names.push(name.clone());
        fields.push(Field::new(name.clone(), position, visibility, false, parameter));
        parameter_uses.push(DropUse::Drops);
    }

    let mut drop_uses = vec![DropUse::Ignores; lifetime_count];
    drop_uses.extend_from_slice(&parameter_uses);
    let variances = vec![Variance::Invariant; drop_uses.len()];
    let variant = Variant::new(Name::new(""), Form::Braces, fields, false);
    let definition = Definition::new(
        Origin::Closure(body),
        ProofView::Plain,
        false,
        false,
        None,
        variances,
        drop_uses,
        vec![variant],
    );

    start_own_table(cx, it, names.len());
    let generics = cx.memory.writer.generics(parent, lifetime_count, names);
    Item::try_new(
        it.path.clone(),
        visibility,
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Type(definition),
    )
}

/// The impl, and its one method. The method's body goes on with the method's table.
pub(crate) fn impl_items(
    cx: &mut Context<'_>,
    it: &Captures,
    declared: TraitMethod,
) -> Option<(Item, Item)>
    requires known { HasCaptures cx.old.types it.now × HasMethod cx.old.types declared }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let shape = shape(cx, it, declared.trait_id);
    let path = it.path.child(cx.types.item(declared.trait_id).name());
    let taken = cx.openings.taken_by(cx.types.head(it.closure));
    items_of_shape(cx, path, shape, &taken, declared)
}

/// The same for any type that is called. `taken` has the openings that it mentions.
pub(crate) fn items_of_shape(
    cx: &mut Context<'_>,
    path: FullName,
    shape: Shape,
    taken: &[Opening],
    declared: TraitMethod,
) -> Option<(Item, Item)>
    requires known { HasMethod cx.old.types declared }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (trait_id, method_name) = (declared.trait_id, cx.types.item(declared.id).name());

    let parent = cx.header();
    start_table(cx, parent, Vec::new(), taken, 0);
    let generics = cx
        .memory
        .writer
        .generics(parent, shape.lifetime_count as usize, Vec::new());
    let self_ty = cx.memory.writer.copy_shape(shape.closure);
    let mut parts = vec![self_ty];
    if let Some((arguments, result)) = shape.call {
        parts.push(cx.memory.writer.copy_shape(arguments));
        let output = cx.memory.writer.copy_shape(result);
        let of_trait = cx.types.trait_of(trait_id).parts();
        for position in 1..of_trait.len() {
            if matches!(&of_trait[position], Part::Type(_)) {
                parts.push(
                    cx.memory
                        .writer
                        .make(Head::Binding(to_u32(position)), &[output]),
                );
            }
        }
    }

    let bound = cx.memory.writer.make(
        Head::Bound {
            trait_id,
            binds: 0,
            has_self: true,
        },
        &parts,
    );
    let table = cx.memory.writer.finish();
    start_table(cx, parent, Vec::new(), taken, 0);
    let method = method_item(cx, shape, &path, declared)?;

    // A proof can't read a default from a table whose `Self` has a part of a witness in it.
    let mut members = vec![path.id().child(method_name)];
    if shape.call.is_none() && has_part(&table, self_ty) {
        for id in supplied_methods(cx, trait_id) {
            members.push(path.id().child(cx.types.find(id)?.name()));
        }
    }

    let kind = ItemKind::Impl(Impl::new(self_ty, Some(bound), members, Origin::Derived));
    let visibility = Visibility::Within(cx.item);
    let owner = Item::try_new(path, visibility, None, table, generics, kind)?;
    Some((owner, method))
}

fn has_part(table: &Table, whole: Ty) -> bool {
    let mut walk = Preorder::new(whole);
    while let Some(ty) = walk.next()
        && table.has(ty)
    {
        if let Head::Part(_) = table.head_at(ty) {
            return true;
        }
        walk.enter(table.children_at(ty));
    }
    false
}

/// Those of a trait that the library answers. Each has a default that says no.
fn supplied_methods(cx: &Context<'_>, trait_id: ItemId) -> Vec<ItemId> {
    let mut supplied = Vec::new();
    if let Some(item) = cx.types.find(trait_id)
        && let ItemKind::Trait(declared) = item.kind()
    {
        for &id in declared.methods() {
            if cx.types.items().is_supplied(id) {
                supplied.push(id);
            }
        }
    }
    supplied
}

/// Those that the impl has its own functions for.
pub(crate) fn answered_methods(cx: &Context<'_>, owner: &Item, trait_id: ItemId) -> Vec<ItemId> {
    match owner.kind() {
        ItemKind::Impl(header) if header.members().len() > 1 => supplied_methods(cx, trait_id),
        _ => Vec::new(),
    }
}

/// One of those functions.
pub(crate) fn answer_item(
    cx: &mut Context<'_>,
    it: &Captures,
    owner: &Item,
    trait_id: ItemId,
    declared: &Item,
) -> Option<Item>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let shape = shape(cx, it, trait_id);
    start_own_table(cx, it, 0);
    let (parent, writer) = (cx.header(), &mut cx.memory.writer);
    let (own, first) = (shape.closure, shape.lifetime_count);
    let function = futures::at_self(writer, own, own, first, declared.table(), declared.ty()?)?;

    let count = first.saturating_add(declared.generics().lifetime_count());
    let generics = writer.member_generics(parent, count as usize);
    let ty = writer.copy_shape(function);
    let signature = Signature::new(
        Owner::Impl(owner.id()),
        None,
        ty,
        Implementation::Written,
        false,
        Inline::Unmarked,
    );
    Item::try_new(
        owner.path().child(declared.name()),
        Visibility::Within(cx.item),
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Function(signature),
    )
}

fn method_item(
    cx: &mut Context<'_>,
    shape: Shape,
    owner: &FullName,
    declared: TraitMethod,
) -> Option<Item>
    requires known { HasMethod cx.old.types declared }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (parent, writer) = (cx.header(), &mut cx.memory.writer);
    let (mut receiver, mut lifetime_count) = (shape.closure, shape.lifetime_count as usize);
    if let Some(access) = declared.passing() {
        let lifetime = Lifetime::Declared(shape.lifetime_count);
        receiver = writer.make_shape(Head::Reference(access), &[lifetime], &[receiver]);
        lifetime_count += 1;
    }
    let parts = match shape.call {
        Some((arguments, result)) => vec![result, receiver, arguments],
        None if declared.passing() == Some(types::Access::Shared) => vec![shape.closure, receiver],
        None => vec![
            writer.make_shape(Head::Scalar(Scalar::Unit), &[], &[]),
            receiver,
        ],
    };
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let function = writer.make_shape(head, &[], &parts);

    let generics = writer.member_generics(parent, lifetime_count);
    let ty = writer.copy_shape(function);
    let signature = Signature::new(
        Owner::Impl(owner.id()),
        Some(declared.receiver),
        ty,
        Implementation::Written,
        false,
        Inline::Unmarked,
    );
    Item::try_new(
        owner.child(cx.types.item(declared.id).name()),
        Visibility::Within(cx.item),
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Function(signature),
    )
}

/// What a pointer to the closure points to. It has the generics of the closure's impls, and its body goes
/// on with its table.
pub(crate) fn function_item(cx: &mut Context<'_>, it: &Captures) -> Option<Item>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let shape = shape_as_called(cx, it);
    let (arguments, result) = shape.call?;
    start_own_table(cx, it, 0);

    let (parent, writer) = (cx.header(), &mut cx.memory.writer);
    let mut parts = vec![result];
    parts.extend_from_slice(writer.shape_root(arguments).parts.as_slice());
    let head = Head::Function {
        binds: 0,
        is_unsafe: false,
    };
    let function = writer.make_shape(head, &[], &parts);

    let generics = writer.generics(parent, shape.lifetime_count as usize, Vec::new());
    let ty = writer.copy_shape(function);
    let signature = Signature::new(
        Owner::Module,
        None,
        ty,
        Implementation::Written,
        false,
        Inline::Unmarked,
    );
    Item::try_new(
        it.path.child(body::CLOSURE_AS_FUNCTION),
        Visibility::Within(cx.item),
        None,
        cx.memory.writer.finish(),
        generics,
        ItemKind::Function(signature),
    )
}

pub(crate) fn inferred(count: usize) -> SmallVec<Lifetime> {
    let mut lifetimes = SmallVec::new();
    for _ in 0..count {
        lifetimes.push(Lifetime::Inferred);
    }
    lifetimes
}

fn start_own_table(cx: &mut Context<'_>, it: &Captures, more: usize)
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (parent, taken) = (cx.header(), cx.openings.taken_by(cx.types.head(it.closure)));
    start_table(cx, parent, Vec::new(), &taken, more);
}

pub(crate) fn inherited_arguments(cx: &mut Context<'_>, it: &Captures) -> SmallVec<Ty>
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result }
{
    let taken = cx.openings.taken_by(cx.types.head(it.closure));
    let mut arguments = own_arguments(cx);
    for opening in &taken {
        for index in opening.start..opening.end {
            arguments.push(cx.types.leaf(Head::Parameter(index)));
        }
    }
    arguments
}

pub(crate) fn own_arguments(cx: &mut Context<'_>) -> SmallVec<Ty>
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result }
{
    parameters_of(cx, cx.header())
}

/// An item's parameters, as arguments. Each of its members starts with the same ones.
pub(crate) fn parameters_of(cx: &mut Context<'_>, item: &Item) -> SmallVec<Ty>
    ensures count { AreEnough item.now result }
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result }
{
    parameters_in(cx, 0, item.generics().parameters().len())
}

/// Those of them from `first`, up to `end`.
pub(crate) fn parameters_in(cx: &mut Context<'_>, first: usize, end: usize) -> SmallVec<Ty>
    ensures count { end ≤ first + length result }
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result }
{
    let mut arguments = SmallVec::new();
    for index in first..end {
        arguments.push(cx.types.leaf(Head::Parameter(to_u32(index))));
    }
    arguments
}
