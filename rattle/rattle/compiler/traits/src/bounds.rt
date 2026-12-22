// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Taking bounds apart and building them.

ghost { from Rattle.types.specs.Arity use HasChild, is_bound };
ghost { from Rattle.types.specs.Known use AddsNode, AddsNothing, AreEnough, Mentions, NamesTrait };
ghost { from Rattle.types.specs.Ranges use HasAll, HasBoth };
ghost { from Rattle.types.specs.Table use Has };
ghost { from Rattle.types.types use head-Head as Head };
ghost { from RattleLemmas.Options use IfSome, OnSome };
ghost { from RattleLemmas.Tests use IsTrue };

use base::{ItemId, SmallVec, checked};
use types::proved::Inference;
use types::{Head, Item, Lifetime, Table, Ty};
use walk::{Postorder, Preorder, Step};

pub(crate) fn trait_in(head: Head) -> Option<ItemId>
    ensures names { IfSome result (NamesTrait head) }
    ensures bound { OnSome result (IsTrue (is_bound head)) }
{
    match head {
        Head::Bound { trait_id, .. } => Some(trait_id),
        _ => None,
    }
}

/// If this is a `Part` or an `Apply`, its index and the witness that it is taken from.
#[inline]
pub(crate) fn taken_from(inference: &Inference, ty: Ty) -> Option<(u32, Ty)>
    requires { Has inference.now.table ty }
    ensures { IfSome result (λ it. Has inference.now.table it.1) }
{
    match inference.node(ty) {
        (Head::Part(index) | Head::Apply(index), children) => Some((index, children[0])),
        _ => None,
    }
}

/// The same, for only a `Part`.
#[inline]
pub(crate) fn as_part(inference: &Inference, ty: Ty) -> Option<(u32, Ty)>
    requires { Has inference.now.table ty }
    ensures { IfSome result (λ it. Has inference.now.table it.1) }
{
    match inference.node(ty) {
        (Head::Part(index), children) => Some((index, children[0])),
        _ => None,
    }
}

/// If this is a bound with a `Self`, its trait and that type.
#[inline]
pub(crate) fn as_bound(inference: &Inference, ty: Ty) -> Option<(ItemId, Ty)>
    requires { Has inference.now.table ty }
    ensures has { IfSome result (λ it. Has inference.now.table it.1) }
    ensures mentioned { IfSome result (λ it. Mentions inference.now.table (Head.BuiltIn it.0)) }
{
    match inference.node(ty) {
        (
            Head::Bound {
                has_self,
                trait_id,
                ..
            },
            children,
        ) if has_self => Some((trait_id, children[0])),
        _ => None,
    }
}

/// If this is a `Binding`, its index and its value.
#[inline]
pub(crate) fn as_binding(inference: &Inference, ty: Ty) -> Option<(u32, Ty)>
    requires { Has inference.now.table ty }
    ensures { IfSome result (λ it. Has inference.now.table it.1) }
{
    match inference.node(ty) {
        (Head::Binding(index), children) => Some((index, children[0])),
        _ => None,
    }
}

/// A bound's `Self`, a reference's pointee, or the value of a `Fixed`.
pub(crate) fn first_part(table: &Table, ty: Ty) -> Ty
    requires has { Has table.now ty }
    requires child { HasChild table.now ty }
    ensures { Has table.now result }
{
    table.children_at(ty)[0]
}

pub(crate) fn is_fixed(head: Head) -> bool {
    matches!(head, Head::Binding(_))
}

/// The parts of a bound that are `Self` and the trait's other arguments.
#[inline(always)]
pub(crate) fn arguments_of(inference: &Inference, bound: Ty) -> &[Ty]
    requires { Has inference.now.table bound }
    ensures { HasAll inference.now.table result.now }
{
    let parts = inference.children(bound);
    for index in 0..parts.len() {
        if is_fixed(inference.head(parts[index])) {
            return &parts[..index];
        }
    }
    parts
}

pub(crate) fn argument_count(inference: &Inference, bound: Ty) -> usize
    requires { Has inference.now.table bound }
{
    arguments_of(inference, bound).len()
}

pub(crate) fn unify_arguments(inference: &mut Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth inference.old.table a b }
    ensures { AddsNothing inference.old.table inference.new.table }
{
    let left = SmallVec::from_slice(arguments_of(inference, a));
    let right = SmallVec::from_slice(arguments_of(inference, b));
    if left.len() != right.len() {
        return false;
    }
    for (&x, &y) in left.as_slice().iter().zip(right.as_slice()) {
        if !inference.unify(x, y) {
            return false;
        }
    }
    true
}

/// What the trait's own parameters stand for, given a bound and its witness.
pub(crate) fn trait_arguments(
    inference: &Inference,
    of: &Item,
    bound: Ty,
    witness: Ty,
) -> SmallVec<Ty>
    requires { HasBoth inference.now.table bound witness }
    ensures has { HasAll inference.now.table result }
    ensures enough { AreEnough of.now result }
{
    let mut arguments = SmallVec::new();
    for count in 1..of.generics().parameters().len() {
        arguments.push(inference.child(bound, count - 1));
    }
    arguments.push(witness);
    arguments
}

/// The value that a bound gives to one of its trait's parts. A supertrait's may be several.
pub(crate) fn fixed_values(inference: &Inference, bound: Ty, index: u32) -> SmallVec<Ty>
    requires { Has inference.now.table bound }
    ensures { HasAll inference.now.table result }
{
    let mut values = SmallVec::new();
    for &part in inference.children(bound) {
        if let Some((fixed, value)) = as_binding(inference, part)
            && fixed == index
        {
            values.push(value);
        }
    }
    values
}

/// An item's parameters, as they are seen inside it.
pub(crate) fn own_parameters(inference: &mut Inference, item: &Item) -> SmallVec<Ty>
    ensures length { length result ≡ length item.now.generics.parameters }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { HasAll inference.new.table result }
{
    let mut parameters = SmallVec::new();
    for index in 0..item.generics().parameters().len() {
        parameters.push(inference.leaf(Head::Parameter(checked::to_u32(index))));
    }
    parameters
}

pub(crate) fn impl_witness(inference: &mut Inference, item: &Item, arguments: &[Ty]) -> Ty
    requires { HasAll inference.old.table arguments.now }
    ensures keeps {
        AddsNode inference.old.table inference.new.table
          (Head.Impl item.now.path.id)
          (length arguments.now)
    }
    ensures has { Has inference.new.table result }
{
    let mut lifetimes = SmallVec::new();
    for _ in item.generics().lifetimes() {
        lifetimes.push(Lifetime::Inferred);
    }
    inference.make(
        Head::Impl(item.path().id()),
        lifetimes.as_slice(),
        arguments,
    )
}

/// The trait and the argument, if a declared bound is just `T: Trait` for one of these arguments.
#[inline]
pub(crate) fn on_parameter(table: &Table, bound: Ty, arguments: &[Ty]) -> Option<(ItemId, Ty)>
    requires { Has table.now bound }
    ensures mentioned { IfSome result (λ it. Mentions table.now (Head.Bound true 0 it.0)) }
    ensures has { (other : _) → HasAll other arguments.now → IfSome result (λ it. Has other it.1) }
{
    if let Head::Bound {
        trait_id,
        binds: 0,
        ..
    } = table.head_at(bound)
        && let &[subject] = table.children_at(bound)
        && let Head::Parameter(index) = table.head_at(subject)
    {
        Some((trait_id, *arguments.get(index as usize)?))
    } else {
        None
    }
}

/// A copy of a type with a new unknown, of the same class, for each use of one.
pub(crate) fn with_fresh_unknowns(inference: &mut Inference, ty: Ty) -> Ty
    requires { Has inference.old.table ty }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { Has inference.new.table result }
{
    let mut walk = Postorder::new((ty, (inference.head(ty), ())));
    loop {
        match walk.step() {
            Step::Enter((part, _)) => match inference.unknown_kind(part) {
                Some(class) => walk.finish(inference.fresh(class)),
                None if inference.children(part).is_empty() || inference.is_measured(part) => {
                    walk.finish(part)
                }
                None => {
                    let (head, children) = inference.node(part);
                    walk.open_with((part, (head, ())), children, (head, ()));
                }
            },
            Step::Leave((part, (head, _))) => {
                let copy = inference.with_children(part, head, walk.results());
                walk.finish(copy);
            }
            Step::Done => return walk.result(),
        }
    }
}

/// Whether two types are already the same, apart from lifetimes.
#[inline]
pub fn are_equal(inference: &Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth inference.now.table a b }
{
    let (left, right) = (inference.resolve(a), inference.resolve(b));
    left == right
        || (have_one_form(inference, left, right)
            && (inference.children(left).is_empty() || have_equal_children(inference, left, right)))
}

fn have_equal_children(inference: &Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth inference.now.table a b }
{
    let mut pairs = Preorder::empty();
    pairs.enter_pairs(inference.children(a), inference.children(b));
    while let Some((left, right)) = pairs.next() {
        if inference.resolve(left) == inference.resolve(right) {
            continue;
        }
        if !have_one_form(inference, left, right) {
            return false;
        }
        pairs.enter_pairs(inference.children(left), inference.children(right));
    }
    true
}

/// Whether their heads are alike, and they have as many children.
#[inline]
fn have_one_form(inference: &Inference, a: Ty, b: Ty) -> bool
    requires { HasBoth inference.now.table a b }
{
    are_alike(inference.head(a), inference.head(b))
        && inference.children(a).len() == inference.children(b).len()
}

/// A quick test for witnesses, most of which are parameters or their parts.
#[inline(always)]
pub(crate) fn may_be_alike(a: Head, b: Head) -> bool {
    match (a, b) {
        (Head::Parameter(x), Head::Parameter(y)) | (Head::Part(x), Head::Part(y)) => x == y,
        (Head::Parameter(_) | Head::Part(_), _) => false,
        _ => true,
    }
}

/// Whether two heads are the same, apart from the lifetimes that they bind.
#[inline]
pub(crate) fn are_alike(a: Head, b: Head) -> bool {
    match (a, b) {
        (Head::Named(x), Head::Named(y)) => x == y,
        (Head::Function { is_unsafe: x, .. }, Head::Function { is_unsafe: y, .. }) => x == y,
        (Head::Bound { trait_id: x, .. }, Head::Bound { trait_id: y, .. }) => x == y,
        _ => a == b,
    }
}

/// Leaves the lifetimes that a bound or a function type binds to the borrow checker, so that its
/// parts mean something outside it.
#[inline(always)]
pub(crate) fn open(inference: &mut Inference, binder: Ty) -> Ty
    requires { Has inference.old.table binder }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { Has inference.new.table result }
{
    let (own, written) = inference.node(binder);
    let head = match own {
        Head::Bound {
            trait_id,
            binds,
            has_self,
        } if binds > 0 => Head::Bound {
            trait_id,
            binds: 0,
            has_self,
        },
        Head::Function { binds, is_unsafe } if binds > 0 => Head::Function {
            binds: 0,
            is_unsafe,
        },
        _ => return binder,
    };
    let children = SmallVec::from_slice(written);
    let parts = open_parts(inference, children.as_slice());
    inference.make(head, &[], parts.as_slice())
}

fn open_parts(inference: &mut Inference, children: &[Ty]) -> SmallVec<Ty>
    requires { HasAll inference.old.table children.now }
    ensures count { length result ≡ length children.now }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { HasAll inference.new.table result }
{
    let mut parts = SmallVec::new();
    for index in 0..children.len() {
        parts.push(open_part(inference, children[index]));
    }
    parts
}

pub(crate) fn open_part(inference: &mut Inference, ty: Ty) -> Ty
    requires { Has inference.old.table ty }
    ensures keeps { AddsNothing inference.old.table inference.new.table }
    ensures has { Has inference.new.table result }
{
    if !has_bound_lifetime(inference, ty) {
        return inference.resolve(ty);
    }

    // A part is entered with the number of binders since the opened one, and left with its own added.
    let mut walk = Postorder::new((ty, (inference.head(ty), 0u32)));
    loop {
        match walk.step() {
            Step::Enter((part, (_, inner))) => {
                // A generic binding keeps them, since `binding_at` replaces them at each use.
                if !has_bound_lifetime(inference, part)
                    || (inner == 0 && inference.is_generic_binding(part))
                {
                    walk.finish(inference.resolve(part));
                } else {
                    let (head, children) = inference.node(part);
                    let inside = (head, inner.saturating_add(head.binds_lifetimes() as u32));
                    walk.open_with((part, inside), children, inside);
                }
            }
            Step::Leave((part, (head, inside))) => {
                let lifetimes = without_escaping(inference.lifetimes(part), inside);
                let copy = inference.make(head, lifetimes.as_slice(), walk.results());
                walk.finish(copy);
            }
            Step::Done => return walk.result(),
        }
    }
}

fn without_escaping(lifetimes: &[Lifetime], binders: u32) -> SmallVec<Lifetime> {
    let mut kept = SmallVec::new();
    for &lifetime in lifetimes {
        let escapes = matches!(lifetime, Lifetime::HigherRanked { depth, .. } if depth >= binders);
        kept.push(if escapes {
            Lifetime::Inferred
        } else {
            lifetime
        });
    }
    kept
}

fn has_bound_lifetime(inference: &Inference, ty: Ty) -> bool
    requires { Has inference.now.table ty }
{
    if !inference.has_bound_lifetimes() {
        return false;
    }

    let mut walk = Preorder::new(ty);
    while let Some(part) = walk.next() {
        if matches!(inference.head(part), Head::Closure(_)) {
            continue;
        }
        for lifetime in inference.lifetimes(part) {
            if matches!(lifetime, Lifetime::HigherRanked { .. }) {
                return true;
            }
        }
        walk.enter(inference.children(part));
    }
    false
}
