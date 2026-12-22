// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing witnesses that the library's impls stand in for: drops, clones, futures and closures.

ghost { from Rattle.elaborate.specs.Internal.Asking use Kind, Leads };
ghost {
  from Rattle.elaborate.specs.Internal.Typing use
    Extends, HasAnyTy, HasLang, HasTrait, HasTy, HasTys
};
ghost { from Rattle.types.types use lang-LangItem as LangItem };
ghost { from RattleLemmas.Options use IfSome };

use crate::closures::futures;
use crate::closures::shapes::{Subject, shape_question};
use crate::context::Context;
use crate::context::questions::{Next, Question, Waiting};
use crate::derived::clones_by_copy;
use crate::writer::dyn_calls::{as_dyn_call, number_pointer};
use crate::writer::{Root, Writing};
use crate::{Error, Flaw};
use base::{ItemId, SmallVec};
use stack::Step;
use types::{Head, LangItem, Origin, Parameter, Ty};
use walk::{Preorder, Seen};

/// The library has impls for the common built-in drops, which are proved like any other function.
pub(crate) fn with_library_drop(
    cx: &mut Context<'_>,
    writing: Writing,
    witness: Ty,
    copy: Option<Ty>,
) -> Next
    requires known { HasTy cx.old.types witness × HasAnyTy cx.old.types copy }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let ty = cx.types.child(witness, 0);
    if let Some(by) = copy
        && let Some(id) = drop_for_copy(cx, ty)
    {
        let for_copy = cx.types.make(Head::Impl(id), &[], &[ty, by]);
        return cx.write_plain(writing, for_copy);
    }
    let chosen = cx.types.library_drop(witness).unwrap_or(witness);
    write_witness(cx, writing, chosen)
}

/// The impl that drops a `Copy` type, unless it is dropped by its parts.
pub(crate) fn drop_for_copy(cx: &mut Context<'_>, ty: Ty) -> Option<ItemId>
    requires known { HasTy cx.old.types ty }
    ensures typed {
        Extends cx.old.types cx.new.types
        × IfSome result (HasLang cx.new.types LangItem.DropForCopy)
    }
{
    let id = cx.types.lang(LangItem::DropForCopy)?;
    if is_aggregate(cx.types.head(ty)) && holds_witness_by_parts(cx, LangItem::Drop) {
        return None;
    }
    Some(id)
}

pub(super) fn write_witness(cx: &mut Context<'_>, writing: Writing, witness: Ty) -> Next
    requires known { HasTy cx.old.types witness }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    match cx.about_closure(witness) {
        Some((trait_id, closure)) => Step::Call(
            Question::Evidence(trait_id, closure),
            Waiting::ClosureWitness {
                writing,
                trait_id,
                subject: cx.types.head(cx.types.child(witness, 0)),
            },
        ),
        None if let Some(trait_id) = as_dyn_call(cx, witness) => {
            number_pointer(cx, writing, trait_id, witness)
        }
        None => cx.write_plain(writing, witness),
    }
}

fn is_aggregate(head: Head) -> bool {
    matches!(head, Head::Tuple | Head::Array | Head::MaybeUninit)
}

/// Whether a type here holds an aggregate's witness of this trait, `Drop` or `Clone`. Generic code
/// builds that from its parts, so this item has to as well, even where the aggregate is `Copy`.
///
/// The witnesses of a returned `impl Trait` always go by parts, and the types in them have to be the
/// body's. So there a future's or a hidden type's own witnesses count too, and those of a closure.
#[inline(never)]
pub(super) fn holds_witness_by_parts(cx: &mut Context<'_>, of: LangItem) -> bool
    ensures typed { Extends cx.old.types cx.new.types }
{
    let found = if of == LangItem::Drop {
        cx.memory.writer.holds_drop_by_parts
    } else {
        cx.memory.writer.holds_clone_by_parts
    };
    if let Some(known) = found {
        return known;
    }

    let hides = !cx.types.items().returned_types(cx.header().id()).is_empty();
    let (mut holds, mut seen) = (false, Seen::new());
    for index in 0..cx.types.count() {
        let ty = Ty::from_index(index);
        if matches!(cx.types.head(ty), Head::Named(_)) {
            for &argument in cx.types.children(ty) {
                let is_witness = match cx.types.head(argument) {
                    Head::Impl(_) => true,
                    Head::BuiltIn(_) => hides,
                    _ => false,
                };
                if is_witness && has_witness_by_parts(cx, argument, of, hides, &mut seen) {
                    holds = true;
                }
            }
        }
    }
    if of == LangItem::Drop {
        cx.memory.writer.holds_drop_by_parts = Some(holds);
    } else {
        cx.memory.writer.holds_clone_by_parts = Some(holds);
    }
    holds
}

/// It may miss one inside a term that is in `seen`.
fn has_witness_by_parts(
    cx: &Context<'_>,
    term: Ty,
    of: LangItem,
    hides: bool,
    seen: &mut Seen<Ty>,
) -> bool
    requires known { HasTy cx.now.types term }
{
    let mut walk = Preorder::new(term);
    while let Some(part) = walk.next() {
        if is_witness_by_parts(cx, part, of, hides) {
            return true;
        }
        if seen.is_new(cx.types.resolve(part)) {
            walk.enter(cx.types.children(part));
        }
    }
    false
}

fn is_witness_by_parts(cx: &Context<'_>, term: Ty, of: LangItem, hides: bool) -> bool
    requires known { HasTy cx.now.types term }
{
    match (cx.types.head(term), cx.types.children(term).first()) {
        (Head::BuiltIn(trait_id), Some(&ty)) => {
            let head = cx.types.head(ty);
            (of == LangItem::Drop && cx.is_drop(trait_id) && is_aggregate(head))
                || (hides && matches!(head, Head::Closure(_) | Head::AsyncBlock(_)))
        }
        (Head::Impl(id), _) => {
            of == LangItem::Clone && cx.types.lang(LangItem::CloneForArray) == Some(id)
        }
        _ => false,
    }
}

/// The array that a witness clones, unless someone wrote a `Clone` for what it holds.
#[inline(never)]
pub(super) fn plainly_cloned(cx: &mut Context<'_>, witness: Ty) -> Option<Ty>
    requires known { HasTy cx.old.types witness }
    ensures typed { Extends cx.old.types cx.new.types × HasAnyTy cx.new.types result }
{
    let &[element, length, inner] = cx.types.children(witness) else {
        return None;
    };
    if !is_plain_clone(cx, inner) {
        return None;
    }
    Some(cx.types.make(Head::Array, &[], &[element, length]))
}

/// A `plainly_cloned` array that is `Copy` is copied.
pub(crate) fn clone_by_copying(
    cx: &mut Context<'_>,
    writing: Writing,
    witness: Ty,
    array: Ty,
    copy: Option<Ty>,
) -> Next
    requires known {
        HasTy cx.old.types witness × HasTy cx.old.types array × HasAnyTy cx.old.types copy
    }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let (Some(by), Some(id)) = (copy, cx.types.lang(LangItem::CloneForCopy)) else {
        return cx.write_plain(writing, witness);
    };
    let for_copy = cx.types.make(Head::Impl(id), &[], &[array, by]);
    cx.write_plain(writing, for_copy)
}

/// Whether a witness and those that it is given are all core's, or derived as copies. A closure's
/// depends on its captures, so it doesn't count.
fn is_plain_clone(cx: &Context<'_>, whole: Ty) -> bool
    requires known { HasTy cx.now.types whole }
{
    let (mut walk, mut seen) = (Preorder::new(whole), Seen::new());
    while let Some(witness) = walk.next() {
        if !seen.is_new(cx.types.resolve(witness)) {
            continue;
        }
        let id = match cx.types.head(witness) {
            Head::Impl(_) if matches!(copied_by(cx, witness), Some(Head::Closure(_))) => {
                return false;
            }
            Head::Impl(id) if cx.types.lang(LangItem::CloneForCopy) == Some(id) => continue,
            Head::Impl(id) => id,
            Head::BuiltIn(_) => continue,
            _ => return false,
        };

        let item = cx.types.item(id);
        let is_in_core = matches!(cx.crate_of(LangItem::Clone), Some(core) if core == item.krate());
        let is_derived_copy = cx.types.impl_of(id).origin() == Origin::Derived
            && matches!(item.self_head(), Some(head) if clones_by_copy(cx, head));
        if !is_in_core && !is_derived_copy {
            return false;
        }

        for (index, parameter) in item.generics().parameters().iter().enumerate() {
            if matches!(parameter, Parameter::Witness(_)) {
                walk.push(cx.types.child(witness, index));
            }
        }
    }
    true
}

/// Whether a witness of `Clone` would copy a closure or a tuple.
pub(crate) fn copies_parts(cx: &Context<'_>, witness: Ty) -> bool
    requires known { HasTy cx.now.types witness }
{
    matches!(copied_by(cx, witness), Some(Head::Closure(_) | Head::Tuple))
}

/// The head of the type that a witness of `Clone` would copy.
fn copied_by(cx: &Context<'_>, witness: Ty) -> Option<Head>
    requires known { HasTy cx.now.types witness }
{
    if cx.types.head(witness) != Head::Impl(cx.types.lang(LangItem::CloneForCopy)?) {
        return None;
    }
    Some(cx.types.head(*cx.types.children(witness).first()?))
}

/// Such a value is copied, if each of its parts is `Copy` and nobody can have written its `Clone`.
pub(super) fn clone_parts(cx: &mut Context<'_>, writing: Writing, witness: Ty) -> Next
    requires known { HasTy cx.old.types witness }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let (Some(&ty), Some(clone)) = (
        cx.types.children(witness).first(),
        cx.types.lang(LangItem::Clone),
    ) else {
        return cx.write_plain(writing, witness);
    };
    if is_plainly_cloned(cx, clone, ty) {
        return cx.write_plain(writing, witness);
    }
    if let Head::Closure(index) = cx.types.head(ty) {
        return closure_witness(cx, writing, clone, Head::Closure(index), Some(Vec::new()));
    }
    cx.report(writing.span, Error::Unimplemented(clone, ty));
    cx.write_plain(writing, witness)
}

fn is_plainly_cloned(cx: &mut Context<'_>, clone: ItemId, closure: Ty) -> bool
    requires known { HasTrait cx.old.types clone × HasTy cx.old.types closure }
    ensures typed { Extends cx.old.types cx.new.types }
{
    let mut pending = SmallVec::from_slice(&[closure]);
    while let Some(ty) = pending.pop() {
        let Some(inner) = plain_parts(cx, clone, ty) else {
            return false;
        };
        pending.extend_from_slice(inner.as_slice());
    }
    true
}

/// Those of a closure or a tuple. Another type has none, or gives `None` unless its clone is a copy.
fn plain_parts(cx: &mut Context<'_>, clone: ItemId, ty: Ty) -> Option<SmallVec<Ty>>
    requires known { HasTrait cx.old.types clone × HasTy cx.old.types ty }
    ensures typed { Extends cx.old.types cx.new.types × IfSome result (HasTys cx.new.types) }
{
    if let Head::Closure(index) = cx.types.head(ty) {
        return Some(cx.types.captures(index)?.types());
    }
    if cx.types.head(ty) == Head::Tuple {
        return Some(SmallVec::from_slice(cx.types.children(ty)));
    }
    let copy = cx.types.lang(LangItem::Copy)?;
    cx.types.witness(copy, ty)?;
    let witness = cx.types.witness(clone, ty)?;
    if is_plain_clone(cx, witness) {
        Some(SmallVec::new())
    } else {
        None
    }
}

pub(super) fn write_future(cx: &mut Context<'_>, writing: Writing, index: u32) -> Next
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let Some(block) = cx.types.captures(index).cloned() else {
        cx.flaw(writing.span, Flaw::UndraftedClosure);
        return cx.write_plain(writing, cx.types.unit());
    };
    let (question, id) = (
        Question::CalledShape(Subject::of(&block)),
        futures::future_path(&block).id(),
    );
    Step::Call(question, Waiting::ImplRoot(writing, block, Head::Named(id)))
}

/// A closure's witnesses are impls from here on, but for those of markers.
pub(crate) fn closure_witness(
    cx: &mut Context<'_>,
    writing: Writing,
    trait_id: ItemId,
    subject: Head,
    found: Option<Vec<Ty>>,
) -> Next
    requires known {
        HasTrait cx.old.types trait_id × IfSome found (λ it. HasTys cx.old.types it)
    }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let (Head::Closure(index) | Head::AsyncBlock(index)) = subject else {
        cx.wrong_shape();
        return cx.write_plain(writing, cx.types.unit());
    };
    let (Some(lang), Some(evidence), Some(closure)) = (
        cx.types.item(trait_id).lang(),
        found,
        cx.types.captures(index).cloned(),
    ) else {
        crate::closures::captures::report_unfit(cx, writing.span, trait_id, index);
        return cx.write_plain(writing, cx.types.unit());
    };
    if let Head::AsyncBlock(_) = subject {
        let id = futures::impl_path(&closure, lang).id();
        let question = Question::CalledShape(Subject::of(&closure));
        return Step::Call(
            question,
            Waiting::ImplRoot(writing, closure, Head::Impl(id)),
        );
    }
    if !cx.types.trait_of(trait_id).is_marker() {
        cx.types.want(&closure, lang);
        let id = closure.path.id().child(cx.types.item(trait_id).name());
        return Step::Call(
            shape_question(cx, &closure, trait_id),
            Waiting::ImplRoot(writing, closure, Head::Impl(id)),
        );
    }

    let mut parts = SmallVec::from_slice(&[closure.closure]);
    parts.extend_from_slice(&evidence);
    cx.write_root(
        writing,
        Root {
            head: Head::BuiltIn(trait_id),
            lifetimes: SmallVec::new(),
            parts,
        },
    )
}
