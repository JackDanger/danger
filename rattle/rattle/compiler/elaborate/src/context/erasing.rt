// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Erasing a whole type, with a question only for a part that isn't written as it is.

ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasTy, HasTys };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };
ghost { from RattleLemmas.Results use IfErr };

use super::Context;
use crate::context::known::Known;
use crate::context::questions::Question;
use crate::writer::dyn_calls::as_dyn_call;
use crate::writer::{Root, Writer, copies_parts, drop_for_copy};
use base::{SmallVec, Span};
use types::{Head, LangItem, Ty};
use walk::Preorder;

/// Each type, and whether it is met again after its parts.
type Unwritten = Preorder<(Ty, bool)>;

impl Context<'_> {
    /// Only a caller that no question is waiting for may use this, since it asks some.
    #[inline(never)]
    pub fn newly_erased(&mut self, span: Span, whole: Ty) -> Ty
        requires known { HasTy self.old.types whole }
        ensures typed { Extends self.old.types self.new.types }
    {
        let (mut next, mut later) = ((whole, false), Preorder::empty());
        loop {
            match self.erase_or_wait(span, next, &mut later) {
                Err(part) => next = (part, false),
                Ok(entry) => match later.next() {
                    Some(other) => next = other,
                    None => return entry,
                },
            }
        }
    }

    /// The error is a part that has to be written first.
    #[inline(always)]
    fn erase_or_wait(&mut self, span: Span, it: (Ty, bool), later: &mut Unwritten) -> Result<Ty, Ty>
        requires known {
            HasTy self.old.types it.0 × All (λ other. HasTy self.old.types other.0) later.old
        }
        ensures typed {
            Extends self.old.types self.new.types
            × All (λ other. HasTy self.new.types other.0) later.new
            × IfErr result (HasTy self.new.types)
        }
    {
        let (asked, is_again) = it;
        if !is_again
            && let Some(done) = erased_whole(&self.types, &mut self.memory.writer, asked)
        {
            return Ok(done);
        }
        let found = self.types.resolve(asked);
        let head = self.types.head_at(found);
        if self.is_special(head, found) {
            let Some(root) = self.drop_by_copy(found) else {
                return Ok(self.ask(Question::Erased(span, asked)).written());
            };
            let (writer, count) = (&mut self.memory.writer, root.lifetimes.len());
            let top = (root.head, count, root.parts.as_slice());
            return write_or_wait(&self.types, writer, asked, top, later);
        }
        if !is_again
            && let Head::Impl(_) = head
        {
            self.check_witness(span, found);
        }
        let (types, writer) = (&self.types, &mut self.memory.writer);
        let top = (
            head,
            types.lifetimes_at(found).len(),
            types.children_at(found),
        );
        write_or_wait(types, writer, asked, top, later)
    }

    /// Whether it isn't simply written as it is.
    #[inline(always)]
    pub fn is_special(&self, head: Head, ty: Ty) -> bool
        requires known { HasTy self.now.types ty }
    {
        match head {
            Head::Closure(_) | Head::AsyncBlock(_) => true,
            Head::BuiltIn(id) => {
                self.is_drop(id)
                    || self.about_closure(ty).is_some()
                    || as_dyn_call(self, ty).is_some()
            }
            Head::Impl(id) => {
                self.types.lang(LangItem::CloneForArray) == Some(id) || copies_parts(self, ty)
            }
            _ => head.binds_lifetimes(),
        }
    }

    /// The library's witness, if this is the built-in drop of a `Copy` type. Asking again takes no
    /// search.
    #[inline(never)]
    fn drop_by_copy(&mut self, found: Ty) -> Option<Root>
        requires known { HasTy self.old.types found }
        ensures typed {
            Extends self.old.types self.new.types
            × IfSome result (λ it. HasTys self.new.types it.parts)
        }
    {
        let (trait_id, ty) = self.types.as_built_in(found)?;
        if !self.is_drop(trait_id) {
            return None;
        }
        let by = self.lasting_copy_witness(ty)?;
        Some(Root {
            head: Head::Impl(drop_for_copy(self, ty)?),
            lifetimes: SmallVec::new(),
            parts: SmallVec::from_slice(&[ty, by]),
        })
    }
}

/// `top` has the head, the number of lifetimes and the parts that `asked` is written with.
fn write_or_wait(
    types: &Known<'_>,
    writer: &mut Writer,
    asked: Ty,
    top: (Head, usize, &[Ty]),
    later: &mut Unwritten,
) -> Result<Ty, Ty>
    requires known {
        HasTy types.now asked
        × HasTys types.now top.2.now
        × All (λ other. HasTy types.now other.0) later.old
    }
    ensures typed {
        All (λ other. HasTy types.now other.0) later.new × IfErr result (HasTy types.now)
    }
{
    let (mut written, mut left) = (SmallVec::new(), top.2);
    while let Some((&part, rest)) = left.split_first() {
        let Some(entry) = erased_whole(types, writer, part) else {
            later.push((asked, true));
            later.enter_with(rest, false);
            return Err(part);
        };
        written.push(entry);
        left = rest;
    }
    Ok(writer.erased_entry(
        types.resolve(asked),
        asked,
        top.0,
        top.1,
        written.as_slice(),
    ))
}

/// Erases a type with no look at its parts, if it has been erased before or has none.
#[inline(always)]
pub(crate) fn erased_whole(types: &Known<'_>, writer: &mut Writer, asked: Ty) -> Option<Ty>
    requires known { HasTy types.now asked }
{
    if let Some(done) = writer.erased.get(asked) {
        return Some(done);
    }
    newly_erased_whole(types, writer, asked)
}

#[inline(never)]
fn newly_erased_whole(types: &Known<'_>, writer: &mut Writer, asked: Ty) -> Option<Ty>
    requires known { HasTy types.now asked }
{
    let found = types.resolve(asked);
    if let Some(done) = writer.erased.get(found) {
        writer.erased.set(asked, done);
        return Some(done);
    }
    if !is_bare_at(types, found) {
        return None;
    }
    Some(writer.erased_entry(found, asked, types.head_at(found), 0, &[]))
}

/// Whether it is only a name.
pub(crate) fn is_bare(types: &Known<'_>, ty: Ty) -> bool
    requires known { HasTy types.now ty }
{
    is_bare_at(types, types.resolve(ty))
}

#[inline(always)]
fn is_bare_at(types: &Known<'_>, found: Ty) -> bool
    requires known { HasTy types.now found }
{
    match types.head_at(found) {
        Head::Scalar(_) | Head::Parameter(_) => true,
        Head::Named(_) => {
            types.children_at(found).is_empty()
                && types.lifetimes_at(found).is_empty()
                && types.levels_at(found).is_empty()
        }
        _ => false,
    }
}
