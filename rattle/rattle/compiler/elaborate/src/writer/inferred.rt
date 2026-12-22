// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writing an inferred type, one part at a time.

ghost { from Rattle.elaborate.specs.Internal.Asking use HasQuestion, HasTop, Kind, Leads, asks };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasAnyTy, HasTy, HasTys };
ghost { from RattleLemmas.Options use IfSome };

use crate::closures::shapes::Subject;
use crate::context::questions::{Answer, Next, Question, Waiting};
use crate::context::{Context, erased_whole, is_bare};
use crate::writer::witnesses::{
    clone_parts, copies_parts, holds_witness_by_parts, plainly_cloned, write_future, write_witness,
};
use crate::writer::{Parts, Root, Style, Top, Writing};
use crate::{Error, Flaw};
use base::{SmallVec, Span};
use stack::Step;
use types::{Head, LangItem, Ty};
use walk::{Preorder, Seen};

impl Context<'_> {
    /// Equal types have the same one, so that each question about them is asked once.
    #[inline(always)]
    pub fn representative(&mut self, ty: Ty) -> Ty
        requires known { HasTy self.old.types ty }
        ensures typed { Extends self.old.types self.new.types × HasTy self.new.types result }
    {
        let found = self.types.resolve(ty);
        if self.stands_for_itself(found) {
            return found;
        }
        let entry = self.erased(Span::new(0, 0), found);
        self.example(entry, found)
    }

    /// It gives `None` if erasing the type raises a question.
    pub fn known_representative(&mut self, found: Ty) -> Option<Ty>
        requires known { HasTy self.old.types found }
        ensures typed { Extends self.old.types self.new.types × HasAnyTy self.new.types result }
    {
        if self.stands_for_itself(found) {
            return Some(found);
        }
        let entry = self.erased_at_once(Span::new(0, 0), found)?;
        Some(self.example(entry, found))
    }

    /// A closure can't be written until the whole function is drafted.
    #[inline(always)]
    fn stands_for_itself(&self, found: Ty) -> bool
        requires known { HasTy self.now.types found }
    {
        let was_asked_about = self.memory.copies.get(found).is_some();
        was_asked_about || (self.types.has_closures() && self.mentions_closure(found))
    }

    /// The first type that was written as this entry, which may be this one.
    pub fn example(&mut self, entry: Ty, found: Ty) -> Ty
        requires known { HasTy self.old.types found }
        ensures typed { Extends self.old.types self.new.types × HasTy self.new.types result }
    {
        if let Some(example) = self.memory.writer.examples.get(entry)
            && self.types.has(example)
        {
            return example;
        }
        self.memory.writer.examples.set(entry, found);
        found
    }

    pub fn mentions_closure(&self, ty: Ty) -> bool
        requires known { HasTy self.now.types ty }
    {
        let (mut walk, mut seen) = (Preorder::new(ty), Seen::new());
        while let Some(part) = walk.next() {
            let found = self.types.resolve(part);
            if let Head::Closure(_) | Head::AsyncBlock(_) = self.types.head_at(found) {
                return true;
            }
            if seen.is_new(found) {
                walk.enter(self.types.children_at(found));
            }
        }
        false
    }

    /// Writes a type with its free lifetimes left to the borrow checker.
    #[inline(always)]
    pub fn erased(&mut self, span: Span, ty: Ty) -> Ty
        requires known { HasTy self.old.types ty }
        ensures typed { Extends self.old.types self.new.types }
    {
        match self.memory.writer.erased.get(ty) {
            Some(done) => done,
            None => self.newly_erased(span, ty),
        }
    }

    /// Most types raise no question: they are written as they are, and so are their parts.
    fn erased_at_once(&mut self, span: Span, asked: Ty) -> Option<Ty>
        requires known { HasTy self.old.types asked }
        ensures typed { Extends self.old.types self.new.types }
    {
        if let Some(done) = erased_whole(&self.types, &mut self.memory.writer, asked) {
            return Some(done);
        }
        let found = self.types.resolve(asked);
        let head = self.types.head_at(found);
        if self.is_special(head, found) {
            return None;
        }

        let mut parts = SmallVec::new();
        for &part in self.types.children_at(found) {
            parts.push(erased_whole(&self.types, &mut self.memory.writer, part)?);
        }
        if let Head::Impl(_) = head {
            self.check_witness(span, found);
        }
        let (writer, count) = (
            &mut self.memory.writer,
            self.types.lifetimes_at(found).len(),
        );
        Some(writer.erased_entry(found, asked, head, count, parts.as_slice()))
    }

    pub fn erase(&mut self, span: Span, asked: Ty) -> Next
        requires known { HasTy self.old.types asked }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types Kind.written result
        }
    {
        if let Some(done) = erased_whole(&self.types, &mut self.memory.writer, asked) {
            return Step::Done(Answer::Written(done));
        }
        let found = self.types.resolve(asked);
        self.write(
            Writing::new(span, Style::Remembered { found, asked }),
            found,
        )
    }

    /// Writes a type with the lifetimes and levels that it has, except in its inferred parts.
    pub fn exact(&mut self, span: Span, ty: Ty) -> Ty
        requires known { HasTy self.old.types ty }
        ensures typed { Extends self.old.types self.new.types }
    {
        if self.is_always_erased(ty) {
            return self.erased(span, ty);
        }
        self.ask(Question::Part(Writing::new(span, Style::Exact), ty))
            .written()
    }

    fn is_always_erased(&self, ty: Ty) -> bool
        requires known { HasTy self.now.types ty }
    {
        (self.types.resolve(ty) != ty && !self.types.is_under_binder(ty))
            || is_bare(&self.types, ty)
    }

    /// Inference ignores lifetimes, so an unknown's value may have any, even from under another binder.
    pub fn write_part(&mut self, writing: Writing, ty: Ty) -> Next
        requires known { HasTy self.old.types ty }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types Kind.written result
        }
    {
        let found = self.types.resolve(ty);
        if found != ty && writing.stops_at_unknowns && !self.types.is_under_binder(ty) {
            self.write(
                Writing {
                    binders: 0,
                    ..writing
                },
                ty,
            )
        } else if found == ty || matches!(writing.style, Style::Numbered) {
            self.write(writing, ty)
        } else if self.types.is_under_binder(ty) {
            self.write(
                Writing {
                    style: Style::Erased,
                    ..writing
                },
                found,
            )
        } else {
            self.erase(writing.span, ty)
        }
    }

    /// A closure becomes a struct, and some built-in witnesses become impls.
    #[inline(always)]
    pub(super) fn write(&mut self, writing: Writing, ty: Ty) -> Next
        requires known { HasTy self.old.types ty }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types Kind.written result
        }
    {
        match self.types.head(ty) {
            Head::Closure(index) => {
                let Some(closure) = self.types.captures(index).cloned() else {
                    self.flaw(writing.span, Flaw::UndraftedClosure);
                    return self.write_plain(writing, self.types.unit());
                };
                let count = Question::StructLifetimes(Subject::of(&closure));
                return Step::Call(count, Waiting::StructRoot(writing, closure));
            }
            Head::AsyncBlock(index) => return write_future(self, writing, index),
            Head::BuiltIn(trait_id) if self.is_drop(trait_id) => {
                let copy = Question::CopyWitness(self.types.child(ty, 0));
                return Step::Call(copy, Waiting::LibraryDrop(writing, ty));
            }
            Head::BuiltIn(_) => return write_witness(self, writing, ty),
            Head::Impl(id) if self.types.lang(LangItem::CloneForArray) == Some(id) => {
                if !holds_witness_by_parts(self, LangItem::Clone)
                    && let Some(array) = plainly_cloned(self, ty)
                {
                    let waiting = Waiting::CloneByCopying {
                        writing,
                        witness: ty,
                        array,
                    };
                    return Step::Call(Question::CopyWitness(array), waiting);
                }
            }
            Head::Impl(_) if copies_parts(self, ty) => return clone_parts(self, writing, ty),
            Head::Impl(_) => self.check_witness(writing.span, ty),
            _ => {}
        }
        self.write_plain(writing, ty)
    }

    /// Each witness by an impl comes here as it is written, whatever the body needs it for.
    pub fn check_witness(&mut self, span: Span, witness: Ty)
        requires known { HasTy self.old.types witness }
        ensures typed { Extends self.old.types self.new.types }
    {
        if !self.types.has_finite_types(witness) {
            self.report(span, Error::EndlessType);
        } else if let Some(mixing) = self.types.mixing_in(witness) {
            self.report(span, Error::Mixed(mixing));
        }
    }

    pub(super) fn write_plain(&mut self, outside: Writing, ty: Ty) -> Next
        requires known { HasTy self.old.types ty }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types Kind.written result
        }
    {
        if let Style::Numbered = outside.style {
            let root = self.plain_root(ty);
            return self.write_root(outside, root);
        }
        let binders = self.binders_inside(self.types.head(ty), outside.binders);
        self.write_parts(Parts {
            writing: Writing { binders, ..outside },
            top: Top::Inferred(ty),
            written: SmallVec::new(),
        })
    }

    #[inline(never)]
    pub fn write_root(&mut self, outside: Writing, mut root: Root) -> Next
        requires known { HasTys self.old.types root.parts }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types Kind.written result
        }
    {
        let binders = self.binders_inside(root.head, outside.binders);
        if let Style::Numbered = outside.style {
            // Inference ignores lifetimes, so only a closure's mean anything. It has no item yet.
            let is_closure = matches!(root.head, Head::Named(id) if self.types.find(id).is_none());
            root.lifetimes = self
                .memory
                .writer
                .numbered(root.lifetimes.as_slice(), binders, is_closure);
        }
        self.write_parts(Parts {
            writing: Writing { binders, ..outside },
            top: Top::Made(root),
            written: SmallVec::new(),
        })
    }

    #[inline(always)]
    fn write_parts(&mut self, mut it: Parts) -> Next
        requires known { HasTop self.old.types it.top }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types Kind.written result
        }
    {
        match self.next_question(&mut it) {
            Some(part) => Step::Call(part, Waiting::Parts(Box::new(it))),
            None => Step::Done(Answer::Written(self.finish_parts(&it))),
        }
    }

    pub fn add_part(&mut self, mut it: Box<Parts>, written: Ty) -> Next
        requires known { HasTop self.old.types it.top }
        ensures typed {
            Extends self.old.types self.new.types × Leads self.new.types Kind.written result
        }
    {
        it.written.push(written);
        match self.next_question(&mut it) {
            Some(part) => Step::Call(part, Waiting::Parts(it)),
            None => Step::Done(Answer::Written(self.finish_parts(&it))),
        }
    }

    /// Writes the parts up to one that raises a question.
    fn next_question(&mut self, it: &mut Parts) -> Option<Question>
        requires known { HasTop self.old.types it.old.top }
        ensures typed { Extends self.old.types self.new.types × HasTop self.new.types it.new.top }
        ensures asks {
            IfSome result (λ part. HasQuestion self.new.types part × (asks part ≡ Kind.written))
        }
    {
        while let Some(part) = self.unwritten(it) {
            let is_numbered = matches!(it.writing.style, Style::Numbered);
            if is_numbered && is_bare(&self.types, part) {
                it.written.push(
                    self.memory
                        .writer
                        .make_shape(self.types.head(part), &[], &[]),
                );
                continue;
            }
            if let Some(writing) = it.writing.of_parts()
                && (is_numbered || !self.is_always_erased(part))
            {
                return Some(Question::Part(writing, part));
            }
            let Some(done) = self.erased_at_once(it.writing.span, part) else {
                return Some(Question::Erased(it.writing.span, part));
            };
            it.written.push(done);
        }
        None
    }

    fn unwritten(&self, it: &Parts) -> Option<Ty>
        requires known { HasTop self.now.types it.now.top }
        ensures typed { HasAnyTy self.now.types result }
    {
        match &it.top {
            Top::Inferred(ty) => self.types.children(*ty).get(it.written.len()).copied(),
            Top::Made(root) => root.parts.as_slice().get(it.written.len()).copied(),
        }
    }

    fn finish_parts(&mut self, it: &Parts) -> Ty
        requires known { HasTop self.old.types it.now.top }
        ensures typed { Extends self.old.types self.new.types }
    {
        let (writer, parts) = (&mut self.memory.writer, it.written.as_slice());
        let Writing { style, binders, .. } = it.writing;
        match &it.top {
            Top::Inferred(ty) => writer.entry(
                style,
                binders,
                self.types.head(*ty),
                self.types.lifetimes(*ty),
                self.types.levels(*ty),
                parts,
            ),
            Top::Made(root) => writer.entry(
                style,
                binders,
                root.head,
                root.lifetimes.as_slice(),
                &[],
                parts,
            ),
        }
    }

    #[inline(always)]
    pub fn binders_inside(&mut self, head: Head, outside: u32) -> u32
        ensures typed { Extends self.old.types self.new.types }
    {
        if outside == u32::MAX {
            self.wrong_shape();
            return outside;
        }
        if head.binds_lifetimes() {
            outside + 1
        } else {
            outside
        }
    }

    #[inline(always)]
    fn plain_root(&self, ty: Ty) -> Root
        requires known { HasTy self.now.types ty }
        ensures typed { HasTys self.now.types result.parts }
    {
        Root {
            head: self.types.head(ty),
            lifetimes: SmallVec::from_slice(self.types.lifetimes(ty)),
            parts: self.children(ty),
        }
    }
}
