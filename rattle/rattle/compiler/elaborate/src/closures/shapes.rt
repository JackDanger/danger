// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! How a typed body names a closure and its impls.
//!
//! Those items don't exist yet, so these types are kept out of the inference, in a table of their own.

ghost { from Rattle.elaborate.specs.Internal.Asking use HasBounds, HasQuestion, Kind, Leads, asks };
ghost { from Rattle.elaborate.specs.Internal.Typing use Extends, HasCaptures, HasTy, HasTys };
ghost { from Rattle.elaborate.types use context-questions-Question as Question };

mod arguments;

use crate::closures::captures::Captures;
use crate::closures::{inferred, inherited_arguments};
use crate::context::Context;
use crate::context::questions::{Answer, Next, Question, Waiting};
use crate::writer::openings::bounds_of;
use crate::writer::{Root, Style, Writing};
use base::checked::to_u32;
use base::{ItemId, SmallVec, Span};
use stack::Step;
use types::{Head, Item, Lifetime, Parameter, Ty};
use walk::{Postorder, Preorder, Step as Visit};

/// A closure's types, as an impl sees them.
#[derive(Clone, Copy)]
pub(crate) struct Shape {
    pub(crate) closure: Ty,
    /// The tuple of arguments and the result, unless the trait is `Drop`.
    pub(crate) call: Option<(Ty, Ty)>,
    pub(crate) lifetime_count: u32,
}

/// The closure that a question is about.
#[derive(Clone, Copy)]
pub(crate) struct Subject {
    closure: Ty,
    body: Span,
    stops_at_unknowns: bool,
}

impl Subject {
    pub fn of(it: &Captures) -> Self
        ensures { result.closure ≡ it.now.closure }
    {
        Subject {
            closure: it.closure,
            body: it.body,
            stops_at_unknowns: it.stops_at_unknowns,
        }
    }
}

/// A closure whose lifetimes are being numbered, and the number that the outer shape resumes at.
#[derive(Clone, Copy)]
pub(crate) struct Numbering {
    closure: Ty,
    interrupted: u32,
}

/// The bounds of the `dyn`s whose hidden types a closure mentions.
pub(crate) type Bounds = Vec<(Span, Ty)>;

pub(crate) fn struct_root(cx: &mut Context<'_>, it: &Captures, lifetime_count: u32) -> Root
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result.parts }
{
    let lifetimes = own_lifetimes(cx.header(), lifetime_count);
    let mut parts = inherited_arguments(cx, it);
    parts.extend_from_slice(it.types().as_slice());
    Root {
        head: Head::Named(it.path.id()),
        lifetimes,
        parts,
    }
}

/// A closure has its function's witnesses, which fix each lifetime that their bounds mention.
fn own_lifetimes(function: &Item, count: u32) -> SmallVec<Lifetime> {
    let mut lifetimes = SmallVec::new();
    for index in 0..count {
        let own = Lifetime::Declared(index);
        let is_fixed = index < function.generics().lifetime_count() && is_in_a_bound(function, own);
        lifetimes.push(if is_fixed { own } else { Lifetime::Inferred });
    }
    lifetimes
}

fn is_in_a_bound(function: &Item, lifetime: Lifetime) -> bool {
    let (table, mut walk) = (function.table(), Preorder::empty());
    for parameter in function.generics().parameters() {
        if let Parameter::Witness(bound) = parameter {
            walk.push(*bound);
        }
    }
    while let Some(ty) = walk.next() {
        if !table.has(ty) || table.lifetimes_at(ty).contains(&lifetime) {
            return true;
        }
        walk.enter(table.children_at(ty));
    }
    false
}

pub(crate) fn struct_lifetimes(cx: &mut Context<'_>, it: &Captures) -> u32
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    match cx.memory.structs.get(it.closure) {
        Some(known) => known,
        None => cx.ask(Question::StructLifetimes(Subject::of(it))).count(),
    }
}

pub(crate) fn count_lifetimes(cx: &mut Context<'_>, it: Subject) -> Next
    requires known { HasTy cx.old.types it.closure }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.count result }
{
    if let Some(known) = cx.memory.structs.get(it.closure) {
        return Step::Done(Answer::Count(known));
    }
    let numbering = number_from(cx, it, cx.header().generics().lifetime_count());
    Step::Call(Question::Signature(it), Waiting::StructLifetimes(numbering))
}

pub(crate) fn remember_lifetimes(cx: &mut Context<'_>, it: Numbering) -> Next
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.count result }
{
    let count = cx.memory.writer.number_from(it.interrupted);
    cx.memory.structs.set(it.closure, count);
    Step::Done(Answer::Count(count))
}

pub(crate) fn impl_root(cx: &mut Context<'_>, it: &Captures, head: Head, shape: Shape) -> Root
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types × HasTys cx.new.types result.parts }
{
    let lifetimes = match head {
        Head::Named(_) => own_lifetimes(cx.header(), shape.lifetime_count),
        _ => inferred(shape.lifetime_count as usize),
    };
    Root {
        head,
        lifetimes,
        parts: inherited_arguments(cx, it),
    }
}

pub(crate) fn shape(cx: &mut Context<'_>, it: &Captures, trait_id: ItemId) -> Shape
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    match shape_question(cx, it, trait_id) {
        Question::CalledShape(_) => shape_as_called(cx, it),
        question => cx.ask(question).shape(),
    }
}

pub(crate) fn shape_as_called(cx: &mut Context<'_>, it: &Captures) -> Shape
    requires known { HasCaptures cx.old.types it.now }
    ensures typed { Extends cx.old.types cx.new.types }
{
    match cx.memory.called.get(it.closure) {
        Some(known) => known,
        None => cx.ask(Question::CalledShape(Subject::of(it))).shape(),
    }
}

pub(crate) fn shape_question(cx: &Context<'_>, it: &Captures, trait_id: ItemId) -> Question
    requires known { HasCaptures cx.now.types it.now }
    ensures typed { HasQuestion cx.now.types result × (asks result ≡ Kind.shape) }
{
    if cx.is_drop(trait_id) || cx.types.lang(types::LangItem::Clone) == Some(trait_id) {
        return Question::DroppedShape(Subject::of(it));
    }
    Question::CalledShape(Subject::of(it))
}

pub(crate) fn dropped_shape(cx: &mut Context<'_>, it: Subject) -> Next
    requires known { HasTy cx.old.types it.closure }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.shape result }
{
    if let Some(known) = cx.memory.dropped.get(it.closure) {
        return Step::Done(Answer::Shape(known));
    }
    let numbering = number_from(cx, it, 0);
    Step::Call(
        numbered(it.body, it.closure),
        Waiting::DroppedShape(numbering),
    )
}

pub(crate) fn remember_dropped(cx: &mut Context<'_>, it: Numbering, closure: Ty) -> Next
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.shape result }
{
    let shape = Shape {
        closure,
        call: None,
        lifetime_count: cx.memory.writer.number_from(it.interrupted),
    };
    cx.memory.dropped.set(it.closure, shape);
    Step::Done(Answer::Shape(shape))
}

pub(crate) fn called_shape(cx: &Context<'_>, it: Subject) -> Next
    requires known { HasTy cx.now.types it.closure }
    ensures typed { Leads cx.now.types Kind.shape result }
{
    match cx.memory.called.get(it.closure) {
        Some(known) => Step::Done(Answer::Shape(known)),
        None => Step::Call(Question::DroppedShape(it), Waiting::CalledShape(it)),
    }
}

pub(crate) fn number_call(cx: &mut Context<'_>, it: Subject, dropped: Shape) -> Next
    requires known { HasTy cx.old.types it.closure }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.shape result }
{
    let numbering = number_from(cx, it, cx.header().generics().lifetime_count());
    Step::Call(
        Question::Signature(it),
        Waiting::Signature(numbering, dropped),
    )
}

pub(crate) fn remember_called(
    cx: &mut Context<'_>,
    it: Numbering,
    dropped: Shape,
    signature: Ty,
) -> Next
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.shape result }
{
    cx.memory.writer.number_from(it.interrupted);
    let shape = with_call(cx, it.closure, dropped, signature);
    cx.memory.called.set(it.closure, shape);
    Step::Done(Answer::Shape(shape))
}

fn with_call(cx: &mut Context<'_>, closure: Ty, dropped: Shape, signature: Ty) -> Shape
    ensures typed { Extends cx.old.types cx.new.types }
{
    let (mut parts, mut next) = (Vec::new(), dropped.lifetime_count);
    for &part in cx.memory.writer.shape_root(signature).parts.as_slice() {
        parts.push(unbound(cx, part, dropped.lifetime_count, &mut next));
    }
    arguments::tie_to_future(cx, closure, dropped.lifetime_count, &mut parts);

    let Some((&result, parameters)) = parts.split_first() else {
        cx.wrong_shape();
        return dropped;
    };
    Shape {
        closure: dropped.closure,
        call: Some((cx.memory.writer.tuple_shape(parameters), result)),
        lifetime_count: next,
    }
}

/// Its lifetimes come after those of the `dyn`s whose hidden types the closure mentions.
pub(crate) fn numbered_signature(cx: &mut Context<'_>, subject: Subject) -> Next
    requires known { HasTy cx.old.types subject.closure }
    ensures typed { Extends cx.old.types cx.new.types × Leads cx.new.types Kind.written result }
{
    let mut bounds = Vec::new();
    for &opening in &cx.openings.taken_by(cx.types.head(subject.closure)) {
        for &bound in bounds_of(cx, opening).as_slice() {
            bounds.push((opening.call, bound));
        }
    }
    number_inherited(cx, subject, bounds, 0)
}

pub(crate) fn number_inherited(cx: &Context<'_>, it: Subject, bounds: Bounds, done: usize) -> Next
    requires known { HasTy cx.now.types it.closure × HasBounds cx.now.types bounds }
    ensures typed { Leads cx.now.types Kind.written result }
{
    if done >= bounds.len() {
        let writing = Writing::of_signature(it.body, it.stops_at_unknowns);
        return Step::Tail(Question::Part(writing, cx.types.child(it.closure, 0)));
    }
    let (span, bound) = bounds[done];
    Step::Call(
        numbered(span, bound),
        Waiting::Inherited(it, bounds, done + 1),
    )
}

fn number_from(cx: &mut Context<'_>, it: Subject, first: u32) -> Numbering
    ensures typed { Extends cx.old.types cx.new.types }
{
    Numbering {
        closure: it.closure,
        interrupted: cx.memory.writer.number_from(first),
    }
}

/// Asks for the shape of an inferred type, in which each free lifetime is the next parameter.
pub(crate) fn numbered(span: Span, ty: Ty) -> Question
    ensures { (writing : _) × (result ≡ Question.Part writing ty) }
{
    Question::Part(Writing::new(span, Style::Numbered), ty)
}

/// Makes the lifetimes that a signature binds into parameters, from `first` up to `end`.
pub(crate) fn unbound(cx: &mut Context<'_>, shape: Ty, first: u32, end: &mut u32) -> Ty
    ensures typed { Extends cx.old.types cx.new.types }
{
    let mut walk = Postorder::new((shape, 0));
    loop {
        match walk.step() {
            Visit::Enter((part, _)) if cx.memory.writer.is_bare_shape(part) => walk.finish(part),
            Visit::Enter((part, outside)) => {
                let root = cx.memory.writer.shape_root(part);
                let inside = cx.binders_inside(root.head, outside);
                walk.open_with((part, inside), root.parts.as_slice(), inside);
            }
            Visit::Leave((part, inside)) => {
                let root = cx.memory.writer.shape_root(part);
                let lifetimes = unbound_lifetimes(root.lifetimes.as_slice(), first, end, inside);
                let made = cx
                    .memory
                    .writer
                    .make_shape(root.head, lifetimes.as_slice(), walk.results());
                walk.finish(made);
            }
            Visit::Done => return walk.result(),
        }
    }
}

fn unbound_lifetimes(
    bound: &[Lifetime],
    first: u32,
    end: &mut u32,
    binders: u32,
) -> SmallVec<Lifetime> {
    let mut lifetimes = SmallVec::new();
    for &lifetime in bound {
        match lifetime {
            Lifetime::HigherRanked { depth, index } if depth == binders => {
                let position = first as usize + index as usize;
                lifetimes.push(Lifetime::Declared(to_u32(position)));
                *end = (*end).max(to_u32(position + 1));
            }
            _ => lifetimes.push(lifetime),
        }
    }
    lifetimes
}
