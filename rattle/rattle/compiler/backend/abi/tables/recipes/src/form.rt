// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A term, or what a slot holds, in the one form from which a graph's nodes are made.

ghost {
  from Rattle.recipes.specs.Graphs use
    ask_formula, formula, formula_of, named_formula, term_formula, wanted_operation, wanted_shape,
    wanted_subject
};
ghost { from Rattle.recipes.specs.Ranges use HasRange };
ghost { from Rattle.recipes.types use form-Shape as Shape };

use crate::graph::Operation;
use crate::slots::{Ask, Wanted};
use base::ItemId;
use mir::{List, Term, TermIndex, Ty};

#[derive(Clone, Copy)]
pub enum Shape {
    /// It is just its subject.
    Subject,
    /// It is a type with no parameters.
    Plain(ItemId),
    Node,
    /// The operation's one input is this number.
    Counted(u64),
    /// It is its subject, as the result of a step of its own.
    Copied,
}

#[derive(Drop)]
pub struct Form<'a> {
    pub shape: Shape,
    pub operation: Operation,
    pub subject: Ty,
    pub terms: List<'a, TermIndex>,
    pub path: &'a [(u32, u32)],
}

#[inline(always)]
pub fn form_of<'a>(term: &'a Term<'_>) -> Form<'a>
    ensures { (formula_of result ≡ term_formula term.now) × HasRange term.now }
{
    match term {
        Term::Type(ty) => unary(Shape::Subject, Operation::MaybeUninit, *ty),
        Term::FixedArray(ty, count) => unary(Shape::Counted(*count), Operation::Array, *ty),
        Term::FixedSimd(ty, count) => unary(Shape::Counted(*count as u64), Operation::Simd, *ty),
        Term::MaybeUninit(ty) => unary(Shape::Node, Operation::MaybeUninit, *ty),
        Term::Named(id, terms) => named(*id, terms.clone()),
        Term::Const(n) => unary(Shape::Node, Operation::Const(*n), Ty::Unit),
        Term::Array(ty, count) => applied(Operation::Array, Ty::Term(*ty), only(count)),
        Term::Simd(ty, count) => applied(Operation::Simd, Ty::Term(*ty), only(count)),
        Term::Impl(id, terms) => applied(Operation::Impl(*id), Ty::Unit, terms.clone()),
        Term::Part(witness, index) => unary(
            Shape::Node,
            Operation::Part(*index),
            Ty::Term(*witness),
        ),
        Term::Apply(witness, terms) => {
            applied(Operation::MoreArguments, Ty::Term(*witness), terms.clone())
        }
    }
}

/// With `is_free`, a term's own step fills the slot.
#[inline(always)]
pub fn form_for(ask: &Ask, is_free: bool) -> Form<'_>
    ensures { formula_of result ≡ ask_formula ask.now is_free }
{
    Form {
        shape: shape_for(ask.wanted, is_free),
        operation: operation_for(ask.wanted),
        subject: subject_for(ask.wanted),
        terms: List::new(ask.arguments.as_slice()),
        path: ask.path.as_slice(),
    }
}

fn shape_for(wanted: Wanted, is_free: bool) -> Shape
    ensures { result ≡ wanted_shape wanted is_free }
{
    match wanted {
        Wanted::Nothing => Shape::Subject,
        Wanted::Term(_) => if is_free {
            Shape::Subject
        } else {
            Shape::Copied
        },
        _ => Shape::Node,
    }
}

fn operation_for(wanted: Wanted) -> Operation
    ensures { result ≡ wanted_operation wanted }
{
    match wanted {
        Wanted::Nothing | Wanted::Term(_) => Operation::MaybeUninit,
        Wanted::Offset(_) => Operation::Offset,
        Wanted::Field(_) => Operation::Field,
        Wanted::Callee(id) => Operation::Function(id),
        Wanted::Method(_, index) => Operation::Method(index),
        Wanted::Vtable(_) => Operation::Vtable,
        Wanted::Constant(_, index) => Operation::Constant(index),
    }
}

fn subject_for(wanted: Wanted) -> Ty
    ensures { result ≡ wanted_subject wanted }
{
    match wanted {
        Wanted::Nothing | Wanted::Callee(_) => Ty::Unit,
        Wanted::Term(term) => Ty::Term(term),
        Wanted::Offset(term) => Ty::Term(term),
        Wanted::Field(term) => Ty::Term(term),
        Wanted::Method(term, _) => Ty::Term(term),
        Wanted::Vtable(term) => Ty::Term(term),
        Wanted::Constant(term, _) => Ty::Term(term),
    }
}

#[inline(always)]
fn unary<'a>(shape: Shape, operation: Operation, subject: Ty) -> Form<'a>
    ensures { formula_of result ≡ formula shape operation subject [] }
{
    with_terms(shape, operation, subject, List::empty())
}

#[inline(always)]
pub fn applied(operation: Operation, subject: Ty, terms: List<'_, TermIndex>) -> Form<'_>
    ensures { formula_of result ≡ formula Shape.Node operation subject terms }
{
    with_terms(Shape::Node, operation, subject, terms)
}

#[inline(always)]
fn named(id: ItemId, terms: List<'_, TermIndex>) -> Form<'_>
    ensures { formula_of result ≡ named_formula id terms }
{
    let shape = if terms.len() == 0 {
        Shape::Plain(id)
    } else {
        Shape::Node
    };
    with_terms(shape, Operation::Named(id), Ty::Unit, terms)
}

#[inline(always)]
fn with_terms(
    shape: Shape,
    operation: Operation,
    subject: Ty,
    terms: List<'_, TermIndex>,
) -> Form<'_>
    ensures { formula_of result ≡ formula shape operation subject terms }
{
    Form {
        shape,
        operation,
        subject,
        terms,
        path: &[],
    }
}

#[inline(always)]
fn only(term: &TermIndex) -> List<'_, TermIndex>
    ensures { result ≡ [ term.now ] }
{
    List::new(std::slice::from_ref(term))
}
