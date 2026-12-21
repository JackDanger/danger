// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The terms that may lead to exposed callees.

ghost { from Rattle.specializer.specs.Inside use IsSmall };
ghost { from Rattle.specializer.specs.Internal.Homes use HasSmallLeaf, IsLegible, IsListed };
ghost { from Rattle.specializer.specs.Internal.Ids use AreBelow, AreQuestions, IsHead, IsQuestion };
ghost { from Rattle.specializer.specs.Internal.Results use CanAsk, IsInstance, MentionsTerms };
ghost { from Rattle.specializer.specs.Internal.Tables use instruction_of };
ghost { from Rattle.specializer.types use code-Op as Kind };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleSpecializer.Code use slice };

use crate::code::{Code, Instruction, Op, Store};
use crate::lender::Lender;
use crate::pack::homes::{leaf_of, show_sizes};
use crate::policy::exposed::statics::Statics;
use crate::terms::{Node, TermId, Terms};
use base::ItemId;
use mir::{Function, FunctionRef, Rvalue, Statement, Ty};

/// A term whose value is a callee or a witness. Its arguments may be open.
#[derive(Drop)]
pub(crate) struct Question {
    pub(crate) head: Head,
    pub(crate) arguments: Vec<TermId>,
    pub(crate) origin: Origin,
}

#[derive(Clone, Copy)]
pub(crate) enum Head {
    Witness(TermId),
    Function(ItemId),
    Method(u32),
    Part(u32),
    /// What it points to raises the questions.
    Static(ItemId),
}

#[derive(Clone, Copy)]
pub(crate) struct Origin {
    /// The instance whose code raises the question.
    pub(crate) instance: TermId,
    /// How many exposed callees lie between the buyer and that instance.
    pub(crate) generation: u32,
    /// For a member of a witness, how deep the arguments of the witnesses that it leads to may nest.
    pub(crate) deepest: Option<u16>,
    pub(crate) is_last_try: bool,
}

/// What a witness has, and how deep its arguments nest.
#[derive(Clone, Copy)]
pub(crate) struct Members {
    pub(crate) parts: u32,
    pub(crate) methods: u32,
    pub(crate) depth: u16,
}

#[never_panics]
pub(super) fn raised_by(
    store: &Store<'_>,
    code: &Code,
    origin: Origin,
    statics: &mut Statics,
    lender: &Lender<'_, '_, '_>,
) -> Vec<Question>
    requires { IsSmall store.now → IsLegible store.now code.now }
    ensures {
        (terms : ℕ)
        → CanAsk store.now code.now terms × (origin.instance < terms)
        → AreQuestions result terms
    }
{
    show_sizes(store);
    let mut questions = Vec::new();
    for position in 0..code.instructions.len {
        if let Some(question) = question_at(store, code, position, origin)
            && statics.is_worth_asking(lender, question.head)
        {
            questions.push(question);
        }
    }
    questions
}

#[inline]
#[never_panics]
fn question_at(store: &Store<'_>, code: &Code, position: u32, origin: Origin) -> Option<Question>
    requires { IsLegible store.now code.now × (position < code.now.instructions.len) }
    ensures {
        (terms : ℕ)
        → CanAsk store.now code.now terms × (origin.instance < terms)
        → IfSome result (IsQuestion terms)
    }
{
    let row = store.instructions.later(code.instructions.start, position);
    if matches!(row.op, Op::Other) & (row.b == 0) {
        question_of(store, row, origin)
    } else {
        None
    }
}

/// The row has no operands, so its list is all terms.
#[never_panics]
fn question_of(store: &Store<'_>, row: Instruction, origin: Origin) -> Option<Question>
    requires { HasSmallLeaf store.now row × (row.op ≡ Kind.Other) × (row.b ≡ 0) }
    ensures {
        (terms : ℕ)
        → MentionsTerms store.now terms (instruction_of row) × (origin.instance < terms)
        → IfSome result (IsQuestion terms)
    }
{
    let other = leaf_of(store, row);
    let arguments = terms_from(store, row.a, other.term_count);
    let Some(statement) = other.statement.clone().next() else {
        unreachable!()
    };
    let head = head_of(&statement, &arguments)?;
    Some(Question {
        head,
        arguments,
        origin,
    })
}

#[never_panics]
fn head_of(statement: &Statement<'_>, arguments: &[TermId]) -> Option<Head>
    ensures { (terms : ℕ) → AreBelow arguments.now terms → IfSome result (IsHead terms) }
{
    let Statement::Assign(_, rvalue) = statement else {
        return None;
    };
    if let Rvalue::StaticPointer(id) = rvalue {
        return Some(Head::Static(*id));
    }
    let first = *arguments.first()?;
    match rvalue {
        Rvalue::TablePointer(_) => Some(Head::Witness(first)),
        Rvalue::FunctionPointer(FunctionRef::Function(id, _)) => Some(Head::Function(*id)),
        Rvalue::FunctionPointer(FunctionRef::Method(_, _, index, _)) => Some(Head::Method(*index)),
        _ => None,
    }
}

#[never_panics]
fn terms_from(store: &Store<'_>, start: u32, count: u32) -> Vec<TermId>
    requires { IsListed store.now start count }
    ensures {
        (terms : ℕ)
        → AreBelow (slice store.now.lists start count) terms
        → AreBelow result terms
    }
{
    let mut terms = Vec::new();
    for index in 0..count {
        terms.push(store.lists.later(start, index));
    }
    terms
}

/// It has to be generic, and not a method that lacks arguments of its own.
#[never_panics]
pub(super) fn is_worth_a_copy(
    terms: &Terms<'_>,
    lender: &Lender<'_, '_, '_>,
    question: &Question,
    callee: TermId,
) -> bool
    requires { IsInstance terms.now callee }
{
    let node = terms.known(callee);
    let Some(function) = function_of(terms, lender, node) else {
        return false;
    };
    (node.arguments.len > 0)
        & (function.generics.parameter_count == node.arguments.len)
        & is_shallow(lender, node)
        & !is_adapter(terms, question, callee, &function)
}

/// Making a descriptor that nests too deeply would stop the program before `main`.
#[never_panics]
fn is_shallow(lender: &Lender<'_, '_, '_>, callee: Node) -> bool {
    callee.depth as u32 <= layout::Items::limits(lender).max_type_depth()
}

#[never_panics]
fn function_of<'a>(
    terms: &Terms<'_>,
    lender: &Lender<'_, '_, 'a>,
    node: Node,
) -> Option<Function<'a>>
    requires { node.payload < length terms.now.items }
{
    let body = lender.function(terms.items.item(node.payload))?.body?;
    Some(body.get())
}

/// A trait's own method that takes `self` by value, such as an iterator's `rev`, is rarely called on a `dyn`.
#[never_panics]
fn is_adapter(
    terms: &Terms<'_>,
    question: &Question,
    callee: TermId,
    function: &Function<'_>,
) -> bool
    requires { callee < length terms.now.nodes }
{
    let Some(witness) = question.arguments.first() else {
        return false;
    };
    let count = function.generics.parameter_count;
    question.origin.deepest.is_some()
        & has_argument(terms, callee, *witness)
        & matches!(function.parameters.clone().next(), Some(Ty::Term(it)) if it < count)
}

#[never_panics]
fn has_argument(terms: &Terms<'_>, term: TermId, argument: TermId) -> bool
    requires { term < length terms.now.nodes }
{
    for index in 0..terms.known(term).arguments.len {
        if terms.known_argument(term, index) == argument {
            return true;
        }
    }
    false
}
