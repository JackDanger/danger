// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Writes closed terms back as MIR, numbered from zero.

ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.specializer.specs.Internal.Terms.Ids use AreBelow };
ghost {
  from Rattle.specializer.specs.Internal.Terms.Steps use
    CanWrite, CanWriteSpan, Clears, HasKind, HasOutput, IsCountedIfValue, IsWrittenType,
    KeepsOutput, Notes, OnlyOutput, Steps, Writes, WritesAs, applied_term
};
ghost { from Rattle.specializer.specs.Internal.Terms.Table use IsWritten, graph_of };
ghost { from Rattle.specializer.types use terms-Kind as Kind };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfErr, IfOk };
ghost { from native.List use get_elem? as slice_get };

use crate::table::{NONE, Span, Table};
use crate::terms::{Kind, TermId, Terms, scalar, scalar_at};
use base::ItemId;
use mir::{Generics, List, Term, TermBuf, TermIndex, Ty};
use stack::Stack;

#[derive(Drop)]
pub(crate) struct Output {
    terms: TermBuf,
    /// Where each term of the table has been written, or `NONE`.
    indices: Table<TermIndex>,
    written: Table<TermId>,
}

impl Output {
    #[never_panics]
    pub(crate) fn new() -> Self
        ensures { (result.terms ≡ []) × (result.indices ≡ []) × (result.written ≡ []) }
    {
        Output {
            terms: TermBuf::new(),
            indices: Table::new(),
            written: Table::new(),
        }
    }
}

#[never_panics]
pub(crate) fn clear_output(terms: &mut Terms<'_>)
    ensures steps { Steps terms.old terms.new λ declarations. HasOutput declarations terms.new }
    ensures only { OnlyOutput terms.old terms.new }
    ensures own { terms.new.own ≡ terms.old.own }
    ensures pending { terms.new.pending ≡ terms.old.pending }
{
    clear(&mut terms.output);
}

#[never_panics]
fn clear(output: &mut Output)
    requires { AreBelow output.old.written (length output.old.indices) }
    ensures clears { Clears output.old output.new }
    ensures empty { output.new.written ≡ [] }
{
    for index in 0..output.written.len() {
        let term = output.written.item(index);
        output.indices.put(term, NONE);
    }
    output.written.clear();
    output.terms.clear();
}

/// The terms that have been written since the output was cleared.
#[never_panics]
pub(crate) fn generics<'t>(terms: &'t Terms<'_>) -> Generics<'t>
    ensures { (result.parameter_count ≡ 0) × (result.terms ≡ terms.now.output.terms) }
{
    Generics {
        parameter_count: 0,
        terms: terms.output.terms.as_list(),
    }
}

#[inline]
#[never_panics]
pub(crate) fn write_type(terms: &mut Terms<'_>, ty: TermId) -> Ty
    requires { CanWrite terms.old ty }
    ensures steps {
        WritesAs terms.old terms.new ty λ declarations.
          IsWrittenType declarations (graph_of terms.new) terms.new.output ty (ty_of result)
    }
    ensures writes { Writes terms.old terms.new }
{
    match scalar(ty) {
        Some(found) => found,
        None => Ty::Term(write(terms, ty)),
    }
}

/// Writes a term after its arguments, unless it is already there. The indices only grow as terms
/// are written.
#[inline]
#[never_panics]
pub(crate) fn write(terms: &mut Terms<'_>, term: TermId) -> TermIndex
    requires { CanWrite terms.old term }
    ensures steps {
        WritesAs terms.old terms.new term
          λ declarations. IsWritten declarations (graph_of terms.new) terms.new.output term result
    }
    ensures writes { Writes terms.old terms.new }
{
    match written(terms, term) {
        Some(index) => index,
        None => write_whole(terms, term),
    }
}

#[never_panics]
fn write_whole(terms: &mut Terms<'_>, term: TermId) -> TermIndex
    requires { CanWrite terms.old term }
    ensures steps {
        WritesAs terms.old terms.new term
          λ declarations. IsWritten declarations (graph_of terms.new) terms.new.output term result
    }
    ensures writes { Writes terms.old terms.new }
{
    'tries: loop {
        match write_new(terms, term) {
            Ok(index) => return index,
            Err(missing) => write_all(terms, missing),
        }
    }
}

/// Writes these arguments in order, each after its own.
#[never_panics]
fn write_all(terms: &mut Terms<'_>, mut left: Span)
    requires { CanWriteSpan terms.old left }
    ensures steps { KeepsOutput terms.old terms.new }
    ensures writes { Writes terms.old terms.new }
{
    let mut outer = Stack::new();
    'arguments: loop {
        if left.len == 0 {
            let Some(waiting) = outer.pop() else {
                return;
            };
            left = waiting;
            continue;
        }
        let next = terms.arguments.item(left.start);
        if let Err(missing) = try_write(terms, next) {
            outer.push(left);
            left = missing;
            continue;
        }
        left = Span {
            start: left.start + 1,
            len: left.len - 1,
        };
    }
}

/// Fails with the arguments that have to be written first.
#[inline(always)]
#[never_panics]
fn try_write(terms: &mut Terms<'_>, term: TermId) -> Result<TermIndex, Span>
    requires { CanWrite terms.old term }
    ensures steps {
        WritesAs terms.old terms.new term λ declarations.
          IfOk result (IsWritten declarations (graph_of terms.new) terms.new.output term)
    }
    ensures writes { Writes terms.old terms.new }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    match written(terms, term) {
        Some(index) => Ok(index),
        None => write_new(terms, term),
    }
}

#[inline(always)]
#[never_panics]
fn written(terms: &Terms<'_>, term: TermId) -> Option<TermIndex>
    ensures {
        WritesAs terms.now terms.now term λ declarations.
          IfSome result (IsWritten declarations (graph_of terms.now) terms.now.output term)
    }
{
    match terms.output.indices.find(term) {
        Some(index) if index != NONE => Some(index),
        _ => None,
    }
}

#[inline]
#[never_panics]
fn written_type(terms: &Terms<'_>, ty: TermId) -> Option<Ty>
    ensures {
        WritesAs terms.now terms.now ty λ declarations.
          IfSome result
            λ it. IsWrittenType declarations (graph_of terms.now) terms.now.output ty (ty_of it)
    }
{
    match scalar(ty) {
        Some(found) => Some(found),
        None => Some(Ty::Term(written(terms, ty)?)),
    }
}

#[never_panics]
pub(super) fn first_arguments(terms: &Terms<'_>, term: TermId, len: u32) -> Span
    requires value { CanWrite terms.now term }
    requires arity {
        (node : _) × (slice_get terms.now.nodes term ≡ Some node) × (len ≤ node.arguments.len)
    }
    ensures { CanWriteSpan terms.now result }
{
    Span {
        start: terms.known(term).arguments.start,
        len,
    }
}

#[never_panics]
fn write_new(terms: &mut Terms<'_>, term: TermId) -> Result<TermIndex, Span>
    requires { CanWrite terms.old term }
    ensures steps {
        WritesAs terms.old terms.new term λ declarations.
          IfOk result (IsWritten declarations (graph_of terms.new) terms.new.output term)
    }
    ensures writes { Writes terms.old terms.new }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    let index = write_term(terms, term)?;
    note(&mut terms.output, term, index);
    Ok(index)
}

#[inline]
#[never_panics]
fn write_term(terms: &mut Terms<'_>, term: TermId) -> Result<TermIndex, Span>
    requires { CanWrite terms.old term }
    ensures steps {
        WritesAs terms.old terms.new term λ declarations.
          IfOk result (IsWritten declarations (graph_of terms.new) terms.new.output term)
    }
    ensures writes { Writes terms.old terms.new }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    let node = terms.known(term);
    match node.kind {
        Kind::Scalar => Ok(terms.output.terms.push(&Term::Type(scalar_at(term)))),
        Kind::Const => {
            let number = terms.number(term);
            Ok(terms.output.terms.push(&Term::Const(number)))
        }
        Kind::Named | Kind::Impl => write_applied(terms, term),
        Kind::MaybeUninit => {
            let inner = terms.known_argument(term, 0);
            let Some(inner) = written_type(terms, inner) else {
                return Err(first_arguments(terms, term, 1));
            };
            Ok(terms.output.terms.push(&Term::MaybeUninit(inner)))
        }
        Kind::Array | Kind::Simd => write_counted(terms, term),
        _ => unreachable!(),
    }
}

#[never_panics]
fn note(output: &mut Output, term: TermId, index: TermIndex)
    requires { term + 1 < 2 ^ 32 }
    ensures notes { Notes output.old output.new term index }
    ensures long {
        (length output.old.indices ≤ length output.new.indices) × (term < length output.new.indices)
    }
{
    output.indices.grow(term + 1, NONE);
    output.indices.put(term, index);
    output.written.push(term);
}

#[never_panics]
fn write_applied(terms: &mut Terms<'_>, term: TermId) -> Result<TermIndex, Span>
    requires value { CanWrite terms.old term }
    requires kind {
        HasKind (graph_of terms.old) term λ kind. (kind ≡ Kind.Named) ⊎ (kind ≡ Kind.Impl)
    }
    ensures steps {
        WritesAs terms.old terms.new term λ declarations.
          IfOk result (IsWritten declarations (graph_of terms.new) terms.new.output term)
    }
    ensures writes { Writes terms.old terms.new }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    let (node, start) = (terms.known(term), terms.pending.len());
    for index in 0..node.arguments.len {
        let argument = terms.arguments.item(node.arguments.at(index));
        let Some(found) = written(terms, argument) else {
            terms.pending.truncate(start);
            return Err(first_arguments(terms, term, node.arguments.len));
        };
        terms.pending.push(found);
    }
    let id = terms.items.item(node.payload);
    let index = push_applied(
        &mut terms.output.terms,
        node.kind,
        id,
        terms.pending.from(start),
    );
    terms.pending.truncate(start);
    Ok(index)
}

#[never_panics]
fn push_applied(out: &mut TermBuf, kind: Kind, id: ItemId, arguments: &[TermIndex]) -> TermIndex
    ensures position { result ≡ length out.old }
    ensures terms { out.new ≡ out.old ++ [ applied_term kind id arguments.now ] }
{
    if let Kind::Named = kind {
        return out.push(&Term::Named(id, List::new(arguments)));
    }
    out.push(&Term::Impl(id, List::new(arguments)))
}

#[never_panics]
fn write_counted(terms: &mut Terms<'_>, term: TermId) -> Result<TermIndex, Span>
    requires value { CanWrite terms.old term }
    requires kind { HasKind (graph_of terms.old) term IsCountedIfValue }
    requires arity {
        (node : _) × (slice_get terms.old.nodes term ≡ Some node) × (1 < node.arguments.len)
    }
    ensures steps {
        WritesAs terms.old terms.new term λ declarations.
          IfOk result (IsWritten declarations (graph_of terms.new) terms.new.output term)
    }
    ensures writes { Writes terms.old terms.new }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    let (kind, inner) = (terms.known(term).kind, terms.known_argument(term, 0));
    let counter = terms.known_argument(term, 1);
    let count = terms.number(counter);
    if kind != Kind::Array && count > u32::MAX as u64 {
        let (Some(lane), Some(lanes)) = (written(terms, inner), written(terms, counter)) else {
            return Err(first_arguments(terms, term, 2));
        };
        return Ok(terms.output.terms.push(&Term::Simd(lane, lanes)));
    }
    let Some(inner) = written_type(terms, inner) else {
        return Err(first_arguments(terms, term, 1));
    };
    if let Kind::Array = kind {
        return Ok(terms.output.terms.push(&Term::FixedArray(inner, count)));
    }
    Ok(
        terms
            .output
            .terms
            .push(&Term::FixedSimd(inner, count as u32)),
    )
}
