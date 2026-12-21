// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Hands each term to `Layouts` once, after its arguments.

ghost {
  from Rattle.specializer.specs.Internal.Terms.Handles use AreGathered, IsFormerOf, Remember
};
ghost {
  from Rattle.specializer.specs.Internal.Terms.Steps use
    CanWrite, CanWriteSpan, HasKind, Steps, Writes
};
ghost { from Rattle.specializer.specs.Internal.Terms.Table use IsHandle, IsSpan, graph_of, within };
ghost { from Rattle.specializer.types use terms-Kind as Kind };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Results use IfErr, IfOk };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

use crate::table::{Span, Table};
use crate::terms::output::first_arguments;
use crate::terms::{Kind, TermId, Terms, scalar_at};
use layout::{Concrete, Former};
use stack::Stack;

/// `None` if a declaration is missing.
#[never_panics]
pub(super) fn handle_for(terms: &mut Terms<'_>, term: TermId) -> Option<Concrete>
    requires { CanWrite terms.old term }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          IfSome result (IsHandle declarations (graph_of terms.new) terms.new.layouts term)
    }
    ensures writes { Writes terms.old terms.new }
{
    'tries: loop {
        match try_add(terms, term) {
            Ok(found) => return found,
            Err(missing) => add_all(terms, missing)?,
        }
    }
}

/// Adds these arguments in order, each after its own.
#[never_panics]
fn add_all(terms: &mut Terms<'_>, mut left: Span) -> Option<()>
    requires { CanWriteSpan terms.old left }
    ensures steps { Steps terms.old terms.new λ _. ⊤ }
    ensures writes { Writes terms.old terms.new }
{
    let mut outer = Stack::new();
    'arguments: loop {
        if left.len == 0 {
            let Some(waiting) = outer.pop() else {
                return Some(());
            };
            left = waiting;
            continue;
        }
        let next = terms.arguments.item(left.start);
        match try_add(terms, next) {
            Ok(found) => found?,
            Err(missing) => {
                outer.push(left);
                left = missing;
                continue;
            }
        };
        left = Span {
            start: left.start + 1,
            len: left.len - 1,
        };
    }
}

/// Fails with the arguments that have to be added first.
#[inline]
#[never_panics]
fn try_add(terms: &mut Terms<'_>, term: TermId) -> Result<Option<Concrete>, Span>
    requires { CanWrite terms.old term }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          IfOk result λ found.
            IfSome found (IsHandle declarations (graph_of terms.new) terms.new.layouts term)
    }
    ensures writes { Writes terms.old terms.new }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    if let Some(handle) = known(&terms.handles, term) {
        return Ok(Some(handle));
    }
    if let Kind::Scalar = terms.known(term).kind {
        return Ok(Some(add_scalar(terms, term)));
    }
    let former = former_of(terms, term)?;
    Ok(add(terms, term, former))
}

#[inline(always)]
#[never_panics]
fn known(handles: &Table<Option<Concrete>>, term: TermId) -> Option<Concrete>
    ensures { IfSome result λ it. get_elem__ handles.now term ≡ some (Some it) }
{
    match handles.find(term) {
        Some(found) => found,
        None => None,
    }
}

#[never_panics]
fn remember(handles: &mut Table<Option<Concrete>>, term: TermId, handle: Concrete)
    requires { term + 1 < 2 ^ 32 }
    ensures { Remember handles.old handles.new term handle }
{
    handles.grow(term + 1, None);
    handles.put(term, Some(handle));
}

#[never_panics]
fn add_scalar(terms: &mut Terms<'_>, term: TermId) -> Concrete
    requires value { CanWrite terms.old term }
    requires kind { HasKind (graph_of terms.old) term λ kind. kind ≡ Kind.Scalar }
    ensures steps {
        Steps terms.old terms.new
          λ declarations. IsHandle declarations (graph_of terms.new) terms.new.layouts term result
    }
    ensures writes { Writes terms.old terms.new }
{
    let handle = Concrete::scalar(scalar_at(term));
    remember(&mut terms.handles, term, handle);
    handle
}

#[never_panics]
fn add(terms: &mut Terms<'_>, term: TermId, former: Former) -> Option<Concrete>
    requires value { CanWrite terms.old term }
    requires former { IsFormerOf terms.old term former }
    ensures steps {
        Steps terms.old terms.new λ declarations.
          IfSome result (IsHandle declarations (graph_of terms.new) terms.new.layouts term)
    }
    ensures writes { Writes terms.old terms.new }
{
    let arguments = terms.gathered.as_slice();
    let Ok(handle) = terms.layouts.add(former, arguments, &mut terms.noted) else {
        return None;
    };
    remember(&mut terms.handles, term, handle);
    Some(handle)
}

/// The generic arguments go to `gathered`.
#[never_panics]
fn former_of(terms: &mut Terms<'_>, term: TermId) -> Result<Former, Span>
    requires value { CanWrite terms.old term }
    requires kind { HasKind (graph_of terms.old) term λ kind. ¬ (kind ≡ Kind.Scalar) }
    ensures steps { Steps terms.old terms.new λ _. ⊤ }
    ensures writes { Writes terms.old terms.new }
    ensures former { IfOk result (IsFormerOf terms.new term) }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    let node = terms.known(term);
    match node.kind {
        Kind::Const => Ok(Former::Const(terms.number(term))),
        Kind::Named | Kind::Impl => applied(terms, term),
        _ => wrapped(terms, term),
    }
}

#[never_panics]
fn applied(terms: &mut Terms<'_>, term: TermId) -> Result<Former, Span>
    requires value { CanWrite terms.old term }
    requires kind {
        HasKind (graph_of terms.old) term λ kind. (kind ≡ Kind.Named) ⊎ (kind ≡ Kind.Impl)
    }
    ensures steps { Steps terms.old terms.new λ _. ⊤ }
    ensures writes { Writes terms.old terms.new }
    ensures former { IfOk result (IsFormerOf terms.new term) }
    ensures missing { IfErr result (CanWriteSpan terms.new) }
{
    let node = terms.known(term);
    let (all, handles) = (&terms.arguments, &terms.handles);
    if !gather(all, node.arguments, handles, &mut terms.gathered) {
        return Err(first_arguments(terms, term, node.arguments.len));
    }
    let id = terms.items.item(node.payload);
    match node.kind {
        Kind::Named => Ok(Former::Instance(id)),
        _ => Ok(Former::Witness(id)),
    }
}

/// Says whether each of these terms has a handle.
#[never_panics]
fn gather(
    arguments: &Table<TermId>,
    span: Span,
    handles: &Table<Option<Concrete>>,
    out: &mut Table<Concrete>,
) -> bool
    requires { IsSpan span arguments.now }
    ensures { IsTrue result → AreGathered handles.now (within arguments.now span) out.new }
{
    out.clear();
    for index in 0..span.len {
        let Some(handle) = known(handles, arguments.item(span.at(index))) else {
            return false;
        };
        out.push(handle);
    }
    true
}

/// A type that holds its first argument.
#[never_panics]
fn wrapped(terms: &Terms<'_>, term: TermId) -> Result<Former, Span>
    requires value { CanWrite terms.now term }
    requires kind {
        HasKind
          (graph_of terms.now)
          term
          λ kind. (kind ≡ Kind.MaybeUninit) ⊎ ((kind ≡ Kind.Array) ⊎ (kind ≡ Kind.Simd))
    }
    ensures former { IfOk result (IsFormerOf terms.now term) }
    ensures missing { IfErr result (CanWriteSpan terms.now) }
{
    let kind = terms.known(term).kind;
    let Some(inner) = known(&terms.handles, terms.known_argument(term, 0)) else {
        return Err(first_arguments(terms, term, 1));
    };
    if let Kind::MaybeUninit = kind {
        return Ok(Former::MaybeUninit(inner));
    }
    let count = terms.number(terms.known_argument(term, 1));
    match kind {
        Kind::Array => Ok(Former::Array(inner, count)),
        _ => Ok(Former::Simd(inner, count)),
    }
}
