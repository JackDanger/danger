// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Type checks the text of one body.

ghost { from Rattle.typeck.specs.Closed use CanSolve, CanWord, IsFinished };
ghost { from RattleLemmas.Results use IfOk, OnOk };

use crate::error::{Error, Failure};
use crate::passes::Text;
use crate::passes::arguments::Number;
use crate::passes::made_up::Claim;
use crate::passes::stages::Typed as Ready;
use crate::scope::Scope;
use crate::scratch::Scratch;
use base::{Diagnostics, ItemId, Span};
use resolve::{BodyScope, Numbers};
use syntax::ParsedFile;
use traits::Solver;
use types::Scalar;

pub(super) type Typed = Result<(typeck::Closure, Diagnostics<typeck::Error>), Failure>;

pub(super) fn check_text(
    scope: &Scope,
    scratch: &mut Scratch,
    solver: &Solver<'_>,
    file: &ParsedFile,
    id: ItemId,
    text: Text<'_>,
    numbers: Numbers,
    reads: &mut Option<Vec<ItemId>>,
) -> Typed
    requires { CanSolve scope.now.definitions.items solver.now.inner scratch.old.inference.inner }
    ensures errors {
        IfOk result (λ it. CanWord scope.now.definitions.items id scratch.new.inference.inner it.1)
    }
    ensures solver {
        OnOk result
          (CanSolve scope.now.definitions.items solver.now.inner scratch.new.inference.inner)
    }
    ensures tree {
        IfOk result λ it.
          IsFinished scope.now.definitions.items scratch.new.inference.inner scratch.new.typeck.tree
            it.0
    }
{
    match &text {
        Text::Function(function, written) => {
            scratch.typeck.set_promoting(scratch.promoting_in(id));
            check_function(
                scope, scratch, solver, file, id, *function, *written, numbers, reads,
            )
        }
        Text::Value(value) => {
            scratch.typeck.set_promoting(scratch.promoting_in(id));
            check_value(scope, scratch, solver, file, id, *value, numbers, reads)
        }
        &Text::Number(
            Number {
                span,
                ty,
                within,
                ..
            },
        ) => {
            let Some(written) = file.file().input().part(span) else {
                return Err(Failure::at_item(id, Error::Resolve(resolve::Error::Internal)));
            };
            let (braced, start) = (
                written.surrounded("{(", ")}"),
                span.start().saturating_sub(2),
            );
            check_number(
                scope,
                scratch,
                solver,
                file,
                id,
                braced.input(),
                start,
                ty,
                within,
                numbers,
                reads,
            )
        }
    }
}

fn check_function(
    scope: &Scope,
    scratch: &mut Scratch,
    solver: &Solver<'_>,
    file: &ParsedFile,
    id: ItemId,
    function: syntax::Function<'_>,
    written: Option<syntax::BodyText<'_>>,
    numbers: Numbers,
    reads: &mut Option<Vec<ItemId>>,
) -> Typed
    requires { CanSolve scope.now.definitions.items solver.now.inner scratch.old.inference.inner }
    ensures errors {
        IfOk result (λ it. CanWord scope.now.definitions.items id scratch.new.inference.inner it.1)
    }
    ensures solver {
        OnOk result
          (CanSolve scope.now.definitions.items solver.now.inner scratch.new.inference.inner)
    }
    ensures tree {
        IfOk result λ it.
          IsFinished scope.now.definitions.items scratch.new.inference.inner scratch.new.typeck.tree
            it.0
    }
{
    let (inference, typed) = (&mut scratch.inference, &mut scratch.typeck);
    let Some(mut names) = BodyScope::new(&scope.definitions, id, &mut inference.inner) else {
        return Err(Failure::at_item(id, Error::Resolve(resolve::Error::Internal)));
    };
    names.lend_numbers(numbers);

    let body = parsed_body(id, written, &mut scratch.syntax)?;
    if body.has_calls() {
        body.recycle(&mut scratch.syntax);
        return Err(Failure::at_item(id, Error::Unexpanded));
    }

    lend_reads(&mut names, reads);
    let checked = typeck::check(
        names,
        solver,
        inference,
        typed,
        file.file().input(),
        function,
        body.block(),
    );
    body.recycle(&mut scratch.syntax);
    Ok(checked)
}

/// A missing one is empty.
fn parsed_body<'a>(
    id: ItemId,
    written: Option<syntax::BodyText<'a>>,
    scratch: &mut syntax::Scratch,
) -> Result<syntax::Body<'a>, Failure> {
    let (start, parsed) = match written {
        Some(text) => (text.span().start(), syntax::parse_body_text(text, scratch)),
        None => (0, syntax::parse_body("{}")),
    };
    parsed.map_err(|(span, error)| syntax_failure(id, start, span, error))
}

fn check_value(
    scope: &Scope,
    scratch: &mut Scratch,
    solver: &Solver<'_>,
    file: &ParsedFile,
    id: ItemId,
    value: syntax::Expr<'_>,
    numbers: Numbers,
    reads: &mut Option<Vec<ItemId>>,
) -> Typed
    requires { CanSolve scope.now.definitions.items solver.now.inner scratch.old.inference.inner }
    ensures errors {
        IfOk result (λ it. CanWord scope.now.definitions.items id scratch.new.inference.inner it.1)
    }
    ensures solver {
        OnOk result
          (CanSolve scope.now.definitions.items solver.now.inner scratch.new.inference.inner)
    }
    ensures tree {
        IfOk result λ it.
          IsFinished scope.now.definitions.items scratch.new.inference.inner scratch.new.typeck.tree
            it.0
    }
{
    let (inference, typed) = (&mut scratch.inference, &mut scratch.typeck);
    let Some(mut names) = BodyScope::new(&scope.definitions, id, &mut inference.inner) else {
        return Err(Failure::at_item(id, Error::Resolve(resolve::Error::Internal)));
    };
    names.lend_numbers(numbers);

    lend_reads(&mut names, reads);
    Ok(typeck::check_value(names, solver, inference, typed, file.file().input(), value))
}

/// `braced` is the number's text as a body, which would begin at `start`.
pub(super) fn check_number(
    scope: &Scope,
    scratch: &mut Scratch,
    solver: &Solver<'_>,
    file: &ParsedFile,
    id: ItemId,
    braced: syntax::Input<'_>,
    start: u32,
    ty: Scalar,
    within: Option<ItemId>,
    numbers: Numbers,
    reads: &mut Option<Vec<ItemId>>,
) -> Typed
    requires { CanSolve scope.now.definitions.items solver.now.inner scratch.old.inference.inner }
    ensures errors {
        IfOk result (λ it. CanWord scope.now.definitions.items id scratch.new.inference.inner it.1)
    }
    ensures solver {
        OnOk result
          (CanSolve scope.now.definitions.items solver.now.inner scratch.new.inference.inner)
    }
    ensures tree {
        IfOk result λ it.
          IsFinished scope.now.definitions.items scratch.new.inference.inner scratch.new.typeck.tree
            it.0
    }
{
    let (inference, typed) = (&mut scratch.inference, &mut scratch.typeck);
    let Some(mut names) = BodyScope::new(&scope.definitions, id, &mut inference.inner) else {
        return Err(Failure::at_item(id, Error::Resolve(resolve::Error::Internal)));
    };
    names.lend_numbers(numbers);

    let body = syntax::parse_body_input(braced, &mut scratch.syntax).map_err(|(
        span,
        error,
    )| syntax_failure(id, start, span, error))?;
    lend_reads(&mut names, reads);
    names.start_number(within);
    let checked = typeck::check_number(
        names,
        solver,
        inference,
        typed,
        file.file().input(),
        start,
        body.block(),
        ty,
    );
    body.recycle(&mut scratch.syntax);
    Ok(checked)
}

fn syntax_failure(id: ItemId, start: u32, span: Span, error: syntax::Error) -> Failure {
    Failure::new(
        id,
        Span::new(start.saturating_add(span.start()), span.len()),
        Error::Syntax(error),
    )
}

fn lend_reads(names: &mut BodyScope<'_>, reads: &mut Option<Vec<ItemId>>)
    ensures { names.new ≡ names.old }
{
    if let Some(list) = reads.take() {
        names.record_reads(list);
    }
}
