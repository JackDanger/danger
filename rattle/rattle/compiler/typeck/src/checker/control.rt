// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Blocks, branches, loops and jumps.

mod arms;
mod branches;
mod joins;
mod jumps;
mod lets;
mod loops;
mod question;

ghost { from Rattle.typeck.specs.Forms use Continues, HasOpenBlock };
ghost {
  from Rattle.typeck.specs.Ids use Builds, HasAnyTy, HasExpr, HasFrame, HasStatement, HasVariable
};

use super::Checker;
use super::slices::Operand;
use super::steps::{Part, Rest, Step, done};
use crate::context::Frame;
use crate::tree::Filling;
use crate::{Arm, Error, Expr, ExprKind, Label, Origin, PatternKind, Statement, Variable};
use base::{SmallVec, Span};
use resolve::Outside;
use syntax::{Block, List, StatementKind};
use types::Ty;

type Source<'src> = syntax::Expr<'src>;

pub(super) type Arms<'src> = List<'src, syntax::Arm<'src>>;

/// The type of a form that has several ways out.
#[derive(Clone, Copy)]
pub(super) struct Join {
    ty: Ty,
    is_reached: bool,
    /// Whether earlier ways out gave another type: a `&mut` for a `&`, or a `&String` for a `&str`.
    is_weakened: bool,
}

/// A block, some of whose statements have been checked.
#[derive(Clone, Copy)]
pub(super) struct OpenBlock<'src> {
    block: Block<'src>,
    expected: Option<Ty>,
    /// What was foreseen at its start, which may be its tail. Its statements can foresee others.
    becomes_dyn: Option<(Span, Ty)>,
    /// The index of the next statement to check.
    next: usize,
    statements: Filling,
    outer_names: usize,
    was_unreachable: bool,
    error_count: usize,
}

/// A `let` statement, apart from its value.
#[derive(Clone, Copy)]
pub(super) struct Let<'src> {
    pattern: syntax::Pattern<'src>,
    written: Option<Ty>,
    fallback: Option<Block<'src>>,
}

/// What the pattern of a `let` is matched against.
#[derive(Clone, Copy)]
pub(super) struct Matched {
    value: Option<Expr>,
    ty: Ty,
    is_unsized: bool,
}

/// An `if` or a `match`, between its branches.
#[derive(Clone, Copy)]
pub(super) struct Branches {
    span: Span,
    /// What each branch is told to expect.
    known: Option<Ty>,
    join: Join,
    outer_names: usize,
    was_unreachable: bool,
}

/// A `match`, some of whose arms have been checked.
#[derive(Clone, Copy)]
pub(super) struct OpenMatch {
    branches: Branches,
    scrutinee: Operand,
    next: usize,
    arms: Filling,
}

/// A loop or a labeled block, and how things stood at its start.
#[derive(Clone, Copy)]
pub(super) struct Entered {
    pub(super) span: Span,
    pub(super) label: Label,
    outer_names: usize,
    was_unreachable: bool,
}

impl<'src> Checker<'src> {
    pub(super) fn start_block(&mut self, block: Block<'src>, expected: Option<Ty>) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        if block.has_items() {
            self.block_with_items(block, expected)
        } else {
            self.statements(block, expected)
        }
    }

    #[cold]
    fn block_with_items(&mut self, block: Block<'src>, expected: Option<Ty>) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let outside = match self.cx.enter_block(block) {
            Ok(outside) => outside,
            Err(error) => {
                return done(self.reject(self.at(block.span()), Error::Unresolved(error)));
            }
        };
        let hidden_count = self.hidden.len();
        self.hide_variables();

        self.then(
            Part::Statements(block),
            expected,
            Rest::BlockWithItems {
                outside,
                hidden_count,
            },
        )
    }

    pub(super) fn leave_items(&mut self, outside: Outside, hidden_count: usize)
        ensures { self.new.cx ≡ self.old.cx }
    {
        self.hidden.truncate(hidden_count);
        self.cx.leave_block(outside);
    }

    /// A block's items hide the variables from outside it.
    fn hide_variables(&mut self)
        ensures { self.new.cx ≡ self.old.cx }
    {
        for &variable in SmallVec::from_slice(self.cx.names()).as_slice() {
            if let Some(name) = self.name_of(variable)
                && self.cx.hides_variable(name)
            {
                self.hidden.push(variable);
            }
        }
    }

    fn name_of(&self, variable: Variable) -> Option<&'src str>
        requires { HasVariable self.now.cx variable }
    {
        let span = self.cx.declaration(variable).name();
        let name = self.text.as_str().get(
            span.start() as usize..span.start() as usize + span.len() as usize,
        );
        if name.is_none() {
            self.cx.note_flaw();
        }
        name
    }

    pub(super) fn statements(&mut self, block: Block<'src>, expected: Option<Ty>) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let begun = OpenBlock {
            block,
            expected,
            becomes_dyn: self.cx.becomes_dyn(),
            next: 0,
            statements: Filling::new(block.statements().len()),
            outer_names: self.cx.names().len(),
            was_unreachable: self.is_unreachable,
            error_count: self.cx.error_count(),
        };
        self.is_unreachable = false;
        self.next_statement(begun)
    }

    fn next_statement(&mut self, mut begun: OpenBlock<'src>) -> Step
        requires { HasOpenBlock self.old.cx begun }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let written = begun.block.statements();
        for index in begun.next..written.len() {
            begun.next = index + 1;
            match written.element(index).kind() {
                StatementKind::Let {
                    pattern,
                    ty,
                    value,
                    otherwise,
                } => {
                    let source = self.annotated_let(pattern, ty, otherwise);
                    if let Some(initial) = value {
                        return self.let_value(begun, source, initial);
                    }
                    let statement = self.let_without_value(source);
                    begun.statements = self.cx.fill_statement(begun.statements, statement);
                }
                StatementKind::Item(_) => {}
                StatementKind::Expr {
                    value,
                    has_semicolon: true,
                } => return self.expr(value, None, Rest::Statement(begun)),
                StatementKind::Expr { value, .. } if index + 1 < written.len() => {
                    return self.coerced(value, self.cx.unit(), Rest::Statement(begun));
                }
                StatementKind::Expr { value, .. } => {
                    self.cx.set_becomes_dyn(begun.becomes_dyn);
                    return self.expr(value, begun.expected, Rest::Tail(begun));
                }
            }
        }
        done(self.block_without_tail(begun))
    }

    pub(super) fn after_statement(&mut self, begun: OpenBlock<'src>, statement: Statement) -> Step
        requires { HasOpenBlock self.old.cx begun × HasStatement self.old.cx statement }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let statements = self.cx.fill_statement(begun.statements, statement);
        self.next_statement(OpenBlock {
            statements,
            ..begun
        })
    }

    fn block_without_tail(&mut self, begun: OpenBlock<'src>) -> Expr
        requires { HasOpenBlock self.old.cx begun }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let span = self.at(begun.block.span());
        let value = if self.is_unreachable {
            self.cx.add(ExprKind::Unreachable, self.cx.never(), span)
        } else if self.cx.error_count() > begun.error_count {
            // A statement with an error may have been a jump.
            self.stand_in(span)
        } else {
            self.unit(span)
        };
        self.end_block(begun, value)
    }

    /// A block's value is coerced inside it, while its variables are alive.
    pub(super) fn after_tail(&mut self, begun: OpenBlock<'src>, tail: Expr) -> Expr
        requires { HasOpenBlock self.old.cx begun × HasExpr self.old.cx tail }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let value = match begun.expected {
            Some(ty) if !self.is_jump(tail) => self.coerce(tail, ty),
            _ => tail,
        };
        self.end_block(begun, value)
    }

    fn end_block(&mut self, begun: OpenBlock<'src>, value: Expr) -> Expr
        requires { HasOpenBlock self.old.cx begun × HasExpr self.old.cx value }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.cx.truncate_names(begun.outer_names);
        self.is_unreachable |= begun.was_unreachable;

        let kind = ExprKind::Block(begun.statements.run(), value);
        self.cx
            .add(kind, self.cx.ty(value), self.at(begun.block.span()))
    }

    /// For a body that goes in a made-up block or call. Before 2024 it becomes `match () { _ => body }`,
    /// so that its temporaries still end with it.
    pub(super) fn ending_temporaries(&mut self, body: Expr) -> Expr
        requires { HasExpr self.old.cx body }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if !self.cx.settings().late_temporaries {
            return body;
        }
        let (ty, span) = (self.cx.ty(body), self.cx.span(body));
        let nothing = self.unit(span);
        let anything = self.cx.add_pattern(PatternKind::Wild, self.cx.unit(), span);
        let arms = self.cx.add_arms(&[Arm::new(anything, None, body)]);
        let kind = ExprKind::Match(Origin::AsIs, nothing, arms);
        self.cx.add(kind, ty, span)
    }

    pub(super) fn unsafe_block(&mut self, block: Block<'src>, expected: Option<Ty>) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let was_unsafe = std::mem::replace(&mut self.is_unsafe, true);
        self.block(block, expected, Rest::UnsafeBlock { was_unsafe })
    }

    pub(super) fn finally_after_body(
        &mut self,
        span: Span,
        cleanup: Block<'src>,
        value: Expr,
    ) -> Step
        requires { HasExpr self.old.cx value }
        ensures { Continues self.old.cx self.new.cx result }
    {
        // Nothing jumps out of the cleanup.
        let outer = self.cx.frame();
        self.cx.set_frame(Frame {
            innermost: None,
            may_return: false,
            is_async: false,
            ..outer
        });
        self.coerced_block(
            cleanup,
            self.cx.unit(),
            Rest::FinallyCleanup(span, outer, value),
        )
    }

    pub(super) fn finally_after_cleanup(
        &mut self,
        span: Span,
        outer: Frame,
        value: Expr,
        last: Expr,
    ) -> Expr
        requires {
            HasFrame self.old.cx outer × HasExpr self.old.cx value × HasExpr self.old.cx last
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.cx.set_frame(outer);
        self.cx
            .add(ExprKind::Finally(value, last), self.cx.ty(value), span)
    }
}
