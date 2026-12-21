// Modified by Anthropic, 2026-12-14

//! `async` blocks, `async` closures and `await`.

ghost { from Rattle.typeck.specs.Forms use Continues, HasOpenFuture };
ghost {
  from Rattle.typeck.specs.Ids use Builds, Column, Grows, HasAnyTy, HasExpr, HasFrame, HasRun, HasTy
};
ghost { from RattleLemmas.Quantifiers use All };

use super::{Enclosing, OpenClosure};
use crate::checker::Checker;
use crate::checker::steps::{Rest, Step, done};
use crate::context::Frame;
use crate::tree::count;
use crate::{Closure, Error, Expr, ExprKind, Feature, Maker, PatternKind, Run, Statement};
use base::{SmallVec, Span};
use syntax::{Block, Parameter};
use traits::Implements;
use types::{Head, LangItem, Ty, Variance};

/// An `async` block, or the future that an `async` closure makes, apart from its body.
#[derive(Clone, Copy)]
pub(crate) struct OpenFuture {
    span: Span,
    is_move: bool,
    maker: Maker,
    output: Ty,
    written_output: Option<Ty>,
    /// The statements that take a closure's arguments.
    bindings: Run,
}

impl<'src> Checker<'src> {
    pub(crate) fn async_block(&mut self, span: Span, is_move: bool, block: Block<'src>) -> Step
        ensures { Continues self.old.cx self.new.cx result }
    {
        let output = self.fresh();
        let begun = OpenFuture {
            span,
            is_move,
            maker: Maker::Any,
            output,
            written_output: None,
            bindings: self.cx.add_statements(&[]),
        };
        let outer = self.enter_body(self.new_frame(output, true));
        self.coerced_block(block, output, Rest::AsyncBody(begun, outer))
    }

    /// It is a closure whose body is an `async` block, which takes the arguments and matches them.
    pub(crate) fn async_closure(
        &mut self,
        span: Span,
        inner: syntax::Expr<'src>,
        expected: Option<Ty>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let syntax::ExprKind::Closure(source) = inner.kind() else {
            self.cx.note_flaw();
            return done(self.stand_in(span));
        };
        if source.clauses().len() > 0 {
            return done(self.reject(span, Error::Unsupported(Feature::AsyncClosureClause)));
        }

        let expectation = self.expectation_of_closure(span, expected);
        let (kind, mut binds, known_result) = match expectation {
            Some(it) => (Some(it.kind), it.binds, it.result),
            None => (None, 0, None),
        };
        let (types, typed) = self.parameter_types(
            source.parameters(),
            expectation,
            kind.is_none(),
            &mut binds,
        );
        let result = match known_result {
            Some(ty) => ty,
            None => self.fresh(),
        };

        let outer = self.enter_body(self.new_frame(result, false));
        let (parameters, arguments) = self.unnamed_parameters(span, types.as_slice());
        let closure = OpenClosure {
            span: self.at(inner.span()),
            is_move: source.is_move(),
            kind,
            binds,
            parameters,
            types: self.cx.add_types(types.as_slice()),
            result,
            written_result: None,
            is_kept_as_dyn: false,
        };
        self.wait_for(result, Rest::ClosureBody(closure, outer));

        let output = self.fresh();
        let written_output = self.annotate(source.result(), output);
        let around = self.enter_body(Frame {
            written_result: written_output,
            ..self.new_frame(output, true)
        });
        let begun = OpenFuture {
            span,
            is_move: source.is_move(),
            maker: if kind == Some(LangItem::FnOnce) {
                Maker::OnceClosure
            } else {
                Maker::Closure
            },
            output,
            written_output,
            bindings: self.take_arguments(span, typed.as_slice(), arguments.as_slice()),
        };
        self.coerced(source.body(), output, Rest::AsyncBody(begun, around))
    }

    /// All of an argument lives until the future ends, so what a pattern leaves of it gets a variable too.
    fn take_arguments(
        &mut self,
        span: Span,
        typed: &[(Parameter<'src>, Ty, Option<Ty>)],
        arguments: &[Expr],
    ) -> Run
        requires {
            All (λ it. HasTy self.old.cx it.1 × HasAnyTy self.old.cx it.2) typed.now
            × All (HasExpr self.old.cx) arguments.now
        }
        ensures { Grows self.old.cx self.new.cx × HasRun self.new.cx Column.statements result }
    {
        let (first_name, mut statements) = (self.cx.names().len(), SmallVec::new());
        for index in 0..typed.len().min(arguments.len()) {
            let ((source, ty, written), mut value) = (typed[index], arguments[index]);
            let pattern = self.parameter(source, ty, first_name);
            if let Some(annotated) = written {
                self.cx
                    .set_written_type(pattern, Variance::Invariant, annotated);
            }
            if !matches!(
                self.cx.pattern_kind(pattern),
                PatternKind::Binding(_, None, None)
            ) {
                let (whole, held) = self.unnamed(span, ty, true);
                statements.push(Statement::Let {
                    pattern: whole,
                    written: None,
                    value: Some(value),
                    otherwise: None,
                });
                value = held;
            }
            statements.push(Statement::Let {
                pattern,
                written: None,
                value: Some(value),
                otherwise: None,
            });
        }
        self.cx.add_statements(statements.as_slice())
    }

    pub(crate) fn async_after_body(
        &mut self,
        begun: OpenFuture,
        outer: Enclosing,
        value: Expr,
    ) -> Expr
        requires {
            HasOpenFuture self.old.cx begun
            × HasFrame self.old.cx outer.frame
            × HasExpr self.old.cx value
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let mut body = value;
        if let Some(written) = begun.written_output {
            body = self.with_lifetimes_of(body, written);
        }
        if begun.maker != Maker::Any {
            let block = ExprKind::Block(begun.bindings, self.ending_temporaries(body));
            body = self.cx.add(block, self.cx.ty(body), self.cx.span(body));
        }
        self.leave_body(outer);

        let (number, output) = (count(self.cx.closures()), begun.output);
        let signature = self.function_of(0, &[], output);
        let captures = self.cx.make(Head::Closure(number), &[], &[signature]);
        let future = self
            .cx
            .make(Head::AsyncBlock(number), &[], &[output, captures]);

        let (kind, parameters) = (Some(LangItem::FnOnce), self.cx.add_subpatterns(&[]));
        let closure = Closure::new(captures, begun.is_move, kind, parameters, body);
        let index = self.cx.add_closure(closure.made_by(begun.maker));
        self.cx.add(ExprKind::Closure(index), future, begun.span)
    }

    pub(crate) fn await_future(&mut self, span: Span, awaited: Expr) -> Expr
        requires { HasExpr self.old.cx awaited }
        ensures { Builds self.old.cx self.new.cx result }
    {
        if !self.cx.frame().is_async {
            return self.reject(span, Error::AwaitOutsideAsync);
        }
        let Some(trait_id) = self.cx.lang(LangItem::Future) else {
            return self.reject(span, Error::MissingLangItem);
        };

        let future = self.future_of(span, awaited);
        let witness = self.require_trait(span, trait_id, &[self.cx.ty(future)]);
        let output = self.output_of(span, trait_id, witness);
        self.solve();
        self.cx.add(ExprKind::Await(future, witness), output, span)
    }

    /// A future's own `into_future` does nothing, so it isn't called.
    fn future_of(&mut self, span: Span, awaited: Expr) -> Expr
        requires { HasExpr self.old.cx awaited }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let ty = self.cx.ty(awaited);
        if !matches!(
            self.head(ty),
            Head::Named(_) | Head::Parameter(_) | Head::Part(_) | Head::Reference(_)
        ) || self.probe_lang(LangItem::Future, ty) != Implements::No
            || self.probe_lang(LangItem::IntoFuture, ty) == Implements::No
        {
            return awaited;
        }
        self.call_trait(span, LangItem::IntoFuture, &[ty], &[awaited])
    }
}
