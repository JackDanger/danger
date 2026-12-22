// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Checking nested expressions without recursion.
//!
//! A form that needs one of its parts checked notes that part, and leaves the rest of its own
//! work in the context.

ghost { from Rattle.typeck.specs.Forms use Continues, HasRest };
ghost { from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyTy, HasExpr, HasOperand, HasTy };
ghost { from Rattle.typeck.types use checker-steps-Step as Step };
ghost { from RattleLemmas.Options use IfSome };

use super::Checker;
use super::calls::{Arguments, OpenCall, Site};
use super::closures::{Enclosing, OpenClosure, OpenFuture};
use super::control::{Arms, Branches, Entered, Join, Let, Matched, OpenBlock, OpenMatch};
use super::destructuring::Assignments;
use super::iteration::{Held, OpenRange, State};
use super::operators::{Applied, Cast, Operation};
use super::slices::{Operand, Unsized};
use super::structs::{Braced, Elements, OpenVariant};
use crate::context::Frame;
use crate::{Arm, BinaryOp, Expr, Label, Pattern, Run, Statement, UnaryOp};
use base::{ItemId, Span};
use resolve::Outside;
use std::marker::Model;
use syntax::{ArithmeticOp, Block, Ident, Path, Segment};
use types::{Access, Head, Ty};

type Source<'src> = syntax::Expr<'src>;

#[derive(Clone, Copy)]
pub(super) enum Step {
    /// The checker's next part has to be checked.
    Check,
    /// The same, where the context expects this type.
    CheckAs(Ty),
    /// The innermost form that waits can go on with this part.
    Done(Expr),
    /// The same, with a part that is an unsized place.
    DoneUnsized(Expr),
    /// No form waits, so this is the body.
    End(Expr),
}

/// Something to check.
#[derive(Clone, Copy)]
pub(super) enum Part<'src> {
    Expr(Source<'src>),
    Deref(Span, Unsized, Source<'src>),
    Index(Span, Unsized, Source<'src>, Source<'src>),
    Block(Block<'src>),
    /// Those of a block whose items are in scope.
    Statements(Block<'src>),
    /// `let pattern = value`, in a condition.
    Let(Span, syntax::Pattern<'src>, Source<'src>),
    /// `left && right`, in a condition.
    Chain(Span, Source<'src>, Source<'src>),
}

/// The part to check next. Contracts don't see it.
#[derive(Drop)]
pub(super) struct Next<'src> {
    part: Part<'src>,
}

impl<'src> Model for Next<'src> {
    ghost Value = { ⊤ };

    ghost Next = {
        λ part. tt
    };
}

impl<'src> Next<'src> {
    #[inline(always)]
    pub(super) fn new(part: Part<'src>) -> Self {
        Next { part }
    }

    #[inline(always)]
    fn part(&self) -> Part<'src> {
        self.part
    }
}

/// A form that waits for a part.
#[derive(Clone, Copy)]
pub(crate) struct Waiting<'src> {
    takes: Use,
    rest: Rest<'src>,
}

/// What happens to a part before its form goes on.
#[derive(Clone, Copy)]
struct Use {
    /// Whether what follows is unreachable if the part has the type `!`.
    may_diverge: bool,
    coercion: Option<Ty>,
}

/// What a form has left to do once the part is checked.
#[derive(Clone, Copy)]
pub(super) enum Rest<'src> {
    // Places and operators
    Pointer(Span, Unsized),
    IndexBase(Span, Unsized, Source<'src>),
    Index(Span, Unsized, Expr),
    FieldBase(Span, Ident<'src>),
    Borrowed(Span, syntax::Access),
    RawBorrowed { span: Span, is_mutable: bool },
    Unary(Span, UnaryOp),
    BinaryLeft(Span, BinaryOp, Source<'src>),
    OverloadedRight(Applied),
    PlainRight(Applied),
    LazyLeft {
        span: Span,
        is_and: bool,
        right: Source<'src>,
    },
    LazyRight {
        span: Span,
        is_and: bool,
        left: Expr,
        was_unreachable: bool,
    },
    ComparedLeft(Span, BinaryOp, Source<'src>),
    ComparedRight(Span, BinaryOp, Operand),
    AssignedPlace(Span, Option<ArithmeticOp>, Source<'src>),
    AssignedValue(Span, Expr),
    Destructured(Source<'src>),
    Leaf(Assignments<'src>, Span, Expr),
    Cast(Cast),

    // Calls and other bodies
    Callee(Site<'src>),
    /// It may pick a form of this item, which the function's path goes through.
    FirstArgument(Site<'src>, Path<'src>, ItemId),
    Receiver(Site<'src>, Source<'src>, Segment<'src>),
    Argument(Site<'src>, OpenCall, Ty),
    LateArgument(Site<'src>, OpenCall, Expr),
    OwnedArgument(Site<'src>, OpenCall, Access),
    ClosureBody(OpenClosure, Enclosing),
    AsyncBody(OpenFuture, Enclosing),
    Awaited(Span),

    // Values with fields
    NamedField(OpenVariant<'src>, Braced<'src>, u32),
    Base(OpenVariant<'src>),
    PositionalField(OpenVariant<'src>, Path<'src>, Arguments<'src>, u32),
    LateField(OpenVariant<'src>, Path<'src>, Arguments<'src>, usize),
    Element(Elements<'src>, u32),
    Repeated {
        span: Span,
        ty: Ty,
        element: Ty,
        length: Ty,
    },
    FirstBound(OpenRange, Option<Source<'src>>),
    SecondBound(OpenRange, Expr),

    // Blocks
    BlockWithItems {
        outside: Outside,
        hidden_count: usize,
    },
    Statement(OpenBlock<'src>),
    Tail(OpenBlock<'src>),
    LetPlace(OpenBlock<'src>, Let<'src>, Ty),
    LetBox(OpenBlock<'src>, Let<'src>, Ty),
    LetAnnotated(OpenBlock<'src>, Let<'src>, Ty),
    LetInferred(OpenBlock<'src>, Let<'src>),
    LetElse {
        block: OpenBlock<'src>,
        source: Let<'src>,
        subject: Matched,
        was_unreachable: bool,
    },
    UnsafeBlock { was_unsafe: bool },
    FinallyBody(Span, Block<'src>),
    FinallyCleanup(Span, Frame, Expr),
    ConstBlock(Span, Frame),

    // Branches
    Tested(Span, syntax::Pattern<'src>),
    ChainLeft(Span, Source<'src>),
    IfCondition {
        span: Span,
        body: Block<'src>,
        otherwise: Option<Source<'src>>,
        expected: Option<Ty>,
        outer_names: usize,
    },
    IfBody(Branches, Expr, Option<Source<'src>>),
    IfElse(Branches, Expr, Expr),
    Scrutinee(Span, Arms<'src>, Option<Ty>),
    Guard(Arms<'src>, OpenMatch, Pattern, Source<'src>),
    ArmBody(Arms<'src>, OpenMatch, Pattern, Option<Expr>),
    Tried(Span),

    // Loops and jumps
    LabeledBlock(Entered, Join),
    LoopBody(Entered, Join),
    WhileCondition(Entered, Block<'src>),
    WhileBody(Entered, Expr),
    ForItems(
        Span,
        Option<Ident<'src>>,
        syntax::Pattern<'src>,
        Block<'src>,
    ),
    ForBody(Entered, Held, Expr, Pattern),
    CountingBody {
        entered: Entered,
        state: State,
        test: Expr,
        statements: Run,
    },
    Break(Span, Label),
    Return(Span),
}

#[inline]
pub(super) fn done(expr: Expr) -> Step
    ensures { result ≡ Step.Done expr }
{
    Step::Done(expr)
}

impl<'src> Checker<'src> {
    // Whole bodies

    pub(super) fn check_expr(&mut self, source: Source<'src>, ty: Ty) -> Expr
        requires { HasTy self.old.cx ty }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let value = self.check_body(Part::Expr(source), ty);
        self.note_divergence(value);
        self.coerce(value, ty)
    }

    pub(super) fn check_block(&mut self, block: Block<'src>, ty: Ty) -> Expr
        requires { HasTy self.old.cx ty }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let value = self.check_body(Part::Block(block), ty);
        self.coerce(value, ty)
    }

    // Parts

    /// Checks a literal, a path or a path's field at once. Common forms try this first, for speed.
    #[inline]
    pub(super) fn leaf(&mut self, source: Source<'src>, expected: Option<Ty>) -> Option<Expr>
        requires { HasAnyTy self.old.cx expected }
        ensures { Grows self.old.cx self.new.cx × IfSome result (HasExpr self.new.cx) }
    {
        let span = self.at(source.span());
        let expr = match source.kind() {
            syntax::ExprKind::Literal(token) => self.literal(span, token, false, expected),
            syntax::ExprKind::Path(path) => self.expected_path(span, path, expected),
            syntax::ExprKind::Field { operand, name }
                if let syntax::ExprKind::Path(path) = operand.kind() => {
                let base = self.path(self.at(operand.span()), path);
                self.note_divergence(base);
                self.field(span, name, base)
            }
            _ => return None,
        };
        self.note_divergence(expr);
        Some(expr)
    }

    /// Queues `source` to be checked, and `rest` to go on with its value.
    /// `expected` is the type that the context expects. The value isn't coerced to it here.
    #[inline(always)]
    pub(super) fn expr(
        &mut self,
        source: Source<'src>,
        expected: Option<Ty>,
        rest: Rest<'src>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected × HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let takes = Use {
            may_diverge: true,
            coercion: None,
        };
        self.cx.push_waiting(Waiting { takes, rest });
        self.check_next(Part::Expr(source), expected)
    }

    /// It also coerces the value to `ty`.
    #[inline(always)]
    pub(super) fn coerced(&mut self, source: Source<'src>, ty: Ty, rest: Rest<'src>) -> Step
        requires { HasTy self.old.cx ty × HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let takes = Use {
            may_diverge: true,
            coercion: Some(ty),
        };
        self.cx.push_waiting(Waiting { takes, rest });
        self.check_next(Part::Expr(source), Some(ty))
    }

    /// What is left of a form that waits. The innermost is at depth 0.
    pub(super) fn waiting_rest(&self, depth: usize) -> Option<Rest<'src>> {
        Some(self.cx.waiting_at(depth)?.rest)
    }

    #[inline(always)]
    pub(super) fn block(
        &mut self,
        block: Block<'src>,
        expected: Option<Ty>,
        rest: Rest<'src>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected × HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        self.then(Part::Block(block), expected, rest)
    }

    #[inline(always)]
    pub(super) fn coerced_block(&mut self, block: Block<'src>, ty: Ty, rest: Rest<'src>) -> Step
        requires { HasTy self.old.cx ty × HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let takes = Use {
            may_diverge: false,
            coercion: Some(ty),
        };
        self.cx.push_waiting(Waiting { takes, rest });
        self.check_next(Part::Block(block), Some(ty))
    }

    /// For a form whose part is another form, which the caller starts next.
    pub(super) fn wait_for(&mut self, ty: Ty, rest: Rest<'src>)
        requires { HasTy self.old.cx ty × HasRest self.old.cx rest }
        ensures { self.new.cx ≡ self.old.cx }
    {
        let takes = Use {
            may_diverge: false,
            coercion: Some(ty),
        };
        self.cx.push_waiting(Waiting { takes, rest });
    }

    /// The part is taken as it is.
    #[inline(always)]
    pub(super) fn then(&mut self, part: Part<'src>, expected: Option<Ty>, rest: Rest<'src>) -> Step
        requires { HasAnyTy self.old.cx expected × HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let takes = Use {
            may_diverge: false,
            coercion: None,
        };
        self.cx.push_waiting(Waiting { takes, rest });
        self.check_next(part, expected)
    }

    /// For a part whose form waits already.
    #[inline(always)]
    pub(super) fn check_next(&mut self, part: Part<'src>, expected: Option<Ty>) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        self.next = Next::new(part);
        match expected {
            Some(ty) => Step::CheckAs(ty),
            None => Step::Check,
        }
    }

    // Taking the steps

    /// It goes on until no form waits, so none may be waiting when this is called.
    fn check_body(&mut self, body: Part<'src>, ty: Ty) -> Expr
        requires { HasTy self.old.cx ty }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let mut step = self.check_next(body, Some(ty));
        'steps: loop {
            step = match step {
                Step::Check => self.start_part(None),
                Step::CheckAs(expected) => self.start_part(Some(expected)),
                Step::Done(value) => self.go_on(Operand::sized(value)),
                Step::DoneUnsized(place) => self.go_on(Operand::not_sized(place)),
                Step::End(value) => return value,
            };
        }
    }

    #[inline]
    fn start_part(&mut self, expected: Option<Ty>) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        match self.next.part() {
            Part::Expr(source) => self.form(source, expected),
            Part::Deref(span, allowed, pointer) => self.expr(
                pointer,
                None,
                Rest::Pointer(span, allowed),
            ),
            Part::Index(span, allowed, base, index) => self.index(span, allowed, base, index),
            Part::Block(block) => self.start_block(block, expected),
            Part::Statements(block) => self.statements(block, expected),
            Part::Let(span, pattern, value) => self.scrutinee(value, Rest::Tested(span, pattern)),
            Part::Chain(span, left, right) => self.condition(left, Rest::ChainLeft(span, right)),
        }
    }

    /// The part as the innermost form takes it.
    #[inline]
    fn take_part(&mut self, part: Operand) -> Operand
        requires { HasOperand self.old.cx part }
        ensures { Grows self.old.cx self.new.cx × HasOperand self.new.cx result }
    {
        let Some(form) = self.cx.innermost_waiting() else {
            return part;
        };
        let takes = form.takes;
        if takes.may_diverge {
            self.note_divergence(part.expr);
        }
        match takes.coercion {
            Some(ty) => Operand::sized(self.coerce(part.expr, ty)),
            None => part,
        }
    }

    #[inline]
    fn note_divergence(&mut self, expr: Expr)
        requires { HasExpr self.old.cx expr }
        ensures { self.new.cx ≡ self.old.cx }
    {
        // Naming a place doesn't read it.
        if matches!(self.cx.head(self.cx.ty(expr)), Head::Never) && !self.cx.kind(expr).is_place() {
            self.is_unreachable = true;
        }
    }

    #[inline(never)]
    fn go_on(&mut self, part: Operand) -> Step
        requires { HasOperand self.old.cx part }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let value = self.take_part(part);
        let expr = value.expr;
        self.cx.pop_waiting();
        let Some(waiting) = self.cx.popped_waiting() else {
            return Step::End(expr);
        };
        match waiting.rest {
            Rest::Pointer(span, allowed) => {
                let place = self.dereference(span, expr);
                self.if_allowed(span, allowed, place)
            }
            Rest::IndexBase(span, allowed, index) => self.expr(
                index,
                None,
                Rest::Index(span, allowed, expr),
            ),
            Rest::Index(span, allowed, base) => {
                let place = self.element(span, base, expr);
                self.if_allowed(span, allowed, place)
            }
            Rest::FieldBase(span, name) => done(self.field(span, name, expr)),
            Rest::Borrowed(span, access) => done(self.borrow_after_place(span, access, value)),
            Rest::RawBorrowed { span, is_mutable } => done(self.raw_borrow(span, is_mutable, expr)),
            Rest::Unary(span, op) => done(self.unary_after_operand(span, op, expr)),
            Rest::BinaryLeft(span, op, right) => self.binary_after_left(span, op, right, expr),
            Rest::OverloadedRight(applied) => done(self.after_right(
                applied,
                Operation::ByTrait,
                expr,
            )),
            Rest::PlainRight(applied) => done(self.after_plain_right(applied, expr)),
            Rest::LazyLeft {
                span,
                is_and,
                right,
            } => self.lazy_after_left(span, is_and, right, expr),
            Rest::LazyRight {
                span,
                is_and,
                left,
                was_unreachable,
            } => done(self.lazy_after_right(span, is_and, left, was_unreachable, expr)),
            Rest::ComparedLeft(span, op, right) => self.compare_after_left(span, op, right, value),
            Rest::ComparedRight(span, op, left) => done(self.compare_after_right(
                span, op, left, value,
            )),
            Rest::AssignedPlace(span, op, source) => self.assign_after_place(
                span, op, source, expr,
            ),
            Rest::AssignedValue(span, place) => done(self.assign_after_value(span, place, expr)),
            Rest::Destructured(target) => self.destructure(target, expr),
            Rest::Leaf(left, span, variable) => self.after_leaf(left, span, variable, expr),
            Rest::Cast(cast) => done(self.cast_after_operand(cast, expr)),

            Rest::Callee(site) => self.call_value(site, expr),
            Rest::FirstArgument(site, path, origin) => self.call_in_form(
                site,
                path,
                origin,
                Some(expr),
            ),
            Rest::Receiver(site, source, method) => self.method_call(site, source, method, value),
            Rest::Argument(site, call, ty) => self.after_argument(site, call, ty, expr),
            Rest::LateArgument(site, call, placeholder) => self.after_late_argument(
                site,
                call,
                placeholder,
                expr,
            ),
            Rest::OwnedArgument(site, call, access) => self.after_owned_argument(
                site, call, access, expr,
            ),
            Rest::ClosureBody(closure, outer) => done(self.closure_after_body(
                closure, outer, expr,
            )),
            Rest::AsyncBody(future, outer) => done(self.async_after_body(future, outer, expr)),
            Rest::Awaited(span) => done(self.await_future(span, expr)),

            Rest::NamedField(whole, written, index) => self.after_named_field(
                whole,
                written,
                (index, expr),
            ),
            Rest::Base(whole) => done(self.update_after_base(whole, expr)),
            Rest::PositionalField(whole, path, written, index) => self.after_positional_field(
                whole,
                path,
                written,
                (index, expr),
            ),
            Rest::LateField(whole, path, written, position) => self.after_late_field(
                whole, path, written, position, expr,
            ),
            Rest::Element(whole, index) => self.after_element(whole, (index, expr)),
            Rest::Repeated {
                span,
                ty,
                element,
                length,
            } => done(self.repeat_after_value(span, ty, element, length, expr)),
            Rest::FirstBound(range, second) => self.range_after_first(range, second, expr),
            Rest::SecondBound(range, first) => done(self.range_after_second(range, first, expr)),

            Rest::BlockWithItems {
                outside,
                hidden_count,
            } => {
                self.leave_items(outside, hidden_count);
                done(expr)
            }
            Rest::Statement(block) => self.after_statement(block, Statement::Expr(expr)),
            Rest::Tail(block) => done(self.after_tail(block, expr)),
            Rest::LetPlace(block, source, ty) => self.let_after_place(block, source, ty, expr),
            Rest::LetBox(block, source, ty) => self.let_after_box(block, source, ty, expr),
            Rest::LetAnnotated(block, source, ty) => self.let_after_value(block, source, ty, value),
            Rest::LetInferred(block, source) => self.let_after_inferred(block, source, value),
            Rest::LetElse {
                block,
                source,
                subject,
                was_unreachable,
            } => self.let_after_else(block, source, subject, was_unreachable, expr),
            Rest::UnsafeBlock { was_unsafe } => {
                self.is_unsafe = was_unsafe;
                done(expr)
            }
            Rest::FinallyBody(span, cleanup) => self.finally_after_body(span, cleanup, expr),
            Rest::FinallyCleanup(span, outer, body) => done(self.finally_after_cleanup(
                span, outer, body, expr,
            )),
            Rest::ConstBlock(span, outer) => done(self.end_const_block(span, outer, expr)),

            Rest::Tested(span, pattern) => done(self.test_after_value(span, pattern, value)),
            Rest::ChainLeft(span, right) => self.chain_after_left(span, right, expr),
            Rest::IfCondition {
                span,
                body,
                otherwise,
                expected,
                outer_names,
            } => self.if_after_condition(span, body, otherwise, expected, outer_names, expr),
            Rest::IfBody(branches, condition, otherwise) => self.if_after_body(
                branches, condition, otherwise, expr,
            ),
            Rest::IfElse(branches, condition, on_true) => done(self.if_after_else(
                branches, condition, on_true, expr,
            )),
            Rest::Scrutinee(span, arms, expected) => self.match_after_scrutinee(
                span, arms, expected, value,
            ),
            Rest::Guard(arms, whole, pattern, body) => self.arm_body(
                arms,
                whole,
                pattern,
                Some(expr),
                body,
            ),
            Rest::ArmBody(arms, whole, pattern, guard) => self.after_arm(
                arms,
                whole,
                Arm::new(pattern, guard, expr),
            ),
            Rest::Tried(span) => done(self.question(span, expr)),

            Rest::LabeledBlock(entered, start) => done(self.after_labeled_block(
                entered, start, expr,
            )),
            Rest::LoopBody(entered, start) => done(self.loop_after_body(entered, start, expr)),
            Rest::WhileCondition(entered, body) => self.while_after_condition(entered, body, expr),
            Rest::WhileBody(entered, condition) => done(self.while_after_body(
                entered, condition, expr,
            )),
            Rest::ForItems(span, label, pattern, body) => self.for_loop(
                span, label, pattern, body, expr,
            ),
            Rest::ForBody(entered, iterator, next, on_some) => done(self.for_after_body(
                entered, iterator, next, on_some, expr,
            )),
            Rest::CountingBody {
                entered,
                state,
                test,
                statements,
            } => done(self.counting_after_body(entered, state, test, statements, expr)),
            Rest::Break(span, label) => done(self.break_with(span, label, expr)),
            Rest::Return(span) => done(self.return_checked(span, expr)),
        }
    }
}
