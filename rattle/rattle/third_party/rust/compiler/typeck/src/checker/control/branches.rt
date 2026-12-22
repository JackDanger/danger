// Modified by Anthropic, 2026-12-14

//! Conditions, `if` and `match`.

ghost { from Rattle.typeck.specs.Forms use Continues, HasBranches, HasOpenMatch, HasRest };
ghost {
  from Rattle.typeck.specs.Ids use Builds, Grows, HasAnyTy, HasArm, HasExpr, HasOperand, HasPattern
};
ghost { from RattleLemmas.Options use IfSome };

use super::{Arms, Branches, OpenMatch, Source};
use crate::checker::Checker;
use crate::checker::slices::Operand;
use crate::checker::steps::{Part, Rest, Step, done};
use crate::tree::Filling;
use crate::{Arm, Expr, ExprKind, Origin, Pattern};
use base::{SmallVec, Span};
use syntax::Block;
use types::Ty;

impl<'src> Checker<'src> {
    /// Its `let`s stay in scope.
    #[inline(always)]
    pub(crate) fn condition(&mut self, source: Source<'src>, rest: Rest<'src>) -> Step
        requires { HasRest self.old.cx rest }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let span = self.at(source.span());
        match source.kind() {
            syntax::ExprKind::Let { pattern, value } => self.then(
                Part::Let(span, pattern, value),
                None,
                rest,
            ),
            syntax::ExprKind::Binary {
                op: syntax::BinaryOp::And,
                left,
                right,
            } => self.then(Part::Chain(span, left, right), None, rest),
            _ => self.coerced(source, self.cx.boolean(), rest),
        }
    }

    pub(crate) fn test_after_value(
        &mut self,
        span: Span,
        pattern: syntax::Pattern<'src>,
        value: Operand,
    ) -> Expr
        requires { HasOperand self.old.cx value }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let tested = self.unless_too_large(value.expr);
        let bound = self.bind_scrutinee(pattern, self.cx.ty(tested), value.is_unsized);
        self.cx
            .add(ExprKind::Let(bound, tested), self.cx.boolean(), span)
    }

    pub(crate) fn chain_after_left(&mut self, span: Span, right: Source<'src>, left: Expr) -> Step
        requires { HasExpr self.old.cx left }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let rest = Rest::LazyRight {
            span,
            is_and: true,
            left,
            was_unreachable: self.is_unreachable,
        };
        self.condition(right, rest)
    }

    /// What the branches share, once the condition or the scrutinee is checked.
    fn branches(&mut self, span: Span, outer_names: usize, expected: Option<Ty>) -> Branches
        requires { HasAnyTy self.old.cx expected }
        ensures { Grows self.old.cx self.new.cx × HasBranches self.new.cx result }
    {
        let was_unreachable = self.is_unreachable;
        let known = self.for_branch(expected);
        Branches {
            span,
            known,
            join: self.new_join(known),
            outer_names,
            was_unreachable,
        }
    }

    pub(crate) fn if_after_condition(
        &mut self,
        span: Span,
        body: Block<'src>,
        otherwise: Option<Source<'src>>,
        expected: Option<Ty>,
        outer_names: usize,
        condition: Expr,
    ) -> Step
        requires { HasAnyTy self.old.cx expected × HasExpr self.old.cx condition }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let branches = self.branches(span, outer_names, expected);
        self.block(
            body,
            branches.known,
            Rest::IfBody(branches, condition, otherwise),
        )
    }

    pub(crate) fn if_after_body(
        &mut self,
        before: Branches,
        condition: Expr,
        otherwise: Option<Source<'src>>,
        first: Expr,
    ) -> Step
        requires {
            HasBranches self.old.cx before
            × HasExpr self.old.cx condition
            × HasExpr self.old.cx first
        }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let mut join = before.join;
        let on_true = self.arrive(&mut join, first);
        let branches = Branches { join, ..before };
        self.cx.truncate_names(branches.outer_names);

        let Some(source) = otherwise else {
            let second = self.unit(branches.span);
            return done(self.end_if(branches, condition, on_true, second));
        };
        self.expr(
            source,
            branches.known,
            Rest::IfElse(branches, condition, on_true),
        )
    }

    pub(crate) fn if_after_else(
        &mut self,
        before: Branches,
        condition: Expr,
        on_true: Expr,
        second: Expr,
    ) -> Expr
        requires {
            HasBranches self.old.cx before
            × HasExpr self.old.cx condition
            × HasExpr self.old.cx on_true
            × HasExpr self.old.cx second
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let join = self.weaken(before, second);
        self.end_if(Branches { join, ..before }, condition, on_true, second)
    }

    fn end_if(&mut self, branches: Branches, condition: Expr, on_true: Expr, second: Expr) -> Expr
        requires {
            HasBranches self.old.cx branches
            × HasExpr self.old.cx condition
            × HasExpr self.old.cx on_true
            × HasExpr self.old.cx second
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let mut join = branches.join;
        let on_false = self.arrive(&mut join, second);

        self.is_unreachable = branches.was_unreachable;
        let kind = ExprKind::If(
            condition,
            self.coerce_jump(join, on_true),
            self.coerce_jump(join, on_false),
        );
        self.cx.add(kind, self.joined(join), branches.span)
    }

    pub(crate) fn match_after_scrutinee(
        &mut self,
        span: Span,
        written: Arms<'src>,
        expected: Option<Ty>,
        mut scrutinee: Operand,
    ) -> Step
        requires { HasAnyTy self.old.cx expected × HasOperand self.old.cx scrutinee }
        ensures { Continues self.old.cx self.new.cx result }
    {
        scrutinee.expr = self.unless_too_large(scrutinee.expr);
        let known = self.for_arms(
            span,
            written,
            self.cx.ty(scrutinee.expr),
            scrutinee.is_unsized,
            expected,
        );
        let begun = OpenMatch {
            branches: self.branches(span, self.cx.names().len(), known),
            scrutinee,
            next: 0,
            arms: Filling::new(written.len()),
        };
        self.next_arm(written, begun)
    }

    fn next_arm(&mut self, written: Arms<'src>, begun: OpenMatch) -> Step
        requires { HasOpenMatch self.old.cx begun }
        ensures { Continues self.old.cx self.new.cx result }
    {
        if begun.next >= written.len() {
            return done(self.end_match(begun));
        }
        let (arm, Operand { expr, is_unsized }) = (written.element(begun.next), begun.scrutinee);
        let pattern = self.bind_scrutinee(arm.pattern(), self.cx.ty(expr), is_unsized);

        let later = OpenMatch {
            next: begun.next + 1,
            ..begun
        };
        match arm.guard() {
            Some(test) => self.condition(test, Rest::Guard(written, later, pattern, arm.body())),
            None => self.arm_body(written, later, pattern, None, arm.body()),
        }
    }

    pub(crate) fn arm_body(
        &mut self,
        written: Arms<'src>,
        begun: OpenMatch,
        pattern: Pattern,
        guard: Option<Expr>,
        body: Source<'src>,
    ) -> Step
        requires {
            HasOpenMatch self.old.cx begun
            × HasPattern self.old.cx pattern
            × IfSome guard (HasExpr self.old.cx)
        }
        ensures { Continues self.old.cx self.new.cx result }
    {
        self.expr(
            body,
            begun.branches.known,
            Rest::ArmBody(written, begun, pattern, guard),
        )
    }

    pub(crate) fn after_arm(&mut self, written: Arms<'src>, begun: OpenMatch, arm: Arm) -> Step
        requires { HasOpenMatch self.old.cx begun × HasArm self.old.cx arm }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let mut join = self.weaken(begun.branches, arm.body());
        let body = self.arrive(&mut join, arm.body());
        let arms = self
            .cx
            .fill_arm(begun.arms, Arm::new(arm.pattern(), arm.guard(), body));
        self.cx.truncate_names(begun.branches.outer_names);

        self.next_arm(
            written,
            OpenMatch {
                branches: Branches {
                    join,
                    ..begun.branches
                },
                arms,
                ..begun
            },
        )
    }

    fn end_match(&mut self, begun: OpenMatch) -> Expr
        requires { HasOpenMatch self.old.cx begun }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let join = begun.branches.join;
        let arms = SmallVec::from_slice(self.cx.arms(begun.arms.run()));
        let mut coerced = SmallVec::new();
        for &arm in arms.as_slice() {
            let body = self.coerce_jump(join, arm.body());
            coerced.push(Arm::new(arm.pattern(), arm.guard(), body));
        }

        self.is_unreachable = begun.branches.was_unreachable;
        let run = self.cx.add_arms(coerced.as_slice());
        let kind = ExprKind::Match(Origin::AsIs, begun.scrutinee.expr, run);
        self.cx.add(kind, self.joined(join), begun.branches.span)
    }
}
