// Modified by Anthropic, 2026-12-14

//! Ranges and `for` loops.

ghost { from Rattle.typeck.specs.Forms use Continues, HasHeld, HasOpenRange, HasState };
ghost {
  from Rattle.typeck.specs.Ids use
    Builds, Column, Grows, HasAnyTy, HasExpr, HasLabel, HasPattern, HasRun, HasTy, Makes, NamesTrait
};
ghost { from RattleLemmas.Options use IfSome };

use super::Checker;
use super::control::Entered;
use super::steps::{Rest, Step, done};
use crate::{
    Arm, BinaryOp, Callee, Declaration, Error, Expr, ExprKind, Origin, Pattern, PatternKind, Run,
    Statement,
};
use base::{ItemId, Span};
use syntax::{Block, Ident};
use traits::Implements;
use types::variants::{NONE, SOME};
use types::{Access, Head, LangItem, Scalar, Ty, UnknownKind};

type Source<'src> = syntax::Expr<'src>;

/// What a `for` loop keeps between its steps.
#[derive(Clone, Copy)]
pub(super) enum State {
    Iterator(Held),
    /// A range of integers needs no iterator. So it makes no call, and a proof sees that its end stays.
    Counter { counter: Held, end: Held },
}

/// A variable that the loop keeps between its steps.
#[derive(Clone, Copy)]
pub(super) struct Held {
    binding: Pattern,
    variable: Expr,
    first_value: Expr,
}

/// A range, apart from its bounds.
#[derive(Clone, Copy)]
pub(super) struct OpenRange {
    span: Span,
    id: ItemId,
    bound: Ty,
    is_inclusive: bool,
}

impl<'src> Checker<'src> {
    pub(super) fn range(
        &mut self,
        span: Span,
        start: Option<Source<'src>>,
        end: Option<Source<'src>>,
        is_inclusive: bool,
        expected: Option<Ty>,
    ) -> Step
        requires { HasAnyTy self.old.cx expected }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let lang = match (start.is_some(), end.is_some(), is_inclusive) {
            (true, true, false) => LangItem::Range,
            (true, true, true) => LangItem::RangeInclusive,
            (true, false, false) => LangItem::RangeFrom,
            (false, true, false) => LangItem::RangeTo,
            (false, true, true) => LangItem::RangeToInclusive,
            (false, false, false) => LangItem::RangeFull,
            (_, false, true) => return done(self.reject(span, Error::InclusiveRangeWithNoEnd)),
        };
        let Some(id) = self.cx.lang(lang) else {
            return done(self.reject(span, Error::MissingLangItem));
        };
        let (first, second) = match (start, end) {
            (Some(low), _) => (low, end),
            (None, Some(high)) => (high, None),
            (None, None) => {
                let ty = self.cx.make(Head::Named(id), &[], &[]);
                return done(self.construct(span, ty, 0, &[]));
            }
        };

        let begun = OpenRange {
            span,
            id,
            bound: self.expected_bound(id, expected),
            is_inclusive,
        };
        self.coerced(first, begun.bound, Rest::FirstBound(begun, second))
    }

    /// The type that a range's bounds are coerced to.
    fn expected_bound(&mut self, range: ItemId, expected: Option<Ty>) -> Ty
        requires { HasAnyTy self.old.cx expected }
        ensures { Makes self.old.cx self.new.cx result }
    {
        if let Some(ty) = expected
            && self.cx.head(ty) == Head::Named(range)
            && let Some(&bound) = self.cx.children(ty).first()
        {
            return bound;
        }
        self.fresh()
    }

    pub(super) fn range_after_first(
        &mut self,
        begun: OpenRange,
        second: Option<Source<'src>>,
        first: Expr,
    ) -> Step
        requires { HasOpenRange self.old.cx begun × HasExpr self.old.cx first }
        ensures { Continues self.old.cx self.new.cx result }
    {
        if let Some(source) = second {
            return self.coerced(source, begun.bound, Rest::SecondBound(begun, first));
        }
        let ty = self.cx.make(Head::Named(begun.id), &[], &[begun.bound]);
        done(self.construct(begun.span, ty, 0, &[(0, first)]))
    }

    pub(super) fn range_after_second(&mut self, begun: OpenRange, first: Expr, last: Expr) -> Expr
        requires {
            HasOpenRange self.old.cx begun × HasExpr self.old.cx first × HasExpr self.old.cx last
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let ty = self.cx.make(Head::Named(begun.id), &[], &[begun.bound]);
        if begun.is_inclusive {
            self.inclusive_range(begun.span, ty, begun.bound, first, last)
        } else {
            self.construct(begun.span, ty, 0, &[(0, first), (1, last)])
        }
    }

    /// Its fields are private, so a function makes it.
    fn inclusive_range(&mut self, span: Span, ty: Ty, bound: Ty, start: Expr, end: Expr) -> Expr
        requires {
            HasTy self.old.cx ty
            × HasTy self.old.cx bound
            × HasExpr self.old.cx start
            × HasExpr self.old.cx end
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let Some(new) = self.cx.lang(LangItem::RangeInclusiveNew) else {
            return self.reject(span, Error::MissingLangItem);
        };
        let callee = Callee::Item(new, self.cx.add_types(&[bound]));
        let operands = self.cx.add_exprs(&[start, end]);
        self.cx.add(ExprKind::Call(callee, operands), ty, span)
    }

    /// `{ match items.into_iter() { mut iterator => loop { step } }; }`
    pub(super) fn for_loop(
        &mut self,
        span: Span,
        written: Option<Ident<'src>>,
        pattern: syntax::Pattern<'src>,
        block: Block<'src>,
        items: Expr,
    ) -> Step
        requires { HasExpr self.old.cx items }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let state = self.start_state(pattern, items);
        let entered = self.enter(span, written, true, None);
        match state {
            State::Iterator(iterator) => self.for_step(entered, iterator, pattern, block),
            State::Counter { counter, end } => self.counting_step(
                entered, counter, end, pattern, block,
            ),
        }
    }

    fn for_after_step(&mut self, entered: Entered, state: State, step: Expr) -> Expr
        requires {
            HasLabel self.old.cx entered.label
            × HasState self.old.cx state
            × HasExpr self.old.cx step
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        self.leave(entered);

        let (span, unit) = (entered.span, self.cx.unit());
        let steps = self.cx.add(ExprKind::Loop(Origin::For, entered.label, step), unit, span);
        let whole = match state {
            State::Iterator(iterator) => self.holding(span, iterator, steps),
            State::Counter { counter, end } => {
                let inner = self.holding(span, end, steps);
                self.holding(span, counter, inner)
            }
        };

        let (statements, end) = (
            self.cx.add_statements(&[Statement::Expr(whole)]),
            self.unit(span),
        );
        self.cx.add(ExprKind::Block(statements, end), unit, span)
    }

    /// `match first_value { binding => body }`
    fn holding(&mut self, span: Span, held: Held, body: Expr) -> Expr
        requires { HasHeld self.old.cx held × HasExpr self.old.cx body }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let arms = self.cx.add_arms(&[Arm::new(held.binding, None, body)]);
        let kind = ExprKind::Match(Origin::AsIs, held.first_value, arms);
        self.cx.add(kind, self.cx.unit(), span)
    }

    fn start_state(&mut self, pattern: syntax::Pattern<'src>, items: Expr) -> State
        requires { HasExpr self.old.cx items }
        ensures { Grows self.old.cx self.new.cx × HasState self.new.cx result }
    {
        let span = self.cx.span(items);
        self.solve();
        let Some((first, last)) = self.integer_bounds(items) else {
            let first_value = self.iterator_over(items);
            let (binding, variable) = self.unnamed(span, self.cx.ty(first_value), true);
            return State::Iterator(Held {
                binding,
                variable,
                first_value,
            });
        };

        let ty = self.cx.ty(first);
        let (counter, end) = (
            self.counter(pattern, span, ty),
            self.unnamed(span, ty, false),
        );
        State::Counter {
            counter: Held {
                binding: counter.0,
                variable: counter.1,
                first_value: first,
            },
            end: Held {
                binding: end.0,
                variable: end.1,
                first_value: last,
            },
        }
    }

    /// Those of `start..end`, if it is written out and they are integers.
    fn integer_bounds(&self, items: Expr) -> Option<(Expr, Expr)>
        requires { HasExpr self.now.cx items }
        ensures { IfSome result (λ it. HasExpr self.now.cx it.0 × HasExpr self.now.cx it.1) }
    {
        let ExprKind::Construct(_, fields) = self.cx.kind(items) else {
            return None;
        };
        let &[(first_field, start), (_, end)] = self.cx.fields(fields) else {
            return None;
        };
        if first_field != 0 {
            return None;
        }

        let ty = self.cx.ty(start);
        let is_integer = matches!(self.cx.head(ty), Head::Scalar(Scalar::Int(_)))
            || self.cx.unknown_kind(ty) == Some(UnknownKind::Integer);
        let range = self.cx.ty(items);
        if is_integer
            && self.lang_of(range) == Some(LangItem::Range)
            && !self.is_overridden(LangItem::Iterator, range)
            && !self.is_overridden(LangItem::IntoIterator, range)
        {
            Some((start, end))
        } else {
            None
        }
    }

    /// The code can't name it, but the loop's invariant does, by the pattern's variable.
    fn counter(&mut self, pattern: syntax::Pattern<'src>, span: Span, ty: Ty) -> (Pattern, Expr)
        requires { HasTy self.old.cx ty }
        ensures {
            Grows self.old.cx self.new.cx
            × HasPattern self.new.cx result.0
            × HasExpr self.new.cx result.1
        }
    {
        let name = match pattern.kind() {
            syntax::PatternKind::Path(path) if path.as_ident().is_some() => self.at(pattern.span()),
            _ => return self.unnamed(span, ty, true),
        };

        let variable = self
            .cx
            .add_variable(Declaration::new(name, ty, true, false));
        let binding = self
            .cx
            .add_pattern(PatternKind::Binding(variable, None, None), ty, span);
        (binding, self.cx.add(ExprKind::Variable(variable), ty, span))
    }

    /// An iterator's own `into_iter` does nothing, so it isn't called.
    fn iterator_over(&mut self, items: Expr) -> Expr
        requires { HasExpr self.old.cx items }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let (ty, span) = (self.cx.ty(items), self.cx.span(items));
        let is_plain = self.cx.unknown_kind(ty).is_none()
            && !matches!(self.cx.head(ty), Head::Reference(_))
            && !self.is_overridden(LangItem::IntoIterator, ty)
            && !self.has_bound(LangItem::IntoIterator, ty);
        let may_have_own = is_plain
            && self.cx.has_unknown(ty)
            && self.fitting_impls(LangItem::IntoIterator, &[ty]) > 0;
        if is_plain
            && !may_have_own
            && self.probe_lang(LangItem::Iterator, ty) == Implements::Maybe
        {
            return items;
        }

        let iterator = self.call_trait(span, LangItem::IntoIterator, &[ty], &[items]);
        if is_plain && self.probe_lang(LangItem::IntoIterator, ty) == Implements::No {
            // That call has its error, so `next` shouldn't get another.
            let hidden = self.error_type();
            return self.cx.add(ExprKind::Value(iterator), hidden, span);
        }
        iterator
    }

    pub(super) fn probe_lang(&mut self, lang: LangItem, ty: Ty) -> Implements
        requires { HasTy self.old.cx ty × NamesTrait lang }
        ensures { Grows self.old.cx self.new.cx }
    {
        match self.cx.lang(lang) {
            Some(trait_id) => self.cx.probe(trait_id, ty),
            None => Implements::No,
        }
    }

    /// `if counter < end { let pattern = counter; counter = wrapping_add(counter, 1); body } else { break }`
    fn counting_step(
        &mut self,
        entered: Entered,
        counter: Held,
        end: Held,
        pattern: syntax::Pattern<'src>,
        block: Block<'src>,
    ) -> Step
        requires {
            HasLabel self.old.cx entered.label
            × HasHeld self.old.cx counter
            × HasHeld self.old.cx end
        }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let (ty, span) = (self.cx.ty(counter.variable), self.cx.span(counter.variable));
        let test = self.cx.add(
            ExprKind::Binary(BinaryOp::Lt, counter.variable, end.variable),
            self.cx.boolean(),
            span,
        );

        let value = self.cx.add(ExprKind::Value(counter.variable), ty, span);
        let binding = Statement::Let {
            pattern: self.bind(pattern, ty),
            written: None,
            value: Some(value),
            otherwise: None,
        };
        let increment = Statement::Expr(self.increment(counter.variable));

        let rest = Rest::CountingBody {
            entered,
            state: State::Counter { counter, end },
            test,
            statements: self.cx.add_statements(&[binding, increment]),
        };
        self.coerced_block(block, self.cx.unit(), rest)
    }

    pub(super) fn counting_after_body(
        &mut self,
        entered: Entered,
        state: State,
        test: Expr,
        statements: Run,
        body: Expr,
    ) -> Expr
        requires {
            HasLabel self.old.cx entered.label
            × HasState self.old.cx state
            × HasExpr self.old.cx test
            × HasRun self.old.cx Column.statements statements
            × HasExpr self.old.cx body
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let (span, unit) = (self.cx.span(test), self.cx.unit());
        let ended = self.ending_temporaries(body);
        let go_on = self.cx.add(ExprKind::Block(statements, ended), unit, span);
        let stop = self.plain_break(span, entered.label);
        let step = self.cx.add(ExprKind::If(test, go_on, stop), unit, span);
        self.for_after_step(entered, state, step)
    }

    /// It never wraps, but `+` would leave a goal.
    fn increment(&mut self, counter: Expr) -> Expr
        requires { HasExpr self.old.cx counter }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let (ty, span) = (self.cx.ty(counter), self.cx.span(counter));
        let Some(add) = self.cx.lang(LangItem::WrappingAdd) else {
            return self.reject(span, Error::MissingLangItem);
        };

        let one = self.cx.add(ExprKind::Constant(1), ty, span);
        let callee = Callee::Item(add, self.cx.add_types(&[ty]));
        let operands = self.cx.add_exprs(&[counter, one]);
        let sum = self.cx.add(ExprKind::Call(callee, operands), ty, span);
        self.cx
            .add(ExprKind::Assign(None, counter, sum), self.cx.unit(), span)
    }

    /// `match iterator.next() { Some(pattern) => body, None => break }`
    fn for_step(
        &mut self,
        entered: Entered,
        held: Held,
        pattern: syntax::Pattern<'src>,
        block: Block<'src>,
    ) -> Step
        requires { HasLabel self.old.cx entered.label × HasHeld self.old.cx held }
        ensures { Continues self.old.cx self.new.cx result }
    {
        let (iterator, span) = (held.variable, self.cx.span(held.variable));
        let receiver = self.borrow(Access::Unique, iterator);
        let next = self.call_trait(
            span,
            LangItem::Iterator,
            &[self.cx.ty(iterator)],
            &[receiver],
        );
        let option = self.cx.ty(next);

        // The call has no `Option` for its type only after an error.
        let item_ty = match self.cx.children(option).first().copied() {
            Some(ty) => ty,
            None => self.error_type(),
        };
        let item = self.bind(pattern, item_ty);
        let fields = self.cx.add_subpatterns(&[(0, item)]);
        let on_some = self
            .cx
            .add_pattern(PatternKind::Construct(SOME, fields), option, span);
        let rest = Rest::ForBody(entered, held, next, on_some);
        self.coerced_block(block, self.cx.unit(), rest)
    }

    pub(super) fn for_after_body(
        &mut self,
        entered: Entered,
        held: Held,
        next: Expr,
        on_some: Pattern,
        body: Expr,
    ) -> Expr
        requires {
            HasLabel self.old.cx entered.label
            × HasHeld self.old.cx held
            × HasExpr self.old.cx next
            × HasPattern self.old.cx on_some
            × HasExpr self.old.cx body
        }
        ensures { Builds self.old.cx self.new.cx result }
    {
        let span = self.cx.span(held.variable);
        let (on_none, _fields) = self.match_variant(span, self.cx.ty(next), NONE, &[]);
        let stop = self.plain_break(span, entered.label);

        let arms = self.cx.add_arms(&[
            Arm::new(on_some, None, body),
            Arm::new(on_none, None, stop),
        ]);
        let kind = ExprKind::Match(Origin::For, next, arms);
        let step = self.cx.add(kind, self.cx.unit(), span);
        self.for_after_step(entered, State::Iterator(held), step)
    }
}
