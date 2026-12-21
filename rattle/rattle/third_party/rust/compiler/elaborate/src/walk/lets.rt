// Modified by Anthropic, 2026-12-14

//! Blocks and their statements.

ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    CanExit, Has, HasAny, HasAnyTy, HasBlock, HasExpr, HasPattern, HasStatement, IsReady, Keeps,
    scope_count
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::draft::{Depth, ScopeId};
use crate::exhaustive::covers_everything;
use crate::op::{Name, Op};
use crate::place::{Place, Use};
use crate::subtrees::{Exprs, Patterns};
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Destination, Walk};
use base::Span;
use typeck::{Expr, ExprKind, Origin, Pattern, PatternKind, Run, Statement};
use types::{Head, Ty, Variance};

/// What a block does after its statements.
#[derive(Clone, Copy)]
pub(crate) struct Block {
    destination: Destination,
    span: Span,
    value: Expr,
    /// The shift of captures' offsets before the statements.
    shift: u32,
    /// What kept temporaries before the block began.
    keeper: ScopeId,
}

impl<'a> Walk<'a> {
    pub(crate) fn block(
        &mut self,
        todo: &mut Tasks<'a>,
        destination: Destination,
        span: Span,
        statements: Run,
        value: Expr,
    )
        requires destination { HasAny self.old destination }
        requires known {
            IsReady self.old
            × HasRun self.old.tree.now Column.statements statements
            × HasExpr self.old value
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let block = Block {
            destination,
            span,
            value,
            shift: self.open.shift,
            keeper: self.open.draft.keeper(),
        };
        let scope = self.open.draft.open_scope(span);
        then!(
            self,
            todo,
            [
                Task::Statements(block, scope, self.tree.statements(statements)),
                Task::CloseScope(span),
            ]
        );
    }

    /// The block's value comes after the last one.
    pub(crate) fn statements(
        &mut self,
        todo: &mut Tasks<'a>,
        block: Block,
        mut scope: ScopeId,
        left: &'a [Statement],
    )
        requires scope { scope < scope_count self.old }
        requires known {
            IsReady self.old × HasBlock self.old block × All (HasStatement self.old) left.now
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Some((&first, later)) = left.split_first() else {
            self.open.shift = block.shift;
            if self.tree.settings().late_temporaries {
                return self.kept_by(todo, block.destination, block.value, block.keeper);
            }
            return self.scoped(todo, block.destination, block.value);
        };
        match first {
            Statement::Expr(expr) => {
                then!(self, todo, after self.discard(todo, expr), [
                    Task::Statements(block, scope, later)
                ]);
            }
            Statement::Let {
                pattern,
                written,
                value,
                otherwise,
            } => {
                // This keeps a variable out of the frame unless an `await` comes after its `let`.
                if self.open.is_async {
                    scope = self.open.draft.open_scope(block.span);
                    todo.push(self, Task::CloseScope(block.span));
                }
                then!(
                    self,
                    todo,
                    after self.let_statement(todo, scope, pattern, written, value, otherwise),
                    [Task::Statements(block, scope, later)]
                );
            }
        }
    }

    fn let_statement(
        &mut self,
        todo: &mut Tasks<'a>,
        scope: ScopeId,
        pattern: Pattern,
        written: Option<Ty>,
        value: Option<Expr>,
        otherwise: Option<Expr>,
    )
        requires scope { scope < scope_count self.old }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasAnyTy self.old written
            × IfSome value (HasExpr self.old)
            × IfSome otherwise (HasExpr self.old)
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        self.declare_bindings(scope, pattern);
        if value.is_none() {
            self.mark_unassigned(pattern);
        }

        self.swap_sides(pattern, value, false);
        let already_extended = self.open.draft.extended_count();
        then!(self, todo, after self.initialize(todo, scope, pattern, written, value, otherwise), [
            Task::FinishLet(scope, pattern, value, already_extended)
        ]);
    }

    pub(crate) fn finish_let(
        &mut self,
        scope: ScopeId,
        pattern: Pattern,
        value: Option<Expr>,
        already_extended: usize,
    )
        requires scope { scope < scope_count self.old }
        requires known {
            IsReady self.old × HasPattern self.old pattern × IfSome value (HasExpr self.old)
        }
        ensures { Keeps self.old self.new }
    {
        self.open.draft.truncate_extended(already_extended);
        self.release_bindings_later(scope, pattern);
        self.swap_sides(pattern, value, true);
    }

    pub(crate) fn require_irrefutable(&mut self, pattern: Pattern, is_valid: bool)
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        if covers_everything(
            &mut self.cx,
            self.tree,
            &[pattern],
            self.tree.pattern_ty(pattern),
            is_valid,
        )
        .is_err()
        {
            self.cx
                .report(self.tree.pattern_span(pattern), Error::Refutable);
        }
    }

    /// In `(a, b) = value`, whose `let` has only unnamed variables, the two sides count as written in
    /// the other order. This moves the offsets of the side that comes next.
    fn swap_sides(&mut self, pattern: Pattern, value: Option<Expr>, targets_next: bool)
        requires known {
            IsReady self.old × HasPattern self.old pattern × IfSome value (HasExpr self.old)
        }
        ensures { Keeps self.old self.new }
    {
        if let Some(expr) = value
            && matches!(self.tree.pattern_kind(pattern), PatternKind::Construct(..))
            && matches!(self.first_binding(pattern), Name::Written(name) if name.len() == 0)
        {
            let span = self.tree.span(expr);
            let before = span
                .start()
                .saturating_sub(self.tree.pattern_span(pattern).start());
            let change = if targets_next {
                before.wrapping_add(span.len())
            } else {
                0u32.wrapping_sub(before)
            };
            self.open.shift = self.open.shift.wrapping_add(change);
        }
    }

    pub(crate) fn mark_unassigned(&mut self, pattern: Pattern)
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        for &(variable, _) in self.bindings(pattern).as_slice() {
            let place = self.variable(variable);
            self.open.draft.mark(place, Use::Unassigned);
        }
    }

    fn discard(&mut self, todo: &mut Tasks<'a>, expr: Expr)
        requires known { IsReady self.old × HasExpr self.old expr }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (ty, span) = (self.tree.ty(expr), self.tree.span(expr));
        self.open.draft.open_scope(span);
        if self.cx.is_unit(ty) || self.cx.types.head(ty) == Head::Never {
            then!(self, todo, after self.expr(todo, None, expr), [Task::CloseScope(span)]);
        } else {
            then!(self, todo, after self.operand(todo, expr), [
                Task::Ignore,
                Task::CloseScope(span),
            ]);
        }
    }

    fn initialize(
        &mut self,
        todo: &mut Tasks<'a>,
        scope: ScopeId,
        pattern: Pattern,
        written: Option<Ty>,
        value: Option<Expr>,
        otherwise: Option<Expr>,
    )
        requires scope { scope < scope_count self.old }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasAnyTy self.old written
            × IfSome value (HasExpr self.old)
            × IfSome otherwise (HasExpr self.old)
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = self.tree.pattern_span(pattern);
        if let Some(expr) = value {
            self.extend_borrows(scope, expr);
        }

        if let PatternKind::Binding(variable, None, None) = self.tree.pattern_kind(pattern)
            && otherwise.is_none()
        {
            let place = self.variable(variable);
            if let Some(ty) = written {
                todo.push(
                    self,
                    Task::Push(span, Op::Ascribe(place, Variance::Invariant, ty)),
                );
            }
            if let Some(expr) = value {
                self.bound_to = Name::Written(self.tree.variable(variable).name());
                self.in_statement(todo, Some(place), expr);
            }
        } else if let Some(expr) = value {
            if self.has_written_ref(pattern) || self.has_ref_behind_default(pattern) {
                self.extend_place(scope, expr);
            }
            self.destructure(todo, scope, pattern, written, expr, otherwise);
        } else {
            self.require_irrefutable(pattern, true);
            if let Some(ty) = written {
                self.ascribe_unbound(pattern, ty);
            }
        }
    }

    fn destructure(
        &mut self,
        todo: &mut Tasks<'a>,
        scope: ScopeId,
        pattern: Pattern,
        written: Option<Ty>,
        value: Expr,
        otherwise: Option<Expr>,
    )
        requires scope { scope < scope_count self.old }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasAnyTy self.old written
            × HasExpr self.old value
            × IfSome otherwise (HasExpr self.old)
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Some(diverging) = otherwise else {
            self.require_irrefutable(pattern, self.is_known_valid(value));
            return self.match_value(todo, pattern, written, value, None);
        };

        let span = self.tree.span(diverging);
        let earlier = self.open.draft.cleanups(scope).last().copied();
        let matched = self.open.draft.open(span, Name::None, Op::Block);
        let unmatched = self.open.draft.open(span, Name::None, Op::Block);
        then!(self, todo, after self.match_value(todo, pattern, written, value, Some(unmatched)), [
            Task::Exit(span, matched),
            Task::Close(span),
            // Even the temporaries that the `let` would have kept end before the `else`.
            Task::RunCleanups(span, scope, earlier),
            Task::Scoped(None, diverging),
            Task::Push(span, Op::Unreachable),
            Task::Close(span),
        ]);
    }

    fn match_value(
        &mut self,
        todo: &mut Tasks<'a>,
        pattern: Pattern,
        written: Option<Ty>,
        value: Expr,
        otherwise: Option<Depth>,
    )
        requires otherwise { CanExit self.old otherwise }
        requires known {
            IsReady self.old
            × HasPattern self.old pattern
            × HasAnyTy self.old written
            × HasExpr self.old value
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = self.tree.span(value);
        self.open.draft.open_scope(span);
        let need = self.need_of(pattern);
        self.bound_to = self.first_binding(pattern);
        let used_at = if self.uses_its_subject(pattern) {
            span.start()
        } else {
            u32::MAX
        };
        then!(self, todo, after self.subject_place(todo, value, need, used_at), [
            Task::MatchPlace(span, pattern, written, otherwise),
            Task::CloseScope(span),
        ]);
    }

    pub(crate) fn match_place(
        &mut self,
        todo: &mut Tasks<'a>,
        span: Span,
        pattern: Pattern,
        written: Option<Ty>,
        place: Place,
        otherwise: Option<Depth>,
    )
        requires place { Has self.old place }
        requires otherwise { CanExit self.old otherwise }
        requires known {
            IsReady self.old × HasPattern self.old pattern × HasAnyTy self.old written
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        self.bound_to = Name::None;
        self.push(span, Op::Mention(place));
        if let Some(ty) = written {
            self.push(span, Op::Ascribe(place, Variance::Covariant, ty));
        }
        self.match_pattern(todo, pattern, place, otherwise);
    }

    // `let r = &f();` keeps the temporary as long as `r`. This goes by what is written, so
    // a borrow that a coercion adds keeps nothing.

    fn extend_borrows(&mut self, scope: ScopeId, expr: Expr)
        requires scope { scope < scope_count self.old }
        requires known { IsReady self.old × HasExpr self.old expr }
        ensures { Keeps self.old self.new }
    {
        let mut walk = Exprs::new(self.tree, expr);
        while let Some(part) = walk.next() {
            match self.tree.kind(self.tree.written(part)) {
                ExprKind::Borrow(_, place) | ExprKind::Address(place) => {
                    self.extend_place(scope, place);
                    walk.push(place);
                }
                ExprKind::Reborrow(pointer) => self.extend_place(scope, pointer),
                ExprKind::Cast(inner)
                | ExprKind::Value(inner)
                | ExprKind::Ascribe(inner, _)
                | ExprKind::ToSlice(inner, _)
                | ExprKind::Block(_, inner)
                | ExprKind::Labeled(_, inner) => walk.push(inner),
                ExprKind::If(_, on_true, on_false) => walk.enter_both(on_true, on_false),
                ExprKind::Construct(_, fields) | ExprKind::Update(fields, _) => {
                    walk.enter_fields(fields)
                }
                ExprKind::Match(Origin::AsIs, _, arms) => walk.enter_bodies(arms),
                _ => {}
            }
        }
    }

    fn extend_place(&mut self, scope: ScopeId, expr: Expr)
        requires scope { scope < scope_count self.old }
        requires known { IsReady self.old × HasExpr self.old expr }
        ensures { Keeps self.old self.new }
    {
        let mut current = expr;
        loop {
            self.open.draft.extend(scope, current);
            let written = self.tree.written(current);
            current = match self.tree.kind(current) {
                _ if written != current => written,
                ExprKind::Field(base, _)
                | ExprKind::Index(base, _)
                | ExprKind::Deref(base)
                | ExprKind::OverloadedDeref(base)
                | ExprKind::OverloadedIndex(base, _)
                | ExprKind::Elements(base)
                | ExprKind::Subslice(base, _)
                | ExprKind::Borrow(_, base)
                | ExprKind::Address(base)
                | ExprKind::Reborrow(base) => base,
                _ => return,
            };
        }
    }

    /// Whether it writes `ref` behind a reference that no `&` matches, as the dialect allows.
    fn has_ref_behind_default(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        let mut walk = Patterns::new(self.tree, pattern);
        while let Some((_, kind)) = walk.next() {
            match kind {
                PatternKind::Binding(variable, _, _) => {
                    if self.tree.variable(variable).keeps_temporary() {
                        return true;
                    }
                }
                PatternKind::Deref(inner) => walk.push(inner),
                PatternKind::Construct(_, parts)
                | PatternKind::Slice(parts, _, _)
                | PatternKind::Or(parts) => walk.enter(parts),
                _ => {}
            }
        }
        false
    }

    /// Whether a pattern writes `ref`, other than behind a reference.
    fn has_written_ref(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        let mut walk = Patterns::new(self.tree, pattern);
        while let Some((_, kind)) = walk.next() {
            match kind {
                PatternKind::Binding(_, Some(_), _) => return true,
                PatternKind::Construct(_, parts)
                | PatternKind::Slice(parts, _, true)
                | PatternKind::Or(parts) => walk.enter(parts),
                _ => {}
            }
        }
        false
    }
}
