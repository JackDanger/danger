// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! `match`, and the single patterns of `let` and `if let`.

ghost {
  from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, OwesClose, OwesSwitch, Settles
};
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    CanExit, CanMatch, Has, HasAny, HasArm, HasExpr, HasKeyed, HasPattern, HasPlan, HasTy, IsReady,
    Keeps, Opens, depth_of, scope_count
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Error;
use crate::decisions::Plan;
use crate::draft::{Depth, ScopeId};
use crate::exhaustive::{covers_everything, fields_need_no_test, is_reference, needs_no_test};
use crate::op::{Name, Op, Rvalue, Value};
use crate::place::{Place, Step};
use crate::subtrees::Patterns;
use crate::walk::control::name_for;
use crate::walk::nested::Matching;
use crate::walk::patterns::Mismatch;
use crate::walk::places::Need;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Destination, Walk};
use base::{SmallVec, Span};
use typeck::{Arm, Expr, ExprKind, Origin, Pattern, PatternKind, Run};
use types::{Access, Head, Scalar, Ty};

/// The variants or integers that a pattern matches all of. A wildcard has an empty list.
pub(crate) type Keys = SmallVec<u64>;

impl<'a> Walk<'a> {
    /// Tests and binds one pattern, whose variables are declared.
    pub(crate) fn match_pattern(
        &mut self,
        todo: &mut Tasks<'a>,
        pattern: Pattern,
        subject: Place,
        otherwise: Option<Depth>,
    )
        requires place { Has self.old subject }
        requires otherwise { CanExit self.old otherwise }
        requires known { IsReady self.old × HasPattern self.old pattern }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let place = self.out_of_element(
            self.tree.pattern_span(pattern),
            subject,
            self.lends_one_of_several(pattern),
        );
        self.check_bounds_if_unused(pattern, place);
        self.note_if_emptied(&[pattern], place);
        let mismatch = Mismatch {
            target: otherwise,
            unpacks: self.is_used_up_by(pattern, place, otherwise.is_some()),
        };
        if let Some(plan) = self.plan_alternatives(pattern, mismatch) {
            let is_used_up = self.is_consumed(pattern, place, mismatch);
            return self.match_alternatives(todo, plan, pattern, place, is_used_up, mismatch);
        }
        todo.push(self, Task::BindTested(pattern, place, mismatch));
        if otherwise.is_some() {
            let span = self.tree.pattern_span(pattern);
            todo.push(self, Task::KeepReachable(span, otherwise));
        }
        self.test(todo, pattern, place, mismatch);
    }

    pub(crate) fn bind_tested(
        &mut self,
        todo: &mut Tasks<'a>,
        pattern: Pattern,
        place: Place,
        tested: Mismatch,
    )
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let is_used_up = self.is_consumed(pattern, place, tested);
        self.bind_or_consume(todo, pattern, place, is_used_up);
    }

    /// Whether a pattern that is tried on its own takes the value apart, if it matches.
    fn is_consumed(&mut self, pattern: Pattern, place: Place, mismatch: Mismatch) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        mismatch.unpacks || mismatch.target.is_none() && self.defuses(pattern, place)
    }

    pub(crate) fn match_arms(
        &mut self,
        todo: &mut Tasks<'a>,
        destination: Destination,
        span: Span,
        origin: Origin,
        scrutinee: Expr,
        arms: Run,
    )
        requires destination { HasAny self.old destination }
        requires known {
            IsReady self.old
            × HasExpr self.old scrutinee
            × HasRun self.old.tree.now Column.arms arms
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let arms = self.tree.arms(arms);
        let mut need = Need::Read;
        for arm in arms {
            need = need.max(self.need_of(arm.pattern()));
        }
        let switch = self.as_one_switch(arms);
        if switch.is_none() || !self.has_variants(self.tree.ty(scrutinee), arms.len()) {
            self.require_exhaustive(self.unguarded(arms).as_slice(), scrutinee);
        }

        let used_at = self.first_use(span, arms);
        then!(self, todo, after self.subject_place(todo, scrutinee, need, used_at), [
            Task::ChooseArm(destination, span, origin, scrutinee, arms, switch)
        ]);
    }

    fn unguarded(&self, arms: &[Arm]) -> SmallVec<Pattern>
        requires known { All (HasArm self.now) arms.now }
        ensures typed { All (HasPattern self.now) result }
    {
        let mut patterns = SmallVec::new();
        for arm in arms {
            if arm.guard().is_none() {
                patterns.push(arm.pattern());
            }
        }
        patterns
    }

    pub(crate) fn choose_arm(
        &mut self,
        todo: &mut Tasks<'a>,
        destination: Destination,
        span: Span,
        origin: Origin,
        scrutinee: Expr,
        subject: Place,
        arms: &'a [Arm],
        switch: Option<Vec<(Arm, Keys)>>,
    )
        requires destination { HasAny self.old destination }
        requires place { Has self.old subject }
        requires known {
            IsReady self.old
            × HasExpr self.old scrutinee
            × All (HasArm self.old) arms.now
            × IfSome switch (λ it. HasKeyed self.old it)
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let place = self.out_of_element(span, subject, self.any_lends_one_of_several(arms));
        let unguarded = self.unguarded(arms);
        let it = Matching {
            span,
            place,
            destination,
            is_used_up: self.prepare_subject(span, place, arms, unguarded.as_slice())
                || (switch.is_some() && self.leave_no_loan(unguarded.as_slice(), place)),
            end: None,
            otherwise: None,
        };
        if let Some(keyed) = switch {
            return self.one_switch(todo, it, name_for(origin), keyed);
        }

        let outside = self.watched.take();
        todo.push(self, Task::RestoreWatched(outside));
        if let Some(plan) = self.checked_plan(scrutinee, arms) {
            self.push(span, Op::Mention(place));
            self.nested_switches(todo, it, arms, plan);
        } else {
            self.in_turn(todo, it, arms);
        }
    }

    /// Switches read each place once, whatever a guard writes. That is promised only of arms that switch
    /// on the subject alone, so others are refused where a guard plainly has a way to write it.
    fn checked_plan(&mut self, scrutinee: Expr, arms: &[Arm]) -> Option<Plan>
        requires known {
            IsReady self.old × HasExpr self.old scrutinee × All (HasArm self.old) arms.now
        }
        ensures { Keeps self.old self.new × IfSome result (HasPlan self.new) }
    {
        let may_write = self.writes_between_tests(arms);
        let reads_once = may_write && self.has_only_keys(arms);
        let plan = if reads_once || !needs_no_test(&self.cx, self.tree, arms.last()?.pattern()) {
            match self.plan_for(arms, true) {
                None => self.plan_for(arms, false),
                found => found,
            }
        } else {
            None
        };

        if may_write && !(reads_once && plan.is_some()) && self.has_raw_pointer(scrutinee) {
            let span = self.tree.span(scrutinee);
            self.cx.report(span, Error::GuardMayWriteSubject);
        }
        plan
    }

    /// Whether each arm has keys, apart from wildcards at the end.
    fn has_only_keys(&self, arms: &[Arm]) -> bool
        requires known { IsReady self.now × All (HasArm self.now) arms.now }
    {
        let mut follows_wildcard = false;
        for arm in arms {
            let Some(keys) = self.keys_of(arm.pattern()) else {
                return false;
            };
            if follows_wildcard && !keys.is_empty() {
                return false;
            }
            follows_wildcard = keys.is_empty();
        }
        true
    }

    /// Whether it is an enum of this many, and more than one, behind any references.
    fn has_variants(&self, mut ty: Ty, count: usize) -> bool
        requires known { IsReady self.now × HasTy self.now ty }
    {
        while let Some(pointee) = self.cx.types.pointee(ty) {
            ty = pointee;
        }
        count > 1 && self.cx.variant_count(ty) as usize == count && !self.cx.may_gain_variants(ty)
    }

    fn require_exhaustive(&mut self, patterns: &[Pattern], scrutinee: Expr)
        requires known {
            IsReady self.old × All (HasPattern self.old) patterns.now × HasExpr self.old scrutinee
        }
        ensures { Keeps self.old self.new }
    {
        let (ty, span) = (self.tree.ty(scrutinee), self.tree.span(scrutinee));
        let is_valid = self.is_known_valid(scrutinee);
        if let Err(error) = covers_everything(&mut self.cx, self.tree, patterns, ty, is_valid) {
            self.cx.report(span, error);
        }
    }

    /// Whether it is in a variable or a temporary.
    pub(crate) fn is_known_valid(&self, expr: Expr) -> bool
        requires known { IsReady self.now × HasExpr self.now expr }
    {
        let mut whole = expr;
        while let ExprKind::Field(base, _) | ExprKind::Index(base, _) = self.tree.kind(whole) {
            if is_reference(&self.cx, self.tree.ty(base)) {
                return false;
            }
            whole = base;
        }
        let kind = self.tree.kind(whole);
        !kind.is_place() || matches!(kind, ExprKind::Variable(_))
    }

    /// The offset at which a `match` first uses its subject.
    fn first_use(&self, span: Span, arms: &[Arm]) -> u32
        requires known { IsReady self.now × All (HasArm self.now) arms.now }
    {
        // If every arm has a guard, `require_assigned` borrows the subject.
        let mut used_at = if self.unguarded(arms).is_empty() {
            span.start()
        } else {
            u32::MAX
        };
        for arm in arms {
            if self.uses_its_subject(arm.pattern()) {
                used_at = used_at.min(self.tree.pattern_span(arm.pattern()).start());
            }
        }
        used_at
    }

    /// With more than two variants, a pattern that fails would need a second test to take the value apart.
    fn is_used_up_by(&mut self, pattern: Pattern, place: Place, may_fail: bool) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        self.uses_up(&[pattern], place)
            || may_fail
                && self.cx.variant_count(self.ty_of(place)) == 2
                && self.leave_no_loan(&[pattern], place)
    }

    /// A subject lasts till the end of its statement, so one whose drop may use a loan keeps that drop.
    fn leave_no_loan(&mut self, patterns: &[Pattern], place: Place) -> bool
        requires place { Has self.old place }
        requires known { IsReady self.old × All (HasPattern self.old) patterns.now }
        ensures { Keeps self.old self.new }
    {
        self.leave_nothing(patterns, place) && !self.cx.drop_may_use_a_loan(self.ty_of(place))
    }

    /// Says whether the arms use the subject up.
    fn prepare_subject(
        &mut self,
        span: Span,
        place: Place,
        arms: &[Arm],
        unguarded: &[Pattern],
    ) -> bool
        requires place { Has self.old place }
        requires known {
            IsReady self.old
            × All (HasArm self.old) arms.now
            × All (HasPattern self.old) unguarded.now
        }
        ensures { Keeps self.old self.new }
    {
        match arms.first() {
            Some(first) if first.guard().is_none() => {
                self.check_bounds_if_unused(first.pattern(), place)
            }
            _ => self.check_bounds(span, place),
        }
        self.require_assigned(span, place, unguarded);
        if unguarded.len() == arms.len() {
            self.note_if_emptied(unguarded, place);
        }
        self.uses_up(unguarded, place)
    }

    /// With no such arm its type has no values, which ends the `match` only if the place has one.
    /// An arm with no guard either reads the place or is taken.
    fn require_assigned(&mut self, span: Span, place: Place, unguarded: &[Pattern])
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        if !unguarded.is_empty() {
            return;
        }
        let ty = self.cx.types.reference(Access::Shared, self.ty_of(place));
        let holder = self.temporary(span, ty);
        self.assign(span, holder, Rvalue::Borrow(Access::Shared, place));
    }

    fn lends_one_of_several(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        self.checks_at_run_time() && self.bindings(pattern).len() > 1 && self.binds_mutably(pattern)
    }

    fn any_lends_one_of_several(&self, arms: &[Arm]) -> bool
        requires known { IsReady self.now × All (HasArm self.now) arms.now }
    {
        for arm in arms {
            if self.lends_one_of_several(arm.pattern()) {
                return true;
            }
        }
        false
    }

    pub(crate) fn uses_its_subject(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        !self.bindings(pattern).is_empty() || self.has_test(pattern)
    }

    pub(crate) fn has_test(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        let mut walk = Patterns::new(self.tree, pattern);
        while let Some((part, kind)) = walk.next() {
            match kind {
                PatternKind::Or(all) => walk.enter(all),
                PatternKind::Construct(_, all)
                    if self.cx.variant_count(self.tree.pattern_ty(part)) == 1 => { walk.enter(all) }
                PatternKind::Deref(inner) => walk.push(inner),
                _ if !needs_no_test(&self.cx, self.tree, part) => return true,
                _ => {}
            }
        }
        false
    }

    fn check_bounds_if_unused(&mut self, pattern: Pattern, place: Place)
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures { Keeps self.old self.new }
    {
        let is_surely_used = match self.tree.pattern_kind(self.behind_references(pattern)) {
            PatternKind::Binding(..) | PatternKind::Equal(_) | PatternKind::Between(..) => true,
            PatternKind::Construct(..) => {
                self.cx
                    .variant_count(self.tree.pattern_ty(self.behind_references(pattern)))
                    > 1
                    || !self.bindings(pattern).is_empty()
            }
            _ => false,
        };
        if !is_surely_used {
            let span = self.tree.pattern_span(pattern);
            self.check_bounds(span, place);
        }
    }

    /// Each arm with its keys, if one look at a variant or an integer chooses the arm, and each arm
    /// can be chosen.
    fn as_one_switch(&self, arms: &[Arm]) -> Option<Vec<(Arm, Keys)>>
        requires known { IsReady self.now × All (HasArm self.now) arms.now }
        ensures typed { IfSome result (λ all. All (λ it. HasArm self.now it.0) all) }
    {
        let mut keyed = Vec::new();
        let mut taken = SmallVec::new();
        for index in 0..arms.len() {
            let arm = arms[index];
            let keys = self.keys_of(arm.pattern())?;
            if arm.guard().is_some() || (keys.is_empty() && index + 1 < arms.len()) {
                return None;
            }
            for key in keys.as_slice() {
                if taken.as_slice().contains(key) {
                    return None;
                }
                taken.push(*key);
            }
            keyed.push((arm, keys));
        }
        if taken.is_empty() { None } else { Some(keyed) }
    }

    pub(crate) fn keys_of(&self, written: Pattern) -> Option<Keys>
        requires known { IsReady self.now × HasPattern self.now written }
    {
        let mut keys = SmallVec::new();
        let mut is_alternative = false;
        let mut walk = Patterns::new(self.tree, written);
        while let Some((pattern, kind)) = walk.next() {
            let ty = self.tree.pattern_ty(pattern);
            let is_integer = matches!(
                self.cx.types.head(ty),
                Head::Scalar(Scalar::Int(_) | Scalar::Char)
            );

            match kind {
                PatternKind::Deref(inner) => walk.push(inner),
                PatternKind::Wild | PatternKind::Binding(_, _, None) if !is_alternative => {}
                PatternKind::Construct(variant, fields)
                    if self.cx.variant_count(ty) > 1
                        && fields_need_no_test(&self.cx, self.tree, fields) => {
                    keys.push(variant as u64)
                }
                PatternKind::Equal(value) if is_integer => keys.push(
                    self.cx.bits_of(self.tree, value)?,
                ),
                PatternKind::Or(alternatives) if self.bindings(pattern).is_empty() => {
                    walk.enter(alternatives);
                    is_alternative = true;
                }
                _ => return None,
            }
        }
        Some(keys)
    }

    /// The enum behind any references, or a copy of the integer.
    pub(crate) fn subject(&mut self, span: Span, place: Place) -> Place
        requires place { Has self.old place }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let mut current = place;
        let mut ty = self.ty_of(current);
        while let Some(pointee) = self.cx.types.pointee(ty) {
            current = self.step(current, Step::Deref, pointee);
            ty = self.ty_of(current);
        }
        if self.cx.variant_count(ty) > 1 {
            return current;
        }

        let integer = self.temporary(span, ty);
        self.assign(span, integer, Rvalue::Value(Value::Copy(current)));
        integer
    }

    fn behind_references(&self, pattern: Pattern) -> Pattern
        requires known { IsReady self.now × HasPattern self.now pattern }
        ensures typed { HasPattern self.now result }
    {
        let mut current = pattern;
        while let PatternKind::Deref(inner) = self.tree.pattern_kind(current) {
            current = inner;
        }
        current
    }

    fn one_switch(&mut self, todo: &mut Tasks<'a>, it: Matching, name: Name, arms: Vec<(Arm, Keys)>)
        requires it { CanMatch self.old it }
        requires known { IsReady self.old × HasKeyed self.old arms }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let value = self.subject(it.span, it.place);
        self.open.draft.open(it.span, name, Op::Switch(value));
        self.switch_arms(todo, it, arms, 0);
    }

    /// From the one at `index` on, and then it closes the switch. One with no keys is the last.
    pub(crate) fn switch_arms(
        &mut self,
        todo: &mut Tasks<'a>,
        it: Matching,
        arms: Vec<(Arm, Keys)>,
        index: usize,
    )
        requires it { CanMatch self.old it }
        requires known { IsReady self.old × HasKeyed self.old arms }
        requires todo { OwesSwitch self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if index >= arms.len() {
            return self.open.draft.close(it.span);
        }
        let arm = arms[index].0;
        let excluded = self.keys_before(it, &arms, index);
        if arms[index].1.is_empty() {
            self.open.draft.otherwise(it.span);
            todo.push(self, Task::Close(it.span));
        } else {
            self.open.draft.arm(it.span, arms[index].1.as_slice());
            todo.push(self, Task::SwitchArms(it, arms, index + 1));
        }
        self.switch_arm(todo, it, arm, excluded);
    }

    /// Those of the earlier arms, if this one has to unpack any other variant.
    fn keys_before(&self, it: Matching, arms: &[(Arm, Keys)], index: usize) -> Option<Keys>
        requires { (index < length arms.now) × HasKeyed self.now arms.now }
    {
        match self.tree.pattern_kind(arms[index].0.pattern()) {
            PatternKind::Wild | PatternKind::Or(_) if it.is_used_up => Some(all_keys(
                &arms[..index],
            )),
            _ => None,
        }
    }

    fn switch_arm(&mut self, todo: &mut Tasks<'a>, it: Matching, arm: Arm, excluded: Option<Keys>)
        requires it { CanMatch self.old it × HasArm self.old arm }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let scope = self.open_arm(arm);
        if let Some(keys) = &excluded {
            self.unpack_any_but(it.span, it.place, keys.as_slice());
        }
        then!(self, todo, after self.bind_or_consume(todo, arm.pattern(), it.place, it.is_used_up), [
            Task::ArmBody(it.destination, scope, arm)
        ]);
    }

    /// An `else` or a later arm is checked even if the pattern before it always matches.
    pub(crate) fn keep_reachable(&mut self, todo: &mut Tasks<'a>, span: Span, target: Option<Depth>)
        requires target { CanExit self.old target }
        requires known { IsReady self.old }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if let Some(block) = target
            && !self.open.draft.is_left(block)
        {
            let always = Value::Constant(self.cx.types.boolean(), 1);
            self.go_on_if(todo, span, Name::None, always, target);
        }
    }

    /// Gives its scope, which has its variables.
    pub(crate) fn open_arm(&mut self, arm: Arm) -> ScopeId
        requires known { IsReady self.old × HasArm self.old arm }
        ensures has { result < scope_count self.new }
        ensures opens { Opens self.old self.new }
    {
        let scope = self.open.draft.open_scope(self.tree.span(arm.body()));
        self.declare_bindings(scope, arm.pattern());
        scope
    }

    pub(crate) fn bind_or_consume(
        &mut self,
        todo: &mut Tasks<'a>,
        pattern: Pattern,
        place: Place,
        is_used_up: bool,
    )
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if is_used_up {
            self.bind_and_consume(todo, pattern, place);
        } else {
            self.bind(todo, pattern, place);
        }
    }

    pub(crate) fn arm_body(
        &mut self,
        todo: &mut Tasks<'a>,
        destination: Destination,
        scope: ScopeId,
        arm: Arm,
    )
        requires destination { HasAny self.old destination }
        requires scope { scope < scope_count self.old }
        requires is_open { 1 < depth_of self.old }
        requires known { IsReady self.old × HasArm self.old arm }
        requires todo { OwesClose self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        // What a guard's `let` holds is dropped before the arm's own variables.
        let of_guard = self.open.draft.take_cleanups(scope);
        self.release_bindings_later(scope, arm.pattern());
        for &cleanup in of_guard.as_slice() {
            self.open.draft.schedule(scope, cleanup);
        }
        then!(self, todo, after self.in_statement(todo, destination, arm.body()), [
            Task::CloseScope(self.tree.span(arm.body()))
        ]);
    }
}

fn all_keys(arms: &[(Arm, Keys)]) -> Keys {
    let mut all = SmallVec::new();
    for (_, keys) in arms {
        all.extend_from_slice(keys.as_slice());
    }
    all
}
