// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A `match`, or a pattern with alternatives, as nested switches.

ghost { from Rattle.elaborate.specs.Internal.Bound use bound };
ghost {
  from Rattle.elaborate.specs.Internal.Deciding use
    HasCases, HasLeaf, HasNode, outcome_exprs, outcome_patterns, route_patterns, row_exprs,
    row_patterns, test_patterns
};
ghost { from Rattle.elaborate.specs.Internal.Narrowing use CanNarrow };
ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, OwesSwitch, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    CanExit, CanFollow, CanMatch, Has, HasArm, HasPattern, HasPlan, IsReady, Keeps, expr_count,
    pattern_count, plan_of
};
ghost { from Rattle.typeck.specs.Ids use Column, HasRun };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::decisions::{
    Cases, Decision, Hop, Leaf, LeafId, Node, Outcome, Plan, Route, Row, Test, Values, decide,
};
use crate::draft::{Depth, Target};
use crate::op::{Name, Op, Value};
use crate::place::{Place, Step};
use crate::subtrees::Patterns;
use crate::walk::guards::Guarded;
use crate::walk::patterns::Mismatch;
use crate::walk::slice_patterns::Position;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use crate::walk::{Destination, Walk};
use base::Span;
use body::BinaryOp;
use std::sync::Arc;
use typeck::{Arm, Pattern, PatternKind, Run};
use types::{Head, Scalar};

/// What all the arms of a `match` share, or all the rows of a plan.
#[derive(Clone, Copy)]
pub(crate) struct Matching {
    pub(crate) span: Span,
    pub(crate) place: Place,
    pub(crate) destination: Destination,
    pub(crate) is_used_up: bool,
    /// The block that a row exits when it is done, unless none needs to.
    pub(crate) end: Option<Depth>,
    /// Where a mismatch goes.
    pub(crate) otherwise: Option<Depth>,
}

/// A plan, and what it is being followed for.
#[derive(Drop)]
pub(crate) struct Following<'a> {
    plan: Plan,
    matching: Matching,
    arms: &'a [Arm],
}

/// A pattern whose tests are still to be added.
#[derive(Clone, Copy)]
struct Inner {
    pattern: Pattern,
    /// The length of the path to the pattern around it.
    depth: usize,
}

#[derive(Drop)]
enum Narrow {
    Part(Hop, Inner),
    /// It gets a row of its own.
    Alternative(Row, Inner),
    /// After the last alternative, with what the `|` around this one had finished.
    Join(Vec<Row>),
}

#[derive(Drop)]
struct Narrowing {
    /// Those that tests are added to.
    rows: Vec<Row>,
    /// Those of the earlier alternatives of the innermost `|`.
    finished: Vec<Row>,
    path: Route,
    /// The next one is last.
    waiting: Vec<Narrow>,
    enters_elements: bool,
}

impl<'a> Walk<'a> {
    /// Unless it `enters_elements`, each pattern of an array or a slice is tried whole.
    pub(crate) fn plan_for(&mut self, arms: &[Arm], enters_elements: bool) -> Option<Plan>
        requires known { IsReady self.old × All (HasArm self.old) arms.now }
        ensures { Keeps self.old self.new × IfSome result (HasPlan self.new) }
    {
        let mut rows = Vec::new();
        for &arm in arms {
            let row = any_value(Outcome::Arm(arm));
            rows.append(&mut self.narrowed(row, arm.pattern(), enters_elements));
        }

        let plan = decide(&rows)?;
        if !self.can_follow(&plan, &rows, arms) {
            return None;
        }
        for it in arms {
            if let Some(guard) = it.guard()
                && self.first_to_choose(it.pattern()).is_some()
            {
                self.checked_choices(it.pattern(), guard);
            }
        }
        Some(plan)
    }

    fn can_follow(&self, plan: &Plan, rows: &[Row], arms: &[Arm]) -> bool
        requires known { IsReady self.now × All (HasArm self.now) arms.now }
        requires rows { bound rows.now row_patterns ≤ pattern_count self.now }
    {
        // The guard of an arm that is never chosen would be checked before the arms above it, and a shared
        // arm's `let` would end too soon.
        for &arm in arms {
            let ways = plan.ways_to(arm);
            if ways == 0 && arm.guard().is_some()
                || ways > 1 && matches!(arm.guard(), Some(it) if !self.lets_in(it).is_empty())
            {
                return false;
            }
        }

        // A guard also runs for each alternative inside an array or a slice.
        for position in 0..rows.len() {
            let leaf = &rows[position].leaf;
            for index in 0..leaf.others.len() {
                if leaf.has_guard() && self.first_to_choose(leaf.others[index].0).is_some() {
                    return false;
                }
            }
        }
        true
    }

    pub(crate) fn nested_switches(
        &mut self,
        todo: &mut Tasks<'a>,
        it: Matching,
        arms: &'a [Arm],
        plan: Plan,
    )
        requires it { CanMatch self.old it }
        requires plan { HasPlan self.old plan }
        requires known { IsReady self.old × All (HasArm self.old) arms.now }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let mut shared = Vec::new();
        for &arm in arms {
            if plan.ways_to(arm) > 1 {
                shared.push(arm);
            }
        }

        if !plan.has_try() && shared.is_empty() && plan.chooses_all(arms) {
            return self.follow(todo, it, arms, plan);
        }
        let end = Some(self.open.draft.open(it.span, Name::None, Op::Block));
        let inside = Matching { end, ..it };
        then!(self, todo, after self.follow_to_shared(todo, inside, arms, plan, &shared), [
            Task::Close(it.span)
        ]);
    }

    /// Each decision that leads to a shared arm binds its variables and exits a block, which its body follows.
    fn follow_to_shared(
        &mut self,
        todo: &mut Tasks<'a>,
        it: Matching,
        arms: &'a [Arm],
        plan: Plan,
        shared: &[Arm],
    )
        requires it { CanMatch self.old it }
        requires plan { HasPlan self.old plan }
        requires known {
            IsReady self.old × All (HasArm self.old) arms.now × All (HasArm self.old) shared.now
        }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        for index in (0..shared.len()).rev() {
            let arm = shared[index];
            let scope = self.open_arm(arm);
            self.mark_unassigned(arm.pattern());
            let label = Target::Arm(arm.pattern());
            self.open
                .draft
                .open_labeled(label, None, it.span, Name::None, Op::Block);
            then!(
                self,
                todo,
                [
                    Task::Close(it.span),
                    Task::ArmBody(it.destination, scope, arm),
                    Task::FinishRow(it.span, it.end),
                ]
            );
        }
        self.follow(todo, it, arms, plan);
    }

    /// For one pattern with variables under a `|`. A mismatch counts as a second arm.
    pub(crate) fn plan_alternatives(&self, pattern: Pattern, mismatch: Mismatch) -> Option<Plan>
        requires known { IsReady self.now × HasPattern self.now pattern }
        ensures { IfSome result (HasPlan self.now) }
    {
        if !self.binds_in_alternatives(pattern) {
            return None;
        }
        let mut rows = self.narrowed(any_value(Outcome::Match(pattern)), pattern, true);
        if mismatch.target.is_some() {
            rows.append(&mut self.mismatches(pattern, mismatch));
        }
        decide(&rows)
    }

    /// A variant that has to be unpacked never reaches the plan.
    fn mismatches(&self, pattern: Pattern, mismatch: Mismatch) -> Vec<Row>
        requires known { IsReady self.now × HasPattern self.now pattern }
        ensures { (bound result row_patterns ≡ 0) × (bound result row_exprs ≡ 0) }
    {
        let mut rows = vec![any_value(Outcome::Mismatch)];
        if mismatch.unpacks
            && let Some(own_variant) = self.test_for(pattern, &Vec::new())
        {
            add_test(&mut rows, &own_variant);
        }
        rows
    }

    /// Binds the pattern's variables, which are declared, where it is known which alternatives matched.
    pub(crate) fn match_alternatives(
        &mut self,
        todo: &mut Tasks<'a>,
        plan: Plan,
        pattern: Pattern,
        place: Place,
        is_used_up: bool,
        mismatch: Mismatch,
    )
        requires plan { HasPlan self.old plan }
        requires place { Has self.old place }
        requires mismatch { CanExit self.old mismatch.target }
        requires known { IsReady self.old × HasPattern self.old pattern }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (span, has_mismatch) = (self.tree.pattern_span(pattern), plan.has_mismatch());
        todo.push(
            self,
            Task::FollowAlternatives(Box::new(plan), span, place, is_used_up, mismatch.target),
        );
        if mismatch.target.is_none() {
            return;
        }

        if mismatch.unpacks
            && self.key_of(pattern).is_some()
            && let PatternKind::Construct(variant, _) = self.tree.pattern_kind(pattern)
        {
            self.test_variant(todo, span, place, variant, mismatch);
        } else if !has_mismatch {
            // What follows a mismatch is checked even if there can't be one.
            let always = Value::Constant(self.cx.types.boolean(), 1);
            self.go_on_if(todo, span, Name::None, always, mismatch.target);
        }
    }

    pub(crate) fn follow_alternatives(
        &mut self,
        todo: &mut Tasks<'a>,
        plan: Plan,
        span: Span,
        place: Place,
        is_used_up: bool,
        otherwise: Option<Depth>,
    )
        requires plan { HasPlan self.old plan }
        requires place { Has self.old place }
        requires otherwise { CanExit self.old otherwise }
        requires known { IsReady self.old }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let it = Matching {
            span,
            place,
            destination: None,
            is_used_up,
            end: Some(self.open.draft.open(span, Name::None, Op::Block)),
            otherwise,
        };
        then!(self, todo, after self.follow(todo, it, &[], plan), [Task::Close(span)]);
    }

    fn binds_in_alternatives(&self, pattern: Pattern) -> bool
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        let mut walk = Patterns::new(self.tree, pattern);
        while let Some((part, kind)) = walk.next() {
            match kind {
                PatternKind::Binding(_, _, Some(inner)) | PatternKind::Deref(inner) => {
                    walk.push(inner)
                }
                PatternKind::Construct(_, parts) | PatternKind::Slice(parts, ..) => {
                    walk.enter(parts)
                }
                PatternKind::Or(_) if !self.bindings(part).is_empty() => return true,
                _ => {}
            }
        }
        false
    }

    fn follow(&mut self, todo: &mut Tasks<'a>, it: Matching, arms: &'a [Arm], plan: Plan)
        requires it { CanMatch self.old it }
        requires plan { HasPlan self.old plan }
        requires known { IsReady self.old × All (HasArm self.old) arms.now }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (root, chooses_all) = (plan.root(), plan.chooses_all(arms));
        let following = Arc::new(Following {
            plan,
            matching: it,
            arms,
        });
        if chooses_all {
            return self.write_decision(todo, &following, root);
        }
        todo.push(self, Task::Decision(following.clone(), root));
        self.write_unchosen(todo, it, arms, &following.plan);
    }

    pub(crate) fn write_decision(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Following<'a>>,
        node: Node,
    )
        requires it { CanFollow self.old it.now }
        requires known { IsReady self.old × HasNode (plan_of it.now) node }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (span, whole) = (it.matching.span, it.matching.place);
        match it.plan.decision(node) {
            Decision::Branch(path, on_true, on_false) => {
                let branch = Op::Branch(Value::Copy(self.along_route(whole, path)));
                self.open.draft.open(span, Name::None, branch);
                then!(
                    self,
                    todo,
                    [
                        Task::Decision(it.clone(), *on_true),
                        Task::Otherwise(span),
                        Task::Decision(it.clone(), *on_false),
                        Task::Close(span),
                    ]
                );
            }
            Decision::Switch(path, cases) => {
                let place = self.along_route(whole, path);
                let value = self.subject(span, place);
                self.open.draft.open(span, Name::None, Op::Switch(value));
                todo.push(self, Task::Cases(it.clone(), *cases));
            }
            Decision::Try(leaf, later) => {
                let next = self.open.draft.open(span, Name::None, Op::Block);
                then!(self, todo, after self.reach(todo, it, *leaf, Some(next)), [
                    Task::Close(span),
                    Task::Decision(it.clone(), *later),
                ]);
            }
            Decision::Take(leaf) => self.reach(todo, it, *leaf, None),
            Decision::Impossible => {
                // A plan doesn't know when a slice's first element is also its last, or which variant a
                // constant is.
                let needs_proof = it.plan.measures_slice() || it.plan.has_comparison();
                self.abort_if(span, self.checks_at_run_time() && needs_proof);
                self.push(span, Op::Unreachable);
            }
        }
    }

    /// It closes the switch too. A case with no key is the last.
    pub(crate) fn write_cases(&mut self, todo: &mut Tasks<'a>, it: &Arc<Following<'a>>, left: Cases)
        requires it { CanFollow self.old it.now }
        requires known { IsReady self.old × HasCases (plan_of it.now) left }
        requires todo { OwesSwitch self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = it.matching.span;
        let Some((case, node, later)) = it.plan.first_case(left) else {
            return self.open.draft.close(span);
        };
        if let Some(key) = case {
            self.open.draft.arm(span, &[key]);
            todo.push(self, Task::Cases(it.clone(), later));
        } else {
            self.open.draft.otherwise(span);
            todo.push(self, Task::Close(span));
        }
        self.write_decision(todo, it, node);
    }

    /// A row that fails goes on to `next`.
    fn reach(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Following<'a>>,
        leaf: LeafId,
        next: Option<Depth>,
    )
        requires it { CanFollow self.old it.now }
        requires next { CanExit self.old next }
        requires known { IsReady self.old × HasLeaf (plan_of it.now) leaf }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (span, row) = (it.matching.span, it.plan.leaf(leaf));
        match row.outcome {
            Outcome::Mismatch => self.fail(todo, span, it.matching.otherwise),
            Outcome::Match(pattern) => {
                let outside = std::mem::replace(&mut self.chosen, row.chosen.to_vec());
                then!(self, todo, after self.test_others(todo, it, leaf, 0, next), [
                    Task::BindOrConsume(pattern, it.matching.place, it.matching.is_used_up),
                    Task::RestoreChosen(outside),
                    Task::FinishRow(span, it.matching.end),
                ]);
            }
            Outcome::Arm(arm) => self.reach_arm(todo, it, arm, leaf, next),
        }
    }

    fn reach_arm(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Following<'a>>,
        arm: Arm,
        leaf: LeafId,
        next: Option<Depth>,
    )
        requires it { CanFollow self.old it.now }
        requires next { CanExit self.old next }
        requires known { IsReady self.old × HasLeaf (plan_of it.now) leaf × HasArm self.old arm }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = it.matching.span;
        match self.open.draft.find(Target::Arm(arm.pattern())) {
            Some((block, _)) => {
                self.open.draft.open_scope(span);
                then!(self, todo, after self.enter_arm(todo, it, arm, leaf, next), [
                    Task::CloseScope(span),
                    Task::Exit(span, block),
                ]);
            }
            None => {
                let scope = self.open_arm(arm);
                then!(self, todo, after self.enter_arm(todo, it, arm, leaf, next), [
                    Task::ArmBody(it.matching.destination, scope, arm),
                    Task::FinishRow(span, it.matching.end),
                ]);
            }
        }
    }

    fn along_route(&mut self, whole: Place, route: &[(Hop, Pattern)]) -> Place
        requires whole { Has self.old whole }
        requires route { route_patterns route.now ≤ pattern_count self.old }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let mut place = whole;
        for index in 0..route.len() {
            let (hop, pattern) = route[index];
            place = self.hop(place, hop, pattern);
        }
        place
    }

    fn hop(&mut self, place: Place, hop: Hop, pattern: Pattern) -> Place
        requires place { Has self.old place }
        requires known { IsReady self.old × HasPattern self.old pattern }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let span = self.tree.pattern_span(pattern);
        match hop {
            Hop::Deref => self.step(place, Step::Deref, self.tree.pattern_ty(pattern)),
            Hop::Field { variant, index } => self.part(span, place, variant, index, pattern),
            Hop::Element(offset) => self.element_at(place, offset, pattern),
            Hop::AtLeast(count) => self.compare_length(span, place, BinaryOp::Ge, count),
        }
    }

    pub(crate) fn finish_row(&mut self, span: Span, end: Option<Depth>)
        requires end { CanExit self.old end }
        requires known { IsReady self.old }
        ensures { Keeps self.old self.new }
    {
        if let Some(block) = end {
            self.open.draft.exit(span, block);
        }
    }

    /// Runs what is left of a row's tests, and binds its arm's variables, which are declared.
    fn enter_arm(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Following<'a>>,
        arm: Arm,
        leaf: LeafId,
        next: Option<Depth>,
    )
        requires it { CanFollow self.old it.now }
        requires next { CanExit self.old next }
        requires known { IsReady self.old × HasLeaf (plan_of it.now) leaf × HasArm self.old arm }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (pattern, place) = (arm.pattern(), it.matching.place);
        let is_used_up = it.matching.is_used_up && self.can_use_up(pattern, place);
        let outside = std::mem::replace(&mut self.chosen, it.plan.leaf(leaf).chosen.to_vec());
        if let (Some(guard), Some(otherwise)) = (arm.guard(), next) {
            let guarded = Guarded {
                arms: it.arms,
                pattern,
                place,
                guard,
                is_used_up,
            };
            return then!(self, todo, after self.test_others(todo, it, leaf, 0, next), [
                Task::GuardAndBind(guarded, otherwise),
                Task::RestoreChosen(outside),
            ]);
        }
        then!(self, todo, after self.test_others(todo, it, leaf, 0, next), [
            Task::BindOrConsume(pattern, place, is_used_up),
            Task::RestoreChosen(outside),
        ]);
    }

    /// From the one at `first` on. A row that can't fail needs no comparisons.
    pub(crate) fn test_others(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Following<'a>>,
        leaf: LeafId,
        first: usize,
        target: Option<Depth>,
    )
        requires it { CanFollow self.old it.now }
        requires target { CanExit self.old target }
        requires known { IsReady self.old × HasLeaf (plan_of it.now) leaf }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let others = &it.plan.leaf(leaf).others;
        for index in first..others.len() {
            let pattern = others[index].0;
            if target.is_some() || !self.bindings(pattern).is_empty() {
                let place = self.along_route(it.matching.place, &others[index].1);
                return then!(self, todo, after self.test_only(todo, pattern, place, target), [
                    Task::TestOthers(it.clone(), leaf, index + 1, target)
                ]);
            }
        }
    }

    /// Adds a pattern's tests to a row, which becomes one for each choice of alternatives.
    fn narrowed(&self, row: Row, pattern: Pattern, enters_elements: bool) -> Vec<Row>
        requires known { IsReady self.now × HasPattern self.now pattern }
        requires row {
            (row_patterns row ≤ pattern_count self.now) × (row_exprs row ≤ expr_count self.now)
        }
        ensures {
            (bound result row_patterns ≤ pattern_count self.now)
            × (bound result row_exprs ≤ expr_count self.now)
        }
    {
        let mut it = Narrowing {
            rows: vec![row],
            finished: Vec::new(),
            path: Vec::new(),
            waiting: Vec::new(),
            enters_elements,
        };
        self.narrow(&mut it, pattern);
        while let Some(next) = it.waiting.pop() {
            match next {
                Narrow::Part(hop, inner) => {
                    it.path.truncate(inner.depth);
                    it.path.push((hop, inner.pattern));
                    self.narrow(&mut it, inner.pattern);
                }
                Narrow::Alternative(own, inner) => {
                    it.finished.append(&mut it.rows);
                    it.rows.push(own);
                    it.path.truncate(inner.depth);
                    self.narrow(&mut it, inner.pattern);
                }
                Narrow::Join(outside) => {
                    it.finished.append(&mut it.rows);
                    it.rows = std::mem::replace(&mut it.finished, outside);
                }
            }
        }
        it.rows
    }

    /// Adds the tests at the top of a pattern. What is inside it waits.
    fn narrow(&self, it: &mut Narrowing, bound: Pattern)
        requires known { IsReady self.now × HasPattern self.now bound × CanNarrow self.now it.old }
        ensures { CanNarrow self.now it.new }
    {
        let mut pattern = bound;
        while let PatternKind::Binding(_, _, Some(inner)) = self.tree.pattern_kind(pattern) {
            pattern = inner;
        }
        let test = self.test_for(pattern, &it.path);
        if let Some(found) = &test {
            add_test(&mut it.rows, found);
        }

        match self.tree.pattern_kind(pattern) {
            PatternKind::Wild | PatternKind::Binding(..) => {}
            PatternKind::Equal(_) if test.is_some() => {}
            PatternKind::Deref(inner) => {
                let target = it.inner(inner);
                it.waiting.push(Narrow::Part(Hop::Deref, target));
            }
            PatternKind::Construct(variant, fields)
                if !self.is_array_pattern(pattern) || it.enters_elements && self.are_few(fields) =>
                {
                    for &(index, inner) in self.tree.subpatterns(fields).iter().rev() {
                        let field = it.inner(inner);
                        it.waiting
                            .push(Narrow::Part(Hop::Field { variant, index }, field));
                    }
                }
            PatternKind::Slice(parts, rest, _) if it.enters_elements && self.are_few(parts) => {
                self.narrow_slice(it, pattern, parts, rest)
            }
            PatternKind::Or(alternatives) if it.rows.len() < limits::MAX_DECISIONS => {
                let outside = std::mem::replace(&mut it.finished, Vec::new());
                it.waiting.push(Narrow::Join(outside));
                while let Some(original) = it.rows.pop() {
                    for &(_, alternative) in self.tree.subpatterns(alternatives).iter().rev() {
                        let mut own = original.clone();
                        own.leaf.chosen.push(alternative);
                        let inner = it.inner(alternative);
                        it.waiting.push(Narrow::Alternative(own, inner));
                    }
                }
            }
            _ => add_other(&mut it.rows, pattern, &it.path),
        }
    }

    fn are_few(&self, elements: Run) -> bool
        requires known { IsReady self.now × HasRun self.now.tree.now Column.subpatterns elements }
    {
        self.tree.subpatterns(elements).len() <= limits::MAX_DECIDED_ELEMENTS
    }

    fn narrow_slice(&self, it: &mut Narrowing, pattern: Pattern, parts: Run, rest: Option<u32>)
        requires known {
            IsReady self.now × HasPattern self.now pattern × CanNarrow self.now it.old
        }
        requires parts { HasRun self.now.tree.now Column.subpatterns parts }
        ensures { CanNarrow self.now it.new }
    {
        let all = self.tree.subpatterns(parts);
        let least = self.least_length(all.len(), rest);
        if least > 0 {
            self.narrow_length(it, pattern, least, 1);
        }
        if rest.is_none() {
            self.narrow_length(it, pattern, least.saturating_add(1), 0);
        }

        for back in (0..all.len()).rev() {
            let (number, part) = all[back];
            if let Position::Element(offset) = Position::of(number, all.len() - 1 - back, rest) {
                let element = it.inner(part);
                it.waiting.push(Narrow::Part(Hop::Element(offset), element));
            }
        }
    }

    /// The key says whether the slice has at least `count` elements.
    fn narrow_length(&self, it: &mut Narrowing, pattern: Pattern, count: u64, key: u64)
        requires known { HasPattern self.now pattern × CanNarrow self.now it.old }
        ensures { CanNarrow self.now it.new }
    {
        let mut path = it.path.to_vec();
        path.push((Hop::AtLeast(count), pattern));
        add_test(
            &mut it.rows,
            &Test {
                path,
                values: Values::Bool,
                key,
            },
        );
    }

    fn test_for(&self, pattern: Pattern, path: &[(Hop, Pattern)]) -> Option<Test>
        requires known { IsReady self.now × HasPattern self.now pattern }
        ensures { IfSome result (λ it. test_patterns it ≤ route_patterns path.now) }
    {
        let (values, key) = self.key_of(pattern)?;
        Some(Test {
            path: path.to_vec(),
            values,
            key,
        })
    }

    /// For an enum's variant or a literal.
    pub(crate) fn key_of(&self, pattern: Pattern) -> Option<(Values, u64)>
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        let ty = self.tree.pattern_ty(pattern);
        Some(
            match (self.tree.pattern_kind(pattern), self.cx.types.head(ty)) {
                (PatternKind::Construct(variant, _), _) if self.cx.variant_count(ty) > 1 => (
                    Values::Variants(self.cx.variant_count(ty) as usize),
                    variant as u64,
                ),
                (PatternKind::Equal(it), Head::Scalar(Scalar::Bool)) => (
                    Values::Bool,
                    self.cx.bits_of(self.tree, it)?,
                ),
                (PatternKind::Equal(it), Head::Scalar(Scalar::Int(_) | Scalar::Char)) => (
                    Values::Integers,
                    self.cx.bits_of(self.tree, it)?,
                ),
                _ => return None,
            },
        )
    }
}

impl Narrowing {
    fn inner(&self, pattern: Pattern) -> Inner
        ensures { result.pattern ≡ pattern }
    {
        Inner {
            pattern,
            depth: self.path.len(),
        }
    }
}

fn add_test(rows: &mut Vec<Row>, test: &Test)
    ensures exprs { bound rows.new row_exprs ≤ bound rows.old row_exprs }
    ensures patterns {
        bound rows.new row_patterns
        ≤ max (bound rows.old row_patterns) (test_patterns test.now)
    }
{
    for index in 0..rows.len() {
        rows[index].tests.push(test.clone());
    }
}

fn add_other(rows: &mut Vec<Row>, pattern: Pattern, path: &[(Hop, Pattern)])
    ensures exprs { bound rows.new row_exprs ≤ bound rows.old row_exprs }
    ensures patterns {
        bound rows.new row_patterns
        ≤ max (bound rows.old row_patterns) (max (pattern.field-0 + 1) (route_patterns path.now))
    }
{
    for index in 0..rows.len() {
        rows[index].leaf.others.push((pattern, path.to_vec()));
    }
}

fn any_value(outcome: Outcome) -> Row
    ensures {
        (row_patterns result ≤ outcome_patterns outcome)
        × (row_exprs result ≡ outcome_exprs outcome)
    }
{
    Row {
        tests: Vec::new(),
        leaf: Leaf {
            outcome,
            chosen: Vec::new(),
            others: Vec::new(),
        },
    }
}
