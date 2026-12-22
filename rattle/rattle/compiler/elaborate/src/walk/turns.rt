// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Trying a `match`'s arms in turn, so that each is written once.
//!
//! A run of arms that test the same place next shares one switch. If the arms of a case all fail,
//! control leaves the switch, and goes on to the arms after the run.

ghost { from Rattle.elaborate.specs.Internal.Ends use past };
ghost { from Rattle.elaborate.specs.Internal.Scheduling use IsSettled, OwesSwitch, Settles };
ghost {
  from Rattle.elaborate.specs.Internal.Walking use
    CanExit, CanMatch, CanTry, Has, HasArm, HasPattern, HasProbe, IsReady, Keeps, depth_of
};
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Quantifiers use All };

use crate::Flaw;
use crate::decisions::Plan;
use crate::draft::Depth;
use crate::exhaustive::may_both_match;
use crate::op::{Name, Op, Value};
use crate::place::{Place, Step};
use crate::subtrees::Patterns;
use crate::walk::Walk;
use crate::walk::effects::Effect;
use crate::walk::guards::Guarded;
use crate::walk::nested::Matching;
use crate::walk::patterns::Mismatch;
use crate::walk::task::Task;
use crate::walk::tasks::{Tasks, then};
use std::collections::HashMap;
use std::sync::Arc;
use typeck::{Arm, Pattern, PatternKind};
use types::{Head, Scalar};
use walk::Preorder;

/// A part of a pattern that needs a test. A variant's fields have probes of their own.
#[derive(Clone, Copy)]
struct Probe {
    pattern: Pattern,
    place: Place,
    /// What a switch would look at. A `|` may go through references first.
    subject: Place,
}

#[derive(Drop)]
pub(crate) struct Trying<'a> {
    matching: Matching,
    arms: &'a [Arm],
    /// Those of each arm, from left to right.
    probes: Vec<Probe>,
}

/// An arm, and the probes that it has still to pass.
#[derive(Clone, Copy)]
pub(crate) struct Turn {
    arm: usize,
    next: usize,
    end: usize,
    guard: Option<Effect>,
    /// Whether it joins no more runs.
    is_alone: bool,
}

/// The arms of a run that want the same keys.
#[derive(Drop)]
pub(crate) struct Group {
    keys: Vec<u64>,
    turns: Vec<Turn>,
}

/// No key is in two of its groups.
#[derive(Drop)]
struct Grouping {
    groups: Vec<Group>,
    group_of: HashMap<u64, usize>,
    most_keys: usize,
}

impl Grouping {
    /// Says whether it fits.
    fn add(&mut self, keys: Vec<u64>, turn: Turn) -> bool {
        if let Some(index) = self.group_with_any(&keys) {
            let fits = index < self.groups.len() && self.groups[index].keys == keys;
            if fits {
                self.groups[index].turns.push(turn);
            }
            return fits;
        }

        if self.group_of.len().saturating_add(keys.len()) > self.most_keys {
            return false;
        }
        for &key in &keys {
            self.group_of.insert(key, self.groups.len());
        }
        let turns = vec![turn];
        self.groups.push(Group { keys, turns });
        true
    }

    fn group_with_any(&self, keys: &[u64]) -> Option<usize> {
        for key in keys {
            if let Some(&index) = self.group_of.get(key) {
                return Some(index);
            }
        }
        None
    }
}

impl<'a> Walk<'a> {
    pub(crate) fn in_turn(&mut self, todo: &mut Tasks<'a>, it: Matching, arms: &'a [Arm])
        requires it { CanMatch self.old it }
        requires known { IsReady self.old × All (HasArm self.old) arms.now }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (probes, turns) = self.first_turns(arms, it.place);
        self.push(it.span, Op::Mention(it.place));
        let end = Some(self.open.draft.open(it.span, Name::None, Op::Block));
        let trying = Arc::new(Trying {
            matching: Matching { end, ..it },
            arms,
            probes,
        });
        then!(self, todo, after self.take_turns(todo, &trying, turns), [
            Task::Push(it.span, Op::Unreachable),
            Task::Close(it.span),
        ]);
    }

    /// An arm that a plan never chooses still has to be checked, so it goes in a branch that isn't taken.
    pub(crate) fn write_unchosen(
        &mut self,
        todo: &mut Tasks<'a>,
        it: Matching,
        arms: &'a [Arm],
        plan: &Plan,
    )
        requires it { CanMatch self.old it }
        requires known { IsReady self.old × All (HasArm self.old) arms.now }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let (probes, mut turns) = self.first_turns(arms, it.place);
        turns.retain(|turn| matches!(arms.get(turn.arm), Some(arm) if plan.ways_to(*arm) == 0));
        let otherwise = Some(self.open.draft.open(it.span, Name::None, Op::Block));
        let trying = Arc::new(Trying {
            matching: Matching { otherwise, ..it },
            arms,
            probes,
        });
        let never = Value::Constant(self.cx.types.boolean(), 0);
        then!(self, todo, after self.go_on_if(todo, it.span, Name::None, never, otherwise), [
            Task::Turns(trying, turns),
            Task::Close(it.span),
        ]);
    }

    /// The first turn comes last.
    fn first_turns(&mut self, arms: &[Arm], place: Place) -> (Vec<Probe>, Vec<Turn>)
        requires place { Has self.old place }
        requires known { IsReady self.old × All (HasArm self.old) arms.now }
        ensures keeps { Keeps self.old self.new }
        ensures probes { All (HasProbe self.new) result.0 }
    {
        let (mut probes, mut turns) = (Vec::new(), Vec::new());
        for index in 0..arms.len() {
            let (arm, next) = (arms[index], probes.len());
            self.add_probes(arm.pattern(), place, &mut probes);
            turns.push(Turn {
                arm: index,
                next,
                end: probes.len(),
                guard: match arm.guard() {
                    Some(guard) => Some(self.effect_of(guard)),
                    None => None,
                },
                is_alone: index + 1 == arms.len(),
            });
        }
        turns.reverse();
        (probes, turns)
    }

    fn add_probes(&mut self, whole: Pattern, matched: Place, probes: &mut Vec<Probe>)
        requires place { Has self.old matched }
        requires probes { All (HasProbe self.old) probes.old }
        requires known { IsReady self.old × HasPattern self.old whole }
        ensures keeps { Keeps self.old self.new }
        ensures probes { All (HasProbe self.new) probes.new }
    {
        let mut walk = Preorder::new(probe(whole, matched));
        while let Some(it) = walk.next() {
            if self.enter_parts(it, &mut walk) {
                let subject = self.behind_alternatives(it);
                probes.push(Probe { subject, ..it });
            }
        }
    }

    /// Says whether the pattern itself needs a test.
    fn enter_parts(&mut self, it: Probe, walk: &mut Preorder<Probe>) -> bool
        requires it { HasProbe self.old it }
        requires walk { All (HasProbe self.old) walk.old }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures walk { All (HasProbe self.new) walk.new }
    {
        match self.tree.pattern_kind(it.pattern) {
            PatternKind::Wild | PatternKind::Binding(_, _, None) => {}
            PatternKind::Binding(_, _, Some(inner)) => walk.push(probe(inner, it.place)),
            PatternKind::Deref(inner) => {
                let pointee = self.step(it.place, Step::Deref, self.tree.pattern_ty(inner));
                walk.push(probe(inner, pointee));
            }
            PatternKind::Construct(variant, fields) if !self.is_array_pattern(it.pattern) => {
                for &(index, inner) in self.tree.subpatterns(fields).iter().rev() {
                    let field = self.field(it.place, variant, index, self.tree.pattern_ty(inner));
                    walk.push(probe(inner, field));
                }
                return self.look_at_variant(it.place);
            }
            _ => return true,
        }
        false
    }

    fn behind_alternatives(&mut self, it: Probe) -> Place
        requires it { HasProbe self.old it }
        requires known { IsReady self.old }
        ensures keeps { Keeps self.old self.new }
        ensures has { Has self.new result }
    {
        let (mut pattern, mut place) = (it.pattern, it.place);
        loop {
            match self.tree.pattern_kind(pattern) {
                PatternKind::Deref(inner) => {
                    place = self.step(place, Step::Deref, self.tree.pattern_ty(inner));
                    pattern = inner;
                }
                PatternKind::Or(all)
                    if let Some(&(_, first)) = self.tree.subpatterns(all).first() => {
                    pattern = first
                }
                _ => return place,
            }
        }
    }

    /// The next one is last.
    pub(crate) fn take_turns(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Trying<'a>>,
        mut turns: Vec<Turn>,
    )
        requires it { CanTry self.old it.now }
        requires known { IsReady self.old }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Some(first) = turns.pop() else {
            return;
        };
        if let Some(probe) = self.shared_probe(it, first)
            && let Some(groups) = self.take_run(it, first, probe, &mut turns)
        {
            return then!(self, todo, after self.switch_on(todo, it, probe, groups), [
                Task::Turns(it.clone(), turns)
            ]);
        }
        let has_later = !turns.is_empty();
        then!(self, todo, after self.take_turn(todo, it, first, has_later), [
            Task::Turns(it.clone(), turns)
        ]);
    }

    /// Its next one, if a switch may make that test.
    fn shared_probe(&self, it: &Arc<Trying<'a>>, turn: Turn) -> Option<Probe>
        requires it { CanTry self.now it.now }
        ensures { IfSome result (HasProbe self.now) }
    {
        if turn.is_alone || turn.next >= turn.end.min(it.probes.len()) {
            return None;
        }
        Some(it.probes[turn.next])
    }

    /// Takes the later arms that share a switch with the first, unless a switch would save no test.
    ///
    /// An arm that fits no case, such as a range, is left for afterwards. A guard that does more
    /// than read ends the run, since each later arm is checked as if that guard had run.
    fn take_run(
        &self,
        it: &Arc<Trying<'a>>,
        first: Turn,
        probe: Probe,
        later: &mut Vec<Turn>,
    ) -> Option<Vec<Group>>
        requires it { CanTry self.now it.now }
        requires known { IsReady self.now × HasProbe self.now probe }
    {
        // A branch has room for one key, as its other side leads to the arms after the run.
        let mut run = Grouping {
            groups: Vec::new(),
            group_of: HashMap::new(),
            most_keys: if self.is_bool(probe.subject) {
                1
            } else {
                usize::MAX
            },
        };
        if !self.join(&mut run, first, probe) {
            return None;
        }

        let mut saves_a_test = run.group_of.len() > 1 && self.is_decided_by_key(probe);
        let mut left = Vec::new();
        let mut last = first;
        while matches!(last.guard, None | Some(Effect::Reads))
            && left.len() < limits::MAX_OVERTAKEN_ARMS
            && let Some(&turn) = later.last()
            && let Some(next) = self.shared_probe(it, turn)
            && next.subject == probe.subject
        {
            later.pop();
            if self.may_overtake(it, turn, next, &left) && self.join(&mut run, turn, next) {
                saves_a_test = true;
            } else {
                left.push(turn);
            }
            last = turn;
        }

        left.reverse();
        later.append(&mut left);
        if saves_a_test { Some(run.groups) } else { None }
    }

    /// Says whether it fits.
    fn join(&self, run: &mut Grouping, mut turn: Turn, probe: Probe) -> bool
        requires known { IsReady self.now × HasProbe self.now probe }
    {
        let Some(keys) = self.wanted_keys(probe.pattern) else {
            return false;
        };
        if self.is_decided_by_key(probe) {
            turn.next = turn.next.saturating_add(1);
        } else {
            turn.is_alone = true;
        }
        run.add(keys, turn)
    }

    /// Whether an arm may be tried before some earlier ones. It mustn't fail once it has its key, or
    /// they would be checked as if they came after its other tests.
    fn may_overtake(&self, it: &Arc<Trying<'a>>, turn: Turn, probe: Probe, earlier: &[Turn]) -> bool
        requires it { CanTry self.now it.now }
        requires known { IsReady self.now × HasProbe self.now probe }
    {
        let may_fail = turn.guard.is_some()
            || turn.next.saturating_add(1) < turn.end
            || !self.is_decided_by_key(probe);
        for &other in earlier {
            let Some(theirs) = self.shared_probe(it, other) else {
                return false;
            };
            if may_fail || may_both_match(&self.cx, self.tree, theirs.pattern, probe.pattern) {
                return false;
            }
        }
        true
    }

    /// In order, if each value that matches has one of them.
    fn wanted_keys(&self, pattern: Pattern) -> Option<Vec<u64>>
        requires known { IsReady self.now × HasPattern self.now pattern }
    {
        let (mut keys, mut walk) = (Vec::new(), Patterns::new(self.tree, pattern));
        while let Some((part, kind)) = walk.next() {
            match kind {
                PatternKind::Deref(inner) => walk.push(inner),
                PatternKind::Or(alternatives) => walk.enter(alternatives),
                _ => keys.push(self.key_of(part)?.1),
            }
        }
        keys.sort_unstable();
        keys.dedup();
        Some(keys)
    }

    /// Any other `|` is tested again in its case.
    fn is_decided_by_key(&self, probe: Probe) -> bool
        requires known { IsReady self.now × HasProbe self.now probe }
    {
        !matches!(self.tree.pattern_kind(probe.pattern), PatternKind::Or(_))
            || self.keys_of(probe.pattern).is_some()
    }

    fn is_bool(&self, place: Place) -> bool
        requires known { IsReady self.now × Has self.now place }
    {
        self.cx.types.head(self.ty_of(place)) == Head::Scalar(Scalar::Bool)
    }

    fn switch_on(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Trying<'a>>,
        probe: Probe,
        mut groups: Vec<Group>,
    )
        requires it { CanTry self.old it.now }
        requires known { IsReady self.old × HasProbe self.old probe }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if self.is_bool(probe.subject)
            && let Some(only) = groups.pop()
        {
            return self.branch_on(todo, it, probe, only);
        }
        let span = self.tree.pattern_span(probe.pattern);
        let value = self.subject(span, probe.subject);
        self.open.draft.open(span, Name::None, Op::Switch(value));
        groups.reverse();
        self.write_groups(todo, it, groups);
    }

    fn branch_on(&mut self, todo: &mut Tasks<'a>, it: &Arc<Trying<'a>>, probe: Probe, group: Group)
        requires it { CanTry self.old it.now }
        requires known { IsReady self.old × HasProbe self.old probe }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Group { keys, mut turns } = group;
        turns.reverse();
        let (on_true, on_false) = if keys.contains(&0) {
            (Vec::new(), turns)
        } else {
            (turns, Vec::new())
        };

        let span = self.tree.pattern_span(probe.pattern);
        self.open
            .draft
            .open(span, Name::None, Op::Branch(Value::Copy(probe.subject)));
        then!(
            self,
            todo,
            [
                Task::Turns(it.clone(), on_true),
                Task::Otherwise(span),
                Task::Turns(it.clone(), on_false),
                Task::Close(span),
            ]
        );
    }

    /// The next one is last. It closes the switch too.
    pub(crate) fn write_groups(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Trying<'a>>,
        mut groups: Vec<Group>,
    )
        requires it { CanTry self.old it.now }
        requires known { IsReady self.old }
        requires todo { OwesSwitch self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = it.matching.span;
        let Some(Group { keys, mut turns }) = groups.pop() else {
            self.open.draft.otherwise(span);
            return self.open.draft.close(span);
        };
        if keys.is_empty() {
            self.cx.flaw(span, Flaw::WrongShape);
            return self.open.draft.close(span);
        }
        turns.reverse();
        self.open.draft.arm(span, &keys);
        then!(
            self,
            todo,
            [
                Task::Turns(it.clone(), turns),
                Task::Groups(it.clone(), groups)
            ]
        );
    }

    /// `has_later` says whether some arm is reached only if this one fails.
    fn take_turn(&mut self, todo: &mut Tasks<'a>, it: &Arc<Trying<'a>>, turn: Turn, has_later: bool)
        requires it { CanTry self.old it.now }
        requires known { IsReady self.old }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let span = it.matching.span;
        if turn.arm >= it.arms.len() {
            return self.cx.flaw(span, Flaw::ForeignNode);
        }
        let arm = it.arms[turn.arm];
        let next = self.open.draft.open(
            self.tree.pattern_span(arm.pattern()),
            Name::None,
            Op::Block,
        );
        let scope = self.open.draft.open_scope(self.tree.span(arm.body()));
        then!(self, todo, after self.try_arm(todo, it, arm, turn, next, has_later), [
            Task::ArmBody(it.matching.destination, scope, arm),
            Task::FinishRow(span, it.matching.end),
            Task::Close(span),
        ]);
    }

    /// Tests an arm, and binds its variables in the innermost scope. If it fails, it goes on to `next`.
    fn try_arm(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Trying<'a>>,
        arm: Arm,
        turn: Turn,
        next: Depth,
        has_later: bool,
    )
        requires it { CanTry self.old it.now }
        requires next { next < depth_of self.old }
        requires known { IsReady self.old × HasArm self.old arm }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let Matching { span, place, .. } = it.matching;
        let is_used_up = it.matching.is_used_up && self.can_use_up(arm.pattern(), place);
        let (pattern, scope) = (arm.pattern(), self.open.draft.innermost_scope());

        // The last arm's pattern can't fail, if those before it were tried.
        let is_last = turn.arm >= it.arms.len().saturating_sub(1);
        let target = exit_if(!is_last || it.matching.otherwise.is_some(), next);
        let kept = exit_if(has_later, next);
        let mismatch = Mismatch {
            target,
            unpacks: false,
        };
        if let Some(guard) = arm.guard() {
            let guarded = Guarded {
                arms: it.arms,
                pattern,
                place,
                guard,
                is_used_up,
            };
            if self.first_to_choose(pattern).is_some() {
                self.declare_bindings(scope, pattern);
                return self.guard_each_choice(todo, guarded, next);
            }
            then!(self, todo, after self.pass_probes(todo, it, turn, target), [
                Task::Guard(guarded, next),
                Task::KeepReachable(span, kept),
                Task::DeclareBindings(scope, pattern),
                Task::BindOrConsume(pattern, place, is_used_up),
            ]);
        } else if let Some(plan) = self.plan_alternatives(pattern, mismatch) {
            self.declare_bindings(scope, pattern);
            self.match_alternatives(todo, plan, pattern, place, is_used_up, mismatch);
        } else {
            then!(self, todo, after self.pass_probes(todo, it, turn, target), [
                Task::KeepReachable(span, kept),
                Task::DeclareBindings(scope, pattern),
                Task::BindOrConsume(pattern, place, is_used_up),
            ]);
        }
    }

    pub(crate) fn pass_probes(
        &mut self,
        todo: &mut Tasks<'a>,
        it: &Arc<Trying<'a>>,
        turn: Turn,
        target: Option<Depth>,
    )
        requires it { CanTry self.old it.now }
        requires target { CanExit self.old target }
        requires known { IsReady self.old }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        if turn.next >= turn.end.min(it.probes.len()) {
            return;
        }
        let rest = Turn {
            next: turn.next + 1,
            ..turn
        };
        then!(self, todo, after self.pass_probe(todo, it.probes[turn.next], target), [
            Task::Probes(it.clone(), rest, target)
        ]);
    }

    fn pass_probe(&mut self, todo: &mut Tasks<'a>, it: Probe, target: Option<Depth>)
        requires target { CanExit self.old target }
        requires known { IsReady self.old × HasProbe self.old it }
        requires todo { IsSettled self.old todo.old }
        ensures { Settles self.old self.new todo.new }
    {
        let mismatch = Mismatch {
            target,
            unpacks: false,
        };
        match self.tree.pattern_kind(it.pattern) {
            PatternKind::Construct(variant, _) if !self.is_array_pattern(it.pattern) => {
                let span = self.tree.pattern_span(it.pattern);
                self.test_variant(todo, span, it.place, variant, mismatch);
            }
            _ => self.test(todo, it.pattern, it.place, mismatch),
        }
    }
}

fn probe(pattern: Pattern, place: Place) -> Probe
    ensures { (result.pattern ≡ pattern) × (result.place ≡ place) × (result.subject ≡ place) }
{
    Probe {
        pattern,
        place,
        subject: place,
    }
}

fn exit_if(is_needed: bool, block: Depth) -> Option<Depth>
    ensures { past result ≤ block + 1 }
{
    if is_needed { Some(block) } else { None }
}
