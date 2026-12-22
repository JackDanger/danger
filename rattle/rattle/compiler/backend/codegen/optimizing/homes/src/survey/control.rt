// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compound statements, and how often their bodies are thought to run.

ghost { from Rattle.o3_homes.specs.Bounds use IsSurvey, Keeps, OnlyFlows };

use crate::flow::{Jump, Meeting};
use crate::survey::Survey;
use mir::{Arm, Body, Intrinsic, List, Local, Operand, Rvalue, Statement, Walk};

/// How much less often a branch runs that has nothing on its other side.
const RARE: u64 = 8;

/// How much more often a loop's body runs.
const TURNS: u64 = 4;

const HEAVIEST: u64 = 1 << 24;

/// Where an exit leads.
#[derive(Drop)]
enum Target {
    /// To the end of a block, from these points so far.
    End(Vec<u64>),
    /// To the start of a loop.
    Start(u64),
}

/// The targets, and whether each has storage inside that the code may reach. No loan of memory
/// goes along an exit to such a target.
#[derive(Drop)]
struct Targets {
    all: Vec<Target>,
    have_storage: Vec<bool>,
}

impl Targets {
    fn push(&mut self, target: Target) {
        self.all.push(target);
        self.have_storage.push(false);
    }

    fn note_storage(&mut self) {
        if let Some(innermost) = self.have_storage.last_mut() {
            *innermost = true;
        }
    }

    fn pop(&mut self) -> (Option<Target>, bool) {
        let has_storage = matches!(self.have_storage.pop(), Some(true));
        if has_storage {
            self.note_storage();
        }
        (self.all.pop(), has_storage)
    }
}

/// A statement that runs one of its bodies.
#[derive(Drop)]
struct Branches<'a> {
    order: u64,
    weight: u64,
    arms: List<'a, Arm<'a>>,
    last: Option<Body<'a>>,
    /// Where the bodies so far end.
    ends: Vec<u64>,
}

#[derive(Drop)]
enum Scope<'a> {
    Plain,
    Storage(Local),
    Block { order: u64 },
    Loop { start: u64, head: u64, weight: u64 },
    Branch(Branches<'a>),
}

pub(crate) fn body(survey: &mut Survey<'_>, body: Body<'_>)
    requires { IsSurvey survey.old }
    ensures { Keeps survey.old survey.new }
{
    let order = survey.point;
    survey.fall_into_block();
    survey.meet(order);

    let mut walk = Walk::new(body);
    let mut targets = Targets {
        all: Vec::new(),
        have_storage: Vec::new(),
    };
    'walk: loop {
        if let Some(next) = walk.next() {
            survey.step();
            statement(survey, &mut walk, &mut targets, next);
        } else if let Some(scope) = walk.leave() {
            resume(survey, &mut walk, &mut targets, scope);
        } else {
            return;
        }
    }
}

fn statement<'a>(
    survey: &mut Survey<'_>,
    walk: &mut Walk<'a, Scope<'a>>,
    targets: &mut Targets,
    statement: Statement<'a>,
)
    requires { IsSurvey survey.old }
    ensures { Keeps survey.old survey.new }
{
    let order = survey.point;
    match statement {
        Statement::WithStorage(pointer, _, inner) => {
            if survey.is_named(pointer) {
                targets.note_storage();
            }
            survey.open(pointer);
            walk.enter(inner, Scope::Storage(pointer))
        }
        Statement::WithWitness(.., inner) => walk.enter(inner, Scope::Plain),
        Statement::Cond(_, on_true, on_false) => cond(survey, walk, on_true, on_false),
        Statement::Switch(_, arms, last) => switch(survey, walk, arms, last),
        Statement::Block(inner) => {
            targets.push(Target::End(Vec::new()));
            walk.enter(inner, Scope::Block { order });
        }
        Statement::Loop(inner) => {
            survey.fall_into_block();
            survey.meet(order);
            let (start, weight) = (survey.point, survey.weight);
            let head = survey.pause();
            targets.push(Target::Start(start));
            survey.weight = weight.saturating_mul(TURNS).min(HEAVIEST);
            walk.enter(
                inner,
                Scope::Loop {
                    start,
                    head,
                    weight,
                },
            );
        }
        Statement::Exit(depth) => {
            exit(survey, &mut targets.all, depth as usize);
            survey.start_unreachable();
        }
        Statement::Abort(_) | Statement::Unreachable => survey.start_unreachable(),
        Statement::Label(_) => {
            survey.end_loans();
            survey.fall_into_block();
            survey.found.flow.labels.push(survey.point);
        }
        Statement::Return(value) => {
            survey.leaf(Statement::Return(value));
            survey.start_unreachable();
        }
        leaf => {
            if let Some((local, stored)) = relayed(survey, &leaf, walk.rest()) {
                let is_built = matches!(leaf, Statement::Assign(_, Rvalue::Construct(..)));
                survey.relay(local, is_built, stored != local);
            }
            survey.leaf(leaf)
        }
    }
}

/// The local that the statement builds or loads and the one that is stored: the same, or the value
/// that the next statement builds around it.
fn relayed(
    survey: &Survey<'_>,
    statement: &Statement<'_>,
    mut rest: Body<'_>,
) -> Option<(Local, Local)> {
    if let Statement::Assign(_, Rvalue::Load(from)) = statement
        && survey.spare(from.pointer).is_some()
    {
        return None;
    }
    let Statement::Assign(local, value) = statement else {
        return None;
    };
    if !matches!(
        value,
        Rvalue::Construct(..)
            | Rvalue::Load(_)
            | Rvalue::Intrinsic(Intrinsic::Repeat(_) | Intrinsic::Transmute(..), _)
    ) {
        return None;
    }
    let mut stored = *local;
    let mut next = rest.next();
    if let (Rvalue::Construct(..), Some(Statement::Assign(outer, around))) = (value, &next)
        && survey.is_wrapped(*local, around)
    {
        stored = *outer;
        next = rest.next();
    }
    match next {
        Some(Statement::Store(place, Operand::Copy(it)))
            if it == stored && survey.spare(place.pointer).is_none() => { Some((*local, stored)) }
        _ => None,
    }
}

fn cond<'a>(
    survey: &mut Survey<'_>,
    walk: &mut Walk<'a, Scope<'a>>,
    on_true: Body<'a>,
    on_false: Body<'a>,
)
    ensures { OnlyFlows survey.old survey.new }
{
    let share = if on_true.is_empty() || on_false.is_empty() {
        RARE
    } else {
        2
    };
    let branches = Branches {
        order: survey.point,
        weight: survey.weight,
        arms: List::empty(),
        last: Some(on_false),
        ends: Vec::new(),
    };
    survey.weight = (survey.weight / share).max(1);
    survey.start_branch(branches.order);
    walk.enter(on_true, Scope::Branch(branches));
}

fn switch<'a>(
    survey: &mut Survey<'_>,
    walk: &mut Walk<'a, Scope<'a>>,
    arms: List<'a, Arm<'a>>,
    last: Body<'a>,
)
    ensures { OnlyFlows survey.old survey.new }
{
    let share = (arms.len() as u64).saturating_add(1);
    let branches = Branches {
        order: survey.point,
        weight: survey.weight,
        arms,
        last: if is_unreachable(last.clone()) {
            None
        } else {
            Some(last)
        },
        ends: Vec::new(),
    };
    survey.weight = (survey.weight / share).max(1);
    next_branch(survey, walk, branches);
}

/// `lowering` writes no code for such a body.
fn is_unreachable(mut body: Body<'_>) -> bool {
    matches!(body.next(), Some(Statement::Unreachable)) && body.is_empty()
}

fn next_branch<'a>(
    survey: &mut Survey<'_>,
    walk: &mut Walk<'a, Scope<'a>>,
    mut branches: Branches<'a>,
)
    ensures { OnlyFlows survey.old survey.new }
{
    let next = match branches.arms.next() {
        Some(Arm { body, .. }) => Some(body),
        None => branches.last.take(),
    };
    let Some(inner) = next else {
        survey.weight = branches.weight;
        return survey.join(branches.order, &branches.ends);
    };
    survey.start_branch(branches.order);
    walk.enter(inner, Scope::Branch(branches));
}

fn resume<'a>(
    survey: &mut Survey<'_>,
    walk: &mut Walk<'a, Scope<'a>>,
    targets: &mut Targets,
    scope: Scope<'a>,
)
    requires { IsSurvey survey.old }
    ensures { Keeps survey.old survey.new }
{
    match scope {
        Scope::Plain => {}
        Scope::Storage(pointer) => {
            if survey.is_named(pointer) {
                survey.end_loans();
            }
            survey.close(pointer)
        }
        Scope::Block { order } => {
            let (target, has_storage) = targets.pop();
            if let Some(Target::End(mut ends)) = target {
                ends.push(survey.point);
                survey.join(order, &ends);
            }
            if has_storage {
                survey.end_loans();
            }
        }
        Scope::Loop {
            start,
            head,
            weight,
        } => {
            if targets.pop().1 {
                survey.end_loans_at(head);
            }
            survey.jump(survey.point, start);
            survey.weight = weight;
            survey.start_unreachable();
        }
        Scope::Branch(mut branches) => {
            branches.ends.push(survey.point);
            next_branch(survey, walk, branches);
        }
    }
}

/// `lowering` declines an exit that has no target.
fn exit(survey: &mut Survey<'_>, targets: &mut Vec<Target>, depth: usize)
    ensures { OnlyFlows survey.old survey.new }
{
    if depth < targets.len() {
        let index = targets.len() - 1 - depth;
        match &mut targets[index] {
            Target::End(ends) => ends.push(survey.point),
            Target::Start(start) => survey.jump(survey.point, *start),
        }
    }
}

impl<'a> Survey<'a> {
    pub(crate) fn start_block(&mut self)
        ensures { OnlyFlows self.old self.new }
    {
        self.step();
        self.found.flow.starts.push(self.point);
    }

    fn jump(&mut self, from: u64, to: u64)
        ensures { OnlyFlows self.old self.new }
    {
        self.found.flow.jumps.push(Jump { from, to });
    }

    /// Paths meet at the block that has just started.
    fn meet(&mut self, order: u64)
        ensures { OnlyFlows self.old self.new }
    {
        let point = self.point;
        self.found.flow.meetings.push(Meeting { point, order });
    }

    fn start_branch(&mut self, from: u64)
        ensures { OnlyFlows self.old self.new }
    {
        self.start_block();
        self.jump(from, self.point);
    }

    fn fall_into_block(&mut self)
        ensures { OnlyFlows self.old self.new }
    {
        self.start_branch(self.point);
    }

    /// No path leads here, so the code may take any local to have its value.
    fn start_unreachable(&mut self)
        ensures { OnlyFlows self.old self.new }
    {
        let order = self.point;
        self.start_block();
        self.meet(order);
    }

    fn join(&mut self, order: u64, ends: &[u64])
        ensures { OnlyFlows self.old self.new }
    {
        self.start_block();
        for &end in ends {
            self.jump(end, self.point);
        }
        self.meet(order);
    }
}
