// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The statements that hold bodies. Each keeps a `Frame` while one of its bodies is propagated.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use ty_of };
ghost { from Rattle.mir_optimizer.specs.Propagating.Knowledge use room };
ghost { from Rattle.mir_optimizer.specs.Propagating.Propagation use IsReady, arms_left, is_cond };
ghost {
  from Rattle.mir_optimizer.specs.Steps.Propagating use
    AddsTo, AfterArms, CanGoOn, CanOpen, CanResume, Ends, IsOutside, Opens, Ready as Ready_,
    Resumes, at, names_of, run_of, steps, with_rest
};
ghost { from Rattle.mir_optimizer.specs.Traversal.Scoping use WholeNames, below };
ghost { from Rattle.mir_optimizer.specs.Traversal.Walking use IsBranch };
ghost { from Rattle.mir_optimizer.specs.Traversal.Writing use arm_bodies };
ghost { from Rattle.mir_optimizer.types use passes-propagate-bodies-Closing as Closing_variants_ };
ghost { from Rattle.stack.specs.Machine use Goes, borrowed, lifted };
ghost { from Rattle.stack.types use step-Step as Step };
ghost { from RattleLanguage.Proofs.Options use All };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLanguage.Syntax use skip, ◌⨾◌ };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleMirOptimizer.Propagate use IsOrFaults };

use super::facts::Fact;
use super::turns::next_turn;
use super::{Join, Propagator, Spare, assume_key, bits_of, forget, recall, taken, targets_in};
use crate::passes::common::{extend, since};
use crate::table::Table;
use crate::terms::Terms;
use crate::walk::Branch;
use crate::writer::Writer;
use mir::{Body, BodyBuf, Local, Operand, Rvalue, Statement, Ty};
use stack::{Machine, Step};

/// What is left of a statement once one of its bodies has ended.
#[derive(Drop)]
pub enum Closing<'b> {
    /// A branch has become the arm that it takes.
    Nothing,
    /// With the output body around it.
    Storage(BodyBuf, Local, Ty),
    Block(Outside),
    /// With the locals that it assigns.
    Loop(Outside, Table<Local>),
    /// With what the tested local holds there.
    Arm(Outside, Option<Operand>, Box<Arms<'b>>),
}

/// The output body, the facts' mark and the count of assignments from before a body was entered.
#[derive(Drop)]
pub struct Outside {
    body: BodyBuf,
    mark: usize,
    assignments: u32,
}

/// A branch that is partly written.
#[derive(Drop)]
pub struct Arms<'b> {
    /// The local that is tested, and whether the branch is a `Cond`.
    test: (Local, bool),
    original: Branch<'b>,
    left: Branch<'b>,
    join: Join,
    written: Vec<BodyBuf>,
}

#[derive(Drop)]
pub struct Propagation<'x, 't> {
    pub propagator: &'x mut Propagator,
    pub terms: &'x mut Terms<'t>,
    pub out: &'x mut Writer,
}

/// What a statement does next.
type Next<'b> = Step<Body<'b>, Closing<'b>, bool>;

/// A statement whose body is being propagated, and the statements after it.
type Frame<'b> = (Closing<'b>, Body<'b>);

/// A body's value says whether control can go on to what follows.
impl<'x, 't, 'b> Machine<Body<'b>> for Propagation<'x, 't> {
    type Frame = Frame<'b>;

    type Value = bool;

    ghost contract = { borrowed run_of names_of (lifted steps) };

    #[inline(always)]
    fn start(&mut self, body: Body<'b>) -> Step<Body<'b>, Frame<'b>, bool> {
        self.propagator.statements(body, self.terms, self.out)
    }

    #[inline(always)]
    fn resume(&mut self, frame: Frame<'b>, goes_on: bool) -> Step<Body<'b>, Frame<'b>, bool> {
        let (closing, rest) = frame;
        followed_by(self.propagator.close(closing, goes_on, self.out), rest)
    }
}

fn note_tag(spare: &mut Spare, statement: &Statement<'_>)
    ensures { spare.new.counters ≡ spare.old.counters }
{
    match statement {
        Statement::Assign(target, Rvalue::VariantAt(_)) => spare.tag = Some(*target),
        Statement::Switch(..) => {
            spare.has_dropped |= common_arm(&Branch::of(statement), spare.tag).is_some();
        }
        _ => {}
    }
}

fn only_faults(mut body: Body<'_>) -> bool
    ensures { IsTrue result → body_of body ≡ (Syntax.unreachable ⨾ skip) }
{
    match body.next() {
        Some(Statement::Unreachable) => body.is_empty(),
        _ => false,
    }
}

/// Whether both are empty, or the same jump.
fn end_alike(mut a: Body<'_>, mut b: Body<'_>) -> bool
    ensures { IsTrue result → body_of a ≡ body_of b }
{
    let is_same = match (a.next(), b.next()) {
        (None, None) => return true,
        (Some(Statement::Return(x)), Some(Statement::Return(y))) => x == y,
        (Some(Statement::Exit(x)), Some(Statement::Exit(y))) => x == y,
        _ => false,
    };
    is_same && a.is_empty() && b.is_empty()
}

/// Whether some arm ends as `first` does, and the others too or can't be reached.
fn end_like(first: &Body<'_>, mut others: Branch<'_>) -> bool
    ensures { IsTrue result → All (IsOrFaults (body_of first.now)) (arm_bodies others) }
{
    let mut found = false;
    'arms: while let Some(arm) = others.next_arm() {
        if end_alike(arm.body.clone(), first.clone()) {
            found = true;
        } else if !only_faults(arm.body.clone()) {
            return false;
        }
    }
    found
}

/// The first arm, if it serves for all. A switch on a computed value stays, since later passes part
/// the code after it by its arms. So does one with a single arm, which tells what it tests.
fn common_arm<'b>(branch: &Branch<'b>, tag: Option<Local>) -> Option<Body<'b>>
    ensures {
        IfSome result λ it.
          (is_cond branch.now ≡ false)
          × ((rest : _) × (arm_bodies branch.now ≡ body_of it ∷ rest)
              × All (IsOrFaults (body_of it)) rest)
    }
{
    let is_tag = matches!(branch.test(), Operand::Copy(tested) if Some(tested) == tag);
    if !is_tag || branch.is_cond() {
        return None;
    }
    let mut others = branch.copy();
    let first = others.next_arm()?;
    if end_like(&first.body, others) {
        Some(first.body.clone())
    } else {
        None
    }
}

#[inline(always)]
fn followed_by<'b>(step: Next<'b>, rest: Body<'b>) -> Step<Body<'b>, Frame<'b>, bool>
    ensures { result ≡ with_rest step rest }
{
    match step {
        Step::Done(true) => Step::Tail(rest),
        Step::Done(false) => Step::Done(false),
        Step::Tail(inner) => Step::Call(inner, (Closing::Nothing, rest)),
        Step::Call(inner, closing) => Step::Call(inner, (closing, rest)),
    }
}

impl Propagator {
    /// Goes as far as the first body inside this one.
    #[inline(always)]
    fn statements<'b>(
        &mut self,
        mut body: Body<'b>,
        terms: &mut Terms<'_>,
        out: &mut Writer,
    ) -> Step<Body<'b>, Frame<'b>, bool>
        requires { Ready_ self.old terms.old (body_of body) }
        ensures {
            Goes steps
              (at self.old terms.old out.old)
              body
              (at self.new terms.new out.new)
              result
        }
    {
        'statements: loop {
            let from = body.clone();
            let Some(statement) = body.next() else {
                return Step::Done(true);
            };
            if let Some(turn) = self.turn_of(&statement) {
                return followed_by(self.block(turn, out), from);
            }
            match followed_by(self.statement(statement, terms, out), body) {
                Step::Tail(rest) => body = rest,
                step => return step,
            }
        }
    }

    /// The body of a loop whose next turn is to be written out before it.
    #[inline(always)]
    fn turn_of<'b>(&mut self, statement: &Statement<'b>) -> Option<Body<'b>>
        requires ready { IsReady self.old }
        requires names { WholeNames (below (room self.old.knowledge)) (statement_of statement.now) }
        ensures ready { IsReady self.new }
        ensures same { self.new ≡ record self.old { spare = self.new.spare } }
        ensures turn { IfSome result λ it. statement_of statement.now ≡ Syntax.loop (body_of it) }
    {
        self.spare.leave(self.is_exited.len());
        note_tag(&mut self.spare, statement);
        let Statement::Loop(inner) = statement else {
            self.spare.pass(self.is_exited.len());
            return None;
        };
        let is_outermost = self.spare.turn.is_none();
        let turn = next_turn(inner.clone(), &self.knowledge, &self.storages, is_outermost)?;
        self.spare.take(turn, self.is_exited.len())?;
        Some(inner.clone())
    }

    #[inline(always)]
    fn statement<'b>(
        &mut self,
        statement: Statement<'b>,
        terms: &mut Terms<'_>,
        out: &mut Writer,
    ) -> Next<'b>
        requires { Ready_ self.old terms.old (statement_of statement ⨾ skip) }
        ensures {
            Ends
              (at self.old terms.old out.old)
              (statement_of statement ⨾ skip)
              (at self.new terms.new out.new)
              result
        }
    {
        match statement {
            Statement::Block(inner) => self.block(inner, out),
            Statement::Loop(inner) => self.repeat(inner, out),
            Statement::WithStorage(pointer, ty, inner) => self.storage(pointer, ty, inner, out),
            Statement::Cond(..) => self.branch(&statement, out),
            Statement::Switch(..) => self.branch(&statement, out),
            _ => Step::Done(self.simple(statement, terms, out)),
        }
    }

    #[inline(always)]
    fn close<'b>(&mut self, closing: Closing<'b>, goes_on: bool, out: &mut Writer) -> Next<'b>
        requires { CanResume self.old out.old closing goes_on }
        ensures { Resumes self.old out.old closing goes_on self.new out.new result }
    {
        match closing {
            Closing::Nothing => Step::Done(goes_on),
            Closing::Storage(outer, pointer, ty) => {
                out.close_storage(outer, pointer, ty);
                Step::Done(goes_on)
            }
            Closing::Block(outside) => Step::Done(self.end_block(outside, goes_on, out)),
            Closing::Loop(outside, targets) => Step::Done(self.end_loop(outside, &targets, out)),
            Closing::Arm(outside, value, mut arms) => {
                self.end_arm(outside, value, &mut arms, goes_on, out);
                self.next_arm(arms, out)
            }
        }
    }

    #[inline(always)]
    fn open(&self, out: &mut Writer) -> Outside
        ensures { IsOutside self.now out.old out.new result }
    {
        Outside {
            mark: self.knowledge.facts.mark(),
            assignments: self.assigned.len(),
            body: out.open(),
        }
    }

    #[inline(always)]
    fn storage<'b>(&mut self, pointer: Local, ty: Ty, inner: Body<'b>, out: &mut Writer) -> Next<'b>
        requires { CanOpen self.old (Syntax.with_storage pointer (ty_of ty) (body_of inner)) }
        ensures {
            Opens self.old out.old
              (Syntax.with_storage pointer (ty_of ty) (body_of inner))
              self.new out.new result
        }
    {
        self.record(pointer, Fact::Storage(ty));
        let outer = out.open();
        Step::Call(inner, Closing::Storage(outer, pointer, ty))
    }

    #[inline(always)]
    fn block<'b>(&mut self, inner: Body<'b>, out: &mut Writer) -> Next<'b>
        ensures {
            Opens self.old out.old (Syntax.block (body_of inner)) self.new out.new result
        }
    {
        let outside = self.open(out);
        self.is_exited.push(false);
        Step::Call(inner, Closing::Block(outside))
    }

    fn end_block(&mut self, outside: Outside, goes_on: bool, out: &mut Writer) -> bool
        requires { CanResume self.old out.old (Closing_variants_.Block outside) goes_on }
        ensures {
            Resumes self.old out.old
              (Closing_variants_.Block outside)
              goes_on self.new out.new
              (Step.Done result)
        }
    {
        let is_exited = self.leave_target();
        out.close_block(outside.body);
        if !is_exited {
            return goes_on;
        }
        // The only way out is the last statement, so what was known there stays.
        if !goes_on && self.is_fresh(self.is_exited.len()) {
            return true;
        }

        let kept = self
            .kept
            .at_end(&self.knowledge, self.is_exited.len(), goes_on);
        self.knowledge.facts.restore(outside.mark);
        forget(
            &mut self.knowledge.facts,
            since(&self.assigned, outside.assignments),
        );
        kept.regain(&mut self.knowledge.facts);
        true
    }

    fn is_fresh(&self, level: u32) -> bool
        ensures { IsTrue result → self.now.fresh ≡ Some level }
    {
        matches!(self.fresh, Some(it) if it == level)
    }

    /// Says whether there is an exit to the innermost block or loop.
    fn leave_target(&mut self) -> bool
        requires { 0 < length self.old.is_exited }
        ensures { self.old ≡ record self.new { is_exited = self.new.is_exited ++ [ result ] } }
    {
        self.is_exited.pop().unwrap()
    }

    #[inline(always)]
    fn repeat<'b>(&mut self, inner: Body<'b>, out: &mut Writer) -> Next<'b>
        requires { CanOpen self.old (Syntax.loop (body_of inner)) }
        ensures {
            Opens self.old out.old (Syntax.loop (body_of inner)) self.new out.new result
        }
    {
        let targets = targets_in(inner.clone(), self.knowledge.types.len());
        forget(&mut self.knowledge.facts, since(&targets, 0));
        self.scratch.last_computed = None;

        let outside = self.open(out);
        self.is_exited.push(false);
        Step::Call(inner, Closing::Loop(outside, targets))
    }

    /// A loop is only left through a block around it, which restores the facts.
    fn end_loop(&mut self, outside: Outside, targets: &Table<Local>, out: &mut Writer) -> bool
        requires { 0 < length self.old.is_exited }
        ensures {
            (goes_on : _)
            → Resumes self.old out.old
                (Closing_variants_.Loop outside targets.now)
                goes_on self.new out.new
                (Step.Done result)
        }
    {
        self.leave_target();
        self.fresh = None;
        out.close_loop(outside.body);
        self.knowledge.facts.restore(outside.mark);

        // Code that can't run assigns nothing, but its targets have been forgotten too.
        self.assigned.truncate(outside.assignments);
        extend(&mut self.assigned, targets, 0);
        false
    }

    #[inline(always)]
    fn branch<'b>(&mut self, statement: &Statement<'b>, out: &mut Writer) -> Next<'b>
        requires branch { IsBranch (statement_of statement.now) }
        requires ready { CanOpen self.old (statement_of statement.now) }
        ensures { Opens self.old out.old (statement_of statement.now) self.new out.new result }
    {
        let branch = Branch::of(statement);
        if let Some(common) = common_arm(&branch, self.spare.tag) {
            return Step::Tail(common);
        }
        let test = self.knowledge.value(branch.test());
        let Operand::Copy(tested) = test else {
            return Step::Tail(taken(branch, bits_of(test)));
        };

        let arms = Arms {
            test: (tested, branch.is_cond()),
            left: branch.copy(),
            original: branch,
            join: Join {
                is_reached: false,
                assigned: Table::new(),
                only: None,
            },
            written: out.no_arms(),
        };
        self.next_arm(Box::new(arms), out)
    }

    #[inline(always)]
    fn next_arm<'b>(&mut self, mut arms: Box<Arms<'b>>, out: &mut Writer) -> Next<'b>
        requires { CanGoOn self.old out.old arms }
        ensures { AfterArms self.old out.old arms self.new out.new result }
    {
        let Some(arm) = arms.left.next_arm() else {
            return Step::Done(self.end_branch(&mut arms, out));
        };

        let outside = self.open(out);
        let value = assume_key(&mut self.knowledge, arms.test, arm.keys);
        Step::Call(arm.body, Closing::Arm(outside, value, arms))
    }

    fn end_arm(
        &mut self,
        outside: Outside,
        value: Option<Operand>,
        arms: &mut Arms<'_>,
        goes_on: bool,
        out: &mut Writer,
    )
        ensures { AddsTo self.old out.old outside value arms.old goes_on self.new out.new arms.new }
    {
        arms.join
            .add(goes_on, value, &self.assigned, outside.assignments);
        self.knowledge.facts.restore(outside.mark);
        out.close_arm(outside.body, &mut arms.written);
    }

    fn end_branch(&mut self, arms: &mut Arms<'_>, out: &mut Writer) -> bool
        requires arms { CanGoOn self.old out.old arms.old }
        requires last { arms_left arms.old.left ≡ [] }
        ensures { AfterArms self.old out.old arms.old self.new out.new (Step.Done result) }
    {
        let written = std::mem::take(&mut arms.written);
        out.write_branch(Operand::Copy(arms.test.0), &arms.original, written);
        recall(&mut self.knowledge.facts, arms.test.0, arms.join.only);
        forget(&mut self.knowledge.facts, since(&arms.join.assigned, 0));
        self.fresh = None;
        arms.join.is_reached
    }
}
