// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Cuts a body into pieces, so that each label starts one. It works from the end to the start.

ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use operand_of };
ghost { use Rattle.resume.specs.Cutting };
ghost { from Rattle.resume.specs.Pieces use pending_of };
ghost { use Rattle.resume.specs.Steps };
ghost {
  from Rattle.resume.specs.Steps use
    GoesOnWith, Takes, cutting, of_body, of_frame, of_statement, of_task, outcome
};
ghost { from Rattle.stack.specs.Machine use lifted };
ghost { use RattleLanguage.Syntax };
ghost { from RattleLemmas.Options use IfSome };

use crate::pieces::{END, Pending, Pieces, Target};
use limits::MAX_SPECIALIZED_COROUTINE_BYTES;
use mir::{AbortKind, AllStatements, Arm, ArmBuf, Body, BodyBuf, List, Local, Operand, Statement};
use stack::{Machine, Stack};

/// A statement is searched for labels again in each body around it, up to about this often.
const MOST_SEARCHES: usize = 16;

/// Code that starts at whichever label the tag names, or else aborts.
pub(crate) fn dispatch(tag: Local, label_count: u32, body: Body<'_>) -> Option<BodyBuf>
    ensures { IfSome result λ it. Cutting.Dispatches tag label_count (body_of body) (body_of it) }
{
    let mut cutter = Cutter {
        pieces: Pieces::new(),
        labels: Stack::new(),
        exits: Vec::new(),
        searched: 0,
    };
    stack::run(&mut cutter, Task::Body(body, END))?;

    let Cutter { pieces, labels, .. } = cutter;
    let start = switch_on_tag(&pieces, tag, label_count, labels)?;
    Some(pieces.after(start))
}

#[derive(Drop)]
struct Cutter {
    pieces: Pieces,
    labels: Stack<(u32, Target)>,
    /// Where an exit goes from the current body, innermost first.
    exits: Vec<Target>,
    /// In bytes.
    searched: usize,
}

/// Each has the piece that follows it.
#[derive(Drop)]
enum Task<'a> {
    Body(Body<'a>, Target),
    /// It has a label.
    Statement(Statement<'a>, Target),
    Arms(List<'a, Arm<'a>>, Body<'a>, Target),
}

/// What some code runs before its first piece. For a switch's arms, `code` is that of the last.
#[derive(Drop)]
struct Start<'a> {
    code: Pending,
    arms: Stack<(List<'a, u128>, Pending)>,
}

/// Each is named for the code that is being cut, and keeps what comes before that.
#[derive(Drop)]
enum Frame<'a> {
    Rest(BodyBuf, Statement<'a>),
    Statement(BodyBuf),
    Block,
    /// The piece with the whole loop follows it.
    Turn(Target),
    OnFalse(Operand, Body<'a>, Target),
    OnTrue(Operand, Pending),
    Arms(Operand),
    LaterArms(Arm<'a>, Target),
    Arm(List<'a, u128>, Start<'a>),
}

type Step<'a> = stack::Step<Task<'a>, Frame<'a>, Option<Start<'a>>>;

impl<'a> Machine<Task<'a>> for Cutter {
    type Frame = Frame<'a>;

    type Value = Option<Start<'a>>;

    ghost contract = { lifted cutting };

    fn start(&mut self, task: Task<'a>) -> Step<'a> {
        Step::or_none(begin(self, task))
    }

    fn resume(&mut self, frame: Frame<'a>, value: Option<Start<'a>>) -> Step<'a> {
        Step::or_none(go_on(self, frame, value))
    }
}

fn begin<'a>(it: &mut Cutter, task: Task<'a>) -> Option<Step<'a>>
    ensures { Takes result it.new (of_task task it.old) }
{
    match task {
        Task::Body(body, next) => begin_body(it, body, next),
        Task::Statement(statement, next) => begin_statement(it, statement, next),
        Task::Arms(mut arms, last, next) => {
            let Some(arm) = arms.next() else {
                return Some(Step::Tail(Task::Body(last, next)));
            };
            Some(Step::Call(Task::Arms(arms, last, next), Frame::LaterArms(arm, next)))
        }
    }
}

fn begin_body<'a>(it: &mut Cutter, mut rest: Body<'a>, next: Target) -> Option<Step<'a>>
    ensures { Takes result it.new (of_body Syntax.skip (body_of rest) next it.old) }
{
    let mut plain = BodyBuf::new();
    while let Some(statement) = rest.next() {
        if has_label(&statement, &mut it.searched)? {
            return Some(Step::Call(Task::Body(rest, next), Frame::Rest(plain, statement)));
        }
        plain.push(&statement);
    }
    with_plain(it, &plain, Pending::at(next))
}

fn begin_statement<'a>(it: &mut Cutter, statement: Statement<'a>, next: Target) -> Option<Step<'a>>
    ensures { Takes result it.new (of_statement (statement_of statement) next it.old) }
{
    match statement {
        Statement::Label(label) => {
            it.labels.push((label, next));
            Some(done(Pending::at(next)))
        }
        Statement::Block(body) => {
            it.exits.insert(0, next);
            Some(Step::Call(Task::Body(body, next), Frame::Block))
        }
        Statement::Loop(body) => {
            let top = add_loop(it, body.clone(), next)?;
            it.exits.insert(0, top);
            Some(Step::Call(Task::Body(body, top), Frame::Turn(top)))
        }
        Statement::Cond(test, on_true, on_false) => {
            Some(Step::Call(
                Task::Body(on_false, next),
                Frame::OnFalse(test, on_true, next),
            ))
        }
        Statement::Switch(test, arms, last) => {
            Some(Step::Call(Task::Arms(arms, last, next), Frame::Arms(test)))
        }
        _ => None,
    }
}

/// Gives a piece with the whole loop.
fn add_loop(it: &mut Cutter, body: Body<'_>, next: Target) -> Option<Target>
    ensures { IfSome result (Steps.AddsLoop (body_of body) next it.old it.new) }
{
    let mut whole = BodyBuf::new();
    whole.push(&Statement::Loop(body));
    let code = it
        .pieces
        .with_plain(whole.as_body(), it.exits.as_slice(), Pending::at(next))?;
    it.pieces.add(code)
}

fn go_on<'a>(it: &mut Cutter, frame: Frame<'a>, inner: Option<Start<'a>>) -> Option<Step<'a>>
    ensures { GoesOnWith frame it.old inner it.new result }
{
    finish(it, frame, inner?)
}

fn finish<'a>(it: &mut Cutter, frame: Frame<'a>, inner: Start<'a>) -> Option<Step<'a>>
    ensures { Takes result it.new (of_frame frame (outcome it.old inner)) }
{
    let Start { code, arms } = inner;
    match frame {
        Frame::Rest(plain, statement) => {
            let next = it.pieces.add(code)?;
            Some(Step::Call(Task::Statement(statement, next), Frame::Statement(plain)))
        }
        Frame::Statement(plain) => with_plain(it, &plain, code),
        Frame::Block => leave(it, code),
        Frame::Turn(top) => leave(it, Pending::at(top)),
        Frame::OnFalse(test, on_true, next) => {
            Some(Step::Call(Task::Body(on_true, next), Frame::OnTrue(test, code)))
        }
        Frame::OnTrue(test, on_false) => Some(done(branch(&it.pieces, test, code, on_false)?)),
        Frame::Arms(test) => Some(done(switch(&it.pieces, test, arms, code)?)),
        Frame::LaterArms(arm, next) => {
            let Arm { keys, body } = arm;
            Some(Step::Call(
                Task::Body(body, next),
                Frame::Arm(keys, Start { code, arms }),
            ))
        }
        Frame::Arm(keys, mut later) => {
            later.arms.push((keys, code));
            Some(Step::Done(Some(later)))
        }
    }
}

fn done<'a>(code: Pending) -> Step<'a>
    ensures { result ≡ Steps.done code }
{
    Step::Done(Some(Start {
        code,
        arms: Stack::new(),
    }))
}

fn with_plain<'a>(it: &Cutter, plain: &BodyBuf, next: Pending) -> Option<Step<'a>>
    ensures {
        Takes result it.now (it.now.exits, Cutting.after_plain (body_of plain.now) it.now.exits (pending_of next) (Steps.state it.now))
    }
{
    Some(done(
        it.pieces
            .with_plain(plain.as_body(), it.exits.as_slice(), next)?,
    ))
}

/// Leaves a block or a loop, which starts with this code.
fn leave<'a>(it: &mut Cutter, code: Pending) -> Option<Step<'a>>
    ensures { Takes result it.new (drop 1 it.old.exits, Cutting.starting (Steps.state it.old) (pending_of code)) }
{
    if it.exits.is_empty() {
        return None;
    }
    it.exits.remove(0);
    Some(done(code))
}

/// `None` once too much has been searched.
fn has_label(statement: &Statement<'_>, searched: &mut usize) -> Option<bool>
    ensures { IfSome result λ it. it ≡ Cutting.has_label (statement_of statement.now) }
{
    let mut alone = BodyBuf::new();
    alone.push(statement);
    *searched = searched.saturating_add(alone.as_body().byte_len());
    if *searched / MOST_SEARCHES > MAX_SPECIALIZED_COROUTINE_BYTES {
        return None;
    }

    let mut all = AllStatements::new(alone.as_body());
    while let Some(inner) = all.next() {
        if is_label(&inner) {
            return Some(true);
        }
    }
    Some(false)
}

#[total]
fn is_label(statement: &Statement<'_>) -> bool
    ensures { result ≡ Cutting.is_label (statement_of statement.now) }
{
    matches!(statement, Statement::Label(_))
}

fn branch(pieces: &Pieces, test: Operand, on_true: Pending, on_false: Pending) -> Option<Pending>
    ensures {
        IfSome result λ it. pending_of it ≡ Cutting.branch pieces.now (operand_of test) (pending_of on_true) (pending_of on_false)
    }
{
    let mut code = BodyBuf::new();
    code.push_cond(
        test,
        &mut pieces.placed(on_true)?,
        &mut pieces.placed(on_false)?,
    );
    Some(pieces.pending(code))
}

pub(crate) fn switch(
    pieces: &Pieces,
    test: Operand,
    mut arms: Stack<(List<'_, u128>, Pending)>,
    last: Pending,
) -> Option<Pending>
    ensures {
        IfSome result λ it. pending_of it ≡ Cutting.switched pieces.now (operand_of test) (Steps.arms_of arms) (pending_of last)
    }
{
    let (mut written, mut code) = (ArmBuf::new(), BodyBuf::new());
    while let Some((keys, arm)) = arms.pop() {
        written.push_arm(keys, &mut pieces.placed(arm)?);
    }
    let mut otherwise = pieces.placed(last)?;
    code.push_switch(test, &mut written, &mut otherwise);
    Some(pieces.pending(code))
}

/// `None` if a label isn't below the count.
fn switch_on_tag(
    pieces: &Pieces,
    tag: Local,
    count: u32,
    mut labels: Stack<(u32, Target)>,
) -> Option<BodyBuf>
    ensures { IfSome result λ it. Cutting.AreBelow count labels × (body_of it ≡ Cutting.on_tag pieces.now tag labels) }
{
    let (mut written, mut abort, mut code) = (ArmBuf::new(), BodyBuf::new(), BodyBuf::new());
    while let Some((label, target)) = labels.pop() {
        if label >= count {
            return None;
        }
        written.push_arm(
            List::new(&[label as u128]),
            &mut pieces.placed(Pending::at(target))?,
        );
    }
    abort.push(&Statement::Abort(AbortKind::UserAbort));
    code.push_switch(Operand::Copy(tag), &mut written, &mut abort);
    Some(code)
}
