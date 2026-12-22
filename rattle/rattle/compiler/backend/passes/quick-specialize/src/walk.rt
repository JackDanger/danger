// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Specializes, inlines and simplifies a function, in one walk.

ghost { from Rattle.specializer.specs.Internal.Copying use CopiesBody, ForgetsAssigned };
ghost {
  from Rattle.specializer.specs.Internal.Nested.Resuming use
    Forking, GoesOn, IsAtControl, IsRest, IsUnderWay, Leads, Resumed, SkipsArms, spot, start,
    walking
};
ghost { from Rattle.specializer.specs.Internal.Tables use HasFlags, op_of };
ghost {
  from Rattle.specializer.specs.Internal.Walking use
    CanCopyBody, CanForget, HasRows, IsSetToWalk, IsSteady, Walks
};
ghost { from Rattle.specializer.types use code-Op as Kind, walk-Waiting as Awaited };
ghost { from Rattle.specializer_rules.specs.Scoping use is_control };
ghost { from Rattle.stack.specs.Machine use Goes };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from RattleSpecializer.Code use reached };

mod calls;
mod frame;
mod rows;
mod thread;

use crate::builder::{Arms, Builder, control};
use crate::code::{
    CLOSES, CONSTANT, Code, Instruction, OPENS, Op, Store, Value, instruction, marker,
};
use crate::graph::{Graph, RecordId};
use crate::sweep::{self, Marks};
use crate::table::{NONE, Table};
use crate::terms::{Environment, TermId};
use calls::{after_joined_callee, after_last_callee, copy_call, leave};
use frame::{bind, closed, fetch, new_frame, value_in};
use rows::{copy_row, skip};
use stack::{Machine, Step};
use thread::Thread;

#[derive(Drop)]
pub struct Walker {
    values: Table<Value>,
    value_count: u32,
    returned: Value,
    pub loops: u32,
    pub room: u32,
    /// What the policy says of the function as a caller.
    pub helps: bool,
    /// For each of the function's terms, its value.
    pub known: Table<TermId>,
    pub sleeps: bool,
    pub asks: bool,
    /// The function is plain, and a crate below has compiled it.
    pub is_below: bool,
    /// Only guards are inlined.
    pub is_trial: bool,
    /// The cycle of calls that the function is in.
    pub cycle: RecordId,
}

impl Walker {
    #[never_panics]
    pub fn new() -> Self {
        Walker {
            values: Table::new(),
            value_count: 0,
            returned: NONE,
            loops: 0,
            room: 0,
            helps: false,
            known: Table::new(),
            sleeps: false,
            asks: false,
            is_below: false,
            is_trial: false,
            cycle: NONE,
        }
    }
}

/// What a `Return` becomes.
#[derive(Clone, Copy)]
enum Returns {
    Itself,
    /// The callee's last step gives its value.
    Last,
    /// It sets the variable, and exits the block.
    Joined(u32, u32),
    /// The caller switches on the result at once. So it exits to the right arm, whose block is
    /// inside this one.
    Threaded(u32, u32, Instruction),
}

/// One function that is being copied.
#[derive(Clone, Copy)]
struct Frame {
    /// Where its instructions are in the store, its values in `values`, and its variables in the
    /// builder.
    code: u32,
    values: u32,
    variables: u32,
    /// How many instructions it has.
    len: u32,
    /// `None` if its terms are closed.
    environment: Option<Environment>,
    returns: Returns,
    inlines: bool,
    /// Its code has just been decoded. So its calls have no targets yet, and it uses each value
    /// within its own body, as threading needs.
    is_outermost: bool,
}

/// In an arm's block, this replaces the one value that has been returned to it.
const SEVERAL: Value = NONE - 1;

/// For a function that has just been decoded. Its callees have been prepared.
#[never_panics]
pub(crate) fn specialize<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    marks: &mut Marks,
    code: &Code,
    environment: Option<Environment>,
) -> Option<Code>
where
    l >= 1,
    logic l
    requires { IsSetToWalk b.old g.now w.old code.now environment }
    ensures { Walks b.old b.new g.now w.old code.now environment result }
{
    show_counts(b);
    w.room = g.policy.inlining_room;
    b.start();
    w.value_count = 0;
    w.returned = NONE;
    let mut frame = new_frame(b, g, w, code, environment, Returns::Itself, true);
    frame.inlines = true;
    frame.is_outermost = true;

    for index in 0..code.parameter_count {
        let mut parameter = fetch(&b.store, &frame, index);
        parameter.ty = closed(b, g, w, &frame, parameter.ty);
        let value = b.out.push(parameter);
        bind(w, &frame, index, value);
    }
    copy_body(b, g, w, frame, code.parameter_count);

    let returned = closed(b, g, w, &frame, code.result);
    if !can_end(b) {
        return None;
    }
    sweep::tails::sink(&mut b.out, &mut marks.tails);
    let mut kept = sweep::keep(b, marks, code.parameter_count, returned);
    kept.sleeps = w.sleeps;
    kept.asks = w.asks;
    Some(kept)
}

/// No term has the number that stands for an unnamed type.
#[total]
fn show_counts(b: &Builder<'_>)
    ensures terms { length b.now.terms.nodes ≤ reached }
    ensures short {
        (length b.now.store.instructions < 2 ^ 32) × (length b.now.store.lists < 2 ^ 32)
    }
{
    let _fit = (b.store.instructions.len(), b.store.lists.len());
}

/// Positions and constants have numbers of their own.
#[never_panics]
fn can_end(b: &Builder<'_>) -> bool
    ensures small {
        IsTrue result → (length b.now.out ≤ 2 ^ 31) × (length b.now.store.constants < 2 ^ 31 - 2)
    }
    ensures short { length b.now.store.lists < 2 ^ 32 }
{
    let _fits = b.store.lists.len();
    b.out.len() <= CONSTANT && b.store.constants.len() < CONSTANT - 2
}

/// Copies up to the end of the body that the position is in, and gives the position of that end.
#[never_panics]
fn copy_body<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: Frame,
    first: u32,
) -> u32
where
    l >= 1,
    logic l
    requires { CanCopyBody g.now frame b.old w.old first frame.len }
    ensures copies { CopiesBody g.now frame b.old b.new w.old w.new first frame.len result }
    ensures steady { IsSteady b.new w.new frame frame.len }
{
    stack::run(&mut Walk { b, g, w, frame }, first)
}

/// Its task is to copy from a position in `frame` up to the end of the body.
#[derive(Drop)]
struct Walk<'a, 'b, 'g> {
    b: &'a mut Builder<'b>,
    g: &'a Graph<'g>,
    w: &'a mut Walker,
    frame: Frame,
}

/// The body that a statement waits for.
#[derive(Clone, Copy)]
enum Waiting {
    Storage(Value),
    Block(u32),
    /// The loop, and how many loops are around it.
    Loop(u32, u32),
    /// How many arms follow.
    TakenArm(u32),
    /// The switch, and how many arms follow.
    Arm(Arms, u32),
    /// The caller and its call.
    LastCallee(Frame, u32),
    /// The caller, its call, and the variable and block of `Returns::Joined`.
    JoinedCallee(Frame, u32, u32, u32),
    ThreadedCallee(Frame, Thread),
    /// The arm's number, and the value that is returned to it, or `SEVERAL`.
    ThreadedArm(Thread, u32, Value),
}

type Next = Step<u32, Waiting, u32>;

impl<level l> Machine<l, u32> for Walk<'_, '_, '_> {
    ghost { from Rattle.specializer.specs.Internal.Nested.Resuming use borrowing };

    type Frame = Waiting;

    type Value = u32;

    ghost contract = { (borrowing {l}) };

    #[inline(always)]
    #[never_panics]
    fn start(&mut self, first: u32) -> Next {
        sequence(self.b, self.g, self.w, &mut self.frame, first)
    }

    #[inline(always)]
    #[never_panics]
    fn resume(&mut self, waiting: Waiting, end: u32) -> Next {
        go_on(self.b, self.g, self.w, &mut self.frame, waiting, end)
    }
}

#[inline(always)]
#[never_panics]
fn go_on<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    waiting: Waiting,
    end: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Resumed {l}) waiting (spot g.now frame.old b.old w.old) end }
    ensures {
        (GoesOn {l}) waiting
          (spot g.now frame.old b.old w.old)
          end
          (spot g.now frame.new b.new w.new)
          result
    }
{
    match waiting {
        Waiting::Storage(pointer) => after_storage(b, g, w, frame, pointer, end),
        Waiting::Block(block) => after_block(b, g, w, frame, block, end),
        Waiting::Loop(head, outer) => after_loop(b, g, w, frame, head, outer, end),
        Waiting::TakenArm(left) => after_taken_arm(b, g, w, frame, left, end),
        Waiting::Arm(arms, left) => next_arm(b, g, w, frame, arms, left, end),
        Waiting::LastCallee(caller, call) => after_last_callee(b, g, w, frame, caller, call),
        Waiting::JoinedCallee(caller, call, variable, done) => {
            after_joined_callee(b, g, w, frame, caller, call, variable, done)
        }
        Waiting::ThreadedCallee(caller, it) => thread::after_callee(b, g, w, frame, caller, it),
        Waiting::ThreadedArm(it, arm, only) => thread::after_arm(
            b, g, w, frame, it, arm, only, end,
        ),
    }
}

#[inline(always)]
#[never_panics]
fn sequence<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    first: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (IsUnderWay {l}) (spot g.now frame.old b.old w.old) first }
    ensures {
        Goes (walking {l})
          (spot g.now frame.old b.old w.old)
          first
          (spot g.now frame.new b.new w.new)
          result
    }
{
    for position in first..frame.len {
        let it = fetch(&b.store, frame, position);
        if it.has(CLOSES) {
            return Step::Done(position);
        }
        if is_control(it) {
            return copy_control(b, g, w, frame, position, it);
        }
        copy_row(b, g, w, frame, position);
    }
    Step::Done(frame.len)
}

/// After the statement whose last position is `end`.
#[inline(always)]
#[never_panics]
fn rest_of_body<level l>(b: &Builder<'_>, frame: &Frame, end: u32) -> Next
    logic l
    requires { HasRows b.now.store frame.now frame.now.len × (end ≤ frame.now.len) }
    ensures { (IsRest {l}) b.now frame.now end result }
{
    let next = end + 1;
    if b.is_reachable {
        Step::Tail(next)
    } else {
        Step::Done(skip(&b.store, frame, next))
    }
}

#[inline(always)]
#[never_panics]
fn is_control(it: Instruction) -> bool
    ensures { HasFlags it → result ≡ is_control (op_of it.op) }
{
    it.has(OPENS) || it.flags == 0 || matches!(it.op, Op::Call | Op::Return)
}

#[inline(always)]
#[never_panics]
fn copy_control<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    position: u32,
    it: Instruction,
) -> Next
where
    l >= 1,
    logic l
    requires { (IsAtControl {l}) g.now frame.old (start b.old w.old position it) }
    ensures {
        (Leads {l}) frame.old (start b.old w.old position it) (spot g.now frame.new b.new w.new) result
    }
{
    match it.op {
        Op::Call => return copy_call(b, g, w, frame, position, it),
        Op::Switch => return open_switch(b, g, w, frame, position, it),
        Op::Storage => return open_storage(b, g, w, frame, position, it),
        Op::Block => return open_block(b, g, w, frame, position, it),
        Op::Loop => return open_loop(b, g, w, frame, position, it),
        Op::Exit => {
            let target = value_in(w, frame, it.c);
            control::exit(b, target);
        }
        Op::Return => {
            let value = value_in(w, frame, it.a);
            leave(b, g, w, frame, value);
        }
        _ => b.stop(it),
    }
    rest_of_body(b, frame, position)
}

#[inline(always)]
#[never_panics]
fn open_storage<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    position: u32,
    it: Instruction,
) -> Next
where
    l >= 1,
    logic l
    requires at { (IsAtControl {l}) g.now frame.now (start b.old w.old position it) }
    requires is { it.op ≡ Kind.Storage }
    ensures {
        (Leads {l}) frame.now (start b.old w.old position it) (spot g.now frame.now b.new w.new) result
    }
{
    let ty = closed(b, g, w, frame, it.c);
    let own = closed(b, g, w, frame, it.ty);
    let pointer = b.out.push(instruction(Op::Storage, own, 0, 0, ty));
    bind(w, frame, position, pointer);
    Step::Call(position + 1, Waiting::Storage(pointer))
}

#[inline(always)]
#[never_panics]
fn after_storage<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    pointer: Value,
    end: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Resumed {l}) (Awaited.Storage pointer) (spot g.now frame.now b.old w.now) end }
    ensures {
        (GoesOn {l})
          (Awaited.Storage pointer)
          (spot g.now frame.now b.old w.now)
          end
          (spot g.now frame.now b.new w.now)
          result
    }
{
    b.out.push(marker(Op::EndStorage, pointer));
    rest_of_body(b, frame, end)
}

#[inline(always)]
#[never_panics]
fn open_block<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    position: u32,
    it: Instruction,
) -> Next
where
    l >= 1,
    logic l
    requires at { (IsAtControl {l}) g.now frame.now (start b.old w.old position it) }
    requires is { it.op ≡ Kind.Block }
    ensures {
        (Leads {l}) frame.now (start b.old w.old position it) (spot g.now frame.now b.new w.new) result
    }
{
    let block = control::open_block(b);
    bind(w, frame, position, block);
    Step::Call(position + 1, Waiting::Block(block))
}

#[inline(always)]
#[never_panics]
fn after_block<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    block: u32,
    end: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Resumed {l}) (Awaited.Block block) (spot g.now frame.now b.old w.now) end }
    ensures {
        (GoesOn {l})
          (Awaited.Block block)
          (spot g.now frame.now b.old w.now)
          end
          (spot g.now frame.now b.new w.now)
          result
    }
{
    control::close_block(b, block);
    rest_of_body(b, frame, end)
}

#[inline(always)]
#[never_panics]
fn open_loop<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    position: u32,
    it: Instruction,
) -> Next
where
    l >= 1,
    logic l
    requires at { (IsAtControl {l}) g.now frame.now (start b.old w.old position it) }
    requires is { it.op ≡ Kind.Loop }
    ensures {
        (Leads {l}) frame.now (start b.old w.old position it) (spot g.now frame.now b.new w.new) result
    }
{
    forget_assigned(b, frame, position);
    let (head, outer) = (control::open_loop(b), w.loops);
    bind(w, frame, position, head);
    w.loops = outer.saturating_add(1);
    Step::Call(position + 1, Waiting::Loop(head, outer))
}

#[inline(always)]
#[never_panics]
fn after_loop<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    head: u32,
    outer: u32,
    end: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Resumed {l}) (Awaited.Loop head outer) (spot g.now frame.now b.old w.old) end }
    ensures {
        (GoesOn {l})
          (Awaited.Loop head outer)
          (spot g.now frame.now b.old w.old)
          end
          (spot g.now frame.now b.new w.new)
          result
    }
{
    w.loops = outer;
    control::close_loop(b, head);
    rest_of_body(b, frame, end)
}

#[never_panics]
fn forget_assigned<level l>(b: &mut Builder<'_>, frame: &Frame, start: u32)
where
    l >= 1,
    logic l
    requires { CanForget frame.now b.old start frame.now.len }
    ensures { ForgetsAssigned frame.now b.old b.new start frame.now.len }
{
    if let Returns::Joined(variable, _) | Returns::Threaded(variable, _, _) = frame.returns {
        b.forget(variable);
    }
    for position in start..frame.len {
        let it = fetch(&b.store, frame, position);
        match it.op {
            Op::Set => b.forget(b.variables.after(frame.variables, it.c)),
            Op::EndLoop => {
                if it.c == start {
                    return;
                }
            }
            _ => {}
        }
    }
}

#[inline(always)]
#[never_panics]
fn open_switch<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    position: u32,
    it: Instruction,
) -> Next
where
    l >= 1,
    logic l
    requires at { (IsAtControl {l}) g.now frame.now (start b.old w.now position it) }
    requires is { it.op ≡ Kind.Switch }
    ensures {
        (Leads {l}) frame.now (start b.old w.now position it) (spot g.now frame.now b.new w.now) result
    }
{
    let (test, case) = (value_in(w, frame, it.a), position + 1);
    if let Some(key) = b.bits(test) {
        let taken = b.store.arm(it, key);
        let case = skip_arms(&b.store, frame, case, taken);
        return Step::Call(case + 1, Waiting::TakenArm(it.b - taken - 1));
    }
    let arms = control::open_switch(b, test, it.b, it.c);
    next_arm(b, g, w, frame, arms, it.b, case)
}

#[inline(always)]
#[never_panics]
fn after_taken_arm<level l>(
    b: &Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    left: u32,
    end: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Resumed {l}) (Awaited.TakenArm left) (spot g.now frame.now b.now w.now) end }
    ensures {
        (GoesOn {l})
          (Awaited.TakenArm left)
          (spot g.now frame.now b.now w.now)
          end
          (spot g.now frame.now b.now w.now)
          result
    }
{
    let last = skip_arms(&b.store, frame, end, left);
    rest_of_body(b, frame, last)
}

#[never_panics]
fn skip_arms<level l>(store: &Store<'_>, frame: &Frame, case: u32, count: u32) -> u32
    logic l
    requires { HasRows store.now frame.now frame.now.len × (case ≤ frame.now.len) }
    ensures skips { (SkipsArms {l}) store.now frame.now case count result }
    ensures inside { result ≤ frame.now.len }
{
    let mut position = case;
    for _arm in 0..count {
        position = skip(store, frame, position + 1);
    }
    position
}

#[inline(always)]
#[never_panics]
fn next_arm<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    arms: Arms,
    left: u32,
    case: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Forking {l}) (spot g.now frame.now b.old w.now) arms left case }
    ensures {
        (it : (Forking {l}) (spot g.now frame.now b.old w.now) arms left case)
        → (Leads {l}) frame.now it.from (spot g.now frame.now b.new w.now) result
    }
{
    if left == 0 {
        control::close_switch(b, arms);
        return rest_of_body(b, frame, case);
    }
    let more = control::next_arm(b, arms);
    Step::Call(case + 1, Waiting::Arm(more, left - 1))
}
