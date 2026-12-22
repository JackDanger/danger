// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Sends each return of an inlined call to the arm that the caller's switch would take.

ghost {
  from Rattle.specializer.specs.Internal.Building use ExistsIn, IsBlockAt, IsWhole, StaysWhole
};
ghost {
  from Rattle.specializer.specs.Internal.Nested.Resuming use
    Arming, GoesOn, IsThreading, Leads, Resumed, Start, spot
};
ghost {
  from Rattle.specializer.specs.Internal.Nested.Threading use
    BindsResult, CanBind, CanSend, ExitsBy, ExitsWith, FindsKeys, FindsSwitch, FindsTest,
    IsArmBlock, IsGiven
};
ghost { from Rattle.specializer.specs.Internal.Terms.Steps use Leaves };
ghost { from Rattle.specializer.specs.Internal.Walking use HasRows, IsSteady };
ghost { from Rattle.specializer.types use walk-Waiting as Awaited };
ghost { from Rattle.specializer_rules.specs.Visiting use several };
ghost { from RattleLemmas.Options use IfSome };

use super::frame::{bind, fetch, type_at, value_in};
use super::rows::{copy_row, skip};
use super::{Frame, Next, Returns, SEVERAL, Waiting, calls};
use crate::builder::{Builder, control};
use crate::code::{CLOSES, COND, Code, Instruction, Op, Store, Value, instruction};
use crate::graph::Graph;
use crate::table::NONE;
use crate::terms::{BOOL, TAG, TermId, Terms, fields};
use crate::walk;
use crate::walk::Walker;
use limits::MAX_THREADED_ARMS;
use stack::Step;

/// The position of a switch on the call's result, or on its variant. A store of it may come
/// between.
#[never_panics]
pub(super) fn switch_after(
    store: &Store<'_>,
    terms: &mut Terms<'_>,
    frame: &Frame,
    call: u32,
    returned: TermId,
) -> Option<u32>
    requires stored { HasRows store.now frame.now frame.now.len }
    requires term { returned < length terms.old.nodes }
    ensures finds {
        FindsSwitch store.now terms.old terms.new frame.now call frame.now.len returned result
    }
    ensures leaves { Leaves terms.old terms.new }
{
    if !frame.is_outermost || call.checked_add(3)? >= frame.len {
        return None;
    }
    let tested = test_of(store, frame, call, returned)?;
    let position = tested + 1;
    let switch = fetch(store, frame, position);
    if !matches!(switch.op, Op::Switch) || switch.a != tested || switch.b > MAX_THREADED_ARMS {
        return None;
    }
    if has_keys(terms, returned, switch.c) {
        Some(position)
    } else {
        None
    }
}

#[never_panics]
fn test_of(store: &Store<'_>, frame: &Frame, call: u32, returned: TermId) -> Option<Value>
    requires { HasRows store.now frame.now (call + 3) }
    ensures finds { FindsTest store.now frame.now call returned result }
    ensures near { IfSome result (◌≤ call + 2) }
{
    if returned == BOOL {
        return Some(call);
    }
    let mut tested = call + 1;
    let mut test = fetch(store, frame, tested);
    if matches!(test.op, Op::Store) && test.b == call {
        tested = call + 2;
        test = fetch(store, frame, tested);
    }
    if matches!(test.op, Op::VariantOf) && test.a == call {
        Some(tested)
    } else {
        None
    }
}

/// The test comes earlier than in the caller's code, so it mustn't fault.
#[never_panics]
fn has_keys(terms: &mut Terms<'_>, returned: TermId, first_arm: u32) -> bool
    requires { returned < length terms.old.nodes }
    ensures finds { FindsKeys terms.old terms.new returned first_arm result }
    ensures leaves { Leaves terms.old terms.new }
{
    if returned == BOOL {
        return first_arm == COND;
    }
    first_arm != COND && fields::variant_count(terms, returned) > 0
}

/// A call, and the switch on its result.
#[derive(Clone, Copy)]
pub(super) struct Thread {
    call: u32,
    at: u32,
    switch: Instruction,
    variable: u32,
    done: u32,
}

/// Opens a block for the switch and for each arm, and goes into the callee. An arm is written after
/// its block.
#[inline(always)]
#[never_panics]
pub(super) fn thread<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    call: u32,
    at: u32,
    callee: &Code,
    is_in_loop: bool,
) -> Next
where
    l >= 1,
    logic l
    requires { IsGiven g.now frame.old b.old w.old call at frame.old.len callee.now }
    ensures {
        (from : (Start {l}))
        → IsThreading g.now frame.old from b.old w.old call at callee.now
        → Leads frame.old from (spot g.now frame.new b.new w.new) result
    }
{
    let (variable, done) = (b.variable(callee.result), control::open_block(b));
    let switch = fetch(&b.store, frame, at);
    'blocks: for _arm in 0..switch.b {
        control::open_block(b);
    }
    let it = fetch(&b.store, frame, call);
    let caller = calls::inline(
        b,
        g,
        w,
        frame,
        it,
        callee,
        Returns::Threaded(variable, done, switch),
        is_in_loop,
    );
    let thread = Thread {
        call,
        at,
        switch,
        variable,
        done,
    };
    Step::Call(
        callee.parameter_count,
        Waiting::ThreadedCallee(caller, thread),
    )
}

#[inline(always)]
#[never_panics]
pub(super) fn after_callee<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    caller: Frame,
    it: Thread,
) -> Next
where
    l >= 1,
    logic l
    requires {
        (end : ℕ) × (Resumed {l})
          (Awaited.ThreadedCallee caller it)
          (spot g.now frame.old b.old w.old)
          end
    }
    ensures {
        (end : ℕ)
        → (GoesOn {l})
            (Awaited.ThreadedCallee caller it)
            (spot g.now frame.old b.old w.old)
            end
            (spot g.now frame.new b.new w.new)
            result
    }
{
    calls::leave_callee(b, w, frame, caller);
    next_arm(b, g, w, &caller, it, 0, it.at + 1)
}

/// Goes into the next arm that some return comes to.
#[inline(always)]
#[never_panics]
fn next_arm<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    it: Thread,
    next: u32,
    case: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Arming {l}) (spot g.now frame.now b.old w.old) it next case }
    ensures {
        (so_far : (Arming {l}) (spot g.now frame.now b.old w.old) it next case)
        → Leads frame.now so_far.from (spot g.now frame.now b.new w.new) result
    }
{
    let mut position = case;
    'arms: for arm in next..it.switch.b {
        let (block, first) = (arm_block(it.done, it.switch, arm), position + 1);
        let only = type_at(b, block);
        control::close_block(b, block);
        if !b.is_reachable {
            position = skip(&b.store, frame, first);
            continue;
        }

        let row = fetch(&b.store, frame, first);
        if it.at == it.call + 3 {
            bind_result(b, w, frame, it.call, it.at, it.variable, only);
            copy_row(b, g, w, frame, it.call + 1);
            let value = value_in(w, frame, it.call);
            control::assume_arm(b, value, it.switch, arm);
        } else if row.flags != 0 && !row.has(CLOSES) {
            bind_result(b, w, frame, it.call, it.at, it.variable, only);
        }
        return Step::Call(first, Waiting::ThreadedArm(it, arm, only));
    }

    let only = type_at(b, it.done);
    control::close_block(b, it.done);
    if b.is_reachable {
        bind_result(b, w, frame, it.call, it.at, it.variable, only);
    }
    walk::rest_of_body(b, frame, position)
}

#[inline(always)]
#[never_panics]
pub(super) fn after_arm<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    it: Thread,
    arm: u32,
    only: Value,
    end: u32,
) -> Next
where
    l >= 1,
    logic l
    requires { (Resumed {l}) (Awaited.ThreadedArm it arm only) (spot g.now frame.now b.old w.old) end }
    ensures {
        (GoesOn {l})
          (Awaited.ThreadedArm it arm only)
          (spot g.now frame.now b.old w.old)
          end
          (spot g.now frame.now b.new w.new)
          result
    }
{
    if b.is_reachable {
        exit_with(b, only, it.done);
    }
    b.forget(it.variable);
    next_arm(b, g, w, frame, it, arm + 1, end)
}

#[never_panics]
fn bind_result<level l>(
    b: &mut Builder<'_>,
    w: &mut Walker,
    frame: &Frame,
    call: u32,
    switch: u32,
    variable: u32,
    only: Value,
)
where
    l >= 1,
    logic l
    requires { CanBind frame.now b.old w.old call switch variable only }
    ensures binds { BindsResult frame.now b.old b.new w.old w.new call switch variable only }
    ensures steady {
        (len : ℕ) → IsSteady b.old w.old frame.now len → IsSteady b.new w.new frame.now len
    }
{
    let value = if only < SEVERAL {
        only
    } else {
        b.get(variable)
    };
    bind(w, frame, call, value);
    if switch >= call + 2 {
        let tag = b.emit(instruction(Op::VariantOf, TAG, value, 0, 0));
        bind(w, frame, switch - 1, tag);
    }
}

#[never_panics]
pub(super) fn exit_by<level l>(
    b: &mut Builder<'_>,
    test: Value,
    value: Value,
    done: u32,
    switch: Instruction,
)
where
    l >= 1,
    logic l
    requires { CanSend b.old test value done switch }
    ensures exits { ExitsBy b.old b.new test value done switch }
    ensures whole { StaysWhole b.old b.new [] }
{
    if let Some(key) = b.bits(test) {
        let arm = b.store.arm(switch, key);
        return exit_with(b, value, arm_block(done, switch, arm));
    }
    let mut arms = control::open_switch(b, test, switch.b, switch.c);
    for arm in 0..switch.b {
        arms = control::next_arm(b, arms);
        exit_with(b, value, arm_block(done, switch, arm));
    }
    control::close_switch(b, arms);
}

#[never_panics]
fn exit_with<level l>(b: &mut Builder<'_>, value: Value, block: u32)
where
    l >= 1,
    logic l
    requires { IsWhole b.old × IsBlockAt b.old block × (value < several → ExistsIn b.old value) }
    ensures exits { ExitsWith b.old b.new value block }
    ensures whole { StaysWhole b.old b.new [] }
{
    let mut opener = b.out.item(block);
    opener.ty = if opener.ty == NONE { value } else { SEVERAL };
    b.out.put(block, opener);
    control::exit(b, block);
}

/// The first arm's block is the innermost.
#[total]
fn arm_block(done: u32, switch: Instruction, arm: u32) -> u32
    requires { (arm < switch.b) × (done + switch.b < 2 ^ 32) }
    ensures { IsArmBlock done switch.b arm result }
{
    done + switch.b - arm
}
