// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Copies calls and returns, and inlines callees.

ghost { from Rattle.specializer.specs.Internal.Copying use Chooses, CopiesReturn, FindsTarget };
ghost {
  from Rattle.specializer.specs.Internal.Nested.Resuming use
    Enters, GoesOn, IsAtControl, Leads, LeavesCallee, Resumed, spot, start
};
ghost { from Rattle.specializer.specs.Internal.Results use IsFinishedCode, IsIndexed };
ghost { from Rattle.specializer.specs.Internal.Terms.Table use HasRecord, IsInside };
ghost {
  from Rattle.specializer.specs.Internal.Walking use
    CanAim, CanCopyCallee, CanReturn, HasRows, HasSlots, IsSteady
};
ghost { from Rattle.specializer.types use code-Op as Kind, walk-Waiting as Awaited };
ghost { from RattleLemmas.Options use IfSome };
ghost { from native.List use get_elem? as get_elem__ };
ghost { from std.Option use some };

use super::frame::{bind, closed, fetch, new_frame, value_in};
use super::rows::copy_list;
use super::{Frame, Next, Returns, Waiting, Walker, rest_of_body, thread};
use crate::builder::{Builder, control, memory};
use crate::code::{Code, Instruction, Op, Store, UNIT_VALUE, Value, instruction};
use crate::graph::Graph;
use crate::table::NONE;
use crate::terms::{BOOL, TAG, TermId, Terms, UNIT};
use crate::{finish, policy, targets};
use limits::MAX_ROWS_TO_A_STOP;
use stack::Step;

#[inline(always)]
#[never_panics]
pub(super) fn copy_call<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    position: u32,
    mut it: Instruction,
) -> Next
where
    l >= 1,
    logic l
    requires at { (IsAtControl {l}) g.now frame.old (start b.old w.old position it) }
    requires is { it.op ≡ Kind.Call }
    ensures {
        (Leads {l}) frame.old (start b.old w.old position it) (spot g.now frame.new b.new w.new) result
    }
{
    let is_in_loop = comes_again(&b.store, w, frame, position);
    it.c = target(b, g, w, frame, it.c);
    let is_decided = is_decided(b, g, w, frame, it);
    let Some(callee) = choose(&b.terms, g, w, frame, it, is_decided, is_in_loop) else {
        it.a = copy_list(&mut b.store, w, frame, it.list());
        it.ty = closed(b, g, w, frame, it.ty);
        let value = b.perform(it);
        bind(
            w,
            frame,
            position,
            if it.ty == UNIT { UNIT_VALUE } else { value },
        );
        return rest_of_body(b, frame, position);
    };

    if !callee.returns_early {
        let caller = inline(b, g, w, frame, it, &callee, Returns::Last, is_in_loop);
        return Step::Call(
            callee.parameter_count,
            Waiting::LastCallee(caller, position),
        );
    }
    let switch = thread::switch_after(&b.store, &mut b.terms, frame, position, callee.result);
    if let Some(at) = switch {
        return thread::thread(b, g, w, frame, position, at, &callee, is_in_loop);
    }

    let (variable, done) = (b.variable(callee.result), control::open_block(b));
    let returns = Returns::Joined(variable, done);
    let caller = inline(b, g, w, frame, it, &callee, returns, is_in_loop);
    Step::Call(
        callee.parameter_count,
        Waiting::JoinedCallee(caller, position, variable, done),
    )
}

/// Whether a loop comes back to this call. None does if the run goes on to a stop, or to the
/// function's return. Either answer is right.
#[never_panics]
fn comes_again(store: &Store<'_>, w: &Walker, frame: &Frame, call: u32) -> bool
    requires { HasRows store.now frame.now frame.now.len }
{
    if w.loops == 0 || !frame.inlines {
        return false;
    }
    let (next, mut depth) = (call.saturating_add(1), 0u32);
    for position in next..frame.len.min(next.saturating_add(MAX_ROWS_TO_A_STOP)) {
        let it = fetch(store, frame, position);
        match it.op {
            Op::Switch | Op::Loop | Op::Block | Op::Storage => depth = depth.wrapping_add(1),
            Op::Return => return !frame.is_outermost || depth > 0,
            Op::Exit if it.c < call => return true,
            Op::Abort(_) | Op::Unreachable if depth == 0 => return false,
            Op::Case | Op::EndSwitch | Op::EndLoop if depth == 0 => return true,
            Op::EndSwitch | Op::EndLoop | Op::EndBlock | Op::EndStorage => {
                depth = depth.saturating_sub(1);
            }
            _ => {}
        }
    }
    true
}

#[inline(always)]
#[never_panics]
pub(super) fn after_last_callee<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    caller: Frame,
    call: u32,
) -> Next
where
    l >= 1,
    logic l
    requires {
        (end : ℕ) × (Resumed {l}) (Awaited.LastCallee caller call) (spot g.now frame.old b.old w.old) end
    }
    ensures {
        (end : ℕ)
        → (GoesOn {l})
            (Awaited.LastCallee caller call)
            (spot g.now frame.old b.old w.old)
            end
            (spot g.now frame.new b.new w.new)
            result
    }
{
    leave_callee(b, w, frame, caller);
    let value = w.returned;
    w.returned = NONE;
    if b.is_reachable {
        bind(w, &caller, call, value);
    }
    rest_of_body(b, &caller, call)
}

#[inline(always)]
#[never_panics]
pub(super) fn after_joined_callee<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    caller: Frame,
    call: u32,
    variable: u32,
    done: u32,
) -> Next
where
    l >= 1,
    logic l
    requires {
        (end : ℕ) × (Resumed {l})
          (Awaited.JoinedCallee caller call variable done)
          (spot g.now frame.old b.old w.old)
          end
    }
    ensures {
        (end : ℕ)
        → (GoesOn {l})
            (Awaited.JoinedCallee caller call variable done)
            (spot g.now frame.old b.old w.old)
            end
            (spot g.now frame.new b.new w.new)
            result
    }
{
    leave_callee(b, w, frame, caller);
    control::close_block(b, done);
    if b.is_reachable {
        let value = b.get(variable);
        bind(w, &caller, call, value);
    }
    rest_of_body(b, &caller, call)
}

/// The function that a call runs.
#[inline(always)]
#[never_panics]
fn target<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &Walker,
    frame: &Frame,
    term: TermId,
) -> TermId
where
    l >= 1,
    logic l
    requires { CanAim g.now frame.now b.old w.now term }
    ensures { FindsTarget g.now frame.now b.old b.new w.now term result }
{
    let callee = closed(b, g, w, frame, term);
    if frame.is_outermost {
        targets::target_of(&b.terms, g, callee)
    } else {
        callee
    }
}

/// Whether the callee starts with a switch on a variant that is known here, as a drop often does.
#[inline(always)]
#[never_panics]
fn is_decided(b: &Builder<'_>, g: &Graph<'_>, w: &Walker, frame: &Frame, call: Instruction) -> bool
    requires arguments { HasSlots b.now.store.lists w.now frame.now call.a call.b }
    requires callee { IsIndexed b.now.terms g.now × HasRecord b.now.terms call.c }
    requires stored {
        (code : _)
        → IsFinishedCode b.now.terms g.now call.c code
        → IsInside code.instructions b.now.store.instructions
    }
{
    let Some(storage) = memory::storage_with_variant(b) else {
        return false;
    };
    call.b > 0
        && value_in(w, frame, b.store.lists.item(call.a)) == storage
        && matches!(finished(&b.terms, g, call.c), Some(code) if policy::asks_variant(&b.store, &code))
}

/// `None` for a callee that isn't finished.
#[never_panics]
fn finished(terms: &Terms<'_>, g: &Graph<'_>, callee: TermId) -> Option<Code>
    requires { IsIndexed terms.now g.now × HasRecord terms.now callee }
    ensures { IfSome result (IsFinishedCode terms.now g.now callee) }
{
    let record = g.records.item(terms.known(callee).memo);
    if record.code == NONE {
        return None;
    }
    Some(g.codes.item(record.code))
}

/// The code to copy in the place of the call, if there is any.
#[inline(always)]
#[never_panics]
fn choose(
    terms: &Terms<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    call: Instruction,
    is_decided: bool,
    is_in_loop: bool,
) -> Option<Code>
    requires { IsIndexed terms.now g.now × HasRecord terms.now call.c }
    ensures { Chooses terms.now g.now w.old w.new call result }
{
    if !frame.inlines & !is_decided {
        return None;
    }
    let callee = finish::to_inline(
        terms,
        g,
        w,
        call.c,
        frame.is_outermost,
        is_decided,
        is_in_loop,
    )?;
    if fits(w, call, &callee) {
        Some(callee)
    } else {
        None
    }
}

/// The call has the right number of arguments, and the callee's values can be numbered.
#[never_panics]
fn fits(w: &Walker, call: Instruction, callee: &Code) -> bool
    ensures {
        result ≡ true
        → (call.b ≡ callee.now.parameter_count)
          × (w.now.value_count + callee.now.instructions.len < 2 ^ 32)
    }
{
    call.b == callee.parameter_count && callee.instructions.len <= NONE - w.value_count
}

/// Moves the walk into the callee, and gives the caller's frame.
#[never_panics]
pub(super) fn inline<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    call: Instruction,
    callee: &Code,
    returns: Returns,
    is_in_loop: bool,
) -> Frame
where
    l >= 1,
    logic l
    requires { CanCopyCallee g.now frame.old b.old w.old call callee.now returns }
    ensures enters {
        (Enters {l})
          (spot g.now frame.old b.old w.old)
          call callee.now returns
          (spot g.now frame.new b.new w.new)
          callee.now.parameter_count
    }
    ensures caller { result ≡ frame.old }
{
    let (caller, inner) = (
        *frame,
        new_frame(b, g, w, callee, None, returns, is_in_loop),
    );
    for index in 0..callee.parameter_count {
        let argument = value_in(w, &caller, b.store.lists.later(call.list().start, index));
        bind(w, &inner, index, argument);
    }
    *frame = inner;
    caller
}

#[never_panics]
pub(super) fn leave_callee<level l>(
    b: &mut Builder<'_>,
    w: &mut Walker,
    frame: &mut Frame,
    caller: Frame,
)
    logic l
    ensures leaves { (LeavesCallee {l}) frame.old b.old b.new w.old w.new }
    ensures caller { frame.new ≡ caller }
{
    w.value_count = frame.values;
    if b.is_reachable && w.returned == NONE {
        b.stop(instruction(Op::Unreachable, 0, 0, 0, 0));
    }
    *frame = caller;
}

#[never_panics]
pub(super) fn leave<level l>(
    b: &mut Builder<'_>,
    g: &Graph<'_>,
    w: &mut Walker,
    frame: &Frame,
    value: Value,
)
where
    l >= 1,
    logic l
    requires { CanReturn g.now frame.now b.old w.old value }
    ensures copies { CopiesReturn g.now frame.now b.old b.new w.old w.new value }
    ensures steady {
        (len : ℕ) → IsSteady b.old w.old frame.now len → IsSteady b.new w.new frame.now len
    }
{
    match frame.returns {
        Returns::Itself => b.stop(instruction(Op::Return, 0, value, 0, 0)),
        Returns::Last => w.returned = value,
        Returns::Joined(variable, done) => {
            b.set(variable, value);
            control::exit(b, done);
        }
        Returns::Threaded(variable, done, switch) => {
            b.set(variable, value);
            let test = if is_bool(b, variable) {
                value
            } else {
                b.emit(instruction(Op::VariantOf, TAG, value, 0, 0))
            };
            thread::exit_by(b, test, value, done, switch);
        }
    }
}

#[never_panics]
fn is_bool(b: &Builder<'_>, variable: u32) -> bool
    requires { variable < length b.now.variables }
    ensures { (it : _) → get_elem__ b.now.variables variable ≡ some it → result ≡ eqb it.ty 1 }
{
    b.variables.item(variable).ty == BOOL
}
