// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Compound statements, each split into the parts before, between and after its bodies.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use arms_with, body_of };
ghost { from Rattle.mir.specs.Meaning use operand_of, ty_of };
ghost { from Rattle.mir.specs.Size use arms_size, body_size };
ghost { from Rattle.o3_tracking.specs.Shared.Loans use AreAmong };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Scopes use
    Begins, BeginsArm, CanResume, CanSwitch, EndsArm, EndsArms, EndsBlock, EndsLoop, EndsOnFalse,
    EndsOnTrue, EndsStorage, EndsSwitch, Enters, Finishes, Goes, IsAhead, Leaves, Resumes, Succeeds,
    left_in, left_with, waited_by_switch
};
ghost { from Rattle.to_mid.specs.Internal.Control.Walking use WalksStatement };
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    HasFrame, IsSet as IsSet_, KeepsFrame, Knows, Proceeds, borrowers, named_by
};
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use HasHints, Takes, TakesBut };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loans_of };
ghost { from Rattle.to_mid.specs.Internal.Shared.Storing use HideExits, is_shadowed };
ghost { from Rattle.to_mid.specs.Internal.Slots use fixed, is_away_in, is_rooted_in };
ghost { from Rattle.to_mid.specs.Internal.Statements use MayWrite };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Options use IfSome };
ghost { from RattleLemmas.Tests use IsTrue };
ghost { from native.List use get_or };

use super::dispatch::{add_choices, assumed_count, dispatch, filled};
use super::scope::{Next, Scope, Switch};
use super::{allocate_storage, is_open, is_unreachable, join};
use crate::builder::is_true;
use crate::function::{Exit, Lowering};
use crate::loans::{Loan, Source};
use crate::place::storage;
use crate::shared::hints::{Hint, Hints};
use crate::shared::spots::{Spot, ceded, laid};
use crate::shared::wrapper::Chain;
use crate::shared::{Shared, leaves};
use crate::{Declined, loans};
use ids::Label;
use mid::Otherwise;
use mir::{Arm, Body, List, Local, Operand, Ty};

pub(super) fn resume<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    scope: Scope<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires { CanResume pass.old scope × HasHints pass.old shared.now hints.old (left_in scope) }
    ensures hints { TakesBut hints.old hints.new (left_in scope) (left_with result) }
    ensures value { Goes (Finishes scope pass.old shared.now) pass.new shared.now result }
    ensures exists { Resumes pass.old pass.new scope result }
{
    match scope {
        Scope::Storage { outer, in_shadow } => {
            end_storage(pass, outer, in_shadow);
            None
        }
        Scope::Block { done, after } => {
            end_block(pass, done, after);
            None
        }
        Scope::Loop { start, after } => {
            end_loop(pass, shared, hints, start, after);
            None
        }
        Scope::OnTrue {
            otherwise,
            before,
            after,
            on_false,
        } => end_on_true(pass, otherwise, before, after, on_false),
        Scope::OnFalse { done, after } => {
            end_on_false(pass, done, after);
            None
        }
        Scope::Arm {
            switch,
            before,
            arms,
            otherwise,
        } => {
            end_arm(pass, &switch, before);
            next_arm(pass, shared, hints, switch, arms, otherwise)
        }
        Scope::LastArm {
            switch,
            before,
            label,
        } => {
            end_arm(pass, &switch, before);
            end_switch(pass, switch, Otherwise::Goto { to: label });
            None
        }
    }
}

pub(super) fn with_storage<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    pointer: Local,
    ty: Ty,
    body: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HasFrame pass.old shared.old × Knows pass.old (suc pointer) }
    ensures hints { left_with result ≤ body_size (body_of body) }
    ensures value {
        let statement = Mir.with_storage pointer (ty_of ty) (body_of body) in
        MayWrite pass.old statement
        → Goes
            (λ last after. WalksStatement pass.old last shared.old after statement)
            pass.new shared.new result
    }
    ensures exists { Begins pass.old pass.new result × KeepsFrame pass.new shared.old shared.new }
{
    if !shared.is_generic && laid::is_rooted(pass, pointer) {
        return in_spare(pass, shared, pointer, ty, body);
    }
    if is_open(pass, shared, pointer) {
        pass.out.declined = Some(Declined::Generic);
        return None;
    }
    let in_shadow = is_shadowed(pass, shared, pointer);
    if !may_be_left(pass, in_shadow) {
        pass.out.declined = Some(Declined::Borrow);
        return None;
    }

    if let Some(wanted) = wanted_spot(pass, shared, pointer) {
        return in_spot(pass, shared, pointer, ty, body, wanted);
    }
    let outer = allocate_storage(pass, shared, pointer, ty);
    pass.owned.push((pointer, ty));
    Some((Scope::Storage { outer, in_shadow }, body))
}

fn wanted_spot(pass: &Lowering<'_>, shared: &Shared, pointer: Local) -> Option<Spot>
    ensures planned {
        shared.now.is_generic ≡ false → get_or pass.now.ceding pointer None ≡ result
    }
    ensures direct { IfSome result λ _. shared.now.is_generic ≡ false }
{
    if shared.is_generic {
        None
    } else {
        ceded::place(pass, pointer)
    }
}

/// A spare local's spot has the storage's bytes.
fn in_spare<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    pointer: Local,
    ty: Ty,
    body: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × HasFrame pass.old shared.now × Knows pass.old (suc pointer) }
    requires rooted {
        (shared.now.is_generic ≡ false) × (is_rooted_in (fixed pass.old) pointer ≡ true)
    }
    ensures hints { left_with result ≤ body_size (body_of body) }
    ensures value {
        let statement = Mir.with_storage pointer (ty_of ty) (body_of body) in
        MayWrite pass.old statement
        → Goes
            (λ last after. WalksStatement pass.old last shared.now after statement)
            pass.new shared.now result
    }
    ensures exists { Begins pass.old pass.new result }
{
    laid::open(pass, shared, pointer, ty);
    pass.owned.push((pointer, ty));
    let (outer, in_shadow) = (None, true);
    Some((Scope::Storage { outer, in_shadow }, body))
}

/// The storage takes the place of the local that its first statement stores to it.
fn in_spot<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    pointer: Local,
    ty: Ty,
    mut body: Body<'a>,
    wanted: Spot,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires exist { IsSet_ pass.old × HasFrame pass.old shared.now × Knows pass.old (suc pointer) }
    requires wanted {
        shared.now.is_generic ≡ false → get_or pass.old.ceding pointer None ≡ Some wanted
    }
    ensures hints { left_with result ≤ body_size (body_of body) }
    ensures value {
        let statement = Mir.with_storage pointer (ty_of ty) (body_of body) in
        shared.now.is_generic ≡ false
        → is_away_in (fixed pass.old) pointer ≡ false
        → (is_shadowed pass.old shared.now pointer ≡ false → HideExits pass.old)
        → MayWrite pass.old statement
        → Goes
            (λ last after. WalksStatement pass.old last shared.now after statement)
            pass.new shared.now result
    }
    ensures exists { Begins pass.old pass.new result }
{
    let in_shadow = is_shadowed(pass, shared, pointer);
    match ceded::offer(pass, pointer, ty, &body, wanted) {
        Some(spot) if !in_shadow => ceded::take(pass, pointer, spot),
        _ => {
            pass.out.declined = Some(Declined::Borrow);
            return None;
        }
    }
    body.next();
    pass.owned.push((pointer, ty));
    let outer = None;
    Some((Scope::Storage { outer, in_shadow }, body))
}

fn is_shadowed(pass: &Lowering<'_>, shared: &Shared, pointer: Local) -> bool
    requires { IsSet_ pass.now × HasFrame pass.now shared.now × Knows pass.now (suc pointer) }
    ensures { result ≡ is_shadowed pass.now shared.now pointer }
{
    !shared.is_generic && (storage::is_unread(pass, pointer) | laid::is_rooted(pass, pointer))
}

/// A loan of memory may be of this storage, so none goes along an exit out of it.
fn may_be_left(pass: &Lowering<'_>, in_shadow: bool) -> bool
    ensures { IsTrue result → in_shadow ≡ false → HideExits pass.now }
{
    if in_shadow {
        return true;
    }
    for exit in pass.exits.as_slice() {
        if !loans::are_hidden(&exit.loans) {
            return false;
        }
    }
    true
}

fn end_storage(pass: &mut Lowering<'_>, outer: Option<Chain>, in_shadow: bool)
    requires { IsSet_ pass.old }
    ensures value { EndsStorage pass.old pass.new outer in_shadow }
    ensures exists { Proceeds pass.old pass.new }
{
    pass.owned.pop();
    if !in_shadow {
        loans::forget(&mut pass.loans, Source::Memory);
    }
    leaves::free_storage(pass, outer);
}

pub(super) fn block<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    hint: Hint,
    body: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HasHints pass.old shared.now hints.old 0 }
    ensures hints {
        left_with result ≤ body_size (body_of body) × Takes hints.old hints.new 0
    }
    ensures value {
        let statement = Mir.block (body_of body) in
        Goes
          (λ last after. WalksStatement pass.old last shared.now after statement)
          pass.new shared.now result
    }
    ensures exists { Begins pass.old pass.new result }
{
    let after = leaves::lasting(pass, shared, hints, hint);
    let done = pass.out.new_label();
    enter(pass, done, &after);
    Some((Scope::Block { done, after }, body))
}

fn end_block(pass: &mut Lowering<'_>, done: Label, after: Vec<Loan>)
    requires {
        IsSet_ pass.old × IsAhead pass.old [ done.id ] × Knows pass.old (borrowers after)
    }
    ensures value { EndsBlock pass.old pass.new done (loans_of after) }
    ensures exists { Succeeds pass.old pass.new [ done.id ] None }
{
    leave(pass, after);
    pass.out.bind(done);
}

pub(super) fn loop_forever<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    hint: Hint,
    body: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HasHints pass.old shared.now hints.old 0 }
    ensures hints {
        left_with result ≤ body_size (body_of body) × Takes hints.old hints.new 0
    }
    ensures value {
        let statement = Mir.loop (body_of body) in
        Goes
          (λ last after. WalksStatement pass.old last shared.now after statement)
          pass.new shared.now result
    }
    ensures exists { Begins pass.old pass.new result }
{
    let after = leaves::lasting(pass, shared, hints, hint);
    if !has_planned(shared, &pass.loans, &after) {
        pass.out.declined = Some(Declined::Borrow);
        return None;
    }
    pass.loans = loans::copy(&after);
    let start = pass.out.new_label();
    pass.out.bind(start);
    enter(pass, start, &after);
    Some((Scope::Loop { start, after }, body))
}

fn end_loop(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    start: Label,
    after: Vec<Loan>,
)
    requires { IsSet_ pass.old × Knows pass.old (borrowers after) }
    ensures value { EndsLoop pass.old pass.new start (loans_of after) shared.now.is_generic }
    ensures hints { Takes hints.old hints.new 0 }
    ensures exists { Proceeds pass.old pass.new }
{
    leave(pass, after);
    pass.out.jump(start);
    leaves::end_path(pass, shared, hints);
}

/// Lets the code that follows exit to the target.
fn enter(pass: &mut Lowering<'_>, target: Label, after: &[Loan])
    ensures { Enters pass.old pass.new target (loans_of after.now) }
{
    pass.exits.push(Exit {
        target,
        loans: loans::copy(after),
    });
}

fn leave(pass: &mut Lowering<'_>, after: Vec<Loan>)
    requires { IsSet_ pass.old × Knows pass.old (borrowers after) }
    ensures value { Leaves pass.old pass.new (loans_of after) }
    ensures exists { Proceeds pass.old pass.new }
{
    pass.exits.pop();
    join(pass, after);
}

pub(super) fn cond<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    hint: Hint,
    condition: Operand,
    on_true: Body<'a>,
    on_false: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (named_by condition)
        × HasHints pass.old shared.now hints.old 0
    }
    ensures hints {
        left_with result ≤ body_size (body_of on_true) + body_size (body_of on_false)
        × Takes hints.old hints.new 0
    }
    ensures value {
        let statement =
          Mir.cond (operand_of condition) (body_of on_true) (body_of on_false) in
        Goes
          (λ last after. WalksStatement pass.old last shared.now after statement)
          pass.new shared.now result
    }
    ensures exists { Begins pass.old pass.new result }
{
    if !leaves::is_closed(pass, shared, condition) {
        pass.out.declined = Some(Declined::Generic);
        return None;
    }

    let before = loans::copy(&pass.loans);
    let after = leaves::lasting(pass, shared, hints, hint);
    if !covers_skip(shared, &on_false, &before, &after) {
        pass.out.declined = Some(Declined::Borrow);
        return None;
    }
    let flag = pass.word(condition);
    let otherwise = pass.out.skip_unless(is_true(flag));
    let scope = Scope::OnTrue {
        otherwise,
        before,
        after,
        on_false,
    };
    Some((scope, on_true))
}

/// Where there is no second branch, the loans at the test go on.
fn covers_skip(shared: &Shared, on_false: &Body<'_>, before: &[Loan], after: &[Loan]) -> bool
    ensures {
        IsTrue result
        → shared.now.is_generic ≡ false
        → body_of on_false.now ≡ Mir.skip
        → AreAmong (loans_of after.now) (loans_of before.now)
    }
{
    !on_false.is_empty() || has_planned(shared, before, after)
}

/// Only where nothing is generic do the loans come from a plan.
fn has_planned(shared: &Shared, before: &[Loan], after: &[Loan]) -> bool
    ensures {
        IsTrue result
        → shared.now.is_generic ≡ false
        → AreAmong (loans_of after.now) (loans_of before.now)
    }
{
    shared.is_generic || loans::covers(before, after)
}

fn end_on_true<'a, level l>(
    pass: &mut Lowering<'_>,
    otherwise: Label,
    before: Vec<Loan>,
    after: Vec<Loan>,
    on_false: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × IsAhead pass.old [ otherwise.id ]
        × Knows pass.old (borrowers before)
        × Knows pass.old (borrowers after)
    }
    ensures hints { left_with result ≤ body_size (body_of on_false) }
    ensures value {
        (shared : _)
        → Goes
            (EndsOnTrue otherwise
              (loans_of before)
              (loans_of after)
              (body_of on_false)
              pass.old shared)
            pass.new shared result
    }
    ensures exists { Succeeds pass.old pass.new [ otherwise.id ] result }
{
    join(pass, loans::copy(&after));
    if on_false.is_empty() {
        pass.out.bind(otherwise);
        return None;
    }

    let done = pass.out.new_label();
    pass.out.jump(done);
    pass.out.bind(otherwise);
    pass.loans = before;
    Some((Scope::OnFalse { done, after }, on_false))
}

fn end_on_false(pass: &mut Lowering<'_>, done: Label, after: Vec<Loan>)
    requires {
        IsSet_ pass.old × IsAhead pass.old [ done.id ] × Knows pass.old (borrowers after)
    }
    ensures value { EndsOnFalse pass.old pass.new done (loans_of after) }
    ensures exists { Succeeds pass.old pass.new [ done.id ] None }
{
    join(pass, after);
    pass.out.bind(done);
}

pub(super) fn switch<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    hint: Hint,
    value: Operand,
    arms: List<'a, Arm<'a>>,
    otherwise: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (named_by value)
        × HasHints pass.old shared.now hints.old (arms_size (arms_with body_of arms otherwise))
    }
    ensures hints {
        TakesBut hints.old hints.new
          (arms_size (arms_with body_of arms otherwise))
          (left_with result)
    }
    ensures value {
        let statement =
          Mir.switch (operand_of value) (arms_with body_of arms otherwise) in
        Goes
          (λ last after. WalksStatement pass.old last shared.now after statement)
          pass.new shared.now result
    }
    ensures exists { Begins pass.old pass.new result }
{
    if !leaves::is_closed(pass, shared, value) {
        pass.out.declined = Some(Declined::Generic);
        return None;
    }

    let after = leaves::lasting(pass, shared, hints, hint);
    let count = assumed_count(&pass.out.pending, value);
    let start = pass.out.new_label();
    let done = pass.out.new_label();
    pass.out.jump(start);

    let switch = Switch {
        value,
        start,
        done,
        after,
        cases: Vec::new(),
        count,
    };
    next_arm(pass, shared, hints, switch, arms, otherwise)
}

fn next_arm<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &mut Hints,
    mut switch: Switch,
    mut arms: List<'a, Arm<'a>>,
    otherwise: Body<'a>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires {
        CanSwitch pass.old switch
        × HasHints pass.old shared.now hints.old (arms_size (arms_with body_of arms otherwise))
    }
    ensures hints {
        TakesBut hints.old hints.new
          (arms_size (arms_with body_of arms otherwise))
          (left_with result)
    }
    ensures value {
        Goes
          (EndsArms switch (arms_with body_of arms otherwise) pass.old shared.now)
          pass.new shared.now result
    }
    ensures exists { Succeeds pass.old pass.new (waited_by_switch switch) result }
{
    if let Some(arm) = arms.next() {
        let Arm { keys, body } = arm;
        let (label, before) = begin_arm(pass);
        add_choices(&mut switch.cases, keys, label);
        let scope = Scope::Arm {
            switch,
            before,
            arms,
            otherwise,
        };
        return Some((scope, body));
    }

    if is_unreachable(otherwise.clone()) {
        leaves::take_hint(pass, shared, hints);
        end_switch(pass, switch, Otherwise::Stuck);
        return None;
    }
    let (label, before) = begin_arm(pass);
    let scope = Scope::LastArm {
        switch,
        before,
        label,
    };
    Some((scope, otherwise))
}

/// Gives the arm's label, and the loans that each arm starts from.
fn begin_arm(pass: &mut Lowering<'_>) -> (Label, Vec<Loan>)
    requires { IsSet_ pass.old }
    ensures value { BeginsArm pass.old pass.new result.0 × (result.1 ≡ pass.old.loans) }
    ensures exists { Proceeds pass.old pass.new }
{
    let label = pass.out.new_label();
    let before = loans::copy(&pass.loans);
    pass.out.bind(label);
    (label, before)
}

fn end_arm(pass: &mut Lowering<'_>, switch: &Switch, before: Vec<Loan>)
    requires {
        IsSet_ pass.old
        × Knows pass.old (borrowers before)
        × Knows pass.old (borrowers switch.now.after)
    }
    ensures value { EndsArm pass.old pass.new switch.now (loans_of before) }
    ensures exists { Proceeds pass.old pass.new }
{
    join(pass, loans::copy(&switch.after));
    pass.loans = before;
    pass.out.jump(switch.done);
}

fn end_switch<level l>(pass: &mut Lowering<'_>, switch: Switch, default: Otherwise)
where
    l >= 1,
    logic l
    requires { CanSwitch pass.old switch }
    ensures value { EndsSwitch pass.old pass.new switch switch.cases default }
    ensures exists { Succeeds pass.old pass.new (waited_by_switch switch) None }
{
    let Switch {
        value,
        start,
        done,
        after,
        cases,
        count,
    } = switch;
    pass.out.bind(start);
    let rows = filled(cases, count, default);
    dispatch(pass, value, &rows, default);
    pass.out.bind(done);
    pass.loans = after;
}
