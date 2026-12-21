// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Statements and control flow.

ghost { from Prim.Native.Nat use suc };
ghost { from Rattle.mir.specs.Bodies use body_of, statement_of };
ghost { from Rattle.mir.specs.Meaning use abort_kind_of, ty_of };
ghost { from Rattle.mir.specs.Size use body_size, statement_size };
ghost { from Rattle.o3_tracking.specs.Reading.Statements use target_at };
ghost { from Rattle.o3_tracking.specs.Shared.Loans use AreAmong, AreOfOthers };
ghost { from Rattle.o3_tracking.specs.Shared.Spots use ends_path };
ghost { from Rattle.to_mid.specs.Internal.Calls use Traps };
ghost { from Rattle.to_mid.specs.Internal.Code use Writes };
ghost { from Rattle.to_mid.specs.Internal.Control.Following use Follows };
ghost { from Rattle.to_mid.specs.Internal.Control.Scopes use Begins, Goes, left_with };
ghost {
  from Rattle.to_mid.specs.Internal.Control.Walking use
    CoversNames, IsClosed, Joins, WalksBody, WalksFront, WalksLeaves, WalksStatement, type_in
};
ghost {
  from Rattle.to_mid.specs.Internal.Existing use
    Calls, Grows, HasFrame, IsSet as IsSet_, IsSound, KeepsFrame, Knows, Proceeds, Stays, borrowers,
    named_by_leaf
};
ghost { from Rattle.to_mid.specs.Internal.Shaped use NamesSized, is_direct };
ghost { from Rattle.to_mid.specs.Internal.Shared.Hints use HasHints, Takes, TakesBut };
ghost { from Rattle.to_mid.specs.Internal.Shared.Lending use loans_of };
ghost { from Rattle.to_mid.specs.Internal.Shared.Storing use AllocatesIn };
ghost { from Rattle.to_mid.specs.Internal.Slots use fixed, is_away_in };
ghost {
  from Rattle.to_mid.specs.Internal.Statements use
    LowersStatement, MayWrite, exits_in, labels_of, loans_in, owned_in
};
ghost { use Rattle.x64_refinement.specs.Internal.Statement as Emitting };
ghost { use RattleLanguage.Syntax as Mir };
ghost { from RattleLemmas.Tests use IsFalse, IsTrue };
ghost { from native.List use get_or };

mod compound;
pub(crate) mod dispatch;
mod ended;
mod scope;

use crate::builder::Builder;
use crate::call::{callees, results};
use crate::function::{Lowering, names};
use crate::loans::Loan;
use crate::place::{access, bulk, storage};
use crate::shared::hints::{Hint, Hints};
use crate::shared::spots::{answer, relay};
use crate::shared::wrapper::Chain;
use crate::shared::{Shared, leaves};
use crate::{Declined, assign, call, coroutine, loans, vector};
use ended::Ended;
use ids::Label;
use mid::Term;
use mir::{AbortKind, Body, Local, Operand, Statement, Ty, Walk};
use o3_graph::Target;
use object::{Runtime, Symbol};
use scope::{Next, Scope};

/// A compound statement, with the depth of the temporaries before it.
#[derive(Drop)]
struct Begun<'a> {
    scope: Scope<'a>,
    depth: u32,
}

pub(crate) fn lower_body<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    body: Body<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.old
        × HasHints pass.old shared.old hints.old (body_size (body_of body))
    }
    ensures hints { Takes hints.old hints.new (body_size (body_of body)) }
    ensures value { WalksBody pass.old pass.new shared.old shared.new (body_of body) }
    ensures exists { Proceeds pass.old pass.new × KeepsFrame pass.new shared.old shared.new }
{
    let mut walk = Walk::new(body);
    let mut ended = Ended::new();
    'walk: loop {
        if let Some(statement) = walk.next() {
            let (depth, mut rest) = (pass.out.depth, walk.rest());
            ended.pass(&statement);
            let next = lower_statement(pass, shared, hints, statement, &mut rest);
            ended.enter(pass, depth, &next);
            walk.go_to(rest);
            go_on(&mut pass.out, &mut walk, depth, next);
        } else if let Some(Begun { scope, depth }) = walk.leave() {
            let part = ended.leave(&scope);
            let next = compound::resume(pass, shared, hints, scope);
            ended.enter(pass, depth, &next);
            go_on(&mut pass.out, &mut walk, depth, next);
            ended::forget(&mut pass.out, part);
        } else {
            return;
        }
    }
}

#[inline(always)]
fn go_on<'a>(out: &mut Builder, walk: &mut Walk<'a, Begun<'a>>, depth: u32, next: Next<'a>)
    requires { IsSound out.old × (depth ≤ out.old.graph.area) }
    ensures value { Follows out.old out.new walk.old walk.new depth next }
    ensures exists { Grows out.old out.new }
{
    match next {
        Some((scope, body)) => walk.enter(body, Begun { scope, depth }),
        None => free_temporaries(out, depth),
    }
}

pub(crate) fn free_temporaries(out: &mut Builder, depth: u32)
    requires { IsSound out.old × (depth ≤ out.old.graph.area) }
    ensures within { out.old.depth ≤ out.old.graph.area }
    ensures sets { out.new ≡ record out.old { depth = depth } }
    ensures exists { Grows out.old out.new }
{
    out.depth = depth;
}

/// It may take the next statement too, if that stores the value.
fn lower_statement<'a, level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    statement: Statement<'a>,
    rest: &mut Body<'_>,
) -> Next<'a>
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.old
        × HasHints pass.old shared.old hints.old
            (statement_size (statement_of statement) + body_size (body_of rest.old))
    }
    ensures hints {
        TakesBut hints.old hints.new
          (statement_size (statement_of statement) + body_size (body_of rest.old))
          (left_with result + body_size (body_of rest.new))
    }
    ensures value {
        Goes
          (λ last after.
            WalksFront pass.old last shared.old after
              (statement_of statement)
              (body_of rest.old)
              (body_of rest.new))
          pass.new shared.new result
    }
    ensures exists { Begins pass.old pass.new result × KeepsFrame pass.new shared.old shared.new }
{
    hooks::statement(
        &statement,
        &pass.out.graph,
        &pass.out.block,
        pass.out.pending.len(),
    );
    if names::named_by_leaf(&statement) > pass.types.len() as u64 {
        pass.out.declined = Some(Declined::IllTyped);
        return None;
    } else if let Some(first) = pass.out.declined {
        pass.out.declined = Some(first);
        return None;
    } else if writes_owned(pass, &statement) {
        pass.out.declined = Some(Declined::Storage);
        return None;
    }

    let hint = leaves::take_hint(pass, shared, hints);
    match statement {
        Statement::WithStorage(pointer, ty, body) => compound::with_storage(
            pass, shared, pointer, ty, body,
        ),
        Statement::Cond(condition, on_true, on_false) => compound::cond(
            pass, shared, hints, hint, condition, on_true, on_false,
        ),
        Statement::Switch(value, arms, otherwise) => compound::switch(
            pass, shared, hints, hint, value, arms, otherwise,
        ),
        Statement::Block(body) => compound::block(pass, shared, hints, hint, body),
        Statement::Loop(body) => compound::loop_forever(pass, shared, hints, hint, body),
        Statement::Exit(count) => {
            exit(pass, count as usize);
            leaves::end_path(pass, shared, hints);
            None
        }
        Statement::Label(number) => {
            label(pass, number);
            None
        }
        leaf => {
            lower_any_leaf(pass, shared, hints, hint, leaf, rest);
            None
        }
    }
}

fn lower_any_leaf<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    hints: &mut Hints,
    hint: Hint,
    statement: Statement<'_>,
    rest: &mut Body<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.old
        × Knows pass.old (named_by_leaf statement)
        × HasHints pass.old shared.old hints.old (body_size (body_of rest.old))
    }
    ensures hints {
        TakesBut hints.old hints.new (body_size (body_of rest.old)) (body_size (body_of rest.new))
    }
    ensures value {
        CoversNames pass.old shared.old (statement_of statement)
        → WalksLeaves pass.old pass.new shared.old shared.new
            (statement_of statement)
            (body_of rest.old)
            (body_of rest.new)
    }
    ensures exists { Stays pass.old pass.new × KeepsFrame pass.new shared.old shared.new }
{
    if shared.is_generic {
        leaves::lower_leaf(pass, shared, hints, hint, statement, rest);
    } else if ends_path(&statement) {
        leaves::lower_closed(pass, shared, statement);
        leaves::end_path(pass, shared, hints);
    } else if !answer::answer(pass, shared, hints, &statement, rest) {
        lower_with_next(pass, shared, hints, statement, rest);
    }
}

fn lower_with_next<level l>(
    pass: &mut Lowering<'_>,
    shared: &Shared,
    hints: &Hints,
    statement: Statement<'_>,
    rest: &mut Body<'_>,
)
where
    l >= 1,
    logic l
    requires {
        IsSet_ pass.old
        × HasFrame pass.old shared.now
        × Knows pass.old (named_by_leaf statement)
        × (shared.now.is_generic ≡ false)
    }
    ensures shorter { body_size (body_of rest.new) ≤ body_size (body_of rest.old) }
    ensures value {
        CoversNames pass.old shared.now (statement_of statement)
        → WalksLeaves pass.old pass.new shared.now shared.now
            (statement_of statement)
            (body_of rest.old)
            (body_of rest.new)
    }
    ensures exists { Stays pass.old pass.new }
{
    match statement {
        Statement::Assign(local, rvalue) => relay::assign(pass, shared, hints, local, rvalue, rest),
        other => leaves::lower_closed(pass, shared, other),
    }
}

fn ends_path(statement: &Statement<'_>) -> bool
    ensures { IsTrue result → ends_path (statement_of statement.now) ≡ true }
{
    matches!(
        statement,
        Statement::Return(_) | Statement::Abort(_) | Statement::Unreachable
    )
}

/// A statement that has no body, doesn't exit and names nothing open.
pub(crate) fn lower_leaf<level l>(pass: &mut Lowering<'_>, statement: Statement<'_>)
where
    l >= 1,
    logic l
    requires exist {
        IsSet_ pass.old × Knows pass.old (named_by_leaf statement) × NamesSized pass.old statement
    }
    requires kind { is_direct statement ≡ true }
    ensures value { LowersStatement pass.old pass.new (statement_of statement) }
    ensures exists { Stays pass.old pass.new }
{
    match statement {
        Statement::Assign(local, rvalue) => assign::assign(pass, local, rvalue),
        Statement::Store(place, value) => access::store(pass, place, value),
        Statement::Bulk(local, op, operands) => bulk::bulk(pass, local, op, operands),
        Statement::Call(local, callee, arguments) => call::call(pass, local, callee, arguments),

        Statement::Return(value) => results::return_value(pass, value),
        Statement::Abort(kind) => abort(pass, kind),
        Statement::Unreachable => unreachable(pass),

        Statement::Vector(local, op) => vector::vector(pass, local, op),
        _ => unreachable!(),
    }
}

fn is_open<level l>(pass: &Lowering<'_>, shared: &Shared, local: Local) -> bool
where
    l >= 1,
    logic l
    requires { HasFrame pass.now shared.now × Knows pass.now (suc local) }
    ensures value {
        IsFalse result
        → shared.now.is_generic ≡ true
        → IsClosed pass.now shared.now (Mir.copy local)
    }
    ensures own {
        IsFalse result → shared.now.is_generic ≡ false → is_away_in (fixed pass.now) local ≡ false
    }
    ensures free { IsFalse result → AreOfOthers (loans_in pass.now) local }
{
    !(leaves::is_closed(pass, shared, Operand::Copy(local)) & loans::lack(&pass.loans, local))
}

fn allocate_storage<level l>(
    pass: &mut Lowering<'_>,
    shared: &mut Shared,
    pointer: Local,
    ty: Ty,
) -> Option<Chain>
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old × HasFrame pass.old shared.old × Knows pass.old (suc pointer) }
    ensures value {
        (shared.old.is_generic ≡ true → IsClosed pass.old shared.old (Mir.copy pointer))
        → (shared.old.is_generic ≡ false → is_away_in (fixed pass.old) pointer ≡ false)
        → (shared.old.is_generic ≡ false → get_or pass.old.ceding pointer None ≡ None)
        → AreOfOthers (loans_in pass.old) pointer
        → AllocatesIn pass.old pass.new shared.old shared.new pointer (ty_of ty) result
    }
    ensures exists { Stays pass.old pass.new × KeepsFrame pass.new shared.old shared.new }
{
    if shared.is_generic {
        return leaves::allocate_storage(pass, shared, pointer, ty);
    }
    if storage::is_unread(pass, pointer) {
        storage::hide_storage(pass, pointer, ty);
        None
    } else {
        storage::allocate_storage(pass, pointer, ty);
        None
    }
}

/// MIR doesn't find a label inside storage.
fn label<level l>(pass: &mut Lowering<'_>, number: u32)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value {
        (shared : _) → WalksStatement pass.old pass.new shared shared (Mir.label number)
    }
    ensures exists { Proceeds pass.old pass.new }
{
    if pass.owned.is_empty() {
        pass.loans.clear();
        coroutine::resume_here(pass, number as usize);
    } else {
        pass.out.declined = Some(Declined::Storage);
    }
}

pub(crate) fn owned_type(pass: &Lowering<'_>, local: Local) -> Option<Ty>
    ensures { type_in result ≡ owned_in pass.now.owned local }
{
    for &(own, ty) in &pass.owned {
        if own == local {
            return Some(ty);
        }
    }
    None
}

fn writes_owned(pass: &Lowering<'_>, statement: &Statement<'_>) -> bool
    ensures { IsFalse result → MayWrite pass.now (statement_of statement.now) }
{
    match *statement {
        Statement::Assign(local, _)
        | Statement::Vector(local, _)
        | Statement::Bulk(local, ..)
        | Statement::Call(local, ..)
        | Statement::ReadConstant(local, ..)
        | Statement::WithStorage(local, ..) => owned_type(pass, local).is_some(),
        _ => false,
    }
}

/// Goes on with only these loans.
pub(crate) fn join(pass: &mut Lowering<'_>, after: Vec<Loan>)
    requires { IsSet_ pass.old × Knows pass.old (borrowers after) }
    ensures value { Joins pass.old pass.new (loans_of after) }
    ensures exists { Stays pass.old pass.new }
{
    if !loans::covers(&pass.loans, &after) {
        pass.out.declined = Some(Declined::Borrow);
    }
    pass.loans = after;
}

fn exit<level l>(pass: &mut Lowering<'_>, depth: usize)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { (shared : _) → WalksStatement pass.old pass.new shared shared (Mir.exit depth) }
    ensures exists { Stays pass.old pass.new }
{
    if depth >= pass.exits.len() {
        return pass.out.declined = Some(Declined::IllTyped);
    }
    let label = target(pass, depth);
    if !covers_exit(pass, depth) {
        pass.out.declined = Some(Declined::Borrow);
        return;
    }
    pass.out.jump(label);
}

fn covers_exit(pass: &Lowering<'_>, depth: usize) -> bool
    requires { depth < length pass.now.exits }
    ensures {
        let exits = exits_in pass.now in
        IsTrue result → AreAmong (get_or exits (length exits - 1 - depth) []) (loans_in pass.now)
    }
{
    loans::covers(&pass.loans, &pass.exits[pass.exits.len() - 1 - depth].loans)
}

fn target(pass: &Lowering<'_>, depth: usize) -> Label
    requires { depth < length pass.now.exits }
    ensures { result.id ≡ target_at (labels_of pass.now) depth }
{
    pass.exits[pass.exits.len() - 1 - depth].target
}

fn unreachable<level l>(pass: &mut Lowering<'_>)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { LowersStatement pass.old pass.new Mir.unreachable }
    ensures exists { Stays pass.old pass.new }
{
    pass.out.end(Term::Stuck);
}

pub(crate) fn abort<level l>(pass: &mut Lowering<'_>, kind: AbortKind)
where
    l >= 1,
    logic l
    requires { IsSet_ pass.old }
    ensures value { LowersStatement pass.old pass.new (Mir.abort (abort_kind_of kind)) }
    ensures exists { Stays pass.old pass.new }
{
    trap(&mut pass.out, kind);
}

pub(crate) fn trap(out: &mut crate::builder::Builder, kind: AbortKind)
    requires { IsSound out.old }
    ensures value { Writes out.old out.new (Traps (abort_kind_of kind)) }
    ensures exists { Calls out.old out.new }
{
    let target = Target::Symbol(Symbol::Runtime(trap_for(kind)));
    let callee = callees::callee(out, target, &[], &[]);
    out.call_bare(callee);
    out.end(Term::Stuck);
}

fn trap_for(kind: AbortKind) -> Runtime
    ensures { result ≡ Emitting.trap_for (abort_kind_of kind) }
{
    match kind {
        AbortKind::UserAbort => Runtime::Panic,
        _ => Runtime::Overflow,
    }
}

/// Code after it could have a label.
fn is_unreachable(mut body: Body<'_>) -> bool
    ensures { IsTrue result → body_of body ≡ Mir.◌⨾◌ Mir.unreachable Mir.skip }
{
    let Some(Statement::Unreachable) = body.next() else {
        return false;
    };
    body.is_empty()
}
